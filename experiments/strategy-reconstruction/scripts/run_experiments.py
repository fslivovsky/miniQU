#!/usr/bin/env python3
"""Run the experiment: prepare instances, run all configurations, negative tests, certificates.

Results are appended to a JSONL file, one object per (instance, variant, config) run.
Usage:
  run_experiments.py --instances DIR --work DIR --results FILE [--timeout S] [--jobs N]
"""
import argparse
import glob
import json
import os
import resource
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
from qrecon.corrupt import KINDS, corrupt  # noqa: E402
from qrecon.pipeline import prepare  # noqa: E402
from qrecon.qbf import parse_qdimacs  # noqa: E402
from qrecon.strategy import read_strategy  # noqa: E402

CONFIGS = ['B0', 'B1', 'R0', 'R0+', 'R1', 'R2', 'R3', 'R4', 'R4-noET', 'R4-noinc',
           'R5-short', 'R5-unassigned', 'R5-invalidated', 'R6-batch']
NEG_CONFIGS = ['B0', 'R1', 'R4', 'R5-short', 'R6-batch']


def family(name):
    return name.split('_')[0]


def limit(mem_mb):
    def f():
        resource.setrlimit(resource.RLIMIT_AS, (mem_mb << 20, mem_mb << 20))
    return f


def run_one(cfg, formula, strategy, order, timeout, mem_mb, cert=None):
    cmd = [sys.executable, os.path.join(HERE, 'run_config.py'), cfg, formula, strategy,
           '--timeout', str(timeout)]
    if order:
        cmd += ['--order', order]
    if cert:
        cmd += ['--cert', cert, '--check-cert']
    t0 = time.perf_counter()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 30,
                           preexec_fn=limit(mem_mb))
        if r.returncode != 0 or not r.stdout.strip():
            err = r.stderr.strip().splitlines()
            status = 'MEMOUT' if 'MemoryError' in r.stderr else 'ERROR'
            return dict(config=cfg, status=status, error=err[-1] if err else '',
                        wall=time.perf_counter() - t0)
        res = json.loads(r.stdout.strip().splitlines()[-1])
    except subprocess.TimeoutExpired:
        res = dict(config=cfg, status='TIMEOUT')
    res['wall'] = time.perf_counter() - t0
    if res.get('status') == 'TIMEOUT':
        res['time'] = timeout
    return res


def name_of(inst):
    name = os.path.basename(inst)
    for ext in ('.gz', '.qdimacs', '.qcir', '.qdimacs'):
        if name.endswith(ext):
            name = name[:-len(ext)]
    return name


def prep(inst, work, solve_timeout, mem_mb, prep_timeout):
    """Prepare one instance in a child process with a memory and time limit, so that one
    large proof cannot take the whole run down; failures are recorded as PREP_MEMOUT /
    PREP_TIMEOUT / PREP_ERROR."""
    name = name_of(inst)
    mf = os.path.join(work, name + '.meta.json')
    if not os.path.exists(mf):
        cmd = [sys.executable, os.path.join(HERE, 'prepare.py'), inst, '--out', work,
               '--timeout', str(solve_timeout)]
        status, err = None, ''
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, preexec_fn=limit(mem_mb),
                               timeout=solve_timeout + prep_timeout)
            if r.returncode != 0:
                err = (r.stderr.strip().splitlines() or [''])[-1]
                status = 'PREP_MEMOUT' if ('MemoryError' in r.stderr or r.returncode < 0
                                           or 'std::bad_alloc' in r.stderr) else 'PREP_ERROR'
        except subprocess.TimeoutExpired:
            status = 'PREP_TIMEOUT'
        if status and not os.path.exists(mf):
            with open(mf, 'w') as f:
                json.dump(dict(instance=name, path=inst, status=status, error=err), f)
        for ext in ('.trace', '.qlrup', '.qlrup.trim'):   # leftovers of a killed preparation
            if os.path.exists(os.path.join(work, name + ext)):
                os.remove(os.path.join(work, name + ext))
    return json.load(open(mf))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--instances', required=True)
    ap.add_argument('--work', required=True)
    ap.add_argument('--results', required=True)
    ap.add_argument('--timeout', type=float, default=300)
    ap.add_argument('--solve-timeout', type=float, default=300)
    ap.add_argument('--jobs', type=int, default=3)
    ap.add_argument('--mem', type=int, default=6000)
    ap.add_argument('--prep-mem', type=int, default=16000,
                    help='memory limit (MB) for preparing one instance (solver + replay)')
    ap.add_argument('--prep-timeout', type=float, default=3600,
                    help='time limit (s) for proof replay and extraction of one instance')
    ap.add_argument('--configs', default=','.join(CONFIGS))
    ap.add_argument('--neg', type=int, default=4, help='corrupted variants per instance')
    ap.add_argument('--neg-max-rules', type=int, default=20000)
    ap.add_argument('--cert-config', default='R4')
    ap.add_argument('--neg-configs', default=','.join(NEG_CONFIGS))
    ap.add_argument('--only', default=None, help='substring filter on instance names')
    ap.add_argument('--cert-only', action='store_true', help='only the certificate runs')
    ap.add_argument('--no-cert', action='store_true')
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    insts = sorted(f for pat in ('*.qdimacs', '*.qcir', '*.qcir.gz')
                   for f in glob.glob(os.path.join(a.instances, pat)))
    if a.only:
        insts = [i for i in insts if a.only in i]
    configs = a.configs.split(',')

    # 1. preparation (solving with traces, proof replay + validation, extraction)
    with ThreadPoolExecutor(a.jobs) as ex:
        metas = list(ex.map(lambda i: prep(i, a.work, a.solve_timeout, a.prep_mem,
                                           a.prep_timeout), insts))
    with open(a.results + '.instances.json', 'w') as f:
        json.dump(metas, f, indent=1)
    ok = [(i, m) for i, m in zip(insts, metas) if m.get('status') == 'OK']
    print(f"{len(ok)} of {len(insts)} instances prepared", flush=True)

    # 2. jobs
    jobs = []
    for inst, m in ok:
        base = os.path.join(a.work, m['instance'])
        inst = m.get('formula', inst)   # QCIR: the prenex CNF the strategy refers to
        if not a.cert_only:
            for cfg in configs:
                jobs.append((inst, m, 'orig', cfg, base + '.dl', base + '.order', None))
        if not a.no_cert:
            jobs.append((inst, m, 'orig', a.cert_config + '+cert', base + '.dl', base + '.order',
                         base + '.cert'))
        if a.neg and not a.cert_only and m['dl_rules'] <= a.neg_max_rules:
            qbf = parse_qdimacs(inst)
            st = read_strategy(base + '.dl')
            k = 0
            for seed in range(100):
                if k >= a.neg * len(KINDS):
                    break
                kind = KINDS[seed % len(KINDS)]
                c = corrupt(qbf, st, kind, seed)
                if c is None:
                    continue
                k += 1
                f = f"{base}.neg_{kind}_{seed}.dl"
                c.write(f)
                for cfg in a.neg_configs.split(','):
                    jobs.append((inst, m, f'neg:{kind}:{seed}', cfg, f, None, None))
    print(f"{len(jobs)} runs", flush=True)

    def work(job):
        inst, m, variant, cfg, dl, order, cert = job
        real = cfg.replace('+cert', '')
        res = run_one(real, inst, dl, order if real.startswith('R0') else None, a.timeout,
                      a.mem, cert)
        res['config'] = cfg
        res['instance'] = m['instance']
        res['family'] = family(m['instance'])
        res['variant'] = variant
        res['truth'] = m.get('truth', 'false')
        return res
    done = 0
    t0 = time.time()
    with open(a.results, 'a') as out, ThreadPoolExecutor(a.jobs) as ex:
        for res in ex.map(work, jobs):
            out.write(json.dumps(res) + '\n')
            out.flush()
            done += 1
            if done % 50 == 0:
                print(f"{done}/{len(jobs)} runs, {time.time() - t0:.0f}s", flush=True)


if __name__ == '__main__':
    main()
