#!/usr/bin/env python3
"""Fuzz test of the QCIR/QLRUP pipeline: random QCIR instances with a known truth value
(generator: tests/qcir_fuzz.py of the miniQU rewrite), solved with a QLRUP proof; the proof is
replayed and checked, the strategy extracted, checked by brute force against the circuit, and
validated by B0, R0+ and R1.  Usage: fuzz_qcir.py GENERATOR N [--vars V --gates G --blocks B]"""
import argparse
import json
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from qrecon.baseline import validate_direct  # noqa: E402
from qrecon.pipeline import prepare_qcir  # noqa: E402
from qrecon.qbf import parse_qdimacs  # noqa: E402
from qrecon.qcir import QCIR  # noqa: E402
from qrecon.qcir_eval import check  # noqa: E402
from qrecon.recon import CONFIGS, Reconstructor  # noqa: E402
from qrecon.strategy import read_strategy  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument('generator')
ap.add_argument('n', type=int)
ap.add_argument('--start', type=int, default=0)
ap.add_argument('--vars', default='12')
ap.add_argument('--gates', default='30')
ap.add_argument('--blocks', default='5')
ap.add_argument('--cnf', action='store_true')
ap.add_argument('--configs', default='R0+,R1')
a = ap.parse_args()
bad = 0
stats = {}
with tempfile.TemporaryDirectory() as d:
    for seed in range(a.start, a.start + a.n):
        f = os.path.join(d, f'f{seed}.qcir')
        cmd = [sys.executable, a.generator, str(seed), '--vars', a.vars, '--gates', a.gates,
               '--blocks', a.blocks] + (['--cnf'] if a.cnf else [])
        txt = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
        open(f, 'w').write(txt)
        expected = 'true' if '# expected: SAT' in txt else 'false'
        m = prepare_qcir(f, d, 60)
        key = (m['status'], m.get('truth'))
        stats[str(key)] = stats.get(str(key), 0) + 1
        problems = []
        if m['status'] != 'OK':
            problems.append(f"status {m['status']} {m.get('error', '')}")
        else:
            if m['truth'] != expected:
                problems.append(f"solver says {m['truth']}, expected {expected}")
            st = read_strategy(os.path.join(d, f'f{seed}.dl'))
            qc = QCIR(f)
            if check(qc, st, m['side']) is False:
                problems.append("brute force: strategy does not win")
            qbf = parse_qdimacs(m['formula'])
            if validate_direct(qbf, st)['status'] != 'VALID':
                problems.append("B0 rejects")
            st2 = read_strategy(os.path.join(d, f'f{seed}.dl'), os.path.join(d, f'f{seed}.order'))
            for c in a.configs.split(','):
                cert = os.path.join(d, 'c.cert')
                r = Reconstructor(qbf, st2, cert=cert, **CONFIGS[c]).run()
                if r['status'] == 'SUCCESS' and not r.get('cert_error'):
                    from qrecon.cert import check_certificate
                    cr = check_certificate(qbf, st2, cert)
                    if not cr['cert_ok']:
                        problems.append(f"{c}: certificate rejected: {cr['cert_error']}")
                if r['status'] != 'SUCCESS':
                    problems.append(f"{c}: {r['status']}")
        if problems:
            bad += 1
            print(f"seed {seed}: {'; '.join(problems)}", flush=True)
print(json.dumps(dict(instances=a.n, failures=bad, outcomes=stats)))
sys.exit(1 if bad else 0)
