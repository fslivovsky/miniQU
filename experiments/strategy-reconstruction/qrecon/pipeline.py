"""Instance preparation: solve with miniQU (traced), build and validate the Q-resolution
proof, extract the Balabanov-Jiang decision lists."""
import json
import os
import subprocess
import time

from .proof import ProofError, read_qrp, replay_trace
from .qbf import parse_qdimacs
from .strategy import extract_bj

HERE = os.path.dirname(os.path.abspath(__file__))
MINIQU = os.environ.get('MINIQU', os.path.join(HERE, '..', '..', '..', 'build', 'release', 'bin', 'miniQU'))


def prepare(instance, outdir, timeout=60, convention='decomposed', trim=True):
    if instance.endswith('.qcir') or instance.endswith('.qcir.gz'):
        return prepare_qcir(instance, outdir, timeout, convention, trim)
    os.makedirs(outdir, exist_ok=True)
    name = os.path.basename(instance)
    for ext in ('.gz', '.qdimacs'):
        if name.endswith(ext):
            name = name[:-len(ext)]
    base = os.path.join(outdir, name)
    meta = dict(instance=name, path=instance, convention=convention, trim=trim, input='qdimacs')
    trace = base + '.trace'
    t0 = time.perf_counter()
    try:
        r = subprocess.run([MINIQU, '-verb=0', f'-trace={trace}', instance],
                           capture_output=True, text=True, timeout=timeout)
        out = r.stdout.strip().splitlines()
        meta['solver_result'] = out[-1] if out else 'NONE'
    except subprocess.TimeoutExpired:
        meta['solver_result'] = 'TIMEOUT'
    meta['solve_time'] = time.perf_counter() - t0
    if meta['solver_result'] != 'UNSATISFIABLE':
        meta['status'] = 'NOT_FALSE' if meta['solver_result'] == 'SATISFIABLE' else meta['solver_result']
        _cleanup(trace)
        return meta
    qbf = parse_qdimacs(instance)
    meta.update(nvars=qbf.nvars, nclauses=len(qbf.clauses), nblocks=len(qbf.blocks),
                nuniv=len(qbf.universals()))
    t1 = time.perf_counter()
    try:
        proof, info = replay_trace(qbf, trace)
    except (ProofError, ValueError, KeyError) as e:
        meta['status'] = 'REPLAY_ERROR'
        meta['error'] = str(e)
        _cleanup(trace)
        return meta
    meta.update(info)
    meta['untrimmed_' + 'proof_steps'] = len(proof.lits)
    if trim:
        proof = proof.trimmed()
    meta['replay_time'] = time.perf_counter() - t1
    meta.update(proof.stats())
    qrp = base + '.qrp'
    proof.write_qrp(qrp)
    # independent re-validation of the written proof
    t2 = time.perf_counter()
    try:
        read_qrp(qrp, qbf, check=True)
        meta['proof_valid'] = True
    except ProofError as e:
        meta['proof_valid'] = False
        meta['status'] = 'INVALID_PROOF'
        meta['error'] = str(e)
        return meta
    meta['proof_check_time'] = time.perf_counter() - t2
    t3 = time.perf_counter()
    st = extract_bj(proof, convention)
    meta['extract_time'] = time.perf_counter() - t3
    meta.update(st.stats())
    st.write(base + '.dl')
    st.write_order(base + '.order')
    meta['status'] = 'OK'
    meta['formula'] = instance
    meta['truth'] = 'false'
    _cleanup(trace)
    with open(base + '.meta.json', 'w') as f:
        json.dump(meta, f, indent=1)
    return meta


def _cleanup(p):
    if os.path.exists(p) and not os.environ.get('KEEP_TRACE'):
        os.remove(p)


# --------------------------------------------------------------------------------------------
# QCIR input: the CaDiCaL-style rewrite of miniQU writes QLRUP proofs (--proof).
MINIQU_QCIR = os.environ.get('MINIQU_QCIR', 'miniQU')
# qlrup-trim (qu-check, tools/qlrup-trim.cc): keeps only the steps the empty constraint
# depends on, before the (memory-hungry) Python replay.  The replay trims to the same cone,
# so the extracted strategy does not change.
QLRUP_TRIM = os.environ.get('QLRUP_TRIM')
QCIR_OPTS = ['--no-conedeps', '--no-expand', '--no-expanddual', '--mode=0']


def prepare_qcir(instance, outdir, timeout=60, convention='decomposed', trim=True, opts=None):
    """Solve a QCIR instance with a QLRUP proof; for a false formula extract the universal
    strategy, for a true one the existential strategy (as the universal strategy of the dual).
    The prenex CNF the strategy refers to is written to <name>.pcnf.qdimacs."""
    from .qcir import QCIR, QCIRError, pcnf
    from .stream import check_qrp_stream, replay_qlrup_stream
    from .qbf import write_qdimacs
    os.makedirs(outdir, exist_ok=True)
    name = os.path.basename(instance)
    for ext in ('.gz', '.qcir'):
        if name.endswith(ext):
            name = name[:-len(ext)]
    base = os.path.join(outdir, name)
    meta = dict(instance=name, path=instance, convention=convention, trim=trim, input='qcir')
    prf = base + '.qlrup'
    cmd = [MINIQU_QCIR, '--verb=0', f'--proof={prf}'] + (opts if opts is not None else QCIR_OPTS) + [instance]
    meta['solver_cmd'] = ' '.join(cmd)
    t0 = time.perf_counter()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = [l for l in r.stdout.strip().splitlines() if l and not l.startswith('c')]
        meta['solver_result'] = out[-1] if out else 'NONE'
    except subprocess.TimeoutExpired:
        meta['solver_result'] = 'TIMEOUT'
    meta['solve_time'] = time.perf_counter() - t0
    res = meta['solver_result']
    if res not in ('UNSATISFIABLE', 'SATISFIABLE'):
        meta['status'] = res
        _cleanup(prf)
        return meta
    meta['proof_bytes_untrimmed'] = os.path.getsize(prf) if os.path.exists(prf) else 0
    if QLRUP_TRIM and os.path.exists(prf):
        tt = time.perf_counter()
        r = subprocess.run([QLRUP_TRIM, '--text', '--quiet', prf, prf + '.trim'],
                           capture_output=True, text=True)
        meta['trim_time'] = time.perf_counter() - tt
        if r.returncode != 0:
            meta['status'] = 'TRIM_ERROR'
            meta['error'] = (r.stderr.strip().splitlines() or [''])[-1]
            _cleanup(prf)
            _cleanup(prf + '.trim')
            return meta
        os.replace(prf + '.trim', prf)
    side = 'c' if res == 'UNSATISFIABLE' else 't'
    meta['side'] = side
    meta['truth'] = 'false' if side == 'c' else 'true'
    meta['proof_bytes'] = os.path.getsize(prf) if os.path.exists(prf) else 0
    t1 = time.perf_counter()
    qrp = base + '.qrp'
    try:
        qc = QCIR(instance)
        qbf = pcnf(qc, side)
        meta.update(qcir_vars=qc.n, qcir_gates=qc.ngates)
        if convention != 'decomposed':
            raise ValueError('the streaming replay extracts with the decomposed convention')
        st, info, pstats = replay_qlrup_stream(qc, qbf, prf, side, qrp)
    except (ProofError, QCIRError, ValueError, KeyError, IndexError) as e:
        meta['status'] = 'REPLAY_ERROR'
        meta['error'] = f"{type(e).__name__}: {e}"
        _cleanup(prf)
        return meta
    _cleanup(prf)
    meta.update(info)
    meta.update(pstats)
    meta['trimmed_by'] = 'qlrup-trim' if QLRUP_TRIM else 'none'
    meta.update(nvars=qbf.nvars, nclauses=len(qbf.clauses), nblocks=len(qbf.blocks),
                nuniv=len(qbf.universals()))
    meta['replay_time'] = time.perf_counter() - t1
    formula = base + '.pcnf.qdimacs'
    write_qdimacs(formula, qbf.blocks, qbf.clauses, qbf.nvars)
    meta['formula'] = formula
    st.write(base + '.dl')
    st.write_order(base + '.order')
    meta.update(st.stats())
    del st, qbf
    t2 = time.perf_counter()
    try:   # independent re-validation of the written proof against the written formula
        meta.update(check_qrp_stream(qrp, parse_qdimacs(formula)))
        meta['proof_valid'] = True
    except ProofError as e:
        meta['proof_valid'] = False
        meta['status'] = 'INVALID_PROOF'
        meta['error'] = str(e)
        return meta
    meta['proof_check_time'] = time.perf_counter() - t2
    meta['status'] = 'OK'
    with open(base + '.meta.json', 'w') as f:
        json.dump(meta, f, indent=1)
    return meta
