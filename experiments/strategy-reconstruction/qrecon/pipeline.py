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
    os.makedirs(outdir, exist_ok=True)
    name = os.path.basename(instance).rsplit('.', 1)[0]
    base = os.path.join(outdir, name)
    meta = dict(instance=name, path=instance, convention=convention, trim=trim)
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
    _cleanup(trace)
    with open(base + '.meta.json', 'w') as f:
        json.dump(meta, f, indent=1)
    return meta


def _cleanup(p):
    if os.path.exists(p) and not os.environ.get('KEEP_TRACE'):
        os.remove(p)
