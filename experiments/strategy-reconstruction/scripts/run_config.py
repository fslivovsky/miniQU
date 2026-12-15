#!/usr/bin/env python3
"""Run one validation configuration on one (formula, strategy) pair; print a JSON line."""
import argparse
import json
import os
import resource
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from qrecon.baseline import validate_direct  # noqa: E402
from qrecon.qbf import parse_qdimacs  # noqa: E402
from qrecon.recon import CONFIGS, Reconstructor  # noqa: E402
from qrecon.strategy import read_strategy  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('config')
    ap.add_argument('formula')
    ap.add_argument('strategy')
    ap.add_argument('--order')
    ap.add_argument('--timeout', type=float, default=None)
    ap.add_argument('--cert')
    ap.add_argument('--check-cert', action='store_true')
    ap.add_argument('--solver', default='cadical195')
    a = ap.parse_args()
    t0 = time.perf_counter()
    qbf = parse_qdimacs(a.formula)
    st = read_strategy(a.strategy, a.order)
    load = time.perf_counter() - t0
    if a.config in ('B0', 'B1'):
        err = st.check_dependencies(qbf)
        if err:
            res = dict(status='ILLEGAL_DEPENDENCY')
        else:
            res = validate_direct(qbf, st, simplified=(a.config == 'B1'), solver_name=a.solver)
            res['time'] = res['enc_time'] + res['load_time'] + res['sat_time']
            res['solver_time'] = res['sat_time']
    else:
        opts = dict(CONFIGS[a.config])
        opts['solver'] = a.solver
        if a.timeout:
            opts['deadline'] = time.perf_counter() + a.timeout
        if a.cert:
            opts['cert'] = a.cert
        res = Reconstructor(qbf, st, **opts).run()
        if res['status'] == 'SUCCESS':
            res['status'] = 'VALID'
            if a.cert and a.check_cert:
                from qrecon.cert import check_certificate
                res.update(check_certificate(qbf, st, a.cert))
                res['cert_bytes'] = os.path.getsize(a.cert)
                os.remove(a.cert)
    res['config'] = a.config
    res['load_time'] = load
    res['peak_mem_mb'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
    print(json.dumps(res))


if __name__ == '__main__':
    main()
