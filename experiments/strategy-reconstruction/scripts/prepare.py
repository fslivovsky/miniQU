#!/usr/bin/env python3
"""Prepare instances: solve with miniQU -trace, build/validate proof, extract decision lists."""
import argparse
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from qrecon.pipeline import prepare  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument('instances', nargs='+')
ap.add_argument('--out', required=True)
ap.add_argument('--timeout', type=float, default=60)
ap.add_argument('--convention', default='decomposed')
ap.add_argument('--no-trim', action='store_true')
a = ap.parse_args()
for inst in a.instances:
    m = prepare(inst, a.out, a.timeout, a.convention, not a.no_trim)
    mf = os.path.join(a.out, m['instance'] + '.meta.json')
    if not os.path.exists(mf):
        with open(mf, 'w') as f:
            json.dump(m, f, indent=1)
    print(json.dumps({k: m.get(k) for k in ('instance', 'status', 'proof_steps', 'proof_reductions', 'dl_rules', 'error')}))
