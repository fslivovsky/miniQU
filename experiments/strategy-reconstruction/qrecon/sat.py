"""SAT backend (PySAT). All configurations use the same solver (CaDiCaL 1.9.5 by default)."""
from pysat.solvers import Solver


def new_solver(name='cadical195', clauses=None, with_proof=False):
    s = Solver(name=name, with_proof=with_proof)
    if clauses:
        for c in clauses:
            s.add_clause(c)
    return s


def solver_stats(s):
    try:
        st = s.accum_stats() or {}
    except Exception:
        st = {}
    return dict(conflicts=st.get('conflicts', 0), decisions=st.get('decisions', 0),
                propagations=st.get('propagations', 0), restarts=st.get('restarts', 0))
