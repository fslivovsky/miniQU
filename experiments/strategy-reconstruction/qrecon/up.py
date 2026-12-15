"""ctypes wrapper of up.c (compiled on first use)."""
import ctypes
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, 'up.c')
LIB = os.path.join(HERE, '_up.so')


def _load():
    if not os.path.exists(LIB) or os.path.getmtime(LIB) < os.path.getmtime(SRC):
        subprocess.check_call(['cc', '-O2', '-shared', '-fPIC', '-o', LIB, SRC])
    lib = ctypes.CDLL(LIB)
    lib.up_new.restype = ctypes.c_void_p
    lib.up_free.argtypes = [ctypes.c_void_p]
    IP = ctypes.POINTER(ctypes.c_int)
    lib.up_add.argtypes = [ctypes.c_void_p, IP, ctypes.c_int]
    lib.up_rup.argtypes = [ctypes.c_void_p, IP, ctypes.c_int]
    lib.up_rup.restype = ctypes.c_int
    lib.up_inconsistent.argtypes = [ctypes.c_void_p]
    lib.up_root_value.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.up_props.argtypes = [ctypes.c_void_p]
    lib.up_props.restype = ctypes.c_longlong
    return lib


_lib = None


class UP:
    """Unit propagation over a growing clause database."""

    def __init__(self, clauses=()):
        global _lib
        if _lib is None:
            _lib = _load()
        self.lib = _lib
        self.s = _lib.up_new()
        for c in clauses:
            self.add(c)

    @staticmethod
    def _arr(lits):
        lits = list(lits)
        return (ctypes.c_int * max(1, len(lits)))(*lits), len(lits)

    def add(self, clause):
        a, n = self._arr(clause)
        self.lib.up_add(self.s, a, n)

    def rup(self, clause):
        a, n = self._arr(clause)
        return bool(self.lib.up_rup(self.s, a, n))

    def inconsistent(self):
        return bool(self.lib.up_inconsistent(self.s))

    def root_value(self, lit):
        return self.lib.up_root_value(self.s, lit)

    def props(self):
        return self.lib.up_props(self.s)

    def __del__(self):
        try:
            self.lib.up_free(self.s)
        except Exception:
            pass
