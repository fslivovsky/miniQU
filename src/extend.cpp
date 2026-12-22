// The extension stack (ARCHITECTURE 10.4; CaDiCaL's 'extend.cpp' gives the
// name).  It serves the decision variables that 'decompose.cpp' replaces
// by an equivalent literal.  Such a variable is in no live constraint, is
// flagged 'eliminated' and 'replaced', is no decision variable any more
// (heap, 'Block::unassigned', 'VarInfo::decision') and is never assigned.
// Two things can still ask for it.
//
// The certificate.  The value of a replaced variable of the certificate
// block is that of its representative.  The representative is a decision
// variable that depends on no more than the replaced one (D3 of
// 'decompose.cpp'), so it is in the same block, and it may have been
// replaced later itself: 'extend_certificate' walks the stack backwards, so
// that every representative has its value before the variables it stands
// for.  This is sound for both verdicts: the stored constraints are those
// of the formula in which the variable is its representative, and the
// player of the block makes the two equal.
//
// Expansion ('expand.cpp') keeps tables by variable and may write a new
// clause over a replaced variable: an input of the circuit, or a copy of
// an input that a later expansion shares.  'restore_replaced' then makes
// it an ordinary decision variable again and stores the two binary
// constraints of the equivalence, so that it is constrained as before.
// They need no proof step: they were derived when the variable was
// replaced and have not been deleted since ('Entry::ids').  A
// representative that was replaced in turn is restored first.  One that
// expansion has forgotten ('forget_expansions') is gone with every
// constraint that held it; the restored variable is then free, which only
// weakens the constraints of its kind.
//
// Nothing is derived here.

#include "internal.hpp"

#include <algorithm>
#include <cassert>

namespace miniqu {

// The decision variable 'x' leaves the search: no constraint contains it.
// 'ids': see 'Extender::Entry'.
void Internal::push_extension (Kind kind, Var x, Lit repr, uint64_t first,
                               uint64_t second) {
  assert (prefix.vars[x].decision && !val (mk_lit (x)));
  assert (!ftab[x].eliminated && var (repr) != x);
  Heap &heap = heap_of (x);
  if (heap.contains (x))
    heap.remove (x);
  prefix.block (x).unassigned--;
  prefix.vars[x].decision = false;
  ftab[x].eliminated = ftab[x].replaced = true;
  Extender &e = extender;
  e.entry.resize (prefix.size (), 0);
  e.stack.push_back ({x, repr, kind, {first, second}});
  e.entry[x] = static_cast<uint32_t> (e.stack.size ());
  stats.extensions++;
  LOG ("variable %u replaced by literal %u (extension stack)", x + 1,
       index (repr));
}

// At the root: 'x' and the replaced representatives it leads to become
// decision variables again, each with the two constraints that make it
// equal to its representative.
void Internal::restore_replaced (Var x) {
  assert (!decision_level () && ftab[x].replaced);
  Extender &e = extender;
  std::vector<uint32_t> entries;
  for (Var v = x; ftab[v].replaced;) {
    entries.push_back (e.entry[v] - 1);
    v = var (e.stack[entries.back ()].repr);
  }
  // The outermost representative first.
  while (!entries.empty ()) {
    Extender::Entry &entry = e.stack[entries.back ()];
    entries.pop_back ();
    const Var v = entry.var;
    const Lit self = mk_lit (v), repr = entry.repr;
    entry.var = no_var;
    e.entry[v] = 0;
    ftab[v].eliminated = ftab[v].replaced = false;
    prefix.vars[v].decision = true;
    prefix.block (v).unassigned++;
    if (Heap &heap = heap_of (v); !heap.contains (v))
      heap.push (v);
    stats.extendrestored++;
    LOG ("variable %u restored from the extension stack", v + 1);
    if (ftab[var (repr)].eliminated)
      continue; // forgotten by expansion
    for (const int i : {0, 1}) {
      Lit lits[2] = {i ? ~repr : repr, i ? self : ~self};
      order_root_watches (entry.kind, lits);
      const Ref ref =
          new_constraint (entry.ids[i], entry.kind, lits, false, 0);
      rewind_root_propagation (ref);
    }
  }
}

// Called by 'record_certificate' with the values of the other variables.
void Internal::extend_certificate () {
  const auto find = [&] (Var v) {
    const auto it = std::lower_bound (certificate.begin (),
                                      certificate.end (), mk_lit (v));
    return it != certificate.end () && var (*it) == v ? &*it : nullptr;
  };
  const std::vector<Extender::Entry> &stack = extender.stack;
  for (size_t i = stack.size (); i-- > 0;) {
    const Extender::Entry &entry = stack[i];
    if (entry.var == no_var)
      continue;
    Lit *const self = find (entry.var);
    if (!self)
      continue;
    const Lit *const repr = find (var (entry.repr));
    assert (repr);
    if (repr)
      *self = mk_lit (entry.var, sign (*repr) != sign (entry.repr));
  }
}

} // namespace miniqu
