// Quantifier prefix and universal/existential reduction (ARCHITECTURE 4.2,
// 4.6).
//
// 'qreduce' is the reduction rule of Q-resolution: in a clause (cube) an
// universal (existential) literal may be dropped when no existential
// (universal) literal of the clause (cube) is quantified further inside.
// Because variables are numbered in prefix order, "further inside" is a
// comparison of indices, so the rule removes a suffix of the sorted
// literals.  It is a sound derivation of a constraint of the same kind and
// is one QLRUP step (derived from the unreduced constraint alone).
//
// With dependencies by cones ('set_dependencies', '--conedeps',
// ARCHITECTURE 4.6a) a primary variable need not depend on every
// secondary variable left of it, and 'qreduce' removes the secondary
// literals that no primary variable of the constraint depends on, which is
// the reduction of a QLRUP step as well (doc/proof-format.md).
//
// 'qreduce' (for learnt constraints) keeps the order of the literals, as
// the old 'finishLearnt': the order decides which literal of the backjump
// level the constraint is watched by, and with it the search.

#include "prefix.hpp"

#include "message.hpp"

#include <algorithm>
#include <cassert>

namespace miniqu {

Var Prefix::add_var (Quant quant, bool decision, int proof) {
  const Var v = size ();
  if (blocks.empty () || blocks.back ().quant != quant)
    blocks.push_back (Block{quant, v, v, 0});
  Block &b = blocks.back ();
  b.end = v + 1;
  b.unassigned += decision;
  const uint32_t depth = static_cast<uint32_t> (blocks.size () - 1);
  vars.push_back (VarInfo{quant, decision, depth, proof});
  if (has_cones ()) {
    cones.add_var ();
    cone_marks.push_back (0);
  }
  return v;
}

size_t Prefix::reduced_size (std::span<const Lit> lits, Kind kind) const {
  assert (std::is_sorted (lits.begin (), lits.end ()));
  size_t size = lits.size ();
  while (size && !is_primary (kind, var (lits[size - 1])))
    size--;
  return size;
}

void Cones::init (Var vars) {
  excluded.assign (vars, 0);
  bounds.resize (vars);
  for (Var u = 0; u < vars; u++)
    bounds[u] = u;
  offsets.assign (vars, 0);
}

uint32_t Cones::intern (std::span<const Var> extra) {
  if (extra.empty ())
    return 0;
  uint64_t hash = 1469598103934665603ull;
  for (Var u : extra)
    hash = (hash ^ u) * 1099511628211ull;
  const auto [first, last] = known.equal_range (hash);
  for (auto it = first; it != last; ++it) {
    const Var *list = pool.data () + it->second;
    if (*list == extra.size () &&
        std::equal (extra.begin (), extra.end (), list + 1))
      return it->second;
  }
  if (pool.size () + extra.size () + 1 > UINT32_MAX)
    fatal ("out of memory: more than 2^32 dependency list entries");
  const uint32_t offset = static_cast<uint32_t> (pool.size ());
  pool.push_back (static_cast<Var> (extra.size ()));
  pool.insert (pool.end (), extra.begin (), extra.end ());
  known.emplace (hash, offset);
  return offset;
}

void Cones::set (Var v, Var bound, std::span<const Var> extra) {
  bounds[v] = bound;
  offsets[v] = intern (extra);
}

void Prefix::set_dependencies (Var v, Var bound,
                               std::span<const Var> extra) {
  if (cones.empty ()) {
    cones.init (size ());
    cone_marks.assign (vars.size (), 0);
  }
  assert (cones.size () == vars.size ());
  // Never more than the position in the prefix gives.
  assert (bound <= v);
  cones.set (v, bound, extra);
#ifndef NDEBUG
  for (Var u : extra)
    assert (u < v && vars[u].quant != vars[v].quant);
#endif
}

void Prefix::qreduce_cones (std::vector<Lit> &lits, Kind kind) const {
  Var bound = 0;
  bool primary = false;
  // The primary variables with an exclusion, by their set: the largest
  // bound of each.  A clause has few sets.
  cone_classes.clear ();
  for (Lit l : lits) {
    const Var v = var (l);
    if (!is_primary (kind, v))
      continue;
    primary = true;
    const Dependencies &d = cones[v];
    const uint32_t set = cones.exclusion (v);
    if (!set) {
      bound = std::max (bound, d.bound);
      for (Var u : d.extra)
        cone_marks[u] = 1;
      continue;
    }
    auto it = cone_classes.begin ();
    while (it != cone_classes.end () && it->first != set)
      ++it;
    if (it == cone_classes.end ())
      cone_classes.emplace_back (set, d.bound);
    else
      it->second = std::max (it->second, d.bound);
    for (Var u : d.extra)
      if (!cones.excludes (set, u))
        cone_marks[u] = 1;
  }
  if (!primary) {
    lits.clear ();
    return;
  }
  // The marks are needed until the literals are filtered, and the primary
  // literals stay, so they are cleared from the result.
  std::erase_if (lits, [&] (Lit l) {
    const Var v = var (l);
    if (is_primary (kind, v) || v < bound || cone_marks[v])
      return false;
    for (const auto &[set, below] : cone_classes)
      if (v < below && !cones.excludes (set, v))
        return false;
    return true;
  });
  for (Lit l : lits)
    if (is_primary (kind, var (l)))
      for (Var u : cones[var (l)].extra)
        cone_marks[u] = 0;
}

void Prefix::qreduce (std::vector<Lit> &lits, Kind kind) const {
  if (has_cones ()) {
    qreduce_cones (lits, kind);
    return;
  }
  Var rightmost = no_var;
  for (Lit l : lits)
    if (is_primary (kind, var (l)) &&
        (rightmost == no_var || var (l) > rightmost))
      rightmost = var (l);
  if (rightmost == no_var)
    lits.clear ();
  else
    std::erase_if (lits, [=] (Lit l) { return var (l) > rightmost; });
}

} // namespace miniqu
