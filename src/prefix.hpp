#ifndef MINIQU_PREFIX_HPP_INCLUDED
#define MINIQU_PREFIX_HPP_INCLUDED

#include "lit.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>
#include <unordered_map>
#include <vector>

namespace miniqu {

// The quantifier prefix (ARCHITECTURE 4.2).  Internal variables are
// numbered in prefix order (INV-ORDER), so a block is a contiguous range of
// variables and "quantified further inside" is "greater index".

struct Block {
  Quant quant;
  Var begin, end;
  int unassigned; // unassigned decision variables of the block
};

// Static data of a variable, written once when it is created.
struct VarInfo {
  Quant quant;
  bool decision;  // an input variable; gate variables are never decided
  uint32_t depth; // index of its block
  int proof;      // number under which tracers see it (positive)
};

// Dependencies of a primary variable that differ from its position in the
// prefix ('--conedeps', ARCHITECTURE 4.6a): it depends on the secondary
// variables below 'bound' and on those listed in 'extra'.  Without an
// entry a variable depends on every secondary variable left of it.
struct Dependencies {
  Var bound;
  std::span<const Var> extra;
};

// The dependencies of all variables.  Eight bytes per variable, and each
// distinct list of 'extra' variables is stored once: the gates of a circuit
// share few lists (2731 distinct ones among 15 million on the largest
// benchmark, with 272 million entries in total).
class Cones {
  std::vector<Var> bounds;       // per variable
  std::vector<uint32_t> offsets; // per variable: its list in 'pool'
  // Lists, each as its length followed by its variables; the empty list
  // is at offset 0.
  std::vector<Var> pool{0};
  std::unordered_multimap<uint64_t, uint32_t> known; // hash -> offset
  // Exclusions ('inherit'): per variable the index of a set of secondary
  // variables it does not depend on whatever bound and list say, 0 for
  // none; the sets as bits per variable.
  std::vector<uint32_t> excluded;
  std::vector<std::vector<uint64_t>> sets{{}};

  uint32_t intern (std::span<const Var> extra);

public:
  bool empty () const { return bounds.empty (); }
  size_t size () const { return bounds.size (); }
  // Every variable depends on all variables left of it.
  void init (Var vars);
  // A variable added later: depends on all variables left of it.
  void add_var () {
    bounds.push_back (static_cast<Var> (bounds.size ()));
    offsets.push_back (0);
    excluded.push_back (0);
  }
  // A set of secondary variables, for 'inherit'.
  uint32_t add_set (std::span<const Var> vars) {
    std::vector<uint64_t> bits;
    for (const Var u : vars) {
      if (bits.size () <= u / 64)
        bits.resize (u / 64 + 1, 0);
      bits[u / 64] |= uint64_t{1} << (u % 64);
    }
    sets.push_back (std::move (bits));
    return static_cast<uint32_t> (sets.size () - 1);
  }
  // 'v' depends on what 'base' depends on, except the variables of 'set'
  // (expand.cpp: the copy of 'base' under an assignment of them).
  void inherit (Var v, Var base, uint32_t set) {
    bounds[v] = bounds[base];
    offsets[v] = offsets[base];
    excluded[v] = set;
  }
  uint32_t exclusion (Var v) const { return excluded[v]; }
  bool excludes (uint32_t set, Var u) const {
    const std::vector<uint64_t> &bits = sets[set];
    return u / 64 < bits.size () && (bits[u / 64] >> (u % 64) & 1);
  }
  // Variables with the same bound and list have the same value.
  uint64_t klass (Var v) const {
    return static_cast<uint64_t> (bounds[v]) << 32 | offsets[v];
  }
  void set (Var v, Var bound, std::span<const Var> extra);
  Dependencies operator[] (Var v) const {
    const Var *list = pool.data () + offsets[v];
    return {bounds[v], {list + 1, *list}};
  }
};

struct Prefix {
  std::vector<Block> blocks;
  std::vector<VarInfo> vars;

  // Per variable, empty unless some variable was given dependencies; then
  // 'cones[v].bound' is 'v' for the variables that were not.
  Cones cones;
  mutable std::vector<uint8_t> cone_marks; // scratch of 'qreduce'
  mutable std::vector<std::pair<uint32_t, Var>> cone_classes; // the same

  // Whether the primary variable 'v' depends on the secondary variable
  // 'u' (with cones).
  bool depends (Var v, Var u) const {
    const Dependencies d = cones[v];
    if (u >= d.bound &&
        std::find (d.extra.begin (), d.extra.end (), u) == d.extra.end ())
      return false;
    const uint32_t set = cones.exclusion (v);
    return !set || !cones.excludes (set, u);
  }

  bool has_cones () const { return !cones.empty (); }
  void set_dependencies (Var, Var bound, std::span<const Var> extra);

  Var size () const { return static_cast<Var> (vars.size ()); }

  // Appends a variable; consecutive variables of one quantifier form one
  // block.
  Var add_var (Quant, bool decision, int proof);

  Quant quant (Var v) const { return vars[v].quant; }
  uint32_t depth (Var v) const { return vars[v].depth; }
  Block &block (Var v) { return blocks[vars[v].depth]; }
  bool is_primary (Kind kind, Var v) const {
    return vars[v].quant == primary (kind);
  }

  // Removes every secondary literal to the right of all primary ones
  // (ARCHITECTURE 4.6), keeping the order of the others.  With cones:
  // every secondary literal that no primary variable of 'lits' depends on.
  void qreduce (std::vector<Lit> &lits, Kind) const;
  void qreduce_cones (std::vector<Lit> &lits, Kind) const;

  // The number of literals of sorted 'lits' that 'qreduce' keeps (a
  // prefix); for callers that need to know which ones it removes.  It
  // ignores cones, so with them 'qreduce' may remove more.
  size_t reduced_size (std::span<const Lit> lits, Kind) const;

  // Whether 'qreduce' empties 'lits' (any order): no primary literal.
  bool reduces_to_empty (std::span<const Lit> lits, Kind kind) const {
    for (const Lit l : lits)
      if (is_primary (kind, var (l)))
        return false;
    return true;
  }
};

} // namespace miniqu

#endif
