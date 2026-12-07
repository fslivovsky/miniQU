#ifndef MINIQU_PROBE_HPP_INCLUDED
#define MINIQU_PROBE_HPP_INCLUDED

#include "lit.hpp"

#include <cstdint>
#include <vector>

namespace miniqu {

// State of failed literal probing ('probe.cpp').  'fixed' lives as long as
// the solver; everything else is empty outside a round, and 'parent' and
// 'tainted' are meaningful only for the variables assigned above the root
// by the probe in progress.  No reference survives a round.
struct Prober {
  // Per 'index (lit)': one plus the length of the root trail when the
  // literal was probed last without a result, 0 if never.  Probing it
  // again finds nothing new until a root literal is added (CaDiCaL's
  // 'propfixed').
  std::vector<uint64_t> fixed;

  std::vector<Lit> probes;    // of the kind in progress, best last
  std::vector<uint32_t> bins; // per 'index (lit)': occurrences in binary
                              // constraints of that kind
  std::vector<int8_t> phases; // saved phases, restored after the round

  // The implication tree of the probe (hyper binary resolution): the
  // variable whose assignment implied this one, 'no_var' for the probe
  // itself; and whether the reason of the variable has more than one
  // literal assigned above the root, so that no chain goes through it.
  std::vector<Var> parent;
  std::vector<uint8_t> tainted;

  std::vector<Var> touched;    // variables whose 'seen' was set
  std::vector<Var> path;       // tree variables a resolvent is derived over
  std::vector<Lit> lits;       // the derived constraint
  std::vector<Lit> unreduced;  // the same before reduction (certificate)
  std::vector<uint64_t> chain; // its antecedents, only with a proof
  std::vector<uint64_t> units; // root units of the chain

  int64_t ticks = 0;        // work of the round outside propagation
  bool garbage = false;     // a constraint was deleted in the round
  bool stop = false;        // the round ends: the root is in conflict
  Ref conflict = Ref::none; // a unit whose literal vanished at the root
};

} // namespace miniqu

#endif
