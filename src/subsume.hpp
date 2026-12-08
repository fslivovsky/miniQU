#ifndef MINIQU_SUBSUME_HPP_INCLUDED
#define MINIQU_SUBSUME_HPP_INCLUDED

#include "lit.hpp"

#include <cstdint>
#include <vector>

namespace miniqu {

// Scratch state of subsumption and strengthening ('subsume.cpp').
// Everything is empty outside a round, and no reference survives one.
struct Subsumer {
  std::vector<Ref> schedule; // of the kind in progress, by size
  // Per 'index (lit)': the constraints connected there.  A constraint is
  // connected at one of its literals.
  std::vector<std::vector<Ref>> occs;
  // Per variable: 1 or -1 if the candidate has the positive or negative
  // literal, else 0.
  std::vector<int8_t> marks;
  // Per variable: it occurs in a constraint that no round has tried.
  std::vector<uint8_t> added;

  std::vector<Lit> lits;       // the strengthened candidate
  std::vector<Lit> unreduced;  // the same before reduction (certificate)
  std::vector<uint64_t> chain; // its antecedents, only with a proof

  int64_t ticks = 0;    // literal and occurrence visits of the round
  bool garbage = false; // a constraint was deleted in the round
};

} // namespace miniqu

#endif
