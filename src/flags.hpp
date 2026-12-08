#ifndef MINIQU_FLAGS_HPP_INCLUDED
#define MINIQU_FLAGS_HPP_INCLUDED

namespace miniqu {

// Status of a variable that pre- and inprocessing change ('ftab' of
// 'Internal', one entry per variable, grown in 'add_var').
struct Flags {
  // Removed by bounded variable elimination ('elim.cpp') or replaced by
  // an equivalent literal ('decompose.cpp'): no live constraint contains
  // the variable, and it is not assigned until expansion gives a gate
  // variable its definition back ('restore_gate').
  bool eliminated = false;
  // A copy of an input variable (expand.cpp).  One that is no decision
  // variable is never eliminated or replaced: it has no definition to
  // restore it from.
  bool frozen = false;
  // A decision variable replaced by an equivalent literal: 'eliminated'
  // too, and it has a live entry on the extension stack ('extend.cpp').
  bool replaced = false;
  // Per kind (bit 'index (kind)'): the variable is in a constraint of
  // that kind that was added or shortened since the last complete round
  // of 'subsume.cpp' (CaDiCaL's 'subsume' flag).  Only kept with
  // '--subsume'.
  unsigned char subsume = 0;
};

} // namespace miniqu

#endif
