#ifndef MINIQU_DECOMPOSE_HPP_INCLUDED
#define MINIQU_DECOMPOSE_HPP_INCLUDED

#include "lit.hpp"

#include <cstdint>
#include <vector>

namespace miniqu {

// Scratch state of equivalent literal substitution ('decompose.cpp').
// Everything is empty outside a round except 'hyper'; no reference
// survives a round.
struct Decomposer {
  // The binary implication graph of one kind over the literals of its
  // constraints: an edge from x to w stands for the binary constraint
  // (x, ~w), "if x vanishes, so does w".  Edges of the literal with index
  // i are 'targets' and 'edges' from 'offsets[i]' to 'offsets[i + 1]'.
  std::vector<uint32_t> offsets;
  std::vector<Lit> targets;
  std::vector<Ref> edges; // the constraint of each edge

  // Strongly connected components with more than one literal: per
  // literal its component (0: none), and the literals of component c at
  // 'members' from 'begins[c - 1]' to 'begins[c]'.
  std::vector<uint32_t> component;
  std::vector<Lit> members;
  std::vector<uint32_t> begins;
  std::vector<uint32_t> number, low, stack; // of the search for them

  // Per literal: the literal that replaces it, or 'lit_undef'; and the id
  // of the constraint (representative, ~literal) the replacement is a
  // resolution with (set for every literal a tree reached).
  std::vector<Lit> repr;
  std::vector<uint64_t> premise;
  std::vector<uint32_t> reached; // per literal: the tree that reached it
  // Trees from a secondary literal: per literal, whether its premise is
  // the unit (~literal); the first such literal; a step being built.
  std::vector<uint8_t> unit;
  Lit reduced = lit_undef;
  std::vector<Lit> step;
  uint32_t trees = 0;
  std::vector<Lit> queue;

  // Per variable: occurs in a constraint of the other kind.
  std::vector<uint8_t> other;
  bool scanned = false; // 'other' is valid

  std::vector<Var> replaced; // in this round and kind
  std::vector<Var> vars;     // of the component in progress
  std::vector<Ref> garbage;  // the constraints that were rewritten
  // Constraints derived for the proof only, deleted after the round.
  struct Temporary {
    uint64_t id;
    Lit lits[2];
  };
  std::vector<Temporary> temporary;

  std::vector<int8_t> marks; // per literal: in the constraint being built
  std::vector<Lit> lits;
  std::vector<Lit> unreduced;
  std::vector<uint64_t> chain;

  // With '--dl': a replaced variable is mentioned by a dependency.
  bool dependent = false;
  // The hyper binary resolvents learnt up to the last round.
  int64_t hyper = 0;
};

} // namespace miniqu

#endif
