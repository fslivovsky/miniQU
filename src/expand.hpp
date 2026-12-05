#ifndef MINIQU_EXPAND_HPP_INCLUDED
#define MINIQU_EXPAND_HPP_INCLUDED

#include "lit.hpp"

#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace miniqu {

// State of lazy expansion ('expand.cpp', '--expand').  The front end
// hands over the circuit in the solver's variables: the universal input
// variables to instantiate, the gates (by their existential variable) and
// the output.
struct ExpandGate {
  Var out;          // the existential variable of the gate
  bool conjunction; // and, else or
  uint32_t offset, size;
};

struct Expander {
  std::vector<Var> universals;
  std::vector<ExpandGate> gates;
  std::vector<Lit> inputs; // of all gates, flat
  Lit output = lit_undef;

  bool ready = false;
  std::vector<uint32_t> gate_of;     // per original variable: index + 1
  std::vector<int32_t> universal_of; // per original variable: index or -1
  std::vector<uint32_t> order;       // gates that depend on a universal,
                                     // inputs before the gates using them
  std::vector<uint8_t> dependent;    // per gate
  std::vector<uint8_t> touched;      // per gate: depends on a universal
                                     // variable of the current assignment
  // What has been asserted and still depends on a universal variable: the
  // output and the copies of it.  Each is copied by later expansions.
  std::vector<Lit> roots;
  std::vector<Var> extra; // dependencies of the copy being made
  // The value of a gate under the assignment being expanded: 0 false, 1
  // true, otherwise 2 + its literal; negation flips the lowest bit.
  std::vector<uint32_t> value;
  std::vector<uint32_t> scratch;
  std::vector<Lit> clause;
  // Structural hashing of the copies: kind and sorted input codes.
  std::unordered_map<std::string, Var> table;
  // Assignments, a byte per universal variable: 0, 1, or 2 if it is not
  // assigned.
  std::unordered_set<std::string> expanded;
  // 'expandmode' 1: the clauses waiting to be instantiated, the values of
  // the universal variables of the one being instantiated (2: none), and
  // per gate the pass in which 'value' was computed.
  std::vector<std::vector<Lit>> queue;
  std::vector<uint8_t> assigned;
  std::vector<uint32_t> stamp;
  uint32_t pass = 0;
  std::vector<uint32_t> stack;
  std::string pending;                      // the next one; empty: none
  Var original_vars = 0;
  int64_t considered = 0;
};

} // namespace miniqu

#endif
