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
  size_t original_order = 0; // the original gates in 'order'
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
  std::vector<std::vector<Lit>> queue_blocked; // their blocked literals
  std::vector<Lit> blocked;                    // of the current resolvent
  std::vector<uint8_t> assigned;
  std::vector<uint32_t> stamp;
  uint32_t pass = 0;
  std::vector<uint32_t> stack;
  std::vector<std::string> pending;         // waiting to be expanded
  // 'expandmode' 2: how many clauses each set of universal literals has
  // blocked, by a hash of the assignment.
  std::unordered_map<uint64_t, uint32_t> blocked_count;
  // 'expandmode' 3: the assignments expanded so far, and per variable
  // added by expansion the one whose expansion created it.
  std::vector<std::string> assignments;
  std::vector<uint32_t> creator;
  uint32_t current = 0;
  // Per variable: its value may depend on a universal variable (a
  // universal input, an existential input right of one, a gate over
  // such, or a copy that keeps some).
  std::vector<uint8_t> var_dependent;
  Var first_universal = no_var;
  // Copies of existential input variables.  An input right of an
  // assigned universal variable is replaced by a copy that depends only
  // on the universal variables left of it that are not assigned; there
  // is one copy per input and assignment of the variables left of it.
  // Per variable added by expansion: the input it copies ('no_var' for a
  // gate) and that assignment.
  struct Origin {
    Var input = no_var;
    std::string assignment;
  };
  std::vector<Origin> origin;
  std::unordered_map<std::string, Var> input_copies;
  Var original_vars = 0;
  int64_t considered = 0;
};

} // namespace miniqu

#endif
