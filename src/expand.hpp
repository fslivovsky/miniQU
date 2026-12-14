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
  size_t original_order = 0;         // the original gates in 'order'
  size_t original_gates = 0;
  // 'expandmode' 6: the gates each original gate is an input of, marks
  // for the walk upwards, and the facts instantiated so far (by a hash of
  // the literal and the assignment).
  std::vector<uint32_t> fanout_start, fanout, walk;
  uint32_t walk_stamp = 0;
  std::unordered_set<uint64_t> instantiated;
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
  std::vector<std::string> pending; // waiting to be expanded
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
    uint32_t restriction = 0;
  };
  std::vector<Origin> origin;
  // The assignments of the variables left of some input, each stored
  // once, with the dependencies of a copy made under it: the universal
  // variables below 'bound' and those of 'extra'.
  struct Restriction {
    std::string assignment;
    Var bound = 0;
    std::vector<Var> extra;
    bool dependent = false;
    uint32_t exclusion = 0; // 'classes': the assigned variables as a set
    Var selector = no_var;  // '--expandlink': the gate and (assignment)
  };
  std::vector<Restriction> restrictions;
  std::unordered_map<std::string, uint32_t> restriction_ids;
  // Input and restriction to the copy.
  std::unordered_map<uint64_t, Var> input_copies;
  // For the assignment being expanded, by the number of universal
  // variables left of an input: its restriction, -1 if none is assigned.
  std::unordered_map<size_t, int64_t> left_cache;
  Var original_vars = 0;
  int64_t considered = 0;

  // Dependencies by classes ('expandmode' 2 and 3): a copy depends on
  // what its gate or input depends on, except the assigned variables
  // among those, instead of on a list computed from its inputs.  The sets
  // of excepted variables, each stored once ('Cones::add_set'); for the
  // assignment being expanded its assigned variables and, per class of
  // gate dependencies, the set for a copy of such a gate; and the gate
  // being copied with its set, for 'expansion_gate'.
  bool classes = false;
  std::unordered_map<std::string, uint32_t> exclusion_ids;
  std::vector<Var> assigned_vars;
  std::unordered_map<uint64_t, uint32_t> class_exclusion;
  Var base = no_var;
  uint32_t base_exclusion = 0;
  uint32_t block_exclusion = 0; // 'expandmode' 5: the assigned blocks

  // Forgetting ('forget_expansions', '--expandkeep').  Per expansion (the
  // index in 'assignments'): how often conflict analysis met one of its
  // variables since it was made (halved by every sweep), and whether it
  // has been dropped; per variable added by expansion: dropped.
  std::vector<uint32_t> used;
  std::vector<uint8_t> dropped;
  std::vector<uint8_t> forgotten;
  int64_t live = 0;     // variables added and not forgotten
  int64_t made = 0;     // variables added
  uint32_t swept = 0;   // expansions that existed at the last sweep
  int64_t interval = 1; // every so many requests are considered
  int64_t sweep_at = 0; // live variables at which the next sweep is due

  // Proof: the clauses of the output that the instances refer to; they
  // are deleted at the end of the expansion.
  std::vector<uint64_t> temporary;
  bool fresh = false; // 'expansion_gate' made a new variable
};

} // namespace miniqu

#endif
