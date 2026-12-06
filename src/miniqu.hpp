#ifndef MINIQU_MINIQU_HPP_INCLUDED
#define MINIQU_MINIQU_HPP_INCLUDED

#include "lit.hpp"
#include "tracer.hpp"

#include <memory>
#include <span>
#include <string_view>
#include <vector>

namespace miniqu {

struct Internal;

// The public interface of the solver (ARCHITECTURE 3.5).  It is
// single-shot: the formula is given once, in this order, then 'solve' is
// called once.
//
//   1. 'set' options,
//   2. 'add_var' for every variable, in prefix order (outermost first),
//   3. 'connect_tracer' (optional),
//   4. 'add_original' for every constraint,
//   5. 'solve', then 'val' / 'certificate'.
//
// User variables and literals are nonzero 'int's as in DIMACS: variable
// numbers are positive and need not be dense, a literal is the number or
// its negation.  Violations of the order or of the argument ranges abort
// through 'REQUIRE' in every build.
class Solver {
public:
  Solver ();
  ~Solver ();
  Solver (const Solver &) = delete;
  Solver &operator= (const Solver &) = delete;

  // Sets an option by name (one of 'option_table ()'); false if the value
  // is out of range.  Only before the first 'add_var'.
  bool set (std::string_view option, int value);

  // The circuit for lazy expansion ('--expand', expand.cpp), in declared
  // variables: the universal variables to instantiate, each gate by the
  // variable that stands for it in clauses, and the output literal.  After
  // the last 'add_var' and before the first 'add_original'.
  // With 'dual' the same for the cube side ('--expanddual'): the
  // existential variables to instantiate, each gate by the variable that
  // stands for it in cubes, and the negated output literal.
  void expansion_universal (int var, bool dual = false);
  void expansion_gate (int var, bool conjunction,
                       std::span<const int> inputs, bool dual = false);
  void expansion_output (int lit, bool dual = false);

  // Optional: the number of variables 'add_var' will be called for, so
  // that the tables per variable are allocated once at their final size
  // (growing them by doubling leaves up to half of each unused).
  void reserve (int vars);

  // Declares variable 'var'.  Consecutive calls with the same quantifier
  // form one quantifier block.  A variable with 'decision' false is never
  // decided (gate variables of a circuit).  'proof_number' is the number
  // under which tracers see the variable; 0 means 'var' itself (QDIMACS).
  void add_var (int var, Quant, bool decision = true, int proof_number = 0);

  // Restricts the dependencies of the non-decision variable 'var'
  // ('--conedeps'): instead of every variable declared before it, it
  // depends on the variables declared up to and including 'upto' (0:
  // none) and on those in 'extra'.  'upto' and 'extra' must be declared
  // before 'var', and the variables in 'extra' have the other quantifier.
  // Reduction then removes a literal from a constraint when no variable
  // of the other quantifier in it depends on its variable.  The caller is
  // responsible for soundness: the value of 'var' must be a function of
  // the variables it is said to depend on, and of the variables those
  // depend on.  After the last 'add_var' and before the first
  // 'add_original'; mode 0 without '--legacyanalyze' only.  Tracers see
  // steps that reduce with these dependencies (doc/proof-format.md,
  // "Dependencies of gate variables").  There is no certificate
  // ('val', 'certificate'): reduction removes
  // literals of the certificate block from constraints that still have
  // gate variables, so the values the search ends with need not be a
  // winning move.
  void set_dependencies (int var, int upto, std::span<const int> extra);

  // Adds a clause or cube over declared variables.  Duplicate literals are
  // removed and a constraint with a literal and its negation is dropped, so
  // callers can pass the raw encoding of a gate.  'proof_gate' is the proof
  // number of the gate whose definition the constraint belongs to, 0 for
  // the output or when there is none.
  void add_original (Kind, std::span<const int> lits, int proof_gate = 0);

  // Declares that the constraints to come carry the complete dual encoding
  // of a circuit (ARCHITECTURE 4.5, INV-COMPLETE): every complete
  // assignment then falsifies a clause or satisfies a cube, and the solver
  // never builds an initial cube.  Only before the first 'add_original';
  // QDIMACS input does not call it.
  void declare_complete_encoding ();

  // Protects a variable from elimination.  Until elimination exists (M3) it
  // only checks that the variable was declared and has no other effect.
  void freeze (int var);

  // The tracer receives every proof step from now on.
  void connect_tracer (std::unique_ptr<Tracer>);

  // 10: true, 20: false, 0: unknown (limit reached or 'terminate' called).
  int solve ();

  // The certificate block is the outermost block that has decision
  // variables (ARCHITECTURE 10.4); its values are meaningful after a
  // definite answer.  'val' is 1 or -1 for a decision variable of that
  // block (one the search left unassigned is reported true, as by the old
  // solver) and 0 for any other variable; 'certificate' lists the block's
  // decision variables as literals, in prefix order.
  int val (int var) const;
  std::vector<int> certificate () const;

  // Asks 'solve' to return as soon as possible; async-signal-safe.
  void terminate ();

  // Flushes connected tracers; not async-signal-safe.
  void flush_proof ();

  // Prints the statistics table.
  void statistics () const;

private:
  struct Impl; // user <-> internal variable maps, call-order state,
               // Internal
  std::unique_ptr<Impl> impl;

  // The solver state behind the interface, for white-box tests only.
  friend Internal &internal_of (Solver &);
};

} // namespace miniqu

#endif
