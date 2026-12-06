// The public 'Solver' (ARCHITECTURE 3.5): checks the call order and the
// arguments of every call, translates user variables to internal ones and
// back, and forwards to 'Internal'.  It contains no solver logic.
//
// Internal variables are created in the order of the 'add_var' calls,
// which is prefix order, so the map is a renumbering and nothing else.
//
// 'Impl' owns the 'Proof' and through it the tracers.  The internal
// 'Checker' is connected with the first original constraint, when the
// prefix is complete: always with '--check', and by default in builds with
// assertions when no tracer was connected by the caller (ARCHITECTURE
// 8.1).  Long-distance steps (mode 2) are
// not expressible in any tracer's format, so no tracer may be connected
// there.

#include "checker.hpp"
#include "contract.hpp"
#include "internal.hpp"
#include "message.hpp"
#include "miniqu.hpp"
#include "proof.hpp"
#include "util.hpp"

#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>

namespace miniqu {

namespace {

constexpr Var undeclared = UINT32_MAX;

// The calls must come in this order (miniqu.hpp).
enum class Stage { Options, Variables, Constraints, Solved };

} // namespace

struct Solver::Impl {
  Internal internal;
  std::unique_ptr<Proof> proof;
  Stage stage = Stage::Options;
  std::vector<Var> internal_of; // per user variable
  std::vector<int> user_of;     // per internal variable
  std::vector<Lit> lits;        // to translate a constraint

  bool declared (int var) const {
    return var > 0 && (size_t) var < internal_of.size () &&
           internal_of[(size_t) var] != undeclared;
  }

  Lit translate (int lit) const {
    REQUIRE (lit != 0 && lit != INT_MIN, "invalid literal");
    REQUIRE (declared (std::abs (lit)),
             "literal of an undeclared variable");
    return mk_lit (internal_of[(size_t) std::abs (lit)], lit < 0);
  }

  void connect (std::unique_ptr<Tracer> tracer) {
    if (!proof) {
      proof = std::make_unique<Proof> (&internal);
      internal.proof = proof.get ();
    }
    proof->connect (std::move (tracer));
  }

  void connect_checker () {
    const Options &opts = internal.opts;
    if (opts.mode == 2) {
      REQUIRE (!proof, "no tracer can follow mode 2");
      return;
    }
    // Expansion adds variables the internal checker does not know
    // (expand.cpp); a proof has steps for them.
    if (opts.expand && !internal.expander.universals.empty ())
      return;
    if (opts.expanddual && !internal.dual_expander.universals.empty ())
      return;
    if (opts.check || (assertions_enabled && !proof))
      connect (std::make_unique<Checker> (internal));
  }
};

Internal &internal_of (Solver &solver) { return solver.impl->internal; }

Solver::Solver () : impl (std::make_unique<Impl> ()) {}
Solver::~Solver () = default;

bool Solver::set (std::string_view option, int value) {
  REQUIRE (impl->stage == Stage::Options, "option set after add_var");
  Options &opts = impl->internal.opts;
  const std::span<const OptionInfo> table = option_table ();
  REQUIRE (std::any_of (
               table.begin (), table.end (),
               [option] (const OptionInfo &o) { return option == o.name; }),
           "unknown option");
  return opts.set (option, value);
}

void Solver::expansion_universal (int var, bool dual) {
  REQUIRE (impl->stage == Stage::Variables && impl->declared (var),
           "expansion_universal of an undeclared variable or too late");
  Expander &e =
      dual ? impl->internal.dual_expander : impl->internal.expander;
  e.universals.push_back (impl->internal_of[(size_t) var]);
}

void Solver::expansion_gate (int var, bool conjunction,
                             std::span<const int> inputs, bool dual) {
  REQUIRE (impl->stage == Stage::Variables && impl->declared (var),
           "expansion_gate of an undeclared variable or too late");
  Expander &e =
      dual ? impl->internal.dual_expander : impl->internal.expander;
  e.gates.push_back (ExpandGate{impl->internal_of[(size_t) var],
                                conjunction,
                                static_cast<uint32_t> (e.inputs.size ()),
                                static_cast<uint32_t> (inputs.size ())});
  for (int lit : inputs)
    e.inputs.push_back (impl->translate (lit));
}

void Solver::expansion_output (int lit, bool dual) {
  REQUIRE (impl->stage == Stage::Variables, "expansion_output too late");
  Expander &e =
      dual ? impl->internal.dual_expander : impl->internal.expander;
  e.output = impl->translate (lit);
}

void Solver::reserve (int vars) {
  REQUIRE (vars >= 0, "negative number of variables");
  const size_t n = (size_t) vars;
  impl->internal_of.reserve (n + 1);
  impl->user_of.reserve (n);
  impl->internal.reserve_vars (n);
}

void Solver::add_var (int var, Quant quant, bool decision,
                      int proof_number) {
  REQUIRE (impl->stage <= Stage::Variables, "add_var after add_original");
  REQUIRE (var > 0, "variable numbers are positive");
  REQUIRE (!impl->declared (var), "variable declared twice");
  REQUIRE (proof_number >= 0, "negative proof number");
  impl->stage = Stage::Variables;
  if ((size_t) var >= impl->internal_of.size ())
    impl->internal_of.resize ((size_t) var + 1, undeclared);
  impl->internal_of[(size_t) var] = impl->internal.add_var (
      quant, decision, proof_number ? proof_number : var);
  impl->user_of.push_back (var);
}

void Solver::set_dependencies (int var, int upto,
                               std::span<const int> extra) {
  REQUIRE (impl->stage == Stage::Variables,
           "set_dependencies before add_var or after add_original");
  const Options &opts = impl->internal.opts;
  REQUIRE (opts.mode == 0 && !opts.legacyanalyze,
           "dependencies need mode 0 without legacyanalyze");
  REQUIRE (impl->declared (var), "dependencies of an undeclared variable");
  const Var v = impl->internal_of[(size_t) var];
  Prefix &prefix = impl->internal.prefix;
  REQUIRE (!prefix.vars[v].decision, "dependencies of a decision variable");
  Var bound = 0;
  if (upto) {
    REQUIRE (impl->declared (upto), "undeclared variable");
    bound = impl->internal_of[(size_t) upto] + 1;
    REQUIRE (bound <= v, "dependency on a later variable");
  }
  std::vector<Var> vars;
  for (int e : extra) {
    REQUIRE (impl->declared (e), "undeclared variable");
    const Var u = impl->internal_of[(size_t) e];
    REQUIRE (u < v, "dependency on a later variable");
    REQUIRE (prefix.quant (u) != prefix.quant (v),
             "dependency on a variable of the same quantifier");
    vars.push_back (u);
  }
  prefix.set_dependencies (v, bound, vars);
}

void Solver::add_original (Kind kind, std::span<const int> lits,
                           int proof_gate) {
  REQUIRE (impl->stage != Stage::Solved, "add_original after solve");
  REQUIRE (proof_gate >= 0, "negative proof gate");
  if (impl->stage != Stage::Constraints) {
    impl->stage = Stage::Constraints;
    impl->connect_checker ();
    impl->internal.deferred_watches = true;
  }
  impl->lits.clear ();
  for (int lit : lits)
    impl->lits.push_back (impl->translate (lit));
  impl->internal.add_original (kind, impl->lits, proof_gate);
}

void Solver::declare_complete_encoding () {
  REQUIRE (impl->stage <= Stage::Variables,
           "declare_complete_encoding after add_original");
  impl->internal.complete = true;
}

void Solver::freeze (int var) {
  REQUIRE (impl->declared (var), "freeze of an undeclared variable");
}

void Solver::connect_tracer (std::unique_ptr<Tracer> tracer) {
  REQUIRE (impl->stage <= Stage::Variables,
           "connect_tracer after add_original");
  REQUIRE (tracer != nullptr, "no tracer");
  impl->connect (std::move (tracer));
}

int Solver::solve () {
  REQUIRE (impl->stage != Stage::Solved, "solve called twice");
  impl->stage = Stage::Solved;
  switch (impl->internal.solve ()) {
  case Status::True:
    return 10;
  case Status::False:
    return 20;
  default:
    return 0;
  }
}

int Solver::val (int var) const {
  REQUIRE (impl->stage == Stage::Solved, "val before solve");
  REQUIRE (impl->declared (var), "val of an undeclared variable");
  REQUIRE (!impl->internal.prefix.has_cones (),
           "no certificate with restricted dependencies");
  return impl->internal.certificate_value (impl->internal_of[(size_t) var]);
}

std::vector<int> Solver::certificate () const {
  REQUIRE (impl->stage == Stage::Solved, "certificate before solve");
  REQUIRE (!impl->internal.prefix.has_cones (),
           "no certificate with restricted dependencies");
  std::vector<int> result;
  for (Lit l : impl->internal.certificate) {
    const int user = impl->user_of[var (l)];
    result.push_back (sign (l) ? -user : user);
  }
  return result;
}

void Solver::terminate () { impl->internal.terminated = true; }

void Solver::flush_proof () {
  if (impl->proof)
    impl->proof->flush ();
}

void Solver::statistics () const {
  impl->internal.print_tier_limits ();
  impl->internal.stats.print (stdout, process_time ());
  if (impl->internal.opts.profile)
    impl->internal.profiles.print (stdout);
}

} // namespace miniqu
