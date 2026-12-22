// Construction of the solver state, the top-level 'solve' and the search
// loop (ARCHITECTURE 7.1).
//
// Variables are created only while the formula is added, in prefix order
// (INV-ORDER, ARCHITECTURE 4.2); every per-variable array grows here
// except the watch lists ('size_watches').
//
// The loop is the one of the old 'search' / 'solve_' pair, flattened: each
// iteration propagates, and either analyses the conflict found, or stops
// when asked to, or restarts (and forgets the dependencies on their
// schedule, after the restart as in the old 'solve_'), or simplifies the
// databases at the root, or decides (after a reduction, if one is due).
// Root simplification is an iteration of its own: it can assign root
// literals or find a root conflict, and a decision must not come before
// their propagation.  It runs only when root literals are new, so it cannot
// repeat without progress.  Bounded variable elimination ('elim.cpp')
// follows it: a round is due before the first decision ('--elimpre') and
// then on a conflict schedule ('--eliminp'); a round due above level 0
// backtracks to level 0 first, and runs once propagation and root
// simplification had their turn.  It may assign root literals or return a
// root conflict, and the next round is never due right after one.
// Vivification of learnt constraints ('vivify.cpp', '--vivify', modes 0 and
// 1) has the same shape: due on a conflict schedule ('--vivifyint'), it
// backtracks to level 0 first, runs after elimination had its turn, may
// return a root conflict, and is never due right after a round.  Failed
// literal probing ('probe.cpp', '--probe') and equivalent literal
// substitution ('decompose.cpp', '--decompose') are two more rounds of that
// shape, which run before elimination.  When no
// decision variable is left, the clauses are satisfied (QDIMACS) and the
// initial cube taken from the assignment is analysed like any satisfied
// cube (4.5).  Analysis ends the search by deriving an empty constraint,
// which sets 'status'.

#include "internal.hpp"

namespace miniqu {

void Internal::reserve_vars (size_t vars) {
  prefix.vars.reserve (vars);
  vals.reserve (2 * vars);
  vtab.reserve (vars);
  scores.reserve (vars);
  phases.reserve (vars);
  seen.reserve (vars);
  ftab.reserve (vars);
  depend.on.reserve (vars);
  depend.watching.reserve (vars);
}

Var Internal::add_var (Quant quant, bool decision, int proof_number) {
  const Var v = prefix.add_var (quant, decision, proof_number);
  const Var vars = v + 1;
  vals.resize (2 * (size_t) vars, 0);
  vtab.push_back (VarData{0, Ref::none, -1});
  scores.push_back (initial_score ());
  // The initial phase is false (porting note 6).
  phases.push_back (-1);
  seen.push_back (0);
  ftab.push_back (Flags{});
  if (opts.dl) {
    add_dependency_var ();
    if (heaps.empty ())
      heaps.emplace_back (scores);
  } else if (heaps.size () < prefix.blocks.size ())
    heaps.emplace_back (scores, prefix.blocks.back ().begin);
  if (decision)
    heaps.back ().push (v);
  LOG ("new %s variable %u, %sdecision, block %u",
       quant == Quant::Exists ? "existential" : "universal", v + 1,
       decision ? "" : "no ", prefix.depth (v));
  return v;
}

// The watch lists of all variables are allocated in one step when the
// first constraint is added (no variable is added after it) or, without
// constraints, when the search starts.  Growing the array of per-literal
// records one variable at a time would keep the old and the new array
// alive during each reallocation, which raised the peak memory by 8% on
// an instance with two million variables (STATUS.md M1-R2-T2).
void Internal::size_watches () {
  if (watches.size () < prefix.size ())
    watches.resize (prefix.size ());
}

void Internal::search () {
  profiles.enable (opts.profile);
  PROFILE_SCOPE (search);
  init_restart ();
  size_watches ();
  if (deferred_watches)
    connect_watches ();
  else // loading moved the lists that outgrew their first slots
    watches.compact ();
  init_reduce ();
  init_probe ();
  init_decompose ();
  init_subsume ();
  init_elim ();
  init_vivify ();
  init_expand ();
  init_tiers ();
  init_model_cube ();
  if (opts.elim && (opts.mode == 2 || !complete))
    VERBOSE (1, "elimination is not applied %s",
             complete ? "in mode 2" : "to QDIMACS input");
  if (opts.vivify && opts.mode == 2)
    VERBOSE (1, "vivification is not applied in mode 2");
  if (opts.probe && opts.mode == 2)
    VERBOSE (1, "probing is not applied in mode 2");
  if (opts.subsume && opts.mode == 2)
    VERBOSE (1, "subsumption is not applied in mode 2");
  if (opts.decompose &&
      (opts.mode == 2 || (!complete && !opts.decomposedecision)))
    VERBOSE (1, "equivalent literals are not replaced %s",
             opts.mode == 2 ? "in mode 2" : "in QDIMACS input");
  // 'terminated' is checked in every iteration, not only after a
  // propagation without conflict: conflicts can follow each other for
  // minutes (each learnt constraint or dependency leading to the next
  // one), and a time limit has to end the search then too.  Every
  // iteration leaves a consistent state.
  while (status == Status::Unknown && !terminated) {
    if (const Ref conflict = propagate (); conflict != Ref::none) {
      if (opts.expandfly)
        backtrack_to_conflict (conflict);
      analyze (conflict);
    } else if (late_dirty) {
      if (const Ref late = assert_late_units (); late != Ref::none) {
        backtrack_to_conflict (late);
        analyze (late);
      }
    } else if (restarting ()) {
      restart ();
      if (resetting_dependencies ())
        reset_dependencies ();
    } else if (simplifying ()) {
      // It may assign root literals, which are propagated first.
      if (const Ref root_conflict = simplify_root ();
          root_conflict != Ref::none)
        analyze (root_conflict);
    } else if (expanding ()) {
      // At the root, like the rounds below (expand.cpp), unless the
      // copies of a fact are added where the search is ('--expandfly').
      // A replaced decision variable that a copy mentions can only be
      // restored at the root ('restore_replaced').
      if (decision_level () &&
          !(opts.expandfly && extender.stack.empty () &&
            (opts.expandmode == 0 || opts.expandmode == 6)))
        backtrack (0);
      else if (const Ref root_conflict =
                   (opts.expandmode == 1 || opts.expandmode == 6) &&
                           dual_expander.pending.empty ()
                       ? expand_clauses ()
                       : expand ();
               root_conflict != Ref::none)
        analyze (root_conflict);
    } else if (probing ()) {
      // Probing and equivalent literals come before elimination, as in
      // CaDiCaL (probe.cpp, decompose.cpp); same shape.
      if (decision_level ())
        backtrack (0);
      else if (const Ref root_conflict = probe ();
               root_conflict != Ref::none)
        analyze (root_conflict);
    } else if (decomposing ()) {
      if (decision_level ())
        backtrack (0);
      else if (const Ref root_conflict = decompose ();
               root_conflict != Ref::none)
        analyze (root_conflict);
    } else if (subsuming ()) {
      // Same shape (subsume.cpp); before elimination, as in CaDiCaL.
      if (decision_level ())
        backtrack (0);
      else if (const Ref root_conflict = subsume ();
               root_conflict != Ref::none)
        analyze (root_conflict);
    } else if (eliminating ()) {
      // A round needs level 0: backtrack first, then propagation and root
      // simplification have their turn before the round (elim.cpp).
      if (decision_level ())
        backtrack (0);
      else if (const Ref root_conflict = eliminate ();
               root_conflict != Ref::none)
        analyze (root_conflict);
    } else if (vivifying ()) {
      // Same shape as elimination (vivify.cpp).
      if (decision_level ())
        backtrack (0);
      else if (const Ref root_conflict = vivify ();
               root_conflict != Ref::none)
        analyze (root_conflict);
    } else {
      // The size trigger of 'reduce' may stay true, so the loop goes on
      // to decide: see reduce.cpp.
      if (retiering ())
        retier ();
      if (reducing ())
        reduce ();
      if (!decide ()) {
        if (complete) {
          report_missing_cube ();
          break;
        }
        analyze (initial_cube ());
      }
    }
  }
}

Status Internal::solve () {
  if (status == Status::Unknown)
    search ();
  // The old solver records the certificate on the trail as the search
  // left it, before going back to the root.
  record_certificate ();
  backtrack (0);
  return status;
}

} // namespace miniqu
