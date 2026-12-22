// Lazy expansion of universal variables ('--expand'; OPTIMIZATIONS 3).
//
// For a formula  exists X forall U . phi  given as a circuit, and an
// assignment mu of U, the copy phi[mu] of the circuit is a circuit over X
// alone, and the formula implies it.  The copy is added as new gates: an
// existential variable per new gate, defined by clauses, that depends on
// no universal variable (dependencies by cones, 'prefix.hpp'), and the
// unit clause of the copied output.  That is what an expansion-based
// solver adds for a counterexample; here ordinary propagation and clause
// learning then work on it, with learnt clauses over X and the copies that
// need no universal reduction.  Gates that do not depend on U are shared
// with the original circuit, constants are folded, and structurally equal
// copies are the same variable, so a gate that depends on k universal
// variables gets at most 2^k copies.
//
// Soundness.  The definitions of the new variables are a conservative
// extension.  The unit is derivable by Q-resolution from them and the
// original clauses: resolving gate by gate gives (not mu or (g <-> g_mu))
// for every gate, hence (not mu or o_mu), and all of 'not mu' is reduced
// because o_mu depends on no universal variable.  Only the clause side
// changes; cubes never contain a copy (the cube side has its own copies
// with '--expanddual', see 'swap_expanders').
//
// The above is 'expandmode' 0.  With 'expandmode' 1 a learnt clause is
// instantiated instead of the whole formula: when the analysis of a clause
// conflict has found the asserting literal but gate literals still depend
// on universal literals of the resolvent, the resolvent K is kept; at the
// root its universal literals are dropped and each gate literal that
// depends on one is replaced by the copy of its gate under their values.
// Only the gates those gates are computed from are copied (their fan-in),
// a copy keeps the universal variables that K does not assign and depends
// on them, and copies are gates that later clauses can copy again.
//
// When.  A clause conflict above the root happened under some values of
// U: the current ones, completed by the saved phases.  Every
// 'expandint'-th such conflict whose assignment has not been expanded
// asks for its expansion, which happens at the root ('search'), like the
// rounds of elimination and vivification.  'expandmax' bounds the new
// variables as a percentage of the original ones.
//
// Any prefix.  An existential input variable right of an assigned
// universal variable is replaced by a copy as well ('expansion_input'): a
// new decision variable for the value the input takes when the universal
// variables left of it have the assigned values, which depends on the
// ones among them that are not assigned.
//
// Restrictions of this version: mode 0 with cones, no internal checker
// and proofs with 'expandmode' 0 only.  A proof has instantiation steps
// (doc/proof-format.md): the assignment, the new copies ('declare_copy'),
// whose clauses are axioms, and the output under the assignment.
// Elimination stays on: a gate variable it removed is given its definition
// back when a copy refers to it ('restore_gate').

#include "internal.hpp"
#include "proof.hpp"

#include <algorithm>
#include <cassert>

namespace miniqu {

// The cube side ('--expanddual') is the clause side of the negated
// formula: the existential variables are instantiated, a copy is a
// universal variable defined by cubes, and a cube conflict asks for the
// copy of the negated circuit under the values of the existential
// variables, which ends in the unit cube of the copied output.  The same
// code does it with the two expanders swapped: it works with the clauses
// of the negated formula, and what it adds is negated into a cube
// ('expanding_dual').  Always as 'expandmode' 0; proofs by instantiation
// steps only.
void Internal::swap_expanders () {
  std::swap (expander, dual_expander);
  expanding_dual = !expanding_dual;
}

// A variable the expander in use has added is none of the other's.
void Internal::pad_other_expander () {
  Expander &o = dual_expander;
  if (!o.ready)
    return;
  o.creator.push_back (UINT32_MAX);
  o.origin.emplace_back ();
  o.forgotten.push_back (1);
  o.var_dependent.push_back (0);
  o.gate_of.push_back (0);
  o.universal_of.push_back (-1);
}

void Internal::init_expand () {
  if (opts.expand)
    init_expander ();
  if (opts.expanddual) {
    swap_expanders ();
    init_expander ();
    swap_expanders ();
  }
}

void Internal::init_expander () {
  Expander &e = expander;
  if (e.universals.empty () || e.output == lit_undef)
    return;
  if (opts.mode != 0 || !prefix.has_cones ())
    return;
  if (proof && opts.expandlink)
    fatal ("Proofs are not available with --expandlink.");
  if (proof && opts.expandmode && !expanding_dual)
    fatal ("Proofs of --expand are only available with --expandmode=0.");
  const Var vars = prefix.size ();
  e.original_vars = vars;
  e.gate_of.assign (vars, 0);
  e.universal_of.assign (vars, -1);
  std::sort (e.universals.begin (), e.universals.end ());
  e.first_universal = e.universals[0];
  e.var_dependent.assign (vars, 0);
  for (size_t i = 0; i < e.universals.size (); i++) {
    e.universal_of[e.universals[i]] = static_cast<int32_t> (i);
    e.var_dependent[e.universals[i]] = 1;
  }
  // An existential input right of a universal variable depends on it.
  for (Var v = e.first_universal; v < vars; v++)
    if (prefix.vars[v].decision &&
        prefix.quant (v) ==
            (expanding_dual ? Quant::Forall : Quant::Exists))
      e.var_dependent[v] = 1;
  for (size_t g = 0; g < e.gates.size (); g++)
    e.gate_of[e.gates[g].out] = static_cast<uint32_t> (g + 1);
  // Gates that depend on a universal variable, inputs first.
  e.dependent.assign (e.gates.size (), 0);
  std::vector<uint8_t> done (e.gates.size (), 0);
  std::vector<uint32_t> stack;
  const auto visit = [&] (uint32_t root) {
    stack.push_back (root);
    while (!stack.empty ()) {
      const uint32_t g = stack.back ();
      if (done[g]) {
        stack.pop_back ();
        continue;
      }
      const ExpandGate &gate = e.gates[g];
      bool ready = true, dependent = false;
      for (uint32_t i = 0; i < gate.size; i++) {
        const Var v = var (e.inputs[gate.offset + i]);
        if (const uint32_t h = e.gate_of[v]) {
          if (!done[h - 1]) {
            ready = false;
            stack.push_back (h - 1);
          } else if (e.dependent[h - 1])
            dependent = true;
        } else if (e.var_dependent[v])
          dependent = true;
      }
      if (!ready)
        continue;
      done[g] = 1;
      e.dependent[g] = dependent;
      e.var_dependent[gate.out] = dependent;
      if (dependent)
        e.order.push_back (g);
      stack.pop_back ();
    }
  };
  for (uint32_t g = 0; g < e.gates.size (); g++)
    visit (g);
  e.value.assign (e.gates.size (), 0);
  e.touched.assign (e.gates.size (), 0);
  e.stamp.assign (e.gates.size (), 0);
  e.assigned.assign (e.universals.size (), 2);
  e.original_order = e.order.size ();
  e.original_gates = e.gates.size ();
  e.classes =
      !expanding_dual && (opts.expandmode == 2 || opts.expandmode == 3 ||
                          opts.expandmode == 5);
  e.interval = opts.expandint;
  e.ready = true;
  VERBOSE (1,
           "expansion of %zu %s variables, %zu of %zu gates "
           "depend on them",
           e.universals.size (),
           expanding_dual ? "existential" : "universal", e.order.size (),
           e.gates.size ());
}

// Whether a conflict may ask for an expansion now.
bool Internal::expansion_wanted () {
  Expander &e = expander;
  if (!e.ready || !e.pending.empty () || !decision_level ())
    return false;
  if (e.made * 100 >= (int64_t) e.original_vars * opts.expandmax)
    return false;
  return e.considered++ % e.interval == 0;
}

// 'expandmode' 0, for every conflict before its analysis: all universal
// variables, with the saved phase for those that are not assigned.
void Internal::note_counterexample (Ref conflict) {
  if (deref (arena, conflict).kind () == Kind::Cube) {
    // The cube side: all existential variables.
    if (!dual_expander.ready)
      return;
    swap_expanders ();
    note_assignment ();
    swap_expanders ();
  } else if (!opts.expandmode)
    note_assignment ();
  else if (opts.expandmode == 6)
    note_conjuncts (conflict);
}

// The unit clauses that were added above the root are assigned where the
// search is now; one that is false is a conflict.  At the root they
// become root literals and are done.
Ref Internal::assert_late_units () {
  late_dirty = false;
  Ref conflict = Ref::none;
  size_t kept = 0;
  for (size_t i = 0; i < late_units.size (); i++) {
    const LateUnit u = late_units[i];
    const Lit l = forced (u.kind, u.lit);
    const int value = val (l);
    if (value > 0 && !level (var (l)))
      continue;
    if (value > 0 || conflict != Ref::none) {
      late_units[kept++] = u;
      continue;
    }
    // A constraint of its own every time: the one before may be gone.
    const uint64_t id = next_id++;
    if (proof)
      proof->add_derived (id, u.kind, {&u.lit, 1}, {&u.id, 1});
    const Ref ref = new_constraint (id, u.kind, {&u.lit, 1}, false, 0);
    if (value < 0) {
      conflict = ref;
      late_units[kept++] = u;
    } else {
      assign (l, ref);
      if (decision_level ())
        late_units[kept++] = u;
    }
  }
  late_units.resize (kept);
  return conflict;
}

// A clause added above the root can be false below the level the search
// is on: the analysis starts from the highest level of its literals.
void Internal::backtrack_to_conflict (Ref conflict) {
  const Constraint &c = deref (arena, conflict);
  int highest = 0;
  for (const Lit l : c.lits ())
    if (val (l))
      highest = std::max (highest, level (var (l)));
  if (highest < decision_level ())
    backtrack (highest);
}

// 'expandmode' 6, for a clause conflict before its analysis.  The gates
// that have a value at the root are facts of their own: the formula is
// the conjunction of these literals and the definitions.  From the gates
// of the conflicting clause upwards, the first gates with a root value
// are the facts the conflict is about.  Each of them is instantiated under
// the values of the universal variables it depends on (as a clause of one
// literal, 'expand_clauses'): only what it is computed from is copied,
// not the other conjuncts of the formula, and a fact is instantiated once
// per assignment of its own universal variables.
void Internal::note_conjuncts (Ref conflict) {
  Expander &e = expander;
  if (!e.ready || !decision_level () ||
      e.made * 100 >= (int64_t) e.original_vars * opts.expandmax)
    return;
  if (e.considered++ % e.interval)
    return;
  if (e.fanout_start.empty ()) {
    // The gates each gate is an input of.
    const size_t n = e.original_gates;
    std::vector<uint32_t> count (n + 1, 0);
    for (size_t g = 0; g < n; g++)
      for (uint32_t i = 0; i < e.gates[g].size; i++)
        if (const uint32_t h =
                e.gate_of[var (e.inputs[e.gates[g].offset + i])])
          count[h]++;
    e.fanout_start.assign (n + 1, 0);
    for (size_t g = 0; g < n; g++)
      e.fanout_start[g + 1] = e.fanout_start[g] + count[g + 1];
    e.fanout.resize (e.fanout_start[n]);
    std::vector<uint32_t> fill (e.fanout_start.begin (),
                                e.fanout_start.end () - 1);
    for (size_t g = 0; g < n; g++)
      for (uint32_t i = 0; i < e.gates[g].size; i++)
        if (const uint32_t h =
                e.gate_of[var (e.inputs[e.gates[g].offset + i])])
          e.fanout[fill[h - 1]++] = static_cast<uint32_t> (g);
    e.walk.assign (n, 0);
  }
  if (++e.walk_stamp == 0) {
    std::fill (e.walk.begin (), e.walk.end (), 0);
    e.walk_stamp = 1;
  }
  std::vector<uint32_t> &stack = e.stack;
  stack.clear ();
  for (const Lit l : deref (arena, conflict).lits ()) {
    const Var v = var (l);
    if (v < e.original_vars && e.gate_of[v] &&
        e.dependent[e.gate_of[v] - 1])
      stack.push_back (e.gate_of[v] - 1);
  }
  size_t found = 0, steps = 0;
  while (!stack.empty () && found < 4 && steps++ < 100000) {
    const uint32_t g = stack.back ();
    stack.pop_back ();
    if (e.walk[g] == e.walk_stamp)
      continue;
    e.walk[g] = e.walk_stamp;
    const Var out = e.gates[g].out;
    const int value = val (mk_lit (out));
    if (!value || level (out)) {
      for (uint32_t k = e.fanout_start[g]; k < e.fanout_start[g + 1]; k++)
        stack.push_back (e.fanout[k]);
      continue;
    }
    // A fact: the literal of the gate that is true at the root.
    found++;
    const Lit fact = mk_lit (out, value < 0);
    std::vector<Lit> blocked;
    uint64_t hash = 1469598103934665603ull ^ fact.x;
    for (const Var u : e.universals)
      if (prefix.depends (out, u)) {
        const int uv = val (mk_lit (u));
        const bool positive = uv ? uv > 0 : phases[u] > 0;
        blocked.push_back (mk_lit (u, positive)); // the false literal
        hash = (hash ^ blocked.back ().x) * 1099511628211ull;
      }
    if (blocked.empty () || !e.instantiated.insert (hash).second)
      continue;
    e.queue.push_back ({fact});
    e.queue_blocked.push_back (std::move (blocked));
  }
  stack.clear ();
}

void Internal::note_assignment () {
  Expander &e = expander;
  if (!e.ready || !expansion_wanted ())
    return;
  std::string assignment (e.universals.size (), 0);
  bool any = false;
  for (size_t i = 0; i < e.universals.size (); i++) {
    const Var u = e.universals[i];
    const int value = val (mk_lit (u));
    any |= value != 0;
    assignment[i] = value ? value > 0 : phases[u] > 0;
  }
  if (!any || e.expanded.count (assignment))
    return;
  e.pending.push_back (std::move (assignment));
}

// 'expandmode' 1, from the analysis of a clause conflict when it has found
// the asserting literal and gate literals of the resolvent depend on
// universal literals that have to be reduced: the resolvent is in
// 'analyzed' (the literals whose variable is 'seen').
//
// Only the blocked universal literals are instantiated: those that
// reduction cannot remove from the resolvent because an existential
// literal in it depends on them, on the pivot level or above (the
// universal literals of lower levels stay in the learnt clause and are
// in nobody's way).  The others are reduced or kept as they are.
void Internal::note_blocked_clause (int pivot_level) {
  Expander &e = expander;
  if (!e.ready || !decision_level ())
    return;
  if (e.made * 100 >= (int64_t) e.original_vars * opts.expandmax)
    return;
  std::vector<Lit> &blocked = e.blocked;
  blocked.clear ();
  for (const Lit l : analyzed)
    if (seen[var (l)])
      blocked.push_back (l);
  prefix.qreduce (blocked, Kind::Clause);
  std::erase_if (blocked, [&] (Lit l) {
    return e.universal_of[var (l)] < 0 || level (var (l)) < pivot_level;
  });
  if (blocked.empty ())
    return;
  if (opts.expandmode == 5) {
    // The blocks with a blocked literal, whole, with the current values
    // (the saved phase where there is none); the other blocks stay open.
    // A copy depends on what its gate depends on outside those blocks:
    // one set of excepted variables per expansion ('expand').
    if (!e.pending.empty () || e.considered++ % e.interval)
      return;
    std::string assignment (e.universals.size (), 2);
    for (const Lit l : blocked) {
      size_t i = (size_t) e.universal_of[var (l)];
      if (assignment[i] != 2)
        continue;
      const uint32_t depth = prefix.depth (var (l));
      while (i && prefix.depth (e.universals[i - 1]) == depth)
        i--;
      for (; i < e.universals.size () &&
             prefix.depth (e.universals[i]) == depth;
           i++) {
        const Var u = e.universals[i];
        const int value = val (mk_lit (u));
        assignment[i] = value ? value > 0 : phases[u] > 0;
      }
    }
    if (!e.expanded.count (assignment))
      e.pending.push_back (std::move (assignment));
    return;
  }
  if (opts.expandmode == 4) {
    // The blocks from the outermost one with a blocked literal inwards,
    // with the current values (the saved phase where there is none): the
    // copies do not depend on those blocks and still depend on the ones
    // left of them, as position in the prefix would say, so no copy needs
    // a list of dependencies, and only the existential inputs right of
    // that block are copied.  For a blocked innermost block this is the
    // expansion of a formula with one universal block.
    if (!e.pending.empty () || e.considered++ % e.interval)
      return;
    size_t start = e.universals.size ();
    for (const Lit l : blocked)
      start = std::min (start, (size_t) e.universal_of[var (l)]);
    const uint32_t depth = prefix.depth (e.universals[start]);
    while (start && prefix.depth (e.universals[start - 1]) == depth)
      start--;
    std::string assignment (e.universals.size (), 2);
    for (size_t i = start; i < e.universals.size (); i++) {
      const Var u = e.universals[i];
      const int value = val (mk_lit (u));
      assignment[i] = value ? value > 0 : phases[u] > 0;
    }
    if (!e.expanded.count (assignment))
      e.pending.push_back (std::move (assignment));
    return;
  }
  if (opts.expandmode >= 2) {
    // The universal literals of the resolvent, counted by a hash: when
    // they have blocked 'expandfreq' clauses, the circuit is copied
    // under them ('expand').  The copy keeps the other universal
    // variables.  (Two sets with the same hash share a count; either is
    // sound to expand.)
    uint64_t hash = 1469598103934665603ull;
    // Order-independent: the literals come in no fixed order.
    for (const Lit l : blocked)
      hash += (uint64_t) (l.x + 1) * 0x9e3779b97f4a7c15ull;
    if (e.blocked_count.size () > 4000000)
      e.blocked_count.clear ();
    const uint32_t count = ++e.blocked_count[hash];
    if (opts.expandmode == 2 ? count != (uint32_t) opts.expandfreq
                             : count % (uint32_t) opts.expandfreq != 0)
      return;
    std::string assignment (e.universals.size (), 2);
    for (const Lit l : blocked) // the literal is false
      assignment[(size_t) e.universal_of[var (l)]] = sign (l);
    if (opts.expandmode == 3) {
      // A copy in the blocked clause was made under some assignment and
      // still depends on a variable blocked here: the copy under both
      // assignments together does not.  Earlier copies are not copied;
      // the original circuit is, under the union, which is as far as it
      // is consistent the assignment the blocked copies needed.
      for (const Lit l : analyzed) {
        const Var v = var (l);
        if (!seen[v] || v < e.original_vars)
          continue;
        const std::string &made =
            e.assignments[e.creator[v - e.original_vars]];
        bool compatible = true;
        for (size_t u = 0; compatible && u < made.size (); u++)
          compatible = made[u] == 2 || assignment[u] == 2 ||
                       made[u] == assignment[u];
        if (!compatible)
          continue;
        for (size_t u = 0; u < made.size (); u++)
          if (made[u] != 2)
            assignment[u] = made[u];
      }
    }
    if (!e.expanded.count (assignment))
      e.pending.push_back (std::move (assignment));
    return;
  }
  if (e.considered++ % e.interval)
    return;
  e.queue.emplace_back ();
  for (const Lit l : analyzed)
    if (seen[var (l)])
      e.queue.back ().push_back (l);
  e.queue_blocked.push_back (blocked);
}

// With 'expandmode' 1 the waiting clauses are instantiated when the search
// is at the root anyway, or when 'expandbatch' of them wait.
bool Internal::expanding () const {
  if (!dual_expander.pending.empty ())
    return true;
  if (opts.expandmode == 6)
    return !expander.queue.empty ();
  if (opts.expandmode != 1)
    return !expander.pending.empty ();
  const size_t waiting = expander.queue.size ();
  return waiting &&
         (!decision_level () || waiting >= (size_t) opts.expandbatch);
}

// A clause of at least two literals over existing variables, at the root.
void Internal::add_expansion_clause (std::vector<Lit> &lits, Var axiom) {
  assert (lits.size () > 1);
  assert (!proof || axiom != no_var);
  for (const Lit l : lits)
    if (ftab[var (l)].eliminated)
      restore_variable (var (l));
  const Kind kind = expanding_dual ? Kind::Cube : Kind::Clause;
  if (expanding_dual)
    for (Lit &l : lits)
      l = ~l;
  order_root_watches (kind, lits);
  const uint64_t id = next_id++;
  if (proof)
    proof->add_original (id, kind, prefix.vars[axiom].proof, lits);
  const Ref ref = new_constraint (id, kind, lits, false, 0);
  rewind_root_propagation (ref);
  stats.expandclauses++;
}

// A new constraint is about to mention the variable 'v', which is in no
// constraint: eliminated, or replaced by an equivalent literal.
void Internal::restore_variable (Var v) {
  if (ftab[v].replaced)
    restore_replaced (v);
  else
    restore_gate (v);
}

// A clause of a copy is about to mention the eliminated gate variable 'v'
// ('elim.cpp'): no constraint contains it any more, so the clauses of its
// definition are added again, both directions, and it is an ordinary
// variable from here on.  Its inputs are restored with it.  Only gate
// variables are ever eliminated; the expander knows the gate of each.
// (A replaced decision variable comes back by 'restore_replaced'.)
void Internal::restore_gate (Var v) {
  Expander &e = expander;
  std::vector<Var> work = {v};
  std::vector<Lit> clause;
  ftab[v].eliminated = false;
  while (!work.empty ()) {
    const Var w = work.back ();
    work.pop_back ();
    stats.expandrestored++;
    assert (e.gate_of[w]);
    const ExpandGate gate = e.gates[e.gate_of[w] - 1];
    for (uint32_t i = 0; i < gate.size; i++) {
      const Var u = var (e.inputs[gate.offset + i]);
      if (!ftab[u].eliminated)
        continue;
      if (ftab[u].replaced) {
        restore_replaced (u);
        continue;
      }
      ftab[u].eliminated = false;
      work.push_back (u);
    }
    const Lit out = mk_lit (w);
    // A clause of the definition is an axiom of the gate or copy.
    for (uint32_t i = 0; i < gate.size; i++) {
      const Lit l = e.inputs[gate.offset + i];
      clause = {gate.conjunction ? ~out : out, gate.conjunction ? l : ~l};
      add_expansion_clause (clause, w);
    }
    clause = {gate.conjunction ? out : ~out};
    for (uint32_t i = 0; i < gate.size; i++) {
      const Lit l = e.inputs[gate.offset + i];
      clause.push_back (gate.conjunction ? ~l : l);
    }
    std::sort (clause.begin (), clause.end ());
    clause.erase (std::unique (clause.begin (), clause.end ()),
                  clause.end ());
    // An input together with its negation: the clause holds anyway.
    bool tautology = false;
    for (size_t i = 1; i < clause.size (); i++)
      tautology |= clause[i] == ~clause[i - 1];
    if (!tautology)
      add_expansion_clause (clause, w);
  }
}

// The set of these universal variables (sorted), stored once.
uint32_t Internal::expansion_exclusion (std::span<const Var> vars) {
  if (vars.empty ())
    return 0;
  Expander &e = expander;
  std::string key (reinterpret_cast<const char *> (vars.data ()),
                   vars.size () * sizeof (Var));
  const auto [it, fresh] = e.exclusion_ids.try_emplace (std::move (key), 0);
  if (fresh)
    it->second = prefix.cones.add_set (vars);
  return it->second;
}

// The gate with these inputs (codes as in 'Expander::value').
uint32_t Internal::expansion_gate (bool conjunction,
                                   std::vector<uint32_t> &inputs) {
  Expander &e = expander;
  const uint32_t absorbing = conjunction ? 0 : 1, neutral = 1 - absorbing;
  std::sort (inputs.begin (), inputs.end ());
  inputs.erase (std::unique (inputs.begin (), inputs.end ()),
                inputs.end ());
  size_t kept = 0;
  for (size_t i = 0; i < inputs.size (); i++) {
    const uint32_t c = inputs[i];
    if (c == absorbing)
      return absorbing;
    if (c == neutral)
      continue;
    // Sorted: a literal and its negation are adjacent.
    if (kept && inputs[kept - 1] == (c ^ 1))
      return absorbing;
    inputs[kept++] = c;
  }
  inputs.resize (kept);
  if (inputs.empty ())
    return neutral;
  if (inputs.size () == 1)
    return inputs[0];
  std::string key (1 + 4 * inputs.size (), conjunction ? 'a' : 'o');
  for (size_t i = 0; i < inputs.size (); i++)
    for (int b = 0; b < 4; b++)
      key[1 + 4 * i + (size_t) b] =
          static_cast<char> (inputs[i] >> (8 * b));
  // With classes a copy is shared only among gates with the same
  // dependencies and the same excepted variables: its dependencies are
  // then what every one of them would give it.
  const bool inherit = e.classes && e.base != no_var;
  if (inherit) {
    const uint64_t words[2] = {prefix.cones.klass (e.base),
                               e.base_exclusion};
    key.append (reinterpret_cast<const char *> (words), sizeof words);
  }
  const auto [it, fresh] = e.table.try_emplace (std::move (key), no_var);
  if (!fresh)
    return 2 + mk_lit (it->second).x;
  // A new existential gate variable.  It depends on what its inputs
  // depend on: the universal variables among them, and for the others
  // the secondary variables below their bound and the listed ones.
  Var bound = 0;
  bool dependent = false;
  e.extra.clear ();
  for (const uint32_t c : inputs) {
    const Var u = var (Lit{c - 2});
    if (e.universal_of[u] >= 0) {
      e.extra.push_back (u);
      dependent = true;
      continue;
    }
    // An original input depends on the universal variables left of it;
    // gates and copies have their dependencies listed.
    if (prefix.vars[u].decision && u < e.original_vars)
      bound = std::max (bound, u + 1);
    else if (!inherit) {
      const Dependencies d = prefix.cones[u];
      bound = std::max (bound, d.bound);
      e.extra.insert (e.extra.end (), d.extra.begin (), d.extra.end ());
    }
    dependent |= e.var_dependent[u] != 0;
  }
  std::sort (e.extra.begin (), e.extra.end ());
  e.extra.erase (std::unique (e.extra.begin (), e.extra.end ()),
                 e.extra.end ());
  std::erase_if (e.extra, [bound] (Var u) { return u < bound; });
  const Var v = add_var (expanding_dual ? Quant::Forall : Quant::Exists,
                         false, static_cast<int> (prefix.size ()) + 1);
  pad_other_expander ();
  e.made++;
  if (inherit)
    prefix.cones.inherit (v, e.base, e.base_exclusion);
  else
    prefix.set_dependencies (v, bound, e.extra);
  size_watches ();
  it->second = v;
  stats.expandvars++;
  // The copy is a gate like the others: a later expansion copies it if
  // it depends on a universal variable that expansion assigns.
  e.creator.push_back (e.current);
  e.origin.emplace_back ();
  e.forgotten.push_back (0);
  e.live++;
  e.fresh = true;
  e.var_dependent.push_back (dependent);
  e.gate_of.push_back (static_cast<uint32_t> (e.gates.size () + 1));
  e.universal_of.push_back (-1);
  e.gates.push_back (ExpandGate{v, conjunction,
                                static_cast<uint32_t> (e.inputs.size ()),
                                static_cast<uint32_t> (inputs.size ())});
  for (const uint32_t c : inputs)
    e.inputs.push_back (Lit{c - 2});
  e.dependent.push_back (dependent);
  // Under the assignment being expanded the copy is itself.
  e.value.push_back (2 + mk_lit (v).x);
  e.stamp.push_back (e.pass);
  e.touched.push_back (0);
  if (dependent)
    e.order.push_back (static_cast<uint32_t> (e.gates.size () - 1));
  // With a proof the clauses wait for their derivation ('prove_copy').
  if (!proof)
    add_copy_clauses (v);
  return 2 + mk_lit (v).x;
}

// The clauses that define the copy 'v' by its inputs.  and: (-v, c) for
// every input, (v, -c, ...); or: the dual.  With a proof they are axioms
// of the copy.
void Internal::add_copy_clauses (Var v) {
  Expander &e = expander;
  const ExpandGate gate = e.gates[e.gate_of[v] - 1];
  const Lit out = mk_lit (v);
  std::vector<Lit> &clause = e.clause;
  for (uint32_t i = 0; i < gate.size; i++) {
    const Lit l = e.inputs[gate.offset + i];
    clause = {gate.conjunction ? ~out : out, gate.conjunction ? l : ~l};
    add_expansion_clause (clause, v);
  }
  clause = {gate.conjunction ? out : ~out};
  for (uint32_t i = 0; i < gate.size; i++) {
    const Lit l = e.inputs[gate.offset + i];
    clause.push_back (gate.conjunction ? ~l : l);
  }
  add_expansion_clause (clause, v);
}

// With a proof: the new copy 'v' of 'gate' is declared, with
// the assigned variables the gate depends on, and the clauses of its
// definition are axioms of it (the checker computes the definition).
void Internal::declare_copy (Var gate, Var v,
                             const std::string &assignment) {
  Expander &e = expander;
  const Dependencies d = prefix.cones[gate];
  std::vector<Lit> nu;
  for (size_t i = 0; i < e.universals.size (); i++) {
    const Var u = e.universals[i];
    if (assignment[i] == 2)
      continue;
    if (u < d.bound ||
        std::find (d.extra.begin (), d.extra.end (), u) != d.extra.end ())
      nu.push_back (mk_lit (u, assignment[i] == 0));
  }
  proof->add_extension (v, gate, nu);
  add_copy_clauses (v);
}

// The existential input (or copy of one) of the literal 'l' under an
// assignment of universal variables (a byte per universal variable; 2:
// not assigned): the literal itself unless a universal variable left of
// the input is newly assigned, and then the copy of the input for the
// assignment of the variables left of it, created here if it is new.  The
// copy is a decision variable that depends on the universal variables left
// of the input that are still not assigned.
uint32_t Internal::expansion_input (Lit l, const uint8_t *assignment) {
  Expander &e = expander;
  const Var v = var (l);
  const bool copy = v >= e.original_vars;
  const Var input = copy ? e.origin[v - e.original_vars].input : v;
  assert (input != no_var);
  // The universal variables left of the input.
  const size_t left = static_cast<size_t> (
      std::lower_bound (e.universals.begin (), e.universals.end (), input) -
      e.universals.begin ());
  const auto intern = [&] (std::string &&merged) {
    const auto [it, fresh] = e.restriction_ids.try_emplace (
        merged, static_cast<uint32_t> (e.restrictions.size ()));
    if (fresh) {
      // A copy depends on everything below the first assigned universal
      // variable and on the open ones after it.
      Expander::Restriction r;
      size_t first = 0;
      while (merged[first] == 2)
        first++;
      r.bound = e.universals[first];
      for (size_t i = first + 1; i < merged.size (); i++)
        if (merged[i] == 2)
          r.extra.push_back (e.universals[i]);
      r.dependent = first > 0 || !r.extra.empty ();
      if (e.classes) {
        std::vector<Var> vars;
        for (size_t i = first; i < merged.size (); i++)
          if (merged[i] != 2)
            vars.push_back (e.universals[i]);
        r.exclusion = expansion_exclusion (vars);
        r.extra.clear ();
      }
      r.assignment = std::move (merged);
      e.restrictions.push_back (std::move (r));
    }
    return it->second;
  };
  uint32_t id;
  if (copy) {
    std::string merged =
        e.restrictions[e.origin[v - e.original_vars].restriction]
            .assignment;
    bool changed = false;
    for (size_t i = 0; i < left; i++)
      if (merged[i] == 2 && assignment[i] != 2) {
        merged[i] = static_cast<char> (assignment[i]);
        changed = true;
      }
    if (!changed)
      return 2 + l.x;
    id = intern (std::move (merged));
  } else {
    // The same for every input with these variables left of it.
    const auto [it, fresh] = e.left_cache.try_emplace (left, -1);
    if (fresh) {
      bool changed = false;
      for (size_t i = 0; i < left && !changed; i++)
        changed = assignment[i] != 2;
      if (changed)
        it->second = intern (std::string (
            reinterpret_cast<const char *> (assignment), left));
    }
    if (it->second < 0)
      return 2 + l.x;
    id = static_cast<uint32_t> (it->second);
  }
  const auto [it, fresh] = e.input_copies.try_emplace (
      (static_cast<uint64_t> (input) << 32) | id, no_var);
  if (!fresh)
    return 2 + mk_lit (it->second, sign (l)).x;
  const Expander::Restriction &r = e.restrictions[id];
  const bool dependent = r.dependent;
  const Var c =
      add_var (expanding_dual ? Quant::Forall : Quant::Exists,
               opts.expanddecide, static_cast<int> (prefix.size ()) + 1);
  pad_other_expander ();
  e.made++;
  // The copy starts with the saved phase of its input.
  if (opts.expandphase)
    phases[c] = phases[input];
  ftab[c].frozen = true;
  if (e.classes)
    prefix.cones.inherit (c, input, r.exclusion);
  else
    prefix.set_dependencies (c, r.bound, r.extra);
  size_watches ();
  it->second = c;
  stats.expandvars++;
  if (proof) {
    std::vector<Lit> &lits = e.clause;
    lits.clear ();
    for (size_t i = 0; i < left; i++)
      if (r.assignment[i] != 2)
        lits.push_back (mk_lit (e.universals[i], r.assignment[i] == 0));
    proof->add_extension (c, input, lits);
  }
  e.creator.push_back (e.current);
  e.forgotten.push_back (0);
  e.live++;
  e.origin.push_back ({input, id});
  e.var_dependent.push_back (dependent);
  e.gate_of.push_back (0);
  e.universal_of.push_back (-1);
  if (opts.expandlink && !e.classes)
    link_copy (input, c, id);
  return 2 + mk_lit (c, sign (l)).x;
}

// '--expandlink'.  The copy 'c' of the input 'y' under the assignment
// sigma of the variables left of it has the value of 'y' in every play in
// which sigma holds: (-sigma, -y, c) and (-sigma, y, -c).  Without them
// the search may give 'y' another value than its copy has in such a play.
// sigma can be long and many copies are made under the same one, so it is
// a gate of its own, s = and (sigma), and the clauses are (-s, -y, c) and
// (-s, y, -c).  's' depends on the variables of sigma.
// The gate s = and (sigma) for an assignment sigma (a byte per variable;
// 2: not assigned), which depends on the variables of sigma.
Var Internal::expansion_selector (const std::string &assignment) {
  Expander &e = expander;
  std::vector<Var> vars;
  std::vector<Lit> sigma;
  for (size_t i = 0; i < assignment.size (); i++)
    if (assignment[i] != 2) {
      vars.push_back (e.universals[i]);
      sigma.push_back (mk_lit (e.universals[i], assignment[i] == 0));
    }
  const Var s = add_var (expanding_dual ? Quant::Forall : Quant::Exists,
                         false, static_cast<int> (prefix.size ()) + 1);
  pad_other_expander ();
  e.made++;
  ftab[s].frozen = true;
  prefix.set_dependencies (s, 0, vars);
  size_watches ();
  stats.expandvars++;
  e.creator.push_back (e.current);
  e.forgotten.push_back (0);
  e.live++;
  e.origin.emplace_back ();
  e.var_dependent.push_back (1);
  e.gate_of.push_back (0);
  e.universal_of.push_back (-1);
  std::vector<Lit> clause;
  for (const Lit t : sigma) {
    clause = {mk_lit (s, true), t};
    add_expansion_clause (clause);
  }
  clause = {mk_lit (s)};
  for (const Lit t : sigma)
    clause.push_back (~t);
  add_expansion_clause (clause);
  return s;
}

void Internal::link_copy (Var y, Var c, uint32_t id) {
  Expander &e = expander;
  Var s = e.restrictions[id].selector;
  if (s != no_var && e.forgotten[s - e.original_vars])
    s = no_var;
  if (s == no_var) {
    const std::string assignment = e.restrictions[id].assignment;
    s = expansion_selector (assignment);
    e.restrictions[id].selector = s;
  }
  std::vector<Lit> clause = {mk_lit (s, true), mk_lit (y, true),
                             mk_lit (c)};
  add_expansion_clause (clause);
  clause = {mk_lit (s, true), mk_lit (y), mk_lit (c, true)};
  add_expansion_clause (clause);
  stats.expandlinks++;
}

// '--expandlink' 2 and 3: the gate 'g' has the code 'code' under the
// assignment being expanded, whose gate is 's' (made here if 'no_var'):
// (-s, -g, code) and (-s, g, -code), one of them if the code is a
// constant.  Not for a gate that elimination has removed.
void Internal::link_gate (Var &s, const std::string &assignment, Var g,
                          uint32_t code) {
  if (ftab[g].eliminated || code == 2 + mk_lit (g).x)
    return;
  if (code >= 2 && ftab[var (Lit{code - 2})].eliminated)
    return;
  if (s == no_var)
    s = expansion_selector (assignment);
  std::vector<Lit> clause;
  if (code < 2) {
    clause = {mk_lit (s, true), mk_lit (g, code == 0)};
    add_expansion_clause (clause);
  } else {
    const Lit c{code - 2};
    clause = {mk_lit (s, true), mk_lit (g, true), c};
    add_expansion_clause (clause);
    clause = {mk_lit (s, true), mk_lit (g), ~c};
    add_expansion_clause (clause);
  }
  stats.expandlinks++;
}

// Adds the copies of the circuit under the waiting assignments; returns a
// root conflict or 'Ref::none'.  An assignment may leave universal
// variables open ('expandmode' 2): then only the gates that depend on an
// assigned one are copied, and the copies depend on the others.  Only the
// original circuit is copied, never an earlier copy.
Ref Internal::expand () {
  PROFILE_SCOPE (expand);
  if (!expanding_dual && !dual_expander.pending.empty ()) {
    swap_expanders ();
    const Ref conflict = expand ();
    swap_expanders ();
    if (conflict != Ref::none || status != Status::Unknown ||
        expander.pending.empty ())
      return conflict;
    // The units are propagated before the clause side has its turn.
    if (propagated != trail.size ())
      return Ref::none;
  }
  Expander &e = expander;
  const Kind kind = expanding_dual ? Kind::Cube : Kind::Clause;
  assert ((opts.expandfly || !decision_level ()) &&
          propagated == trail.size ());
  assert (e.ready && !e.pending.empty () && simplifier.units.empty ());
  if (opts.expandkeep && !expanding_dual && !decision_level () &&
      e.live * 100 > (int64_t) e.original_vars * opts.expandkeep &&
      e.live > e.sweep_at)
    forget_expansions ();
  std::vector<uint64_t> premises;
  const auto expand_one = [&] (const std::string &assignment) {
    stats.expansions++;
    e.left_cache.clear ();
    if (e.classes) {
      e.assigned_vars.clear ();
      for (size_t i = 0; i < assignment.size (); i++)
        if (assignment[i] != 2)
          e.assigned_vars.push_back (e.universals[i]);
      e.class_exclusion.clear ();
      // Whole blocks: the same set for every gate (a variable the gate
      // does not depend on is excepted without effect).
      if (opts.expandmode == 5)
        e.block_exclusion = expansion_exclusion (e.assigned_vars);
    }
    e.current = static_cast<uint32_t> (e.assignments.size ());
    e.assignments.push_back (assignment);
    Var selector = no_var; // of this assignment ('--expandlink')
    e.used.push_back (0);
    e.dropped.push_back (0);
    if (proof) {
      std::vector<Lit> &lits = e.clause;
      lits.clear ();
      for (size_t i = 0; i < assignment.size (); i++)
        if (assignment[i] != 2)
          lits.push_back (mk_lit (e.universals[i], assignment[i] == 0));
      proof->add_assignment (lits);
    }
    // The value of a literal under the assignment: a constant for an
    // assigned universal variable, the copy for a gate that depends on
    // one, and otherwise the literal itself.
    const auto code = [&] (Lit l) -> uint32_t {
      const Var v = var (l);
      uint32_t c;
      if (const int32_t u = e.universal_of[v]; u >= 0) {
        if (assignment[(size_t) u] == 2)
          return 2 + l.x;
        c = assignment[(size_t) u] ? 1 : 0;
      } else if (const uint32_t g = e.gate_of[v]; g && e.touched[g - 1])
        c = e.value[g - 1];
      else if (!g && e.var_dependent[v])
        return expansion_input (
            l, reinterpret_cast<const uint8_t *> (assignment.data ()));
      else
        return 2 + l.x;
      return sign (l) ? c ^ 1 : c;
    };
    for (size_t k = 0; k < e.original_order; k++) {
      const uint32_t g = e.order[k];
      // By value: 'expansion_gate' appends to 'gates' and 'inputs'.
      const ExpandGate gate = e.gates[g];
      bool touched = false;
      e.scratch.clear ();
      for (uint32_t i = 0; i < gate.size; i++) {
        const Lit l = e.inputs[gate.offset + i];
        const uint32_t c = code (l);
        touched |= c != 2 + l.x;
        e.scratch.push_back (c);
      }
      e.touched[g] = touched;
      if (!touched)
        continue;
      e.fresh = false;
      e.base = gate.out;
      if (e.classes && opts.expandmode == 5)
        e.base_exclusion = e.block_exclusion;
      else if (e.classes) {
        // The assigned variables the gate depends on: the same set for
        // all gates with these dependencies.
        const auto [it, first] = e.class_exclusion.try_emplace (
            prefix.cones.klass (gate.out), 0);
        if (first) {
          std::vector<Var> vars;
          for (const Var u : e.assigned_vars)
            if (prefix.depends (gate.out, u))
              vars.push_back (u);
          it->second = expansion_exclusion (vars);
        }
        e.base_exclusion = it->second;
      }
      e.value[g] = expansion_gate (gate.conjunction, e.scratch);
      e.base = no_var;
      if (proof && e.fresh)
        declare_copy (gate.out, var (Lit{e.value[g] - 2}), assignment);
      if (!e.classes &&
          (opts.expandlink == 3 || (opts.expandlink == 2 && e.fresh)))
        link_gate (selector, assignment, gate.out, e.value[g]);
    }
    const uint32_t out = code (e.output);
    if (out == 1 || out == 2 + e.output.x)
      return; // holds anyway, or does not depend on the assignment
    // The output and its copy, unless the output is a variable.
    if (opts.expandlink >= 2 && !e.classes && out >= 2 &&
        e.gate_of[var (e.output)])
      link_gate (selector, assignment, var (e.output),
                 sign (e.output) ? out ^ 1 : out);
    // With a proof: the clause of the output, whose instance under the
    // assignment is what is added.
    if (proof)
      premises = {expansion_axiom (no_var, {&e.output, 1})};
    const auto empty = [&] {
      const uint64_t id = next_id++;
      if (proof)
        proof->add_instance (id, kind, premises[0], {});
      found_empty (kind);
    };
    if (out == 0) {
      // The formula is false whatever the existential player does.
      empty ();
      return;
    }
    const Lit unit{out - 2};
    if (val (unit) > 0)
      return; // asserted before
    // With open universal variables the copy of the output can be one of
    // them: the formula is false then too.
    std::vector<Lit> &clause = e.clause;
    clause = {unit};
    prefix.qreduce (clause, kind);
    if (clause.empty ()) {
      empty ();
      return;
    }
    stats.expandunits++;
    if (ftab[var (unit)].eliminated)
      restore_variable (var (unit));
    const uint64_t id = next_id++;
    const Lit stored = forced (kind, unit);
    if (proof)
      proof->add_instance (id, kind, premises[0], {&stored, 1});
    if (decision_level ()) {
      // Above the root ('--expandfly'): the search loop assigns it.
      late_units.push_back ({kind, stored, proof ? id : 0});
      late_dirty = true;
    } else
      simplifier.units.push_back ({id, kind, stored});
  };
  for (const std::string &assignment : e.pending) {
    if (status != Status::Unknown || terminated)
      break;
    if (!e.expanded.insert (assignment).second)
      continue;
    expand_one (assignment);
    for (size_t k = 0; k < e.original_order; k++)
      e.touched[e.order[k]] = 0;
    // The clauses that relate the circuit to its copy were only needed
    // for the derivations.
    if (proof) {
      for (const uint64_t id : e.temporary)
        proof->delete_constraint (id, kind, {});
      e.temporary.clear ();
    }
  }
  e.pending.clear ();
  if (status != Status::Unknown) {
    simplifier.units.clear ();
    return Ref::none;
  }
  return add_root_units ();
}

// 'expandmode' 1.  The literal 'l' under the universal values in
// 'expander.assigned': a constant, the literal itself, or the copy of its
// gate, made here together with the copies of the gates it is computed
// from that depend on an assigned variable (its fan-in, not the gates it
// feeds).  Codes as in 'Expander::value'.
uint32_t Internal::fanin_copy (Lit l) {
  Expander &e = expander;
  const auto known = [&] (Lit k, uint32_t &c) {
    const Var v = var (k);
    if (const int32_t u = e.universal_of[v]; u >= 0) {
      const uint8_t a = e.assigned[(size_t) u];
      c = a == 2 ? 2 + k.x : ((a ? 1u : 0u) ^ (sign (k) ? 1u : 0u));
      return true;
    }
    const uint32_t g = e.gate_of[v];
    if (!g && e.var_dependent[v]) {
      c = expansion_input (k, e.assigned.data ());
      return true;
    }
    if (!g || !e.dependent[g - 1]) {
      c = 2 + k.x;
      return true;
    }
    if (e.stamp[g - 1] != e.pass)
      return false;
    c = sign (k) ? e.value[g - 1] ^ 1 : e.value[g - 1];
    return true;
  };
  uint32_t result = 0;
  if (known (l, result))
    return result;
  e.stack.assign (1, e.gate_of[var (l)] - 1);
  while (!e.stack.empty ()) {
    const uint32_t g = e.stack.back ();
    // By value: 'expansion_gate' appends to 'gates' and 'inputs'.
    const ExpandGate gate = e.gates[g];
    bool ready = true, changed = false;
    e.scratch.clear ();
    for (uint32_t i = 0; i < gate.size; i++) {
      const Lit k = e.inputs[gate.offset + i];
      uint32_t c;
      if (!known (k, c)) {
        ready = false;
        e.stack.push_back (e.gate_of[var (k)] - 1);
        continue;
      }
      changed |= c != 2 + k.x;
      e.scratch.push_back (c);
    }
    if (!ready)
      continue;
    e.stack.pop_back ();
    const uint32_t value =
        changed ? expansion_gate (gate.conjunction, e.scratch)
                : 2 + mk_lit (gate.out).x;
    e.value[g] = value;
    e.stamp[g] = e.pass;
  }
  const bool ok = known (l, result);
  assert (ok);
  (void) ok;
  return result;
}

// Instantiates the waiting clauses.  For a clause K over existential
// variables and universal literals 'not nu': the gates of K that depend on
// a variable of nu are replaced by their copies under nu, and the literals
// of nu are dropped.  The result follows from K and the definitions of
// the copies by resolution, and 'not nu' is reduced because no copy
// depends on its variables.  Returns a root conflict or 'Ref::none'.
Ref Internal::expand_clauses () {
  PROFILE_SCOPE (expand);
  Expander &e = expander;
  assert ((opts.expandfly || !decision_level ()) &&
          propagated == trail.size ());
  assert (e.ready && simplifier.units.empty ());
  std::vector<Lit> &clause = e.clause;
  std::vector<Lit> instance;
  for (size_t q = 0; q < e.queue.size (); q++) {
    const std::vector<Lit> &lits = e.queue[q];
    const std::vector<Lit> &blocked = e.queue_blocked[q];
    // The clauses that still wait are dropped at a time limit.
    if (status != Status::Unknown || terminated)
      break;
    if (++e.pass == 0) { // wrapped around
      std::fill (e.stamp.begin (), e.stamp.end (), 0);
      e.pass = 1;
    }
    for (const Lit l : blocked) // the literal is false
      e.assigned[(size_t) e.universal_of[var (l)]] = sign (l);
    stats.expansions++;
    e.left_cache.clear ();
    instance.clear ();
    bool satisfied = false;
    for (const Lit l : lits) {
      if (const int32_t u = e.universal_of[var (l)]; u >= 0) {
        // Dropped if it is instantiated, kept otherwise.
        if (e.assigned[(size_t) u] == 2)
          instance.push_back (l);
        continue;
      }
      const uint32_t c = fanin_copy (l);
      if (c == 1)
        satisfied = true;
      else if (c >= 2)
        instance.push_back (Lit{c - 2});
    }
    for (const Lit l : blocked)
      e.assigned[(size_t) e.universal_of[var (l)]] = 2;
    std::sort (instance.begin (), instance.end ());
    instance.erase (std::unique (instance.begin (), instance.end ()),
                    instance.end ());
    for (size_t i = 1; i < instance.size (); i++)
      satisfied |= instance[i] == ~instance[i - 1];
    if (satisfied)
      continue;
    // A copy can be a universal literal that was not assigned (a gate of
    // one remaining input), so the instance may still need reduction.
    prefix.qreduce (instance, Kind::Clause);
    if (instance.empty ()) {
      next_id++;
      found_empty (Kind::Clause);
    } else if (instance.size () == 1) {
      if (val (instance[0]) > 0)
        continue;
      stats.expandunits++;
      if (ftab[var (instance[0])].eliminated)
        restore_variable (var (instance[0]));
      if (decision_level ()) {
        // Above the root: assigned by the search loop, here and again
        // after every backtrack until the root is reached.
        late_units.push_back ({Kind::Clause, instance[0], 0});
        late_dirty = true;
      } else
        simplifier.units.push_back ({next_id++, Kind::Clause, instance[0]});
    } else {
      clause = instance;
      add_expansion_clause (clause);
    }
  }
  e.queue.clear ();
  e.queue_blocked.clear ();
  if (status != Status::Unknown) {
    simplifier.units.clear ();
    return Ref::none;
  }
  return add_root_units ();
}

// Forgetting ('--expandkeep').  Everything an expansion adds follows from
// the formula, so it can be deleted like a learnt clause: sound for the
// clause side, and the cube side never sees a copy.  When the live
// variables added by expansion exceed the limit, the expansions are
// ranked by how often conflict analysis met their variables; the ones used
// most (and those made since the last sweep) are kept up to half the
// limit, the others are dropped.  A variable is forgotten if its expansion
// is dropped and no kept copy is computed from it and it is not assigned:
// every clause that contains it is deleted, learnt ones included, it
// leaves the tables that share copies, and it is never assigned again (a
// copy of an input stops being a decision variable).  The assignment of a
// dropped expansion may be expanded again.
void Internal::forget_expansions () {
  PROFILE_SCOPE (expand);
  Expander &e = expander;
  assert (!decision_level () && propagated == trail.size ());
  const size_t expansions = e.assignments.size ();
  const size_t added = prefix.size () - e.original_vars;
  stats.expandsweeps++;
  // The variables each expansion made that are still there.
  std::vector<int64_t> size (expansions, 0);
  for (size_t i = 0; i < added; i++)
    if (!e.forgotten[i])
      size[e.creator[i]]++;
  std::vector<uint32_t> ranked;
  for (uint32_t x = 0; x < expansions; x++)
    if (!e.dropped[x])
      ranked.push_back (x);
  // The expansions made since the last sweep have had no chance to be
  // used and stay; of the older ones those used most, up to the target.
  std::stable_sort (
      ranked.begin (), ranked.end (),
      [&] (uint32_t x, uint32_t y) { return e.used[x] > e.used[y]; });
  const int64_t target = (int64_t) e.original_vars * opts.expandkeep / 200;
  std::vector<uint8_t> keep_expansion (expansions, 0);
  int64_t kept = 0;
  for (const uint32_t x : ranked) {
    if (x >= e.swept)
      keep_expansion[x] = 1;
    else if (e.used[x] && kept + size[x] <= target) {
      keep_expansion[x] = 1;
      kept += size[x];
    }
  }
  // Kept: the variables of kept expansions and what they are computed
  // from (inputs have smaller indices), and assigned variables.
  std::vector<uint8_t> keep (added, 0);
  for (size_t i = added; i-- > 0;) {
    if (e.forgotten[i])
      continue;
    const Var v = e.original_vars + static_cast<Var> (i);
    if (keep_expansion[e.creator[i]])
      keep[i] = 1;
    if (val (mk_lit (v))) {
      keep[i] = 1;
      continue;
    }
    if (!keep[i] || !e.gate_of[v])
      continue;
    const ExpandGate &gate = e.gates[e.gate_of[v] - 1];
    for (uint32_t k = 0; k < gate.size; k++)
      if (const Var u = var (e.inputs[gate.offset + k]);
          u >= e.original_vars)
        keep[u - e.original_vars] = 1;
  }
  int64_t forgotten = 0;
  for (size_t i = 0; i < added; i++) {
    if (e.forgotten[i] || keep[i])
      continue;
    const Var v = e.original_vars + static_cast<Var> (i);
    e.forgotten[i] = 1;
    forgotten++;
    ftab[v].eliminated = true;
    if (prefix.vars[v].decision) {
      // A copy of an input: no decision variable any more.
      Heap &heap = heap_of (v);
      if (heap.contains (v))
        heap.remove (v);
      prefix.block (v).unassigned--;
      prefix.vars[v].decision = false;
    }
  }
  // An expansion that was never used is not made again; one that was may
  // be.  If most of the expansions that had their chance (made before
  // the last sweep) were never used, expansions are asked for half as
  // often from now on, and twice as often again otherwise.
  int64_t dropped = 0, old = 0, cold = 0;
  for (uint32_t x = 0; x < expansions; x++) {
    if (!e.dropped[x] && x < e.swept) {
      old++;
      cold += e.used[x] == 0;
    }
    const bool was_used = e.used[x] != 0;
    e.used[x] /= 2;
    if (e.dropped[x] || keep_expansion[x])
      continue;
    e.dropped[x] = 1;
    dropped++;
    if (was_used)
      e.expanded.erase (e.assignments[x]);
  }
  if (old) {
    if (2 * cold > old)
      e.interval = std::min<int64_t> (2 * e.interval, 1 << 20);
    else
      e.interval = std::max<int64_t> (opts.expandint, e.interval / 2);
  }
  e.swept = static_cast<uint32_t> (expansions);
  if (forgotten) {
    const auto gone = [&] (Var v) {
      return e.forgotten[v - e.original_vars] != 0;
    };
    std::erase_if (e.table,
                   [&] (const auto &x) { return gone (x.second); });
    std::erase_if (e.input_copies,
                   [&] (const auto &x) { return gone (x.second); });
    for (auto *lists : {&irredundant, &redundant})
      for (const Ref ref : (*lists)[index (Kind::Clause)]) {
        const Constraint &c = deref (arena, ref);
        if (c.garbage ())
          continue;
        bool hit = false;
        for (const Lit l : c.lits ())
          if (var (l) >= e.original_vars && gone (var (l))) {
            hit = true;
            break;
          }
        if (hit)
          mark_garbage (ref);
      }
    for (auto *lists : {&irredundant, &redundant})
      std::erase_if ((*lists)[index (Kind::Clause)], [&] (Ref ref) {
        return deref (arena, ref).garbage ();
      });
    e.queue.clear ();
    e.queue_blocked.clear ();
    // Learnt dependencies stay: a copy is only ever the variable that
    // waits (it is existential and occurs in no cube), so none waits for
    // a forgotten one, and one that is woken is not decided ('decide').
  }
  e.live -= forgotten;
  // What is left cannot be forgotten now: not before half as much again.
  e.sweep_at = e.live + e.live / 2;
  stats.expandforgotten += forgotten;
  stats.expanddropped += dropped;
  PHASE ("forget", stats.expandsweeps,
         "dropped %" PRId64 " of %zu expansions (%" PRId64 " of %" PRId64
         " older ones never used), forgot %" PRId64 " variables, %" PRId64
         " live, interval %" PRId64,
         dropped, ranked.size (), cold, old, forgotten, e.live, e.interval);
  if (collecting ())
    garbage_collect ();
}

// Proofs (doc/proof-format.md, "Instantiation").  A proof names the
// assignment (e), declares every new copy (x; 'declare_copy' and
// 'expansion_input') and gives the output under the assignment as an
// instance (i).  The clauses of the definition of a copy are axioms of
// it, as those of a gate ('add_expansion_clause').  The checker computes
// the copies itself.

// A clause of the gate or extension variable 'gate', of the output if it
// is 'no_var'.
uint64_t Internal::expansion_axiom (Var gate, std::span<const Lit> lits) {
  const uint64_t id = next_id++;
  // The cube side works with the clauses of the negated formula.
  std::vector<Lit> negated;
  if (expanding_dual) {
    for (const Lit l : lits)
      negated.push_back (~l);
    lits = negated;
  }
  proof->add_original (id, expanding_dual ? Kind::Cube : Kind::Clause,
                       gate == no_var ? 0 : prefix.vars[gate].proof, lits);
  expander.temporary.push_back (id);
  return id;
}

} // namespace miniqu
