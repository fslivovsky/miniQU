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
// changes; cubes never contain a copy.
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
// Restrictions of this version: mode 0 with cones, no proof and no
// internal checker; elimination is off while expansion is on (it would
// have to keep every variable a later copy may refer to).

#include "internal.hpp"

#include <algorithm>
#include <cassert>

namespace miniqu {

void Internal::init_expand () {
  Expander &e = expander;
  if (!opts.expand || e.universals.empty () || e.output == lit_undef)
    return;
  if (opts.mode != 0 || !prefix.has_cones () || proof)
    return;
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
    if (prefix.vars[v].decision && prefix.quant (v) == Quant::Exists)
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
  e.ready = true;
  VERBOSE (1, "expansion of %zu universal variables, %zu of %zu gates "
              "depend on them",
           e.universals.size (), e.order.size (), e.gates.size ());
}

// Whether a conflict may ask for an expansion now.
bool Internal::expansion_wanted () {
  Expander &e = expander;
  if (!e.ready || !e.pending.empty () || !decision_level ())
    return false;
  if ((int64_t) (prefix.size () - e.original_vars) * 100 >=
      (int64_t) e.original_vars * opts.expandmax)
    return false;
  return e.considered++ % opts.expandint == 0;
}

// 'expandmode' 0, for every conflict before its analysis: all universal
// variables, with the saved phase for those that are not assigned.
void Internal::note_counterexample (Ref conflict) {
  Expander &e = expander;
  if (!e.ready || deref (arena, conflict).kind () != Kind::Clause ||
      !expansion_wanted ())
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
  if ((int64_t) (prefix.size () - e.original_vars) * 100 >=
      (int64_t) e.original_vars * opts.expandmax)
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
  if (e.considered++ % opts.expandint)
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
  if (opts.expandmode != 1)
    return !expander.pending.empty ();
  const size_t waiting = expander.queue.size ();
  return waiting && (!decision_level () ||
                     waiting >= (size_t) opts.expandbatch);
}

// A clause of at least two literals over existing variables, at the root.
void Internal::add_expansion_clause (std::vector<Lit> &lits) {
  assert (lits.size () > 1);
  order_root_watches (Kind::Clause, lits);
  const Ref ref = new_constraint (next_id++, Kind::Clause, lits, false, 0);
  rewind_root_propagation (ref);
  stats.expandclauses++;
}

// The gate with these inputs (codes as in 'Expander::value').
uint32_t Internal::expansion_gate (bool conjunction,
                                   std::vector<uint32_t> &inputs) {
  Expander &e = expander;
  const uint32_t absorbing = conjunction ? 0 : 1, neutral = 1 - absorbing;
  std::sort (inputs.begin (), inputs.end ());
  inputs.erase (std::unique (inputs.begin (), inputs.end ()), inputs.end ());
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
    else {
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
  const Var v = add_var (Quant::Exists, false,
                         static_cast<int> (prefix.size ()) + 1);
  prefix.set_dependencies (v, bound, e.extra);
  size_watches ();
  it->second = v;
  stats.expandvars++;
  // The copy is a gate like the others: a later expansion copies it if
  // it depends on a universal variable that expansion assigns.
  e.creator.push_back (e.current);
  e.origin.emplace_back ();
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
  const Lit out = mk_lit (v);
  // and: (-out, c) for every input, (out, -c, ...); or: the dual.
  std::vector<Lit> &clause = e.clause;
  for (const uint32_t c : inputs) {
    const Lit l{c - 2};
    clause = {conjunction ? ~out : out, conjunction ? l : ~l};
    add_expansion_clause (clause);
  }
  clause = {conjunction ? out : ~out};
  for (const uint32_t c : inputs) {
    const Lit l{c - 2};
    clause.push_back (conjunction ? ~l : l);
  }
  add_expansion_clause (clause);
  return 2 + out.x;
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
  std::string merged = copy ? e.origin[v - e.original_vars].assignment
                            : std::string (left, 2);
  bool changed = false;
  for (size_t i = 0; i < left; i++)
    if (merged[i] == 2 && assignment[i] != 2) {
      merged[i] = static_cast<char> (assignment[i]);
      changed = true;
    }
  if (!changed)
    return 2 + l.x;
  std::string key = std::to_string (input) + ':' + merged;
  const auto [it, fresh] = e.input_copies.try_emplace (std::move (key), no_var);
  if (!fresh)
    return 2 + mk_lit (it->second, sign (l)).x;
  // It depends on everything below the first assigned universal variable
  // and on the open ones after it.
  size_t first = 0;
  while (merged[first] == 2)
    first++;
  e.extra.clear ();
  for (size_t i = first + 1; i < left; i++)
    if (merged[i] == 2)
      e.extra.push_back (e.universals[i]);
  const bool dependent = first > 0 || !e.extra.empty ();
  const Var c = add_var (Quant::Exists, true,
                         static_cast<int> (prefix.size ()) + 1);
  prefix.set_dependencies (c, e.universals[first], e.extra);
  size_watches ();
  it->second = c;
  stats.expandvars++;
  e.creator.push_back (e.current);
  e.origin.push_back ({input, std::move (merged)});
  e.var_dependent.push_back (dependent);
  e.gate_of.push_back (0);
  e.universal_of.push_back (-1);
  return 2 + mk_lit (c, sign (l)).x;
}

// Adds the copies of the circuit under the waiting assignments; returns a
// root conflict or 'Ref::none'.  An assignment may leave universal
// variables open ('expandmode' 2): then only the gates that depend on an
// assigned one are copied, and the copies depend on the others.  Only the
// original circuit is copied, never an earlier copy.
Ref Internal::expand () {
  PROFILE_SCOPE (expand);
  Expander &e = expander;
  assert (!decision_level () && propagated == trail.size ());
  assert (e.ready && !e.pending.empty () && simplifier.units.empty ());
  for (const std::string &assignment : e.pending) {
    if (status != Status::Unknown)
      break;
    if (!e.expanded.insert (assignment).second)
      continue;
    stats.expansions++;
    e.current = static_cast<uint32_t> (e.assignments.size ());
    e.assignments.push_back (assignment);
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
      if (touched)
        e.value[g] = expansion_gate (gate.conjunction, e.scratch);
    }
    const uint32_t out = code (e.output);
    for (size_t k = 0; k < e.original_order; k++)
      e.touched[e.order[k]] = 0;
    if (out == 1 || out == 2 + e.output.x)
      continue; // holds anyway, or does not depend on the assignment
    if (out == 0) {
      // The formula is false whatever the existential player does.
      next_id++;
      found_empty (Kind::Clause);
      break;
    }
    const Lit unit{out - 2};
    if (val (unit) > 0)
      continue; // asserted before
    // With open universal variables the copy of the output can be one of
    // them: the formula is false then too.
    std::vector<Lit> &clause = e.clause;
    clause = {unit};
    prefix.qreduce (clause, Kind::Clause);
    if (clause.empty ()) {
      next_id++;
      found_empty (Kind::Clause);
      break;
    }
    stats.expandunits++;
    simplifier.units.push_back ({next_id++, Kind::Clause, unit});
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
    const uint32_t value = changed
                               ? expansion_gate (gate.conjunction, e.scratch)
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
  assert (!decision_level () && propagated == trail.size ());
  assert (e.ready && simplifier.units.empty ());
  std::vector<Lit> &clause = e.clause;
  std::vector<Lit> instance;
  for (size_t q = 0; q < e.queue.size (); q++) {
    const std::vector<Lit> &lits = e.queue[q];
    const std::vector<Lit> &blocked = e.queue_blocked[q];
    if (status != Status::Unknown)
      break;
    if (++e.pass == 0) { // wrapped around
      std::fill (e.stamp.begin (), e.stamp.end (), 0);
      e.pass = 1;
    }
    for (const Lit l : blocked) // the literal is false
      e.assigned[(size_t) e.universal_of[var (l)]] = sign (l);
    stats.expansions++;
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

} // namespace miniqu
