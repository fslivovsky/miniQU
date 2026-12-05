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
// When.  A clause conflict above the root happened under some values of
// U: the current ones, completed by the saved phases.  Every
// 'expandint'-th such conflict whose assignment has not been expanded
// asks for its expansion, which happens at the root ('search'), like the
// rounds of elimination and vivification.  'expandmax' bounds the new
// variables as a percentage of the original ones.
//
// Restrictions of this version: one block of universal input variables
// with no existential input variable after it, mode 0 with cones, no proof
// and no internal checker; elimination is off while expansion is on (it
// would have to keep every variable a later copy may refer to).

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
  for (size_t i = 0; i < e.universals.size (); i++)
    e.universal_of[e.universals[i]] = static_cast<int32_t> (i);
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
        if (e.universal_of[v] >= 0)
          dependent = true;
        else if (const uint32_t h = e.gate_of[v]) {
          if (!done[h - 1]) {
            ready = false;
            stack.push_back (h - 1);
          } else if (e.dependent[h - 1])
            dependent = true;
        }
      }
      if (!ready)
        continue;
      done[g] = 1;
      e.dependent[g] = dependent;
      if (dependent)
        e.order.push_back (g);
      stack.pop_back ();
    }
  };
  for (uint32_t g = 0; g < e.gates.size (); g++)
    visit (g);
  e.value.assign (e.gates.size (), 0);
  e.touched.assign (e.gates.size (), 0);
  e.roots = {e.output};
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
  e.pending = std::move (assignment);
}

// 'expandmode' 1, for the clause in 'derived' before its reduction: the
// universal variables in it are the ones the analysis had to get rid of,
// and the conflict used no others, so the copy under their values alone
// has the same conflict without them.  The copy keeps the other universal
// variables and depends on them.
void Internal::note_reduced_universals () {
  Expander &e = expander;
  if (!e.ready)
    return;
  bool any = false;
  for (const Lit l : derived)
    if (e.universal_of[var (l)] >= 0) {
      any = true;
      break;
    }
  if (!any || !expansion_wanted ())
    return;
  std::string assignment (e.universals.size (), 2);
  for (const Lit l : derived)
    if (const int32_t u = e.universal_of[var (l)]; u >= 0)
      assignment[(size_t) u] = sign (l); // the literal is false
  if (!e.expanded.count (assignment))
    e.pending = std::move (assignment);
}

bool Internal::expanding () const { return !expander.pending.empty (); }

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
    const Dependencies d = prefix.cones[u];
    bound = std::max (bound, prefix.vars[u].decision ? u + 1 : d.bound);
    if (!prefix.vars[u].decision)
      e.extra.insert (e.extra.end (), d.extra.begin (), d.extra.end ());
    if (const uint32_t g = e.gate_of[u])
      dependent |= e.dependent[g - 1] != 0;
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
  e.gate_of.push_back (static_cast<uint32_t> (e.gates.size () + 1));
  e.universal_of.push_back (-1);
  e.gates.push_back (ExpandGate{v, conjunction,
                                static_cast<uint32_t> (e.inputs.size ()),
                                static_cast<uint32_t> (inputs.size ())});
  for (const uint32_t c : inputs)
    e.inputs.push_back (Lit{c - 2});
  e.dependent.push_back (dependent);
  e.value.push_back (0);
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

// Adds the copy of the circuit under the pending assignment; returns a
// root conflict or 'Ref::none'.
Ref Internal::expand () {
  PROFILE_SCOPE (expand);
  Expander &e = expander;
  assert (!decision_level () && propagated == trail.size ());
  assert (e.ready && !e.pending.empty () && simplifier.units.empty ());
  const std::string assignment = std::move (e.pending);
  e.pending.clear ();
  e.expanded.insert (assignment);
  stats.expansions++;
  // The value of a literal under the assignment: a constant for an
  // assigned universal variable, the copy for a gate that depends on one,
  // and otherwise the literal itself.
  const auto code = [&] (Lit l) -> uint32_t {
    const Var v = var (l);
    uint32_t c;
    if (const int32_t u = e.universal_of[v]; u >= 0) {
      if (assignment[(size_t) u] == 2)
        return 2 + l.x;
      c = assignment[(size_t) u] ? 1 : 0;
    } else if (const uint32_t g = e.gate_of[v]; g && e.touched[g - 1])
      c = e.value[g - 1];
    else
      return 2 + l.x;
    return sign (l) ? c ^ 1 : c;
  };
  // Copies made in this pass are appended to 'order'; they do not depend
  // on an assigned variable, so the pass ends where the list ended.
  const size_t gates_before = e.order.size ();
  for (size_t k = 0; k < gates_before; k++) {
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
  const size_t roots_before = e.roots.size ();
  for (size_t k = 0; k < roots_before && status == Status::Unknown; k++) {
    const Lit root = e.roots[k];
    const uint32_t out = code (root);
    if (out == 1 || out == 2 + root.x)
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
    stats.expandunits++;
    simplifier.units.push_back ({next_id++, Kind::Clause, unit});
    if (const uint32_t g = e.gate_of[var (unit)]; g && e.dependent[g - 1])
      e.roots.push_back (unit);
  }
  for (size_t k = 0; k < gates_before; k++)
    e.touched[e.order[k]] = 0;
  if (status != Status::Unknown) {
    simplifier.units.clear ();
    return Ref::none;
  }
  return add_root_units ();
}

} // namespace miniqu
