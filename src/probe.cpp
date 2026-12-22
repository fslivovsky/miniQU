// Failed literal probing with hyper binary resolution (CaDiCaL's
// 'probe.cpp' gives the names and the shape;
// doc/rewrite/INPROCESSING-NOTE). Clauses and cubes go through the same
// code, parameterised by the kind K; each kind is probed on its own, and
// what is derived for one says nothing about the other.  Class (D) of
// ARCHITECTURE 11.2: everything added is a resolvent, reduced, of stored
// constraints of kind K.
//
// A round runs at decision level 0 after a complete conflict-free
// propagation, on a conflict schedule ('--probeint', growing
// arithmetically; with '--probepre' the first round comes before the first
// decision), in modes 0 and 1, for QCIR and QDIMACS input alike, before
// the rounds of 'decompose.cpp', 'elim.cpp' and 'vivify.cpp'.  For each
// kind switched on ('--probeclause', '--probecube') it spends its share of
// '--probeticks' (propagation ticks plus the steps of the walks below).
//
// Probes.  Written in literals of K-constraints: making the literal x
// vanish (false in a clause, true in a cube) is a probe if x is primary and
// unassigned, occurs in a binary K-constraint and its negation in none (a
// root of the binary implication graph, as in CaDiCaL; binary constraints
// with a root-assigned literal do not count).  Probes with more
// occurrences come first.  A probe that brought nothing is not repeated
// until a root literal is added ('Prober::fixed').
//
// A probe assigns the vanishing value of x as the decision of level 1 and
// propagates through the K-constraints only (the watch loop of
// 'propagate.hpp', one trail literal at a time).
//
// Side conditions for QBF.
//
//  P1 (one kind).  Only K-constraints propagate above the root, so every
//     reason there has kind K and every resolution below is one of K's
//     calculus.
//  P2 (reduction).  In mode 0 a K-constraint whose single non-vanished
//     literal is secondary is a conflict of the search (the literal is
//     removed by reduction if nothing depends on it).  A probe stops at it
//     and the analysis keeps that literal in the resolvent; whether it goes
//     is decided by 'qreduce' on the result.  If the result is no unit the
//     probe is repeated with such constraints ignored ('Lone::Ignore', as
//     in vivification), since stopping there would hide everything behind.
//     In mode 1 such a literal is propagated (QU-resolution), and tree
//     variables and pivots may be secondary.
//  P3 (root literals).  A root literal is resolved away only with a stored
//     unit of kind K.  One assigned by the other kind, or by a
//     K-constraint for which no unit could be derived, stays in the
//     resolvent, and the result counts only if 'qreduce' removes it.  So
//     nothing is derived from a root assignment that K's calculus has not
//     derived (INV-DERIVED).
//  P4 (order).  The probe ignores the prefix; the analyses never look at
//     it, and reduction is applied to the finished resolvent only.
//
// Failed literals.  At a conflict the trail is walked back from its end,
// resolving with the reasons, until one marked literal above the root is
// left (the first unique implication point, the dominator of the conflict).
// The resolvent is that literal, the root literals of P3 and the lone
// literal of P2.  Reduced, it must be empty (the formula is decided) or a
// unit; anything longer is dropped ('probeskipped').  The unit is stored
// and assigned at the root at once and propagated there through the
// K-constraints, so that later probes see it.  The probe is repeated while
// it fails and its literal is unassigned: the literals between the
// dominator and the probe fail too, and they need not follow from the unit
// by propagation.
//
// Hyper binary resolution ('--probehbr').  Above the root every implied
// variable has a parent: the variable of the single literal of its reason
// that is assigned above the root.  When a reason C has several such
// literals, their dominator d in that tree implies the propagated literal
// f on its own: resolving C with the reasons along the tree paths up to d
// gives (f, x_d), with x_d the vanished literal of d, plus root literals
// (P3).  If the reduced resolvent is exactly (f, x_d) it is stored, learnt
// with the 'hyper' bit ('reduce.cpp' deletes it unless an analysis used
// it), and replaces C as the reason of f, so that all reasons above the
// root stay binary up to root literals.  If x_d is a literal of C the
// resolvent subsumes C: it takes the place of C, irredundant if C is, and C
// is deleted ('probesubsumed').  Otherwise the variable of f is tainted:
// it keeps d as parent, which is all dominators need, but no chain goes
// through it.  The binary constraints learnt here are what gives
// 'decompose.cpp' its equivalences.
//
// Root conflicts.  A unit whose literal has vanished at the root is
// returned to the search loop like the one of 'add_root_units'.  A
// conflict of the root propagation of a new unit ends the round without a
// result: 'propagated' still is where the round started, so the search
// loop propagates the new root literals again, in both kinds, and finds
// the conflict itself, with the lone literal of mode 0 treated as the
// search treats it.
//
// Proof steps.  A failed literal is one derived step: chain = the
// conflict, the reasons in reverse trail order, then the root units.  A
// hyper binary resolvent is one derived step: chain = C, the reasons of the
// tree variables on the paths in reverse trail order, then the root units;
// if it subsumes C the deletion of C follows.  Each antecedent clashes with
// the running resolvent on exactly one literal, the one it propagated.  Ids
// are consumed alike with and without a proof.
//
// The saved phases are restored after the round, every probe starts and
// ends at level 0, and no 'Ref' is held across a round.
//
// Left out: binary constraints first in propagation (CaDiCaL's
// 'probe_propagate2', which finds better dominators; the watches here do
// not tell binary constraints apart), probes that are no roots, lifting
// (literals implied by both values of a variable), mode 2, effort relative
// to the search ticks, delays after rounds without a result.

#include "contract.hpp"
#include "internal.hpp"
#include "proof.hpp"
#include "propagate.hpp"

#include <algorithm>
#include <cassert>
#include <cinttypes>

namespace miniqu {

void Internal::init_probe () {
  lim.probe = opts.probepre ? 0 : opts.probeint;
}

bool Internal::probing () const {
  if (!opts.probe || (!opts.probeclause && !opts.probecube))
    return false;
  return opts.mode != 2 && stats.conflicts >= lim.probe;
}

// The trail from 'head' through the watch lists of K, one literal at a
// time; above the root each newly implied literal gets its parent.
// 'propagated' and 'depend.propagated' stay as they are, 'head' stays at
// the literal that caused a conflict.
template <Kind K, Lone R>
Ref Internal::probe_propagate_trail (size_t &head) {
  const bool tree = decision_level () && opts.probehbr;
  Ref conflict = Ref::none;
  while (conflict == Ref::none && head < trail.size ()) {
    const size_t before = trail.size ();
    stats.probeprops++;
    conflict = propagate_watches<K, R> (trail[head]);
    if (tree)
      for (size_t i = before; i < trail.size (); i++)
        probe_parent (K, trail[i]);
    if (conflict == Ref::none)
      head++;
  }
  return conflict;
}

// P2: the instance is selected once per call.  With 'ignore' a lone
// secondary literal does nothing in mode 0, else it is a conflict and
// 'lone' holds it.
Ref Internal::probe_propagate (Kind kind, size_t &head, bool ignore) {
  assert (opts.mode != 2);
  if (kind == Kind::Clause) {
    if (opts.mode)
      return probe_propagate_trail<Kind::Clause, Lone::Propagate> (head);
    return ignore
               ? probe_propagate_trail<Kind::Clause, Lone::Ignore> (head)
               : probe_propagate_trail<Kind::Clause, Lone::Conflict> (head);
  }
  if (opts.mode)
    return probe_propagate_trail<Kind::Cube, Lone::Propagate> (head);
  return ignore ? probe_propagate_trail<Kind::Cube, Lone::Ignore> (head)
                : probe_propagate_trail<Kind::Cube, Lone::Conflict> (head);
}

// The closest common ancestor of two variables assigned above the root.
Var Internal::probe_dominator (Var a, Var b) {
  while (a != b) {
    prober.ticks++;
    if (vtab[a].trail < vtab[b].trail)
      std::swap (a, b);
    a = prober.parent[a];
    assert (a != no_var);
  }
  return a;
}

// The parent of the variable of 'p', just implied above the root, and a
// hyper binary resolvent if its reason needs one.
void Internal::probe_parent (Kind kind, Lit p) {
  const Var v = var (p);
  const Ref r = reason (v);
  assert (level (v) && r != Ref::none);
  const Constraint &c = deref (arena, r);
  assert (c.kind () == kind && forced (kind, c[0]) == p);
  Var dom = no_var;
  uint32_t above = 0;
  for (uint32_t k = 1; k < c.size (); k++) {
    const Var u = var (c[k]);
    if (level (u))
      dom = above++ ? probe_dominator (dom, u) : u;
  }
  if (!above) {
    // Implied by the root alone (its propagation was incomplete): any
    // ancestor serves as parent, and its reason names none.
    prober.parent[v] = var (trail[control[0]]);
    prober.tainted[v] = 1;
    return;
  }
  prober.parent[v] = dom;
  prober.tainted[v] = above > 1 && !probe_hyper_binary (kind, r, dom);
}

// Derives (f, x_dom) from the reason 'r' of f, whose literals above the
// root have the dominator 'dom', and makes it the reason.  False if the
// resolvent is something else (P3) or a path is tainted.
bool Internal::probe_hyper_binary (Kind kind, Ref r, Var dom) {
  Prober &pr = prober;
  std::vector<Lit> &lits = pr.lits;
  lits.clear ();
  pr.chain.clear ();
  pr.units.clear ();
  pr.path.clear ();
  bool ok = true;
  // The literals of an antecedent other than the propagated one: root
  // literals by P3, the others start a walk up to 'dom'.
  const auto add = [&] (const Constraint &c) {
    for (uint32_t k = 1; k < c.size () && ok; k++) {
      const Lit l = c[k];
      Var u = var (l);
      if (!level (u)) {
        if (seen[u])
          continue;
        seen[u] = 1;
        pr.touched.push_back (u);
        if (const Constraint *unit = root_unit (kind, l)) {
          if (proof)
            pr.units.push_back (unit->id ());
        } else
          lits.push_back (l);
        continue;
      }
      while (u != dom && !seen[u]) {
        pr.ticks++;
        if (pr.tainted[u]) {
          ok = false;
          break;
        }
        seen[u] = 1;
        pr.touched.push_back (u);
        pr.path.push_back (u);
        u = pr.parent[u];
      }
    }
  };
  add (deref (arena, r));
  for (size_t i = 0; i < pr.path.size () && ok; i++)
    add (deref (arena, reason (pr.path[i])));
  for (const Var u : pr.touched)
    seen[u] = 0;
  pr.touched.clear ();
  if (!ok)
    return false;

  const Constraint &c = deref (arena, r);
  const Lit first = c[0];
  const Lit second = watch_key (kind, mk_lit (dom, val (mk_lit (dom)) < 0));
  assert (kval (kind, first) > 0 && kval (kind, second) < 0);
  lits.push_back (first);
  lits.push_back (second);
  prefix.qreduce (lits, kind);
  const auto has = [&] (Lit l) {
    return std::find (lits.begin (), lits.end (), l) != lits.end ();
  };
  if (lits.size () != 2 || !has (first) || !has (second))
    return false;

  if (proof) {
    pr.chain.push_back (c.id ());
    std::sort (pr.path.begin (), pr.path.end (), [&] (Var a, Var b) {
      return vtab[a].trail > vtab[b].trail;
    });
    for (const Var u : pr.path)
      pr.chain.push_back (deref (arena, reason (u)).id ());
    pr.chain.insert (pr.chain.end (), pr.units.begin (), pr.units.end ());
  }
  const bool contained =
      std::find (c.begin (), c.end (), second) != c.end ();
  const bool learnt = !contained || c.redundant ();
  const uint32_t marks = c.redundant () ? c.marks () : 0;
  // The propagated literal first, as in every reason.
  const Lit binary[2] = {first, second};
  const Ref ref = new_constraint (next_id++, kind, binary, learnt, 2);
  Constraint &d = deref (arena, ref); // 'c' is no longer valid
  if (contained && learnt) {
    d.set_marks (marks);
    d.set_glue (std::min<uint32_t> (d.glue (), 2));
    d.set_vivified (false);
  } else if (learnt)
    d.set_hyper (true);
  if (proof)
    proof->add_derived (d, pr.chain);
  replace_implied_reason (var (first), ref);
  stats.probehbr[index (kind)]++;
  if (contained) {
    stats.probesubsumed++;
    mark_garbage (r);
    pr.garbage = true;
  }
  return true;
}

// The first unique implication point of 'conflict', found above the root:
// its literal, the root literals of P3 and the lone literal of P2 into
// 'prober.lits', reduced, with the chain.  False if more than one literal
// is left.
bool Internal::probe_analyze (Kind kind, Ref conflict) {
  assert (decision_level () > 0);
  Prober &pr = prober;
  std::vector<Lit> &lits = pr.lits;
  std::vector<uint64_t> &ids = pr.chain;
  lits.clear ();
  ids.clear ();
  pr.units.clear ();
  int open = 0; // marked variables above the root not yet met
  const auto mark = [&] (Lit l) {
    assert (kval (kind, l) < 0);
    const Var v = var (l);
    if (seen[v])
      return;
    seen[v] = 1;
    pr.touched.push_back (v);
    open += level (v) > 0;
  };
  const Constraint &s = deref (arena, conflict);
  assert (s.kind () == kind);
  if (proof)
    ids.push_back (s.id ());
  for (const Lit l : s)
    if (val (l))
      mark (l);
    else {
      assert (l == lone);
      lits.push_back (l);
    }
  assert (open > 0);
  for (size_t i = trail.size (); i-- > control[0];) {
    const Lit p = trail[i];
    const Var v = var (p);
    if (!seen[v])
      continue;
    pr.ticks++;
    if (!--open) {
      lits.push_back (watch_key (kind, p));
      break;
    }
    const Constraint &c = deref (arena, reason (v));
    assert (c.kind () == kind && forced (kind, c[0]) == p);
    if (proof)
      ids.push_back (c.id ());
    for (uint32_t k = 1; k < c.size (); k++)
      mark (c[k]);
  }
  assert (!open);
  for (const Var v : pr.touched) {
    seen[v] = 0;
    if (level (v))
      continue;
    const Lit x = watch_key (kind, mk_lit (v, val (mk_lit (v)) < 0));
    if (const Constraint *unit = root_unit (kind, x)) {
      if (proof)
        pr.units.push_back (unit->id ());
    } else
      lits.push_back (x);
  }
  pr.touched.clear ();
  ids.insert (ids.end (), pr.units.begin (), pr.units.end ());
  pr.unreduced = lits;
  prefix.qreduce (lits, kind);
  return lits.size () < 2;
}

// Stores the unit derived under 'id' and gives it to the root assignment,
// as 'add_root_units' does for one unit, then propagates it through the
// K-constraints.
void Internal::probe_assign_unit (Kind kind, uint64_t id, Lit unit) {
  assert (!decision_level ());
  stats.probeunits++;
  const Ref ref = new_constraint (id, kind, {&unit, 1}, false, 0);
  const Lit l = forced (kind, unit);
  if (val (l) < 0) {
    stats.rootconflicts++;
    prober.conflict = ref;
    prober.stop = true;
  } else if (val (l) > 0) {
    if (!root_unit (l))
      replace_reason (var (l), ref);
  } else {
    size_t head = trail.size ();
    assign (l, ref);
    if (probe_propagate (kind, head, true) != Ref::none)
      prober.stop = true; // the search loop finds it again
  }
}

// Makes the literal 'x' of K-constraints vanish, until that brings nothing
// new.
void Internal::probe_literal (Kind kind, Lit x) {
  Prober &pr = prober;
  bool ignore = false; // P2
  while (!val (x) && status == Status::Unknown && !pr.stop) {
    stats.probed[index (kind)]++;
    new_level ();
    size_t head = trail.size ();
    const Lit p = watch_key (kind, x);
    LOG ("probe %s%u", sign (p) ? "-" : "", var (p) + 1);
    assign (p, Ref::none);
    pr.parent[var (p)] = no_var;
    pr.tainted[var (p)] = 0;
    const Ref conflict = probe_propagate (kind, head, ignore);
    bool failed = false, blocked = false;
    if (conflict != Ref::none) {
      blocked = lone != lit_undef;
      failed = probe_analyze (kind, conflict);
      lone = lit_undef;
    }
    backtrack (0);
    if (!failed && blocked) {
      ignore = true;
      continue;
    }
    if (!failed) {
      stats.probeskipped += conflict != Ref::none;
      pr.fixed[index (x)] = trail.size () + 1;
      return;
    }
    stats.probefailed[index (kind)]++;
    const uint64_t id = next_id++;
    if (proof)
      proof->add_derived (id, kind, pr.lits, pr.chain);
    if (pr.lits.empty ()) {
      found_empty (kind, pr.unreduced);
      return;
    }
    probe_assign_unit (kind, id, pr.lits[0]);
    ignore = false;
  }
}

// The probes of one kind into 'prober.probes', those with more binary
// occurrences last.
void Internal::probe_candidates (Kind kind) {
  Prober &pr = prober;
  const Var vars = prefix.size ();
  pr.bins.assign (2 * (size_t) vars, 0);
  for (const auto *lists : {&irredundant, &redundant}) {
    const std::vector<Ref> &list = (*lists)[index (kind)];
    pr.ticks += (int64_t) list.size ();
    for (const Ref ref : list) {
      const Constraint &c = deref (arena, ref);
      if (c.garbage () || c.size () != 2 || val (c[0]) || val (c[1]))
        continue;
      pr.bins[index (c[0])]++;
      pr.bins[index (c[1])]++;
    }
  }
  pr.probes.clear ();
  const uint64_t stamp = trail.size () + 1;
  for (Var v = 0; v < vars; v++) {
    if (val (mk_lit (v)) || !prefix.is_primary (kind, v))
      continue;
    for (const Lit x : {mk_lit (v), ~mk_lit (v)})
      if (pr.bins[index (x)] && !pr.bins[index (~x)] &&
          pr.fixed[index (x)] != stamp)
        pr.probes.push_back (x);
  }
  std::stable_sort (pr.probes.begin (), pr.probes.end (),
                    [&] (Lit a, Lit b) {
                      return pr.bins[index (a)] < pr.bins[index (b)];
                    });
  std::vector<uint32_t> ().swap (pr.bins);
}

// The probes of one kind within 'budget' ticks.
void Internal::probe_kind (Kind kind, int64_t budget) {
  Prober &pr = prober;
  pr.ticks = 0;
  const int64_t start = stats.ticks;
  probe_candidates (kind);
  while (!pr.probes.empty () && status == Status::Unknown && !pr.stop &&
         stats.ticks - start + pr.ticks < budget) {
    const Lit x = pr.probes.back ();
    pr.probes.pop_back ();
    probe_literal (kind, x);
  }
  pr.probes.clear ();
}

// One round; returns a root conflict or 'Ref::none'.  Every exit leaves
// 'probing ()' false.
Ref Internal::probe () {
  PROFILE_SCOPE (probe);
  assert (!decision_level () && propagated == trail.size ());
  assert (opts.mode != 2 && simplifier.units.empty ());
  assert (lone == lit_undef);
  stats.proberounds++;
  Prober &pr = prober;
  const size_t vars = prefix.size ();
  pr.fixed.resize (2 * vars, 0);
  pr.parent.assign (vars, no_var);
  pr.tainted.assign (vars, 0);
  pr.phases = phases;
  pr.stop = pr.garbage = false;
  pr.conflict = Ref::none;
  const int kinds = opts.probeclause + opts.probecube;
  for (const Kind kind : {Kind::Clause, Kind::Cube}) {
    const int on = kind == Kind::Clause ? opts.probeclause : opts.probecube;
    if (on && status == Status::Unknown && !pr.stop)
      probe_kind (kind, opts.probeticks / kinds);
  }
  if (pr.garbage)
    for (auto *lists : {&irredundant, &redundant})
      for (std::vector<Ref> &list : *lists)
        std::erase_if (
            list, [&] (Ref ref) { return deref (arena, ref).garbage (); });
  phases.swap (pr.phases);
  std::vector<int8_t> ().swap (pr.phases);
  std::vector<Var> ().swap (pr.parent);
  std::vector<uint8_t> ().swap (pr.tainted);
  lim.probe =
      stats.conflicts + (int64_t) opts.probeint * (stats.proberounds + 1);
  const Ref conflict = pr.conflict;
  pr.conflict = Ref::none;
  if (status != Status::Unknown)
    return Ref::none;
  PHASE ("probe", stats.proberounds,
         "probed %" PRId64 " clause %" PRId64
         " cube literals, failed %" PRId64 " and %" PRId64
         ", units %" PRId64 ", hyper binary %" PRId64 " clauses %" PRId64
         " cubes",
         stats.probed[0], stats.probed[1], stats.probefailed[0],
         stats.probefailed[1], stats.probeunits, stats.probehbr[0],
         stats.probehbr[1]);
  if (conflict != Ref::none || pr.stop)
    return conflict;
  if (collecting ())
    garbage_collect ();
  else if (assertions_enabled || opts.check)
    check_invariants ();
  return Ref::none;
}

} // namespace miniqu
