// Subsumption and strengthening by self-subsuming resolution (CaDiCaL's
// 'subsume.cpp' gives the name and the shape; ROADMAP M3.1).  Clauses and
// cubes go through the same code, parameterised by the kind K.
//
// A round runs at decision level 0 after a complete conflict-free
// propagation, in modes 0 and 1, for both input formats: before the search
// ('--subsumepre') and on a conflict schedule ('--subsumeint', growing
// arithmetically), after the rounds of 'probe.cpp' and 'decompose.cpp' and
// before those of 'elim.cpp' and 'vivify.cpp'.
//
// The round.  The K-constraints with at least two literals, none of them
// assigned, and at most '--subsumesize' literals are visited by size,
// irredundant and learnt alike.  A candidate C is compared with the
// constraints visited before it, which are not larger: with those
// connected at a literal of C or at the negation of one.  A constraint is
// connected at one literal only, the one with the fewest connections so
// far (none if that list has '--subsumeocclim' entries), which is enough:
// a D that subsumes or strengthens C has each of its literals, or its
// negation, in C.
//
//  S1 (subsumption).  Every literal of D is in C: C is deleted.  If C is
//     irredundant and D is learnt, D becomes irredundant first: 'reduce'
//     could delete it later, which would lose C for good (INV-COMPLETE;
//     for QDIMACS input the "promote" row of ARCHITECTURE 11.1).  The
//     layout of a learnt constraint differs, so D is stored again as an
//     irredundant constraint, one derived step with D as its chain, and
//     the learnt one is deleted.
//  S2 (strengthening).  Every literal of D is in C except one, l, whose
//     negation is: the resolvent of C and D on l is C without ~l.  It is
//     reduced and takes the place of C, as in 'strengthen_root'.  The
//     pivot may be of either quantifier (QU-resolution, which the
//     checkers accept in every mode).  An irredundant C may be
//     strengthened with a learnt D: it is a derivation, and propagation
//     only gets stronger (QDIMACS: the "replace C by C'" row).  C is then
//     compared again.  A unit is stored and assigned after the round
//     ('simplifier.units', 'add_root_units'); the empty constraint
//     decides the formula.
//
// What is tried.  The variables of every constraint that is added or
// shortened are flagged ('Flags::subsume', per kind; 'new_constraint',
// 'shrink_constraint'), and a round compares the constraints with at least
// two flagged variables, as CaDiCaL does: only those can be subsumed or
// strengthened by something new.  All are connected.  A round that visits
// its whole schedule clears the flags of its kind; one that runs out of
// ticks leaves them, so the next one starts over.
//
// Effort.  '--subsumeticks' visits of literals and of list entries per
// round, split between the kinds that are on.  When they are spent the
// rest of the schedule stays untried.
//
// Why this keeps the invariants (ARCHITECTURE 11.1).  INV-DERIVED: S2
// stores a resolvent, reduced.  INV-COMPLETE: S1 deletes a constraint
// that an irredundant one implies; S2 replaces one by a subset.
// INV-SANDWICH: the rows named above.
//
// Proof steps.  S2: one derived step with the chain C, D ('strengthen',
// or 'add_derived' for a unit or the empty constraint) and the deletion of
// C.  S1: the deletion of C, after the step that stores D again if there
// is one.  Ids are consumed alike with and without a proof.
//
// Left out: mode 2, binary constraints in lists of their own, effort
// relative to search ticks, learnt candidates chosen by tier, subsumption
// of the resolvents of 'elim.cpp' as they are made.

#include "contract.hpp"
#include "internal.hpp"
#include "proof.hpp"

#include <algorithm>
#include <cassert>
#include <cinttypes>

namespace miniqu {

void Internal::init_subsume () {
  lim.subsume = opts.subsumepre ? 0 : opts.subsumeint;
}

bool Internal::subsuming () const {
  if (!opts.subsume || (!opts.subsumeclause && !opts.subsumecube))
    return false;
  return opts.mode != 2 && stats.conflicts >= lim.subsume;
}

// Whether 'ref' takes part in a round.
bool Internal::subsume_candidate (Ref ref) const {
  const Constraint &c = deref (arena, ref);
  if (c.garbage () || c.size () < 2 ||
      c.size () > (uint32_t) opts.subsumesize)
    return false;
  for (const Lit l : c)
    if (val (l))
      return false;
  return true;
}

// S1 with a learnt 'ref' and an irredundant candidate: the same literals
// as an irredundant constraint, which is returned.
Ref Internal::subsume_promote (Ref ref) {
  Subsumer &s = subsumer;
  const Constraint &d = deref (arena, ref);
  const Kind kind = d.kind ();
  std::vector<Lit> &lits = s.lits;
  lits.assign (d.begin (), d.end ());
  const uint64_t from = proof ? d.id () : 0, id = next_id++;
  if (proof)
    proof->add_derived (id, kind, lits, {&from, 1});
  mark_garbage (ref);
  stats.subsumepromoted++;
  return new_constraint (id, kind, lits, false, 0);
}

// S2: the candidate 'ref' without the literal of 'pivot', by resolution
// with 'other'.  False if the candidate is gone (a unit or the empty
// constraint).
bool Internal::subsume_strengthen (Ref ref, Ref other, Var pivot) {
  Subsumer &s = subsumer;
  Constraint &c = deref (arena, ref);
  const Kind kind = c.kind ();
  std::vector<Lit> &lits = s.lits;
  std::vector<uint64_t> &ids = s.chain;
  lits.clear ();
  ids.clear ();
  for (const Lit l : c)
    if (var (l) != pivot)
      lits.push_back (l);
  assert (lits.size () + 1 == c.size ());
  if (proof)
    ids = {c.id (), deref (arena, other).id ()};
  s.unreduced = lits;
  prefix.qreduce (lits, kind);
  stats.strengthened[index (kind)]++;
  stats.strengthenedlits += (int64_t) (c.size () - lits.size ());
  LOG (ref, "strengthened to %zu literals", lits.size ());
  if (lits.size () < 2) {
    const uint64_t id = next_id++;
    if (proof)
      proof->add_derived (id, kind, lits, ids);
    if (lits.empty ()) {
      found_empty (kind, s.unreduced);
      return false;
    }
    stats.subsumeunits++;
    mark_garbage (ref);
    s.garbage = true;
    simplifier.units.push_back ({id, kind, lits[0]});
    return false;
  }
  if (proof)
    proof->strengthen (c, lits, ids);
  else
    next_id++;
  detach (ref);
  std::copy (lits.begin (), lits.end (), c.begin ());
  const uint32_t size = static_cast<uint32_t> (lits.size ());
  shrink_constraint (ref, size);
  if (c.redundant ()) {
    c.set_glue (std::min (c.glue (), size));
    c.set_vivified (false);
  }
  watch_root_simplified (ref);
  return true;
}

// Compares the candidate with the connected constraints until nothing
// applies.  False if it is gone.
bool Internal::subsume_try (Ref ref) {
  Subsumer &s = subsumer;
  const Kind kind = deref (arena, ref).kind ();
  for (bool again = true; again;) {
    again = false;
    // The literals are copied: S1 may move the arena.
    const Constraint &c = deref (arena, ref);
    const uint32_t size = c.size ();
    const bool original = !c.redundant ();
    std::vector<Lit> &mine = s.unreduced;
    mine.assign (c.begin (), c.end ());
    for (const Lit l : mine)
      s.marks[var (l)] = sign (l) ? -1 : 1;
    s.ticks += size;
    Ref found = Ref::none;
    Var pivot = no_var;
    std::vector<Ref> *list = nullptr;
    size_t position = 0;
    for (size_t i = 0; i < 2 * mine.size () && found == Ref::none; i++) {
      const Lit at = i & 1 ? ~mine[i / 2] : mine[i / 2];
      std::vector<Ref> &occs = s.occs[index (at)];
      s.ticks += (int64_t) occs.size ();
      for (size_t k = 0; k < occs.size (); k++) {
        const Constraint &d = deref (arena, occs[k]);
        if (d.garbage () || d.size () > size)
          continue;
        s.ticks += d.size ();
        Var flipped = no_var;
        bool fits = true;
        for (const Lit m : d) {
          const int mark = s.marks[var (m)];
          if (!mark) {
            fits = false;
            break;
          }
          if ((mark < 0) == sign (m))
            continue;
          if (flipped != no_var) {
            fits = false;
            break;
          }
          flipped = var (m);
        }
        if (!fits)
          continue;
        found = occs[k];
        pivot = flipped;
        list = &occs;
        position = k;
        break;
      }
    }
    for (const Lit l : mine)
      s.marks[var (l)] = 0;
    if (found == Ref::none)
      return true;
    if (pivot == no_var) {
      // S1.
      if (original && deref (arena, found).redundant ())
        (*list)[position] = subsume_promote (found);
      LOG (ref, "subsumed");
      mark_garbage (ref);
      s.garbage = true;
      stats.subsumed[index (kind)]++;
      return false;
    }
    if (!subsume_strengthen (ref, found, pivot))
      return false;
    again = true;
  }
  return true;
}

void Internal::subsume_kind (Kind kind, int64_t budget) {
  Subsumer &s = subsumer;
  const size_t vars = prefix.size ();
  s.schedule.clear ();
  s.occs.assign (2 * vars, {});
  s.marks.assign (vars, 0);
  s.ticks = 0;
  for (const auto *lists : {&irredundant, &redundant})
    for (const Ref ref : (*lists)[index (kind)]) {
      if (!subsume_candidate (ref))
        continue;
      s.schedule.push_back (ref);
    }
  const unsigned char bit = static_cast<unsigned char> (1u << index (kind));
  std::stable_sort (
      s.schedule.begin (), s.schedule.end (), [&] (Ref a, Ref b) {
        return deref (arena, a).size () < deref (arena, b).size ();
      });
  for (const Ref ref : s.schedule) {
    if (status != Status::Unknown)
      break;
    // Strengthening may have shortened an earlier candidate below the
    // size of this one's predecessors; sizes in the lists are checked.
    const Constraint &c = deref (arena, ref);
    int fresh = 0;
    for (const Lit l : c)
      fresh += (ftab[var (l)].subsume & bit) != 0;
    if (fresh > 1 && s.ticks < budget) {
      stats.subsumechecked++;
      if (!subsume_try (ref))
        continue;
    }
    // Connect it.
    const Constraint &d = deref (arena, ref);
    Lit best = d[0];
    for (const Lit l : d)
      if (s.occs[index (l)].size () < s.occs[index (best)].size ())
        best = l;
    if (s.occs[index (best)].size () < (size_t) opts.subsumeocclim)
      s.occs[index (best)].push_back (ref);
  }
  if (s.ticks < budget && status == Status::Unknown)
    for (Flags &f : ftab)
      f.subsume &= static_cast<unsigned char> (~bit);
  std::vector<Ref> ().swap (s.schedule);
  std::vector<std::vector<Ref>> ().swap (s.occs);
}

// One round; returns a root conflict or 'Ref::none'.  Every exit leaves
// 'subsuming ()' false.
Ref Internal::subsume () {
  PROFILE_SCOPE (subsume);
  assert (!decision_level () && propagated == trail.size ());
  assert (opts.mode != 2 && simplifier.units.empty ());
  stats.subsumerounds++;
  Subsumer &s = subsumer;
  s.garbage = false;
  const int kinds = opts.subsumeclause + opts.subsumecube;
  for (const Kind kind : {Kind::Clause, Kind::Cube}) {
    const int on =
        kind == Kind::Clause ? opts.subsumeclause : opts.subsumecube;
    if (on && status == Status::Unknown)
      subsume_kind (kind, opts.subsumeticks / kinds);
  }
  if (s.garbage)
    for (auto *lists : {&irredundant, &redundant})
      for (std::vector<Ref> &list : *lists)
        std::erase_if (
            list, [&] (Ref ref) { return deref (arena, ref).garbage (); });
  s = Subsumer ();
  lim.subsume = stats.conflicts +
                (int64_t) opts.subsumeint * (stats.subsumerounds + 1);
  if (status != Status::Unknown) {
    simplifier.units.clear ();
    return Ref::none;
  }
  const Ref conflict = add_root_units ();
  PHASE ("subsume", stats.subsumerounds,
         "subsumed %" PRId64 " clauses %" PRId64
         " cubes, strengthened %" PRId64 " and %" PRId64 ", units %" PRId64
         ", checked %" PRId64,
         stats.subsumed[0], stats.subsumed[1], stats.strengthened[0],
         stats.strengthened[1], stats.subsumeunits, stats.subsumechecked);
  if (conflict != Ref::none)
    return conflict;
  if (collecting ())
    garbage_collect ();
  else if (assertions_enabled || opts.check)
    check_invariants ();
  return Ref::none;
}

} // namespace miniqu
