// Q-resolution conflict analysis, mode 0 (ARCHITECTURE 4.7, 7.5; README.md
// "Conflict analysis"; the old 'analyzeQ').
//
// A conflict of kind K (a falsified clause or a satisfied cube; all its
// literals are assigned, mode 0 completes the conflict) is resolved with
// the reasons of its *primary* literals in reverse trail order.  A reason
// of a primary literal has the same kind K, since in mode 0 only primary
// literals are propagated.  Secondary literals cannot be resolved away;
// they disappear by reduction ('qreduce') only if every primary literal of
// the result is quantified further out.  The literals of a secondary
// variable assigned on or after the current pivot level are *blocked*:
// after backjumping they would be unassigned and would keep the learnt
// constraint from being unit.  Hence the asserting condition: a primary
// literal is asserting when it is the only primary literal of its level
// (that level above 0) and is left of ('<') every blocked secondary
// literal.  Once it is found, the primary literals right of the leftmost
// blocked literal are resolved away too, so that reduction removes every
// blocked literal; the others stay.
//
// A decision can be in the way only when decisions do not follow the
// prefix.  Without dependency learning it cannot be: a primary decision
// pivot p on level L was decided when every decision variable of the
// blocks before its own was assigned, on levels below L; a blocked
// variable b < p of the other quantifier lies in such an earlier block and
// has a level >= the pivot level >= L.  The argument needs b to be a
// decision variable: secondary variables of a clause (cube) are universal
// (existential) input variables of the encoding, except in initial cubes
// for QCIR input, which INV-COMPLETE makes unreachable (ARCHITECTURE 4.5).
// With dependency learning the analysis stops there and reports that p
// depends on b ('learn_dependency'); nothing is learnt, but the conflict
// counts, as in the old code.  Since b >= the pivot level, backtracking
// below p unassigns b too.
//
// With '--conedeps' a primary literal is in the way of reducing a blocked
// literal only if its variable depends on that literal's variable
// ('depends_on_blocked', ARCHITECTURE 4.6a): "left of every blocked
// literal" and "right of the leftmost blocked literal" above then read
// "depends on no blocked literal" and "depends on a blocked literal".
//
// Root-level literals stay in the learnt constraint (porting note 5).  All
// comparisons of variables are index comparisons (INV-ORDER); 'no_var' is
// greater than every variable, so "no blocked variable" needs no case.
//
// Every constraint whose literals are added to the resolvent is bumped
// ('tier.cpp'), the conflict and the reasons resolved with.
//
// Proof: the learnt constraint is one QLRUP step whose chain is the
// conflict id followed by the reason ids in resolution order ('chain',
// filled only when a proof is written), logged by 'learn'.

#include "internal.hpp"

#include <algorithm>
#include <cassert>

namespace miniqu {

// The dispatch on the mode (ARCHITECTURE 4.7): mode 2 has its own
// analysis ('analyze_ldq.cpp'), mode 1 and '--legacyanalyze' use the
// level-by-level one ('analyze_qu.cpp').  Every conflict counts once,
// however its analysis ends.
void Internal::analyze (Ref conflict) {
  PROFILE_SCOPE (analyze);
  stats.conflicts++;
  if (opts.mode == 2)
    analyze_ldq (conflict);
  else if (opts.mode == 1 || opts.legacyanalyze)
    analyze_qu (conflict);
  else
    analyze_q (conflict);
}

void Internal::analyze_q (Ref conflict) {
  assert (opts.mode == 0);
  const Kind kind = deref (arena, conflict).kind ();
  LOG (conflict, "analyzing");

  const size_t levels = (size_t) decision_level () + 1;
  if (level_count.size () < levels) {
    level_count.resize (levels, 0);
    level_blocked.resize (levels, no_var);
  }
  chain.clear ();

  int pivot_level = decision_level ();
  Var blocked = no_var;   // leftmost secondary variable at or above it
  Var asserting = no_var; // the asserting variable once found
  int remaining = 0;      // primary literals that may have to be resolved

  // Whether the primary variable 'v' is in the way of reducing a blocked
  // literal.  With cones ('--conedeps') that is no longer "right of the
  // leftmost blocked variable": 'v' depends on the secondary variables
  // below its bound and on the listed ones, and a listed one is blocked
  // if it is in the resolvent ('seen'; secondary literals never leave it)
  // on the pivot level or above.
  const bool cones = prefix.has_cones ();
  const auto depends_on_blocked = [&] (Var v) {
    if (!cones)
      return v > blocked;
    if (blocked == no_var)
      return false;
    const Dependencies &d = prefix.cones[v];
    if (blocked < d.bound)
      return true;
    for (Var u : d.extra)
      if (seen[u] && level (u) >= pivot_level)
        return true;
    return false;
  };

  // Adds the literals of a constraint from position 'from' on.
  const auto add = [&] (Ref ref, uint32_t from) {
    Constraint &c = deref (arena, ref);
    assert (c.kind () == kind);
    bump_constraint (c);
    if (proof)
      chain.push_back (c.id ());
    for (uint32_t i = from; i < c.size (); i++) {
      const Lit l = c[i];
      const Var v = var (l);
      if (seen[v])
        continue;
      assert (val (l));
      seen[v] = 1;
      analyzed.push_back (l);
      bump_variable (v);
      const int lvl = level (v);
      if (prefix.is_primary (kind, v)) {
        level_count[(size_t) lvl]++;
        remaining += asserting == no_var || depends_on_blocked (v);
      } else if (lvl >= pivot_level)
        blocked = std::min (blocked, v);
      else
        level_blocked[(size_t) lvl] =
            std::min (level_blocked[(size_t) lvl], v);
    }
  };

  add (conflict, 0);
  size_t i = trail.size ();
  while (remaining) {
    Var pivot;
    do {
      assert (i > 0);
      pivot = var (trail[--i]);
    } while (!seen[pivot] || !prefix.is_primary (kind, pivot) ||
             (asserting != no_var && !depends_on_blocked (pivot)));

    if (asserting == no_var) {
      // Secondary literals on the levels the pivot level moves past are
      // now blocked as well.
      for (; pivot_level > level (pivot); pivot_level--)
        blocked =
            std::min (blocked, level_blocked[(size_t) pivot_level - 1]);
      if (pivot_level > 0 && level_count[(size_t) pivot_level] == 1 &&
          !depends_on_blocked (pivot)) {
        asserting = pivot;
        LOG ("asserting variable %u, blocked from %u", pivot + 1,
             blocked + 1);
        remaining = 0;
        for (Lit l : analyzed) {
          const Var v = var (l);
          remaining += seen[v] && prefix.is_primary (kind, v) &&
                       depends_on_blocked (v);
        }
        continue;
      }
    }

    const Ref reason = vtab[pivot].reason;
    if (reason == Ref::none) {
      if (!opts.dl)
        fatal ("internal error: decision %u in the way of reducing %u "
               "without dependency learning",
               pivot + 1, blocked + 1);
      assert (blocked < pivot && level (blocked) >= level (pivot));
      clear_analyzed ();
      learn_dependency (pivot, blocked);
      return;
    }
    assert (var (deref (arena, reason)[0]) == pivot);
    seen[pivot] = 0;
    level_count[(size_t) level (pivot)]--;
    remaining--;
    add (reason, 1);
  }

  // '--conemode' (experimental).  With cones the analysis can stop at an
  // asserting gate literal long before the literals of the other
  // quantifier are gone: on 2QBF instances (klieber2017q) the learnt
  // clauses then keep dozens of gate literals and the universal literals
  // of earlier levels, hold under that universal assignment only, and the
  // search needs several times as many conflicts.  These passes resolve
  // away more primary literals after the asserting literal is found:
  //
  //   1: those right of the leftmost blocked variable (what the analysis
  //      without cones resolves);
  //   2: those that depend on a secondary literal still in the resolvent,
  //      blocked or not, repeated until there is none (a resolution can
  //      bring in a secondary literal that an earlier literal on the
  //      trail depends on).
  //
  // The result of the passes is learnt only if reduction then leaves no
  // secondary literal in it, and they are run only if the resolvent has
  // one after reduction; otherwise the resolvent from before the passes
  // is learnt ('analyze_fallback').  Without this test the passes are a
  // loss wherever they cannot get rid of the secondary literals: they
  // replace gate literals by input literals and bring in more secondary
  // literals, so the constraint holds in fewer situations.  Measured for
  // cubes (literals per cube before and after the passes): klieber2017q-
  // 078-19-t1 9.0 -> 25.2 existential literals, jctc4-fail 76 -> 130;
  // jctc4-fail went from 0.3 s to a time-out, and jctc1-pass timed out
  // with the passes on clauses alone.  "Fewer secondary literals" as the
  // test was not enough (ci...c#200.w#6.s#6 still timed out).
  //
  // Decisions and root literals stay.  A literal brought in here can
  // again be in the way of reducing a blocked literal and is then
  // resolved away too; if it is a decision, the resolvent from before
  // these passes is learnt as well.  Every resolved
  // literal was assigned below the asserting level, and so were the
  // literals of its reason, so the result is still asserting.
  // Whether reduction leaves a secondary literal in the resolvent;
  // 'derived' is the scratch copy.
  const auto keeps_secondary = [&] {
    derived.clear ();
    for (Lit l : analyzed)
      if (seen[var (l)])
        derived.push_back (l);
    prefix.qreduce (derived, kind);
    return std::any_of (derived.begin (), derived.end (), [&] (Lit l) {
      return !prefix.is_primary (kind, var (l));
    });
  };
  if (cones && opts.conemode && asserting != no_var && keeps_secondary ()) {
    std::vector<Lit> &fallback = analyze_fallback;
    fallback.clear ();
    for (Lit l : analyzed)
      if (seen[var (l)])
        fallback.push_back (l);
    for (bool changed = true; changed;) {
      changed = false;
      Var leftmost = no_var;
      for (Lit l : analyzed)
        if (seen[var (l)] && !prefix.is_primary (kind, var (l)))
          leftmost = std::min (leftmost, var (l));
      for (size_t j = trail.size (); j-- > 0;) {
        const Var p = var (trail[j]);
        if (!seen[p] || p == asserting || !prefix.is_primary (kind, p))
          continue;
        // A literal brought in by these resolutions may again be in the
        // way of reducing a blocked literal.
        const bool needed = depends_on_blocked (p);
        if (needed && vtab[p].reason == Ref::none) {
          // The extra resolutions led to a decision that would have to
          // be resolved away.  The resolvent before them was a complete
          // result, so it is learnt instead (learning a dependency here
          // made runs of conflicts without a learnt constraint:
          // jctc4-fail went from 0.2 s to a time-out).
          derived = fallback;
          clear_analyzed ();
          learn (kind, asserting);
          return;
        }
        if (!needed) {
          if (!level (p) || vtab[p].reason == Ref::none)
            continue;
          bool wanted;
          if (opts.conemode == 1)
            wanted = p > blocked;
          else {
            const Dependencies &d = prefix.cones[p];
            wanted = leftmost < d.bound;
            for (size_t k = 0; !wanted && k < d.extra.size (); k++)
              wanted = seen[d.extra[k]];
          }
          if (!wanted)
            continue;
        }
        seen[p] = 0;
        level_count[(size_t) level (p)]--;
        add (vtab[p].reason, 1);
        changed = opts.conemode == 2;
      }
    }
    if (keeps_secondary ()) {
      derived = fallback;
      clear_analyzed ();
      learn (kind, asserting);
      return;
    }
  }

  derived.clear ();
  for (Lit l : analyzed)
    if (seen[var (l)])
      derived.push_back (l);
  clear_analyzed ();
  learn (kind, asserting);
}

void Internal::clear_analyzed () {
  for (Lit l : analyzed) {
    const Var v = var (l);
    const size_t lvl = (size_t) level (v);
    seen[v] = 0;
    level_count[lvl] = 0;
    level_blocked[lvl] = no_var;
  }
  analyzed.clear ();
}

} // namespace miniqu
