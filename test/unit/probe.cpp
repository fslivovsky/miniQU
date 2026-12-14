// Failed literal probing (probe.cpp): clauses and cubes through the same
// path, failed literals, hyper binary resolvents with and without
// subsumption, the side conditions P1-P3, the schedule, and the proof
// steps, which the internal checker replays.

#include "checker.hpp"
#include "internal_test.hpp"
#include "proof.hpp"
#include "recorder.hpp"
#include "test.hpp"

#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <vector>

using namespace miniqu;

static constexpr Kind Clause = Kind::Clause, Cube = Kind::Cube;

// An 'Internal' with probing on, the recorder and the checker connected
// if traced, and without garbage collection.
struct Fixture {
  Internal internal;
  Proof proof{&internal};

  Fixture (const char *prefix, bool traced = false, int mode = 0) {
    internal.opts.mode = mode;
    internal.opts.probe = 1;
    internal.opts.gcfrac = 100;
    internal.init_tiers ();
    declare (internal, prefix);
    internal.size_watches ();
    if (!traced)
      return;
    proof.connect (std::make_unique<Recorder> ());
    proof.connect (std::make_unique<Checker> (internal));
    internal.proof = &proof;
  }
  ~Fixture () { internal.proof = nullptr; }

  Ref add (Kind kind, std::initializer_list<int> dimacs) {
    return ::add (internal, kind, dimacs);
  }
  bool garbage (Ref ref) const {
    return deref (internal.arena, ref).garbage ();
  }
  // Whether a live constraint of that kind has exactly these literals,
  // learnt or not as given.
  bool has (Kind kind, std::initializer_list<int> dimacs, bool learnt,
            bool hyper = false) const {
    std::vector<Lit> want = lits (dimacs);
    std::sort (want.begin (), want.end ());
    const auto &lists = learnt ? internal.redundant : internal.irredundant;
    for (const Ref ref : lists[index (kind)]) {
      const Constraint &c = deref (internal.arena, ref);
      std::vector<Lit> got (c.begin (), c.end ());
      std::sort (got.begin (), got.end ());
      if (!c.garbage () && got == want && c.hyper () == hyper)
        return true;
    }
    return false;
  }
  int val (int dimacs) const { return internal.val (L (dimacs)); }

  // Propagates at the root, runs one round, and checks the state after
  // it: level 0, 'seen' clear, phases unchanged, the next round not due,
  // the invariants.  Returns the root conflict.
  Ref probe () {
    if (internal.model_cube == Ref::none)
      internal.init_model_cube ();
    CHECK (internal.propagate () == Ref::none);
    internal.init_probe ();
    internal.lim.probe = 0;
    CHECK (internal.probing ());
    const std::vector<int8_t> phases = internal.phases;
    const Ref conflict = internal.probe ();
    CHECK_EQ (internal.decision_level (), 0);
    CHECK (std::all_of (internal.seen.begin (), internal.seen.end (),
                        [] (uint8_t s) { return !s; }));
    CHECK (internal.phases == phases);
    CHECK (internal.lone == lit_undef);
    CHECK (!internal.probing ());
    if (conflict == Ref::none && internal.status == Status::Unknown) {
      CHECK (internal.propagate () == Ref::none);
      internal.check_invariants ();
    }
    return conflict;
  }
};

// (1) A failed literal.  Making -1 vanish (1 true) forces 2 and 3, which
// falsifies (-2 -3): the unit (-1) is derived from that clause and the two
// reasons and assigned at once.  The probes 2 and 3 (false) then find 1
// assigned and nothing else.
static void test_failed (bool traced) {
  Fixture f ("eeee", traced);
  f.add (Clause, {-1, 2});
  f.add (Clause, {-1, 3});
  f.add (Clause, {-2, -3});
  const uint64_t next = f.internal.next_id;
  CHECK (f.probe () == Ref::none);
  CHECK (f.val (-1) > 0);
  CHECK_EQ (f.internal.stats.probefailed[0], 1);
  CHECK_EQ (f.internal.stats.probeunits, 1);
  CHECK_EQ (f.internal.next_id, next + 1);
  CHECK (f.internal.root_unit (Clause, L (-1)) != nullptr);
  if (traced)
    CHECK_EQ (f.internal.stats.checked, 1);
}

// (2) The dual case for cubes: 1 true forces 2 and 3 true, which satisfies
// the cube (2 3); the unit cube (1) forces 1 false.
static void test_cube () {
  Fixture f ("aaaa", true);
  f.add (Cube, {1, -2});
  f.add (Cube, {1, -3});
  f.add (Cube, {2, 3});
  CHECK (f.probe () == Ref::none);
  CHECK (f.val (1) < 0);
  CHECK_EQ (f.internal.stats.probefailed[1], 1);
  CHECK_EQ (f.internal.stats.checked, 1);
}

// (3) Hyper binary resolution.  1 forces 2 and 3, and (-2 -3 4) then
// forces 4 with two literals above the root, whose dominator is 1: the
// learnt (-1 4) with the 'hyper' bit.  With (-1 -2 4) instead, the
// dominator's literal is in the clause, which the resolvent replaces as an
// irredundant clause.
static void test_hyper (bool traced) {
  {
    Fixture f ("eeeee", traced);
    f.add (Clause, {-1, 2});
    f.add (Clause, {-1, 3});
    const Ref c = f.add (Clause, {-2, -3, 4});
    CHECK (f.probe () == Ref::none);
    CHECK (f.has (Clause, {-1, 4}, true, true));
    CHECK (!f.garbage (c));
    CHECK (f.internal.stats.probehbr[0] >= 1);
    CHECK_EQ (f.internal.stats.probesubsumed, 0);
    CHECK (!f.val (1) && !f.val (4));
    if (traced)
      CHECK (f.internal.stats.checked >= 1);
    // Without the option nothing is learnt.
    Fixture g ("eeeee");
    g.internal.opts.probehbr = 0;
    g.add (Clause, {-1, 2});
    g.add (Clause, {-1, 3});
    g.add (Clause, {-2, -3, 4});
    CHECK (g.probe () == Ref::none);
    CHECK_EQ (g.internal.stats.probehbr[0], 0);
    CHECK (g.internal.redundant[0].empty ());
  }
  {
    Fixture f ("eeeee", traced);
    f.add (Clause, {-1, 2});
    const Ref c = f.add (Clause, {-1, -2, 4});
    CHECK (f.probe () == Ref::none);
    CHECK (f.has (Clause, {-1, 4}, false));
    CHECK (f.garbage (c));
    CHECK_EQ (f.internal.stats.probesubsumed, 1);
  }
}

// (4) P1.  'exists 1 forall 2 exists 3 4': the cube (1 -2) would force 2
// after the probe 1, and (-1 -2 3), (-1 -2 -3) would then fail it; only
// clauses propagate, so nothing is derived.
static void test_one_kind () {
  Fixture f ("eaee");
  f.add (Cube, {1, -2});
  f.add (Clause, {-1, 4});
  f.add (Clause, {-1, -2, 3});
  f.add (Clause, {-1, -2, -3});
  CHECK (f.probe () == Ref::none);
  CHECK_EQ (f.internal.stats.probefailed[0], 0);
  CHECK (!f.val (1));
}

// (5) P3.  'forall 1 exists 2 3 4' with the unit cube (1), which makes 1
// false: the probe 2 forces 3 and 4 and falsifies (1 -3 -4), but 1 has no
// clause unit and 2 depends on it, so the resolvent (1 -2) is no unit and
// nothing is derived.
static void test_root () {
  Fixture f ("aeee", true);
  f.add (Cube, {1});
  f.add (Clause, {-2, 3});
  f.add (Clause, {-2, 4});
  f.add (Clause, {1, -3, -4});
  CHECK (f.probe () == Ref::none);
  CHECK (f.val (1) < 0 && !f.val (2));
  CHECK_EQ (f.internal.stats.probeunits, 0);
  CHECK (f.internal.stats.probeskipped >= 1);
}

// (6) P2.  'forall 1 exists 2 3': the probe 2 forces 3, which leaves the
// universal 1 alone in (1 -3).  With the linear prefix 3 depends on 1, the
// resolvent (1 -3) is no unit, and the probe is repeated without such
// conflicts.  If 3 depends on nothing (cones), reduction gives the unit
// (-3), whose root propagation makes 2 false by (-2 3).  In mode 1 the
// literal 1 is propagated (false) and nothing fails.
static void test_lone () {
  {
    Fixture f ("aee", true);
    f.add (Clause, {-2, 3});
    f.add (Clause, {1, -3});
    CHECK (f.probe () == Ref::none);
    CHECK_EQ (f.internal.stats.probeunits, 0);
    CHECK (!f.val (2) && !f.val (3));
  }
  {
    Fixture f ("aee", true);
    f.internal.prefix.set_dependencies (1, 0, {});
    f.internal.prefix.set_dependencies (2, 0, {});
    f.add (Clause, {-2, 3});
    f.add (Clause, {1, -3});
    CHECK (f.probe () == Ref::none);
    CHECK_EQ (f.internal.stats.probeunits, 1);
    CHECK (f.val (-2) > 0 && f.val (-3) > 0 && !f.val (1));
    CHECK_EQ (f.internal.stats.checked, 1);
  }
  {
    Fixture f ("aee", true, 1);
    f.add (Clause, {-2, 3});
    f.add (Clause, {1, -3});
    CHECK (f.probe () == Ref::none);
    CHECK_EQ (f.internal.stats.probeunits, 0);
  }
}

// (7) A root conflict.  The unit (-1) of the first probe and the root
// literal 7 leave (1 5 -7) and (1 -5 -7) contradicting each other: the
// root propagation of the unit runs into the conflict, the round ends, and
// the propagation of the search finds it again.
static void test_root_conflict () {
  Fixture f ("eeeeeee", true);
  f.add (Clause, {7});
  f.add (Clause, {-1, 2});
  f.add (Clause, {-1, 3});
  f.add (Clause, {-2, -3});
  f.add (Clause, {1, 5, -7});
  f.add (Clause, {1, -5, -7});
  f.internal.init_model_cube ();
  CHECK (f.internal.propagate () == Ref::none);
  f.internal.init_probe ();
  f.internal.lim.probe = 0;
  CHECK (f.internal.probe () == Ref::none);
  CHECK (f.val (-1) > 0);
  CHECK (f.internal.propagated < f.internal.trail.size ());
  CHECK (f.internal.propagate () != Ref::none);
}

// (8) The schedule: after 'probeint' conflicts, or before the search with
// 'probepre'; then growing; never in mode 2.
static void test_schedule () {
  Fixture f ("ee");
  f.add (Clause, {1, 2});
  f.internal.opts.probeint = 5;
  f.internal.opts.probepre = 0;
  f.internal.init_probe ();
  CHECK (!f.internal.probing ());
  f.internal.stats.conflicts = 5;
  CHECK (f.internal.probing ());
  f.internal.init_model_cube ();
  CHECK (f.internal.propagate () == Ref::none);
  CHECK (f.internal.probe () == Ref::none);
  CHECK_EQ (f.internal.lim.probe, 15);
  CHECK (!f.internal.probing ());
  f.internal.opts.probepre = 1;
  f.internal.init_probe ();
  CHECK (f.internal.probing ());
  f.internal.opts.mode = 2;
  CHECK (!f.internal.probing ());
  f.internal.opts.mode = 0;
  f.internal.opts.probeclause = f.internal.opts.probecube = 0;
  CHECK (!f.internal.probing ());
}

// (9) A hyper binary resolvent that no analysis used is deleted by the
// next reduction, whatever its glue.
static void test_reduce () {
  Fixture f ("eeeee");
  f.add (Clause, {-1, 2});
  f.add (Clause, {-1, 3});
  f.add (Clause, {-2, -3, 4});
  CHECK (f.probe () == Ref::none);
  CHECK (f.has (Clause, {-1, 4}, true, true));
  f.internal.reduce ();
  CHECK (!f.has (Clause, {-1, 4}, true, true));
  CHECK (f.internal.stats.reduced[0] >= 1);
}

int main () {
  test_failed (false);
  test_failed (true);
  test_cube ();
  test_hyper (false);
  test_hyper (true);
  test_one_kind ();
  test_root ();
  test_lone ();
  test_root_conflict ();
  test_schedule ();
  test_reduce ();
  return test_result ();
}
