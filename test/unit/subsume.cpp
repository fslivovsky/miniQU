// Subsumption and strengthening (subsume.cpp): S1 with promotion of a
// learnt subsuming constraint, S2 with reduction, units and the empty
// constraint, both kinds, the flags of new variables, the schedule, and the
// proof steps, which the internal checker replays.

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

struct Fixture {
  Internal internal;
  Proof proof{&internal};

  Fixture (const char *prefix, bool traced = false) {
    internal.opts.subsume = 1;
    internal.opts.gcfrac = 100;
    internal.complete = true;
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
  Ref learn (Kind kind, std::initializer_list<int> dimacs,
             std::initializer_list<uint64_t> chain) {
    const std::vector<Lit> ls = lits (dimacs);
    const uint64_t id = internal.next_id++;
    if (internal.proof)
      proof.add_derived (id, kind, ls, std::vector<uint64_t> (chain));
    return internal.new_constraint (id, kind, ls, true, 2);
  }
  uint64_t id (Ref ref) const {
    return internal.proof ? deref (internal.arena, ref).id () : 0;
  }
  bool has (Kind kind, std::initializer_list<int> dimacs,
            bool learnt = false) const {
    std::vector<Lit> want = lits (dimacs);
    std::sort (want.begin (), want.end ());
    const auto &lists = learnt ? internal.redundant : internal.irredundant;
    for (const Ref ref : lists[index (kind)]) {
      const Constraint &c = deref (internal.arena, ref);
      std::vector<Lit> got (c.begin (), c.end ());
      std::sort (got.begin (), got.end ());
      if (!c.garbage () && got == want)
        return true;
    }
    return false;
  }
  size_t live (Kind kind) const {
    size_t count = 0;
    for (const auto *lists : {&internal.irredundant, &internal.redundant})
      for (const Ref ref : (*lists)[index (kind)])
        count += !deref (internal.arena, ref).garbage ();
    return count;
  }
  Ref subsume (bool settle = true) {
    if (internal.model_cube == Ref::none)
      internal.init_model_cube ();
    CHECK (internal.propagate () == Ref::none);
    internal.init_subsume ();
    CHECK (internal.subsuming ());
    const Ref conflict = internal.subsume ();
    CHECK_EQ (internal.decision_level (), 0);
    CHECK (!internal.subsuming ());
    if (settle && conflict == Ref::none &&
        internal.status == Status::Unknown) {
      CHECK (internal.propagate () == Ref::none);
      internal.check_invariants ();
    }
    return conflict;
  }
};

// (1) S1.  (1 2) subsumes (1 2 3) and the duplicate (2 1); the learnt
// (4 5) subsumes the irredundant (4 5 6) and becomes irredundant; a learnt
// constraint subsumed by a learnt one just goes.
static void test_subsumption (bool traced) {
  Fixture f ("eeeeeeee", traced);
  f.add (Clause, {1, 2});
  f.add (Clause, {1, 2, 3});
  f.add (Clause, {2, 1});
  const Ref a = f.add (Clause, {4, 5, 7});
  const Ref b = f.add (Clause, {4, 5, -7});
  f.learn (Clause, {4, 5}, {f.id (a), f.id (b)});
  f.add (Clause, {4, 5, 6});
  const Ref c = f.add (Clause, {6, 7, 8});
  f.learn (Clause, {6, 7, 8}, {f.id (c)});
  CHECK (f.subsume () == Ref::none);
  CHECK (f.has (Clause, {1, 2}) && !f.has (Clause, {1, 2, 3}));
  CHECK (f.has (Clause, {4, 5}) && !f.has (Clause, {4, 5}, true));
  CHECK (!f.has (Clause, {4, 5, 6}) && !f.has (Clause, {4, 5, 7}));
  CHECK (f.has (Clause, {6, 7, 8}) && !f.has (Clause, {6, 7, 8}, true));
  CHECK_EQ (f.live (Clause), 3u);
  CHECK_EQ (f.internal.stats.subsumepromoted, 1);
  CHECK_EQ (f.internal.stats.subsumed[0], 6);
}

// (2) S2.  (1 -2) strengthens (1 2 3) to (1 3); with (-1 3) that gives the
// unit (3), assigned after the round.  'forall 4': (5 -6) strengthens
// (4 5 6 ...) to (4 5), which loses its universal literal... 5 is left of
// 4 here, so the result is the unit (5).
static void test_strengthening (bool traced) {
  Fixture f ("eeeeaE", traced);
  f.add (Clause, {1, -2});
  f.add (Clause, {1, 2, 3});
  f.add (Clause, {-1, 3});
  f.add (Clause, {4, -6});
  f.add (Clause, {4, 5, 6});
  CHECK (f.subsume () == Ref::none);
  CHECK (f.internal.val (lits ({3})[0]) > 0);
  CHECK (f.internal.val (lits ({4})[0]) > 0);
  CHECK_EQ (f.internal.stats.subsumeunits, 2);
  CHECK (f.internal.stats.strengthened[0] >= 3);
}

// (3) The empty constraint: (1 2), (1 -2), (-1 2), (-1 -2).
static void test_empty (bool traced) {
  Fixture f ("ee", traced);
  f.add (Clause, {1, 2});
  f.add (Clause, {1, -2});
  f.add (Clause, {-1, 2});
  f.add (Clause, {-1, -2});
  const Ref conflict = f.subsume (false);
  CHECK (conflict != Ref::none || f.internal.status == Status::False ||
         f.internal.propagate () != Ref::none);
}

// (4) Cubes, with a universal pivot and an existential one.
static void test_cube (bool traced) {
  Fixture f ("eaaa", traced);
  f.add (Cube, {2, 3});
  f.add (Cube, {2, -3, 4});
  f.add (Cube, {1, 3, 4});
  f.add (Cube, {-1, 2, 3, 4});
  CHECK (f.subsume () == Ref::none);
  CHECK (f.has (Cube, {2, 3}) && f.has (Cube, {2, 4}));
  CHECK (!f.has (Cube, {-1, 2, 3, 4}));
  CHECK (f.internal.stats.strengthened[1] >= 1);
  CHECK_EQ (f.internal.stats.subsumed[1], 1);
  CHECK_EQ (f.live (Cube), 3u);
}

// (5) The flags and the schedule.  A second round compares nothing;
// a new constraint brings back the ones that share two variables with it.
static void test_schedule () {
  Fixture f ("eeeee");
  f.add (Clause, {1, 2, 3});
  f.add (Clause, {3, 4, 5});
  f.internal.opts.subsumeint = 5;
  CHECK (f.subsume () == Ref::none);
  CHECK_EQ (f.internal.stats.subsumechecked, 2);
  CHECK_EQ (f.internal.lim.subsume, 10);
  f.internal.stats.conflicts = 10;
  CHECK (f.internal.subsuming ());
  CHECK (f.internal.subsume () == Ref::none);
  CHECK_EQ (f.internal.stats.subsumechecked, 2);
  f.add (Clause, {1, 2});
  f.internal.stats.conflicts = f.internal.lim.subsume;
  CHECK (f.internal.subsume () == Ref::none);
  CHECK_EQ (f.internal.stats.subsumechecked, 4);
  CHECK (!f.has (Clause, {1, 2, 3}) && f.has (Clause, {3, 4, 5}));
  f.internal.opts.mode = 2;
  f.internal.stats.conflicts = f.internal.lim.subsume;
  CHECK (!f.internal.subsuming ());
}

int main () {
  for (const bool traced : {false, true}) {
    test_subsumption (traced);
    test_strengthening (traced);
    test_empty (traced);
    test_cube (traced);
  }
  test_schedule ();
  return test_result ();
}
