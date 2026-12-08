// Equivalent literal substitution (decompose.cpp): clauses and cubes
// through the same path, the side conditions D1-D3, conflicting
// components, unit results, the schedule, and the proof steps, which the
// internal checker replays.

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

// An 'Internal' as for QCIR input with the technique on, the recorder and
// the checker connected if traced, and without garbage collection.
struct Fixture {
  Internal internal;
  Proof proof{&internal};

  Fixture (const char *prefix, bool traced = false, int mode = 0) {
    internal.opts.mode = mode;
    internal.opts.decompose = 1;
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
  bool replaced (int v) const {
    return internal.ftab[(Var) v - 1].eliminated;
  }

  // Propagates at the root, runs one round, and checks the state after
  // it.  Returns the root conflict.
  Ref decompose () {
    if (internal.model_cube == Ref::none)
      internal.init_model_cube ();
    CHECK (internal.propagate () == Ref::none);
    internal.init_decompose ();
    CHECK (internal.decomposing ());
    const Ref conflict = internal.decompose ();
    CHECK_EQ (internal.decision_level (), 0);
    CHECK (!internal.decomposing ());
    if (conflict == Ref::none && internal.status == Status::Unknown) {
      CHECK (internal.propagate () == Ref::none);
      internal.check_invariants ();
    }
    return conflict;
  }
};

// (1) Clauses.  The gate variables 2 and 3 are equivalent by (-2 3) and
// (2 -3); 3 is replaced by 2 in (1 -3 4) and in the learnt (3 4 5), and
// the two binary clauses become tautologies.  Three ids are consumed with
// and without a proof: the results, since each premise is a stored clause.
static void test_clause (bool traced) {
  Fixture f ("eEEee", traced);
  const Ref a = f.add (Clause, {-2, 3});
  f.add (Clause, {2, -3});
  f.add (Clause, {1, -3, 4});
  const Ref b = f.add (Clause, {2, 4, 5});
  f.learn (Clause, {3, 4, 5}, {f.id (b), f.id (a)});
  const uint64_t next = f.internal.next_id;
  CHECK (f.decompose () == Ref::none);
  CHECK (f.replaced (3) && !f.replaced (2));
  CHECK (f.has (Clause, {1, -2, 4}));
  CHECK (f.has (Clause, {2, 4, 5}, true));
  CHECK_EQ (f.live (Clause), 3u);
  CHECK_EQ (f.internal.stats.substituted[0], 1);
  CHECK_EQ (f.internal.stats.decomposed[0], 2);
  CHECK_EQ (f.internal.stats.decomposedeleted[0], 2);
  CHECK_EQ (f.internal.next_id, next + 2);
  if (traced)
    CHECK_EQ (f.internal.stats.checked, 3);
}

// (2) The dual case for cubes over universal variables.
static void test_cube () {
  Fixture f ("aAAa", true);
  f.add (Cube, {-2, 3});
  f.add (Cube, {2, -3});
  f.add (Cube, {1, -3, 4});
  CHECK (f.decompose () == Ref::none);
  CHECK (f.replaced (3));
  CHECK (f.has (Cube, {1, -2, 4}));
  CHECK_EQ (f.live (Cube), 1u);
  CHECK_EQ (f.internal.stats.substituted[1], 1);
}

// (3) A longer cycle, 1 -> 2 -> 3 -> 4 -> 1: the premises of the members
// further from the representative are derived for the proof (two per
// polarity) and deleted after the round.
static void test_chain () {
  Fixture f ("EEEEe", true);
  f.add (Clause, {-1, 2});
  f.add (Clause, {-2, 3});
  f.add (Clause, {-3, 4});
  f.add (Clause, {-4, 1});
  f.add (Clause, {2, -3, 5});
  f.add (Clause, {-2, 4, 5});
  f.add (Clause, {3, 4, 5});
  CHECK (f.decompose () == Ref::none);
  CHECK (!f.replaced (1) && f.replaced (2) && f.replaced (3) &&
         f.replaced (4));
  CHECK (f.has (Clause, {1, 5}));
  CHECK_EQ (f.live (Clause), 1u);
  CHECK_EQ (f.internal.stats.decomposedeleted[0], 6);
}

// (4) D1.  A gate variable is replaced by a decision variable and never
// the other way round, whatever the order; two decision variables stay as
// they are without '--decomposedecision'.
static void test_decision () {
  for (const char *prefix : {"eEe", "Eee"}) {
    Fixture f (prefix, true);
    f.add (Clause, {-1, 2});
    f.add (Clause, {1, -2});
    f.add (Clause, {1, 2, 3});
    CHECK (f.decompose () == Ref::none);
    const int gate = prefix[0] == 'E' ? 1 : 2;
    CHECK (f.replaced (gate) && !f.replaced (3 - gate));
    CHECK (f.has (Clause, {3 - gate, 3}));
  }
  Fixture f ("eee");
  f.internal.opts.decomposedecision = 0;
  f.add (Clause, {-1, 2});
  f.add (Clause, {1, -2});
  CHECK (f.decompose () == Ref::none);
  CHECK_EQ (f.internal.stats.substituted[0], 0);
  CHECK_EQ (f.live (Clause), 2u);
}

// (4a) The extension stack.  The decision variables 2 and 3 are replaced
// by 1 (2 is its negation): they leave the decisions, the certificate
// gives them the value of 1, and restoring 2 brings back its two binary
// clauses under the ids of the steps that derived them (the checker has
// them still).
static void test_extension (bool traced) {
  Fixture f ("eeee", traced);
  Internal &in = f.internal;
  f.add (Clause, {1, 2});
  f.add (Clause, {-1, -2});
  f.add (Clause, {-1, 3});
  f.add (Clause, {1, -3});
  f.add (Clause, {2, 3, 4});
  f.add (Clause, {-2, -3, 4, 1});
  CHECK (f.decompose () == Ref::none);
  CHECK (f.replaced (2) && f.replaced (3) && !f.replaced (1));
  CHECK_EQ (in.stats.substituted[0], 2);
  CHECK_EQ (in.stats.extensions, 2);
  CHECK (!in.prefix.vars[1].decision && !in.prefix.vars[2].decision);
  CHECK_EQ (in.prefix.blocks[0].unassigned, 2);
  // (2 3 4) became the tautology (-1 1 4), (-2 -3 4 1) became (1 -1 4).
  CHECK_EQ (f.live (Clause), 0u);
  in.record_certificate ();
  CHECK_EQ (in.certificate.size (), 4u);
  CHECK_EQ (in.certificate_value (0), 1);
  CHECK_EQ (in.certificate_value (1), -1);
  CHECK_EQ (in.certificate_value (2), 1);
  in.restore_replaced (1);
  CHECK (!f.replaced (2) && f.replaced (3));
  CHECK (in.prefix.vars[1].decision);
  CHECK_EQ (in.prefix.blocks[0].unassigned, 3);
  CHECK (f.has (Clause, {1, 2}) && f.has (Clause, {-1, -2}));
  CHECK_EQ (in.stats.extendrestored, 1);
  CHECK (in.propagate () == Ref::none);
  in.check_invariants ();
  // The values follow an assigned representative.
  in.new_level ();
  in.assign (lits ({-1})[0], Ref::none);
  CHECK (in.propagate () == Ref::none);
  in.record_certificate ();
  CHECK_EQ (in.certificate_value (0), -1);
  CHECK_EQ (in.certificate_value (1), 1);
  CHECK_EQ (in.certificate_value (2), -1);
  in.backtrack (0);
  // A second round replaces 2 again.
  CHECK (in.decompose () == Ref::none);
  CHECK (f.replaced (2));
  CHECK_EQ (in.stats.extensions, 3);
}

// (4b) Chains of entries, and a decision variable that occurs in the
// other kind stays (D2).
static void test_extension_chain () {
  Fixture f ("eeea");
  Internal &in = f.internal;
  f.add (Clause, {-2, 3});
  f.add (Clause, {2, -3});
  f.add (Cube, {1, 4});
  CHECK (f.decompose () == Ref::none);
  CHECK (f.replaced (3) && !f.replaced (2));
  f.add (Clause, {-1, 2});
  f.add (Clause, {1, -2});
  in.stats.conflicts = in.lim.decompose;
  CHECK (in.decompose () == Ref::none);
  // 1 is in a cube, so it is the representative although 2 could be.
  CHECK (f.replaced (2) && !f.replaced (1));
  in.new_level ();
  in.assign (lits ({-1})[0], Ref::none);
  in.record_certificate ();
  CHECK_EQ (in.certificate_value (1), -1);
  CHECK_EQ (in.certificate_value (2), -1);
  in.backtrack (0);
  // Restoring 3 restores its representative 2 first.
  in.restore_replaced (2);
  CHECK (!f.replaced (2) && !f.replaced (3));
  CHECK_EQ (f.live (Clause), 4u);
  CHECK (in.propagate () == Ref::none);
  in.check_invariants ();
}

// (4c) A secondary literal ('--decomposeouter').  'forall 1 exists 2 3':
// the gate variable 2 equals the universal variable 1 and is replaced by
// it; (2 3) becomes (1 3) and (-2 3 4) becomes (-1 3 4).  Not without the
// option.
static void test_outer (bool traced) {
  for (const int on : {1, 0}) {
    Fixture f ("aEee", traced);
    f.internal.opts.decomposeouter = on;
    f.add (Clause, {-1, 2});
    f.add (Clause, {1, -2});
    f.add (Clause, {2, 3});
    f.add (Clause, {-2, 3, 4});
    CHECK (f.decompose () == Ref::none);
    CHECK_EQ (f.replaced (2), on != 0);
    CHECK_EQ (f.internal.stats.substitutedouter[0], on);
    CHECK_EQ (f.has (Clause, {1, 3}), on != 0);
    CHECK_EQ (f.has (Clause, {-1, 3, 4}), on != 0);
    CHECK_EQ (f.live (Clause), on ? 2u : 4u);
  }
  // A decision variable goes on the extension stack.
  Fixture g ("aeE", traced);
  g.add (Clause, {-1, 2});
  g.add (Clause, {1, -2});
  g.add (Clause, {2, -3});
  CHECK (g.decompose () == Ref::none);
  CHECK (g.replaced (2));
  CHECK_EQ (g.internal.stats.extensions, 1);
  CHECK (g.has (Clause, {1, -3}));
}

// (4d) Secondary literals that decide the formula: two universal
// variables in one component; a member that does not depend on the
// universal variable (1 is left of 2 and equal to 3, which equals 2); a
// member with its negation.
static void test_outer_conflict (bool traced) {
  {
    Fixture f ("aaE", traced);
    f.add (Clause, {-1, 3});
    f.add (Clause, {1, -3});
    f.add (Clause, {-2, 3});
    f.add (Clause, {2, -3});
    CHECK (f.decompose () == Ref::none);
    CHECK (f.internal.status == Status::False);
  }
  {
    Fixture f ("eaE", traced);
    f.add (Clause, {-1, 3});
    f.add (Clause, {1, -3});
    f.add (Clause, {-3, 2});
    f.add (Clause, {3, -2});
    CHECK (f.decompose () == Ref::none);
    CHECK (f.internal.status == Status::False);
  }
  {
    Fixture f ("aEE", traced);
    f.add (Clause, {-1, 2});
    f.add (Clause, {1, -2});
    f.add (Clause, {2, 3});
    f.add (Clause, {-2, -3});
    f.add (Clause, {-2, 3});
    f.add (Clause, {2, -3});
    CHECK (f.decompose () == Ref::none);
    CHECK (f.internal.status == Status::False);
  }
  // Cubes: 'exists 1 forall 2', the universal gate variable 2 equals the
  // existential variable 1.
  Fixture f ("eAa", traced);
  f.add (Cube, {-1, 2});
  f.add (Cube, {1, -2});
  f.add (Cube, {2, 3});
  CHECK (f.decompose () == Ref::none);
  CHECK (f.replaced (2));
  CHECK (f.has (Cube, {1, 3}));
}

// (5) D2.  'exists 1 2 forall 3': the variable 2 occurs in a cube, so only
// 1 can be replaced; with both in the cube nothing is.
static void test_other_kind () {
  {
    Fixture f ("EEa", true);
    f.add (Clause, {-1, 2});
    f.add (Clause, {1, -2});
    f.add (Cube, {2, 3});
    CHECK (f.decompose () == Ref::none);
    CHECK (f.replaced (1) && !f.replaced (2));
  }
  {
    Fixture f ("EEa", true);
    f.add (Clause, {-1, 2});
    f.add (Clause, {1, -2});
    f.add (Cube, {1, 2, 3});
    CHECK (f.decompose () == Ref::none);
    CHECK_EQ (f.internal.stats.substituted[0], 0);
  }
}

// (6) D3.  'exists 1 forall 2 exists 3': 1 stands for the gate variable
// 3, which depends on more, and (2 3) becomes (1 2), which reduces to the
// unit (1).  If 3 is the only candidate ('E a e' with the roles swapped)
// nothing is replaced: 3 depends on 2 and 1 does not.  With cones under
// which neither depends on 2 it is.
static void test_dependencies () {
  {
    Fixture f ("eaE", true);
    f.add (Clause, {-1, 3});
    f.add (Clause, {1, -3});
    f.add (Clause, {2, 3});
    CHECK (f.decompose () == Ref::none);
    CHECK (f.replaced (3));
    CHECK_EQ (f.internal.stats.decomposeunits, 1);
    CHECK (f.internal.val (L (1)) > 0);
  }
  {
    Fixture f ("Eae", true);
    f.add (Clause, {-1, 3});
    f.add (Clause, {1, -3});
    CHECK (f.decompose () == Ref::none);
    CHECK_EQ (f.internal.stats.substituted[0], 0);
    CHECK_EQ (f.internal.stats.decomposeskipped, 2);
  }
  {
    Fixture f ("Eaee", true);
    f.internal.prefix.set_dependencies (2, 0, {});
    f.add (Clause, {-1, 3});
    f.add (Clause, {1, -3});
    f.add (Clause, {-1, 2, 4});
    CHECK (f.decompose () == Ref::none);
    CHECK (f.replaced (1));
    CHECK (f.has (Clause, {2, -3, 4}));
  }
}

// (7) A literal equivalent to its negation: 1 -> 2 -> -1 -> 3 -> 1.  The
// two units and the empty clause are derived.
static void test_conflict () {
  Fixture f ("EEE", true);
  f.add (Clause, {-1, 2});
  f.add (Clause, {-2, -1});
  f.add (Clause, {1, 3});
  f.add (Clause, {-3, 1});
  f.internal.init_model_cube ();
  CHECK (f.internal.propagate () == Ref::none);
  f.internal.init_decompose ();
  CHECK (f.internal.decompose () == Ref::none);
  CHECK (f.internal.status == Status::False);
  CHECK (f.internal.stats.checked >= 3);
}

// (8) The schedule: before the search, then on conflicts, and after
// probing learnt a hyper binary resolvent; QCIR input only, never in mode
// 2.
static void test_schedule () {
  Fixture f ("EE");
  f.add (Clause, {1, 2});
  f.internal.opts.decomposeint = 5;
  CHECK (f.decompose () == Ref::none);
  CHECK_EQ (f.internal.lim.decompose, 10);
  f.internal.stats.probehbr[0]++;
  CHECK (f.internal.decomposing ());
  CHECK (f.internal.decompose () == Ref::none);
  CHECK (!f.internal.decomposing ());
  f.internal.stats.conflicts = 15;
  CHECK (f.internal.decomposing ());
  // QDIMACS input has decision variables only.
  f.internal.complete = false;
  CHECK (f.internal.decomposing ());
  f.internal.opts.decomposedecision = 0;
  CHECK (!f.internal.decomposing ());
  f.internal.opts.decomposedecision = 1;
  f.internal.complete = true;
  f.internal.opts.mode = 2;
  CHECK (!f.internal.decomposing ());
  f.internal.opts.mode = 0;
  f.internal.opts.decomposepre = 0;
  f.internal.init_decompose ();
  f.internal.stats.conflicts = 0;
  CHECK (!f.internal.decomposing ());
}

int main () {
  test_clause (false);
  test_clause (true);
  test_cube ();
  test_chain ();
  test_decision ();
  test_extension (false);
  test_extension (true);
  test_extension_chain ();
  test_outer (false);
  test_outer (true);
  test_outer_conflict (false);
  test_outer_conflict (true);
  test_other_kind ();
  test_dependencies ();
  test_conflict ();
  test_schedule ();
  return test_result ();
}
