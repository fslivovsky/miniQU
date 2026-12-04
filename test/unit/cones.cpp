// Dependencies by cones ('--conedeps'): 'Circuit::cones' and reduction
// with them ('Prefix::set_dependencies', 'qreduce').

#include "circuit.hpp"
#include "prefix.hpp"
#include "test.hpp"

#include <vector>

using namespace miniqu;

using Vars = std::vector<int>;

// A u1 (1), E y (2), A u2 (3);  g1 = and (y), g2 = and (u2, g1),
// g3 = or (u1), g4 = or (g2, g3).
static Circuit circuit () {
  Circuit c;
  c.add_variable (Quant::Forall, "u1");
  c.add_variable (Quant::Exists, "y");
  c.add_variable (Quant::Forall, "u2");
  const auto gate = [&c] (GateType type, const char *name,
                          std::vector<const char *> inputs) {
    std::vector<int> numbers;
    for (const char *input : inputs)
      numbers.push_back (c.reference (input, 0));
    CHECK (c.add_gate (type, name, numbers));
  };
  gate (GateType::And, "g1", {"y"});
  gate (GateType::And, "g2", {"u2", "g1"});
  gate (GateType::Or, "g3", {"u1"});
  gate (GateType::Or, "g4", {"g2", "g3"});
  c.set_output (c.reference ("g4", 0));
  CHECK (!c.resolve ());
  return c;
}

static void test_cones () {
  const Circuit c = circuit ();
  const std::vector<Circuit::Cone> cones = c.cones (8);
  CHECK_EQ (cones.size (), 4u);
  // g1 depends on y only: no universal variable beyond y, and u1 is
  // covered by the bound.
  CHECK_EQ (cones[0].max_exists, 2);
  CHECK_EQ (cones[0].max_forall, 0);
  CHECK (cones[0].forall_beyond.empty ());
  CHECK (cones[0].exists_beyond == Vars{2});
  // g2 = and (u2, g1).
  CHECK_EQ (cones[1].max_exists, 2);
  CHECK_EQ (cones[1].max_forall, 3);
  CHECK (cones[1].forall_beyond == Vars{3});
  CHECK (cones[1].exists_beyond.empty ());
  // g3 = or (u1): no existential variable at all.
  CHECK_EQ (cones[2].max_exists, 0);
  CHECK (cones[2].forall_beyond == Vars{1});
  CHECK (!cones[2].forall_unknown && !cones[2].exists_unknown);
  // g4: the union; u1 is left of y.
  CHECK_EQ (cones[3].innermost (), 3);
  CHECK (cones[3].forall_beyond == Vars{3});

  // With limit 0 a nonempty list is unknown, and stays unknown in a gate
  // above unless the input lies below the new bound.
  const std::vector<Circuit::Cone> none = c.cones (0);
  CHECK (!none[0].forall_unknown && none[0].exists_unknown);
  CHECK (none[1].forall_unknown && none[1].forall_beyond.empty ());
  CHECK (!none[1].exists_unknown);
  CHECK (none[2].forall_unknown);
  CHECK (none[3].forall_unknown);
}

static void test_qreduce () {
  Prefix prefix;
  const Var u1 = prefix.add_var (Quant::Forall, true, 1);
  const Var y = prefix.add_var (Quant::Exists, true, 2);
  const Var u2 = prefix.add_var (Quant::Forall, true, 3);
  const Var e = prefix.add_var (Quant::Exists, false, 4);
  const Var f = prefix.add_var (Quant::Exists, false, 5);

  std::vector<Lit> lits{mk_lit (u1), mk_lit (u2), mk_lit (e)};
  prefix.qreduce (lits, Kind::Clause);
  CHECK_EQ (lits.size (), 3u); // linear: both are left of 'e'

  // 'e' depends on u2 only, 'f' on nothing.
  const std::vector<Var> extra{u2};
  prefix.set_dependencies (e, 0, extra);
  prefix.set_dependencies (f, 0, {});
  CHECK (prefix.has_cones ());
  // Equal lists are stored once; reading gives back what was set, and
  // the variables without an entry depend on everything left of them.
  prefix.set_dependencies (f, 0, extra);
  CHECK (prefix.cones[e].extra.data () == prefix.cones[f].extra.data ());
  CHECK_EQ (prefix.cones[f].extra.size (), 1u);
  CHECK_EQ (prefix.cones[f].extra[0], u2);
  CHECK_EQ (prefix.cones[u2].bound, u2);
  CHECK (prefix.cones[u2].extra.empty ());
  prefix.set_dependencies (f, 0, {});
  CHECK (prefix.cones[f].extra.empty ());

  lits = {mk_lit (u1), mk_lit (u2), mk_lit (e)};
  prefix.qreduce (lits, Kind::Clause);
  CHECK (lits == (std::vector<Lit>{mk_lit (u2), mk_lit (e)}));

  // An input variable keeps the dependencies of its position.
  lits = {mk_lit (u2), mk_lit (u1), mk_lit (y), mk_lit (f)};
  prefix.qreduce (lits, Kind::Clause);
  CHECK (lits == (std::vector<Lit>{mk_lit (u1), mk_lit (y), mk_lit (f)}));

  lits = {mk_lit (u1), mk_lit (f), mk_lit (u2)};
  prefix.qreduce (lits, Kind::Clause);
  CHECK (lits == std::vector<Lit>{mk_lit (f)});

  // No primary literal: empty.  The marks of an earlier call are gone.
  lits = {mk_lit (u1), mk_lit (u2)};
  prefix.qreduce (lits, Kind::Clause);
  CHECK (lits.empty ());

  // In a cube 'e' and 'f' are secondary and u1, u2 depend by position.
  lits = {mk_lit (u1), mk_lit (y), mk_lit (e), mk_lit (f)};
  prefix.qreduce (lits, Kind::Cube);
  CHECK (lits == std::vector<Lit>{mk_lit (u1)});
}

int main () {
  test_cones ();
  test_qreduce ();
  return test_result ();
}
