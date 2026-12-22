// Equivalent literal substitution (CaDiCaL's 'decompose.cpp' gives the
// name and the shape; doc/rewrite/INPROCESSING-NOTE).  Clauses and cubes go
// through the same code, parameterised by the kind K; an equivalence found
// in one kind says nothing about the other.
//
// A round runs at decision level 0 after a complete conflict-free
// propagation, in modes 0 and 1 (QDIMACS input, where every variable is a
// decision variable, only with '--decomposedecision'): before the
// search ('--decomposepre'), on a conflict schedule ('--decomposeint',
// growing arithmetically), and after every probing round that learnt a
// hyper binary resolvent ('probe.cpp'), before the rounds of 'elim.cpp' and
// 'vivify.cpp'.  Its cost is linear in the size of the databases, so it
// has no budget.
//
// Equivalences.  Written in literals of K-constraints, a binary
// constraint (x, y) of kind K says that y is disabling whenever x has
// vanished: an edge from x to ~y, and from y to ~x.  The graph has the
// binary K-constraints, irredundant and learnt, whose two variables are
// primary and unassigned.  The literals of a strongly connected component
// vanish together, so they are equivalent in every assignment that
// falsifies no K-constraint.  A component that holds a literal and its
// negation gives two complementary units and the empty constraint of kind
// K.
//
// A secondary literal ('--decomposeouter', as in bloqqer).  A binary
// K-constraint (x, ~u) with u secondary is stored only if x depends on u,
// and such constraints are edges too.  A component then holds at most one
// secondary variable u, every member depends on it, and no member comes
// with its negation, or else the formula is decided: the constraints
// (u, ~x) derived along the tree from u are reduced, which gives the empty
// constraint or two complementary units ('decompose_outer').  Otherwise u
// is the representative and replaces the members that pass D1 and D2;
// D3 holds as every member is played after u.  The results are reduced
// like any other, so u goes where nothing left depends on it.
//
// Substitution.  In each other component one variable is the
// representative and the members that pass D1-D3 are replaced: every
// K-constraint C with a literal x of a replaced variable is resolved with
// (r, ~x), r the representative literal, which puts r in the place of x.
// The result, reduced, is stored in place of C (irredundant if C is,
// otherwise with the glue and marks of C); it is dropped if it holds a
// literal and its negation, which is the case for the constraints of the
// equivalence itself.  A unit is stored and assigned after the round
// ('simplifier.units', 'add_root_units'), an empty result decides the
// formula.  Afterwards no live constraint contains a replaced variable,
// and it is flagged 'eliminated' like a variable of 'elim.cpp'.
//
// Side conditions.
//
//  D1 (candidate).  A replaced variable is not eliminated and unassigned.
//     A variable that is no decision variable (in QCIR input: a gate
//     variable or its copy) must not be frozen; nothing ever asks for its
//     value.  A decision variable ('--decomposedecision') is replaced by a
//     literal of a decision variable only and goes on the extension stack
//     ('extend.cpp'), which takes it out of the decisions, gives it a
//     value in the certificate and brings it back if expansion writes a
//     clause over it.
//  D2 (other kind).  No live constraint of the other kind contains a
//     replaced variable (as E2 of 'elim.cpp'; true of every gate variable).
//     An input of a circuit is in both encodings and stays, as a rule;
//     the replaced decision variables are copies of inputs made by
//     expansion and the variables of QDIMACS input that are in no cube.
//  D3 (dependencies).  The representative depends on no more secondary
//     variables than the replaced variable ('depends_on_no_more': by block
//     depth, or with cones by bound, list and exclusion set), so that it
//     may stand for it in every reduction: the replaced variable is a
//     function of the representative, which is a function of fewer
//     variables.  The representative is chosen among the members with the
//     smallest dependency bound as the one most members pass D3 for; the
//     others stay as they are, with their binary constraints.
//
// Why this keeps the invariants (ARCHITECTURE 11.1).  INV-DERIVED: every
// stored result is a resolvent on a primary pivot, reduced.  INV-COMPLETE:
// take a propagation of the old K-constraints under a total assignment of
// the decision variables and replace every literal of a replaced variable
// by its representative.  Each step of it is a step of the new constraints
// or runs into a falsified one, and a constraint that was dropped as
// tautological propagated a literal whose image already holds.  This uses
// that the replacement is applied to every K-constraint, so learnt binary
// constraints may contribute edges although 'reduce' could delete them
// later.
//
// QDIMACS input (INV-SANDWICH, ARCHITECTURE 11.1), K the clauses: G and L
// with the equivalence are, as a formula, G' and L' and the equivalence,
// and the existential player makes the two literals equal (D3: the
// representative is played first), so 'lo' keeps its value; given a
// winning strategy for G' or T it wins G or T by playing the replaced
// variable as its representative, whichever constraints the equivalence
// came from, so 'hi' does not go up.  No cube changes (D2).  Dually for a
// universal variable that is in no clause.
//
// Learnt constraints are rewritten like irredundant ones.  None of the
// rewritten constraints is a reason: each contains an unassigned variable.
// Dependencies ('--dl') should not mention a replaced gate variable (it
// is primary wherever it occurs); a round that finds one resets them, as
// in 'elim.cpp'.  A replaced decision variable can be a dependency of any
// other one, so replacing one always resets them.
//
// Expansion ('expand.cpp') keeps tables by variable and may hand out a
// replaced gate variable again.  Being flagged 'eliminated', it then gets
// its definition back ('restore_gate'): an ordinary variable again,
// without the equivalence.  Copies of inputs are frozen and never replaced.
//
// Proof steps.  For each component with a replaced member the constraints
// (r, ~x) are derived along a breadth-first tree from r, each from the one
// of its tree parent and the binary constraint of the edge (the children
// of r use that constraint itself); they are deleted at the end of the
// round.  A rewritten constraint is one derived step: chain = C, then
// (r, ~x) for each replaced literal x, each clashing with the running
// resolvent on x alone since the result is not tautological.  All results
// are derived before any old constraint is deleted.  The units of a
// conflicting component are derived along the same trees from x and from
// ~x, then the empty constraint from the two.  Ids are consumed alike with
// and without a proof.  For a replaced decision variable x the constraints
// (r, ~x) and (~r, x) are derived once more, each from the one above
// alone, under ids that are not deleted: 'restore_replaced' stores them
// again without a step.
//
// Left out: a decision variable that occurs in the other kind (replacing
// an existential input in the cubes too keeps the truth value but is no
// derivation from the cubes, so it would need a proof step of its own and
// an expander that maps inputs), mode 2, removal of duplicated results.

#include "contract.hpp"
#include "internal.hpp"
#include "proof.hpp"

#include <algorithm>
#include <cassert>
#include <cinttypes>

namespace miniqu {

void Internal::init_decompose () {
  lim.decompose = opts.decomposepre ? 0 : opts.decomposeint;
}

bool Internal::decomposing () const {
  if (!opts.decompose || (!opts.decomposeclause && !opts.decomposecube))
    return false;
  if (opts.mode == 2 || (!complete && !opts.decomposedecision))
    return false;
  return stats.conflicts >= lim.decompose ||
         stats.probehbr[0] + stats.probehbr[1] > decomposer.hyper;
}

// D1 and D2.  Only valid once 'other' was filled.
bool Internal::decompose_candidate (Var v) const {
  if (ftab[v].eliminated || val (mk_lit (v)) || decomposer.other[v])
    return false;
  if (!prefix.vars[v].decision)
    return !ftab[v].frozen;
  // A copy of an input is not replaced while expansions can be forgotten:
  // what stands for it could go, with the constraints it was put in.
  return opts.decomposedecision && (!ftab[v].frozen || !opts.expandkeep);
}

// D1-D3 for replacing 'b' by a literal of 'r'.  A decision variable is
// replaced by a decision variable only: its value is asked for
// ('extend.cpp'), and a total assignment of the decision variables must
// still decide every constraint.
bool Internal::decompose_replaceable (Var r, Var b) {
  if (b == r || !decompose_candidate (b))
    return false;
  if (prefix.vars[b].decision && !prefix.vars[r].decision)
    return false;
  return depends_on_no_more (r, b);
}

// D3 for two variables of the same quantifier: whether every secondary
// variable 'a' depends on is one 'b' depends on.  Only decision variables
// occur as secondary literals.
bool Internal::depends_on_no_more (Var a, Var b) {
  assert (prefix.quant (a) == prefix.quant (b));
  if (!prefix.has_cones ())
    return prefix.depth (a) <= prefix.depth (b);
  const Cones &cones = prefix.cones;
  const uint32_t ea = cones.exclusion (a), eb = cones.exclusion (b);
  if (cones.klass (a) == cones.klass (b) && (!eb || ea == eb))
    return true;
  const Dependencies d = cones[a];
  const auto covered = [&] (Var u) {
    return (ea && cones.excludes (ea, u)) || prefix.depends (b, u);
  };
  for (const Var u : d.extra)
    if (!covered (u))
      return false;
  for (const Block &block : prefix.blocks) {
    if (block.begin >= d.bound)
      break;
    if (block.quant == prefix.quant (a))
      continue;
    const Var end = std::min (block.end, d.bound);
    for (Var u = block.begin; u < end; u++)
      if (prefix.vars[u].decision && !covered (u))
        return false;
  }
  return true;
}

// The implication graph of the binary constraints of 'kind'.
void Internal::decompose_graph (Kind kind) {
  Decomposer &d = decomposer;
  const size_t nodes = 2 * (size_t) prefix.size ();
  d.offsets.assign (nodes + 1, 0);
  d.targets.clear ();
  d.edges.clear ();
  const auto binary = [&] (const Constraint &c) {
    if (c.garbage () || c.size () != 2)
      return false;
    // At most one literal is secondary: two would have been reduced.
    for (const Lit l : c)
      if (val (l) ||
          (!opts.decomposeouter && !prefix.is_primary (kind, var (l))))
        return false;
    return true;
  };
  for (const bool counting : {true, false}) {
    for (const auto *lists : {&irredundant, &redundant})
      for (const Ref ref : (*lists)[index (kind)]) {
        const Constraint &c = deref (arena, ref);
        if (!binary (c))
          continue;
        for (const uint32_t i : {0u, 1u}) {
          const Lit from = c[i], to = ~c[1 - i];
          if (counting) {
            d.offsets[index (from) + 1]++;
            continue;
          }
          const uint32_t slot = d.offsets[index (from)]++;
          d.targets[slot] = to;
          d.edges[slot] = ref;
        }
      }
    if (counting) {
      for (size_t i = 0; i < nodes; i++)
        d.offsets[i + 1] += d.offsets[i];
      d.targets.resize (d.offsets[nodes]);
      d.edges.resize (d.offsets[nodes]);
    } else {
      // Filling moved each offset to the end of its list.
      for (size_t i = nodes; i > 0; i--)
        d.offsets[i] = d.offsets[i - 1];
      d.offsets[0] = 0;
    }
  }
}

// Tarjan's algorithm without recursion; components of one literal are not
// recorded.
void Internal::decompose_components () {
  Decomposer &d = decomposer;
  const uint32_t nodes = static_cast<uint32_t> (d.offsets.size () - 1);
  const uint32_t done = UINT32_MAX;
  d.component.assign (nodes, 0);
  d.members.clear ();
  d.begins.assign (1, 0);
  d.number.assign (nodes, 0);
  d.low.assign (nodes, 0);
  d.stack.clear ();
  struct Frame {
    uint32_t node, edge;
  };
  std::vector<Frame> work;
  uint32_t next = 0;
  const auto enter = [&] (uint32_t u) {
    d.number[u] = d.low[u] = ++next;
    d.stack.push_back (u);
    work.push_back ({u, d.offsets[u]});
  };
  for (uint32_t start = 0; start < nodes; start++) {
    if (d.number[start] || d.offsets[start] == d.offsets[start + 1])
      continue;
    enter (start);
    while (!work.empty ()) {
      const uint32_t u = work.back ().node;
      if (work.back ().edge < d.offsets[u + 1]) {
        const uint32_t w = index (d.targets[work.back ().edge++]);
        if (!d.number[w])
          enter (w);
        else if (d.number[w] != done)
          d.low[u] = std::min (d.low[u], d.number[w]);
        continue;
      }
      work.pop_back ();
      if (!work.empty ()) {
        const uint32_t parent = work.back ().node;
        d.low[parent] = std::min (d.low[parent], d.low[u]);
      }
      if (d.low[u] != d.number[u])
        continue;
      size_t begin = d.stack.size ();
      while (d.stack[--begin] != u)
        ;
      if (d.stack.size () - begin > 1) {
        const uint32_t id = static_cast<uint32_t> (d.begins.size ());
        for (size_t i = begin; i < d.stack.size (); i++) {
          d.component[d.stack[i]] = id;
          d.members.push_back (Lit{d.stack[i]});
        }
        d.begins.push_back (static_cast<uint32_t> (d.members.size ()));
      }
      for (size_t i = begin; i < d.stack.size (); i++)
        d.number[d.stack[i]] = done;
      d.stack.resize (begin);
    }
  }
  std::vector<uint32_t> ().swap (d.number);
  std::vector<uint32_t> ().swap (d.low);
}

// Derives (root, ~w) for the literals w of the component reached from
// 'root', breadth first, into 'premise'; up to 'target' if one is given.
// With a secondary root the steps are reduced: (root, ~w) loses the root
// if w does not depend on it and is then the unit (~w) ('unit', the first
// such w in 'reduced'; the literals reached through w get units too), and
// it is empty if w is secondary as well, which decides the formula.
void Internal::decompose_tree (Kind kind, uint32_t component, Lit root,
                               Lit target) {
  Decomposer &d = decomposer;
  const bool reducing = !prefix.is_primary (kind, var (root));
  std::vector<Lit> &step = d.step;
  const uint32_t tree = ++d.trees;
  d.queue.assign (1, root);
  d.reached[index (root)] = tree;
  for (size_t head = 0; head < d.queue.size (); head++) {
    const Lit u = d.queue[head];
    for (uint32_t e = d.offsets[index (u)]; e < d.offsets[index (u) + 1];
         e++) {
      const Lit w = d.targets[e];
      if (d.component[index (w)] != component ||
          d.reached[index (w)] == tree)
        continue;
      d.reached[index (w)] = tree;
      const Constraint &edge = deref (arena, d.edges[e]);
      if (u == root)
        d.premise[index (w)] = proof ? edge.id () : 0;
      else {
        const uint64_t id = next_id++;
        // A unit if 'w' is the negation of the root.
        step.clear ();
        if (!d.unit[index (u)] && ~w != root)
          step.push_back (root);
        step.push_back (~w);
        if (reducing) {
          d.unreduced = step;
          prefix.qreduce (step, kind);
        }
        if (proof) {
          const uint64_t ids[2] = {d.premise[index (u)], edge.id ()};
          proof->add_derived (id, kind, step, ids);
        }
        if (step.empty ()) {
          found_empty (kind, d.unreduced);
          return;
        }
        if (reducing && step.size () == 1) {
          d.unit[index (w)] = 1;
          if (d.reduced == lit_undef)
            d.reduced = w;
        }
        d.temporary.push_back ({id, {root, ~w}});
        d.premise[index (w)] = id;
      }
      if (w == target)
        return;
      d.queue.push_back (w);
    }
  }
}

// A component with 'x' and its negation: the units (x) and (~x), then the
// empty constraint.
void Internal::decompose_conflict (Kind kind, Lit x) {
  Decomposer &d = decomposer;
  const uint32_t component = d.component[index (x)];
  LOG ("literal %u is equivalent to its negation", index (x));
  decompose_tree (kind, component, x, ~x);
  decompose_tree (kind, component, ~x, x);
  const uint64_t id = next_id++;
  if (proof) {
    const uint64_t ids[2] = {d.premise[index (~x)], d.premise[index (x)]};
    proof->add_derived (id, kind, {}, ids);
  }
  found_empty (kind);
}

// Per component: a conflict, or the representative and the members it
// replaces (D1-D3) into 'repr', with their premises.
void Internal::decompose_classes (Kind kind) {
  Decomposer &d = decomposer;
  const size_t nodes = d.component.size ();
  d.repr.assign (nodes, lit_undef);
  d.premise.assign (nodes, 0);
  d.reached.assign (nodes, 0);
  d.unit.assign (nodes, 0);
  d.reduced = lit_undef;
  d.trees = 0;
  const auto key = [&] (Var v) {
    return prefix.has_cones () ? prefix.cones[v].bound : prefix.depth (v);
  };
  for (uint32_t c = 1; c < d.begins.size (); c++) {
    const std::span<const Lit> members{d.members.data () + d.begins[c - 1],
                                       d.begins[c] - d.begins[c - 1]};
    Lit outer = lit_undef;
    for (const Lit x : members)
      if (!prefix.is_primary (kind, var (x)))
        outer = x;
    if (outer == lit_undef)
      for (const Lit x : members)
        if (d.component[index (~x)] == c) {
          decompose_conflict (kind, x);
          return;
        }
    // D2 needs one pass over the other kind, made when a component exists.
    if (!d.scanned) {
      d.scanned = true;
      d.other.assign (prefix.size (), 0);
      for (const auto *lists : {&irredundant, &redundant})
        for (const Ref ref : (*lists)[index (other (kind))]) {
          const Constraint &o = deref (arena, ref);
          if (!o.garbage ())
            for (const Lit l : o)
              d.other[var (l)] = 1;
        }
    }
    if (outer != lit_undef) {
      decompose_outer (kind, c, members, outer);
      if (status != Status::Unknown)
        return;
      continue;
    }
    // The members by dependency bound; the mirror component (the
    // negations) sees the same variables and decides alike.
    std::vector<Var> &vars = d.vars;
    vars.clear ();
    for (const Lit x : members)
      vars.push_back (var (x));
    std::sort (vars.begin (), vars.end (), [&] (Var a, Var b) {
      const Var x = key (a), y = key (b);
      return x != y ? x < y : a < b;
    });
    Var best = no_var;
    size_t most = 0;
    for (size_t i = 0; i < vars.size () && i < 3; i++) {
      const Var r = vars[i];
      if (key (r) != key (vars[0]))
        break;
      size_t passing = 0;
      for (const Var b : vars)
        passing += decompose_replaceable (r, b);
      if (passing > most) {
        most = passing;
        best = r;
      }
    }
    if (best == no_var) {
      stats.decomposeskipped += (int64_t) members.size () - 1;
      continue;
    }
    stats.decomposeskipped += (int64_t) (members.size () - 1 - most);
    Lit root = lit_undef;
    for (const Lit x : members)
      if (var (x) == best)
        root = x;
    decompose_tree (kind, c, root);
    for (const Lit x : members) {
      const Var b = var (x);
      if (!decompose_replaceable (best, b))
        continue;
      assert (d.reached[index (x)] == d.trees);
      d.repr[index (x)] = root;
      if (!sign (x))
        d.replaced.push_back (b);
      LOG ("literal %u replaced by %u", index (x), index (root));
    }
  }
}

// A component with the secondary literal 'outer' ('--decomposeouter').
// The tree from it derives (outer, ~x) for every member x, reduced.  The
// formula is decided if there is a second secondary literal (a step is
// empty), if a member does not depend on 'outer' (its step is a unit, and
// so is the step of its negation in the tree from '~outer'), or if a
// member comes with its negation ((outer, ~x) and (outer, x) give (outer),
// which is reduced).  Otherwise the members that pass D1 and D2 are
// replaced by 'outer', which they all depend on.
void Internal::decompose_outer (Kind kind, uint32_t c,
                                std::span<const Lit> members, Lit outer) {
  Decomposer &d = decomposer;
  const auto conclude = [&] (Lit first, Lit second,
                             std::span<const Lit> move) {
    const uint64_t id = next_id++;
    if (proof) {
      const uint64_t ids[2] = {d.premise[index (first)],
                               d.premise[index (second)]};
      proof->add_derived (id, kind, {}, ids);
    }
    found_empty (kind, move);
  };
  decompose_tree (kind, c, outer);
  if (status != Status::Unknown)
    return;
  if (const Lit w = d.reduced; w != lit_undef) {
    LOG ("literal %u is equivalent to %u and does not depend on it",
         index (w), index (outer));
    decompose_tree (kind, d.component[index (~outer)], ~outer);
    if (status != Status::Unknown)
      return;
    if (!d.unit[index (~w)]) {
      // A stored constraint that reduction has not seen: reduce it here.
      const uint64_t id = next_id++;
      if (proof)
        proof->add_derived (id, kind, {&w, 1}, {&d.premise[index (~w)], 1});
      d.premise[index (~w)] = id;
    }
    conclude (w, ~w, {});
    return;
  }
  for (const Lit x : members)
    if (x != outer && d.component[index (~x)] == c) {
      conclude (x, ~x, {&outer, 1});
      return;
    }
  for (const Lit x : members) {
    const Var b = var (x);
    if (x == outer)
      continue;
    assert (prefix.is_primary (kind, b));
    if (!decompose_candidate (b) ||
        (prefix.vars[b].decision && !prefix.vars[var (outer)].decision)) {
      stats.decomposeskipped++;
      continue;
    }
    d.repr[index (x)] = outer;
    if (!sign (x)) {
      d.replaced.push_back (b);
      stats.substitutedouter[index (kind)]++;
    }
    LOG ("literal %u replaced by the secondary literal %u", index (x),
         index (outer));
  }
}

// Rewrites every K-constraint with a replaced literal.
void Internal::decompose_substitute (Kind kind) {
  Decomposer &d = decomposer;
  std::vector<Lit> &lits = d.lits;
  std::vector<uint64_t> &ids = d.chain;
  d.marks.assign (d.repr.size (), 0);
  for (auto *lists : {&irredundant, &redundant}) {
    // Results are appended to the list; they need no second look.
    const size_t end = (*lists)[index (kind)].size ();
    for (size_t i = 0; i < end && status == Status::Unknown; i++) {
      const Ref ref = (*lists)[index (kind)][i];
      const Constraint &c = deref (arena, ref);
      if (c.garbage () || std::none_of (c.begin (), c.end (), [&] (Lit l) {
            return d.repr[index (l)] != lit_undef;
          }))
        continue;
      assert (c.size () > 1 && !is_root_reason (ref));
      lits.clear ();
      ids.clear ();
      if (proof)
        ids.push_back (c.id ());
      bool tautology = false;
      for (const Lit l : c) {
        const Lit r = d.repr[index (l)];
        const Lit image = r == lit_undef ? l : r;
        if (r != lit_undef && proof)
          ids.push_back (d.premise[index (l)]);
        if (d.marks[index (image)])
          continue;
        tautology |= d.marks[index (~image)] != 0;
        d.marks[index (image)] = 1;
        lits.push_back (image);
      }
      for (const Lit l : lits)
        d.marks[index (l)] = 0;
      d.garbage.push_back (ref);
      if (tautology) {
        stats.decomposedeleted[index (kind)]++;
        continue;
      }
      stats.decomposed[index (kind)]++;
      d.unreduced = lits;
      prefix.qreduce (lits, kind);
      const uint64_t id = next_id++;
      if (lits.size () < 2) {
        if (proof)
          proof->add_derived (id, kind, lits, ids);
        if (lits.empty ()) {
          found_empty (kind, d.unreduced);
          return;
        }
        stats.decomposeunits++;
        simplifier.units.push_back ({id, kind, lits[0]});
        continue;
      }
      const bool learnt = c.redundant ();
      const uint32_t marks = learnt ? c.marks () : 0;
      order_root_watches (kind, lits);
      const Ref result = new_constraint (id, kind, lits, learnt, 0);
      Constraint &r = deref (arena, result); // 'c' is no longer valid
      if (learnt) {
        r.set_marks (marks);
        r.set_glue (std::min (r.glue (), r.size ()));
        r.set_vivified (false);
      }
      if (proof)
        proof->add_derived (r, ids);
      rewind_root_propagation (result);
    }
  }
  if (status != Status::Unknown)
    return;
  // Replaced decision variables go on the extension stack, with copies of
  // the two constraints of the equivalence that outlive the round.
  for (const Var b : d.replaced) {
    if (!prefix.vars[b].decision)
      continue;
    const Lit x = mk_lit (b), root = d.repr[index (x)];
    assert (d.repr[index (~x)] == ~root);
    uint64_t kept[2];
    for (const int i : {0, 1}) {
      const Lit pair[2] = {i ? ~root : root, i ? x : ~x};
      kept[i] = next_id++;
      if (proof) {
        const uint64_t from = d.premise[index (i ? ~x : x)];
        proof->add_derived (kept[i], kind, pair, {&from, 1});
      }
    }
    push_extension (kind, b, root, kept[0], kept[1]);
    // Any decision variable may list it as a dependency, watched or not,
    // and would wait for its assignment.
    d.dependent |= opts.dl != 0;
  }
  for (const Ref ref : d.garbage)
    mark_garbage (ref);
  for (auto *lists : {&irredundant, &redundant})
    std::erase_if ((*lists)[index (kind)],
                   [&] (Ref ref) { return deref (arena, ref).garbage (); });
  for (const Var b : d.replaced) {
    if (opts.dl && (!depend.on[b].empty () || !depend.watching[b].empty ()))
      d.dependent = true;
    ftab[b].eliminated = true;
    stats.substituted[index (kind)]++;
  }
}

void Internal::decompose_kind (Kind kind) {
  Decomposer &d = decomposer;
  decompose_graph (kind);
  if (d.targets.empty ())
    return;
  decompose_components ();
  if (d.begins.size () > 1) {
    d.scanned = false;
    decompose_classes (kind);
    if (status == Status::Unknown && !d.replaced.empty ())
      decompose_substitute (kind);
  }
  if (proof && status == Status::Unknown)
    for (const Decomposer::Temporary &t : d.temporary)
      proof->delete_constraint (t.id, kind, t.lits);
  d.temporary.clear ();
  d.replaced.clear ();
  d.garbage.clear ();
}

// One round; returns a root conflict or 'Ref::none'.  Every exit leaves
// 'decomposing ()' false.
Ref Internal::decompose () {
  PROFILE_SCOPE (decompose);
  assert (!decision_level () && propagated == trail.size ());
  assert (opts.mode != 2 && simplifier.units.empty ());
  stats.decomposerounds++;
  Decomposer &d = decomposer;
  for (const Kind kind : {Kind::Clause, Kind::Cube}) {
    const int on =
        kind == Kind::Clause ? opts.decomposeclause : opts.decomposecube;
    if (on && status == Status::Unknown)
      decompose_kind (kind);
  }
  const int64_t hyper = d.hyper;
  const bool dependent = d.dependent;
  d = Decomposer ();
  d.hyper = std::max (hyper, stats.probehbr[0] + stats.probehbr[1]);
  if (dependent)
    reset_dependencies ();
  lim.decompose = stats.conflicts +
                  (int64_t) opts.decomposeint * (stats.decomposerounds + 1);
  if (status != Status::Unknown) {
    simplifier.units.clear ();
    return Ref::none;
  }
  const Ref conflict = add_root_units ();
  PHASE ("decompose", stats.decomposerounds,
         "replaced %" PRId64 " existential %" PRId64
         " universal, rewritten %" PRId64 " clauses %" PRId64
         " cubes, deleted %" PRId64 ", units %" PRId64,
         stats.substituted[0], stats.substituted[1], stats.decomposed[0],
         stats.decomposed[1],
         stats.decomposedeleted[0] + stats.decomposedeleted[1],
         stats.decomposeunits);
  if (conflict != Ref::none)
    return conflict;
  if (collecting ())
    garbage_collect ();
  else if (assertions_enabled || opts.check)
    check_invariants ();
  return Ref::none;
}

} // namespace miniqu
