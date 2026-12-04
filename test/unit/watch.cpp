#include "watch.hpp"
#include "constraint.hpp"
#include "test.hpp"

#include <span>
#include <utility>
#include <vector>

using namespace miniqu;

static_assert (sizeof (WatchSlice) == 8);

static Watch mk_watch (uint32_t i) {
  return Watch{static_cast<Ref> (i), mk_lit (i)};
}

static bool holds (std::span<const Watch> list,
                   std::vector<uint32_t> expected) {
  if (list.size () != expected.size ())
    return false;
  size_t k = 0;
  for (const Watch &w : list)
    if (w.ref != static_cast<Ref> (expected[k++]))
      return false;
  return true;
}

// Every slot of the pool below its size belongs to exactly one list or is
// free, and the free count is right.
static void check_pool (const Watches &watches) {
  const WatchPool &pool = watches.storage ();
  std::vector<int> owners (pool.size (), 0);
  for (Var v = 0; v < watches.size (); v++)
    for (bool negative : {false, true})
      for (Kind kind : {Kind::Clause, Kind::Cube}) {
        const WatchSlice &l = watches.slice (kind, mk_lit (v, negative));
        if (!l.size)
          continue;
        CHECK (l.offset + (size_t) l.size <= pool.size ());
        for (size_t i = l.offset; i < l.offset + (size_t) l.size; i++)
          owners[i]++;
      }
  size_t free_slots = 0;
  for (size_t i = 0; i < pool.size (); i++) {
    const bool is_free = pool.base ()[i].ref == Ref::none;
    CHECK_EQ (owners[i], is_free ? 0 : 1);
    free_slots += is_free;
  }
  CHECK_EQ (free_slots, pool.free_slots ());
}

// Lists keep the order of their pushes whatever moves in the pool, and
// growing one list never changes another.
static void test_growth () {
  Watches watches;
  watches.resize (50);
  std::vector<std::vector<uint32_t>> expected (200);
  const auto list_of = [] (size_t n) {
    return std::pair<Kind, Lit>{n % 2 ? Kind::Cube : Kind::Clause,
                                Lit{static_cast<uint32_t> (n / 2)}};
  };
  uint32_t next = 0;
  // Interleaved pushes: every list is repeatedly blocked by its neighbour.
  for (int round = 0; round < 40; round++)
    for (size_t n = 0; n < 200; n++)
      if ((n * 7 + (size_t) round) % 5 < 3) {
        const auto [kind, p] = list_of (n);
        watches.push (kind, p, mk_watch (next));
        expected[n].push_back (next++);
      }
  check_pool (watches);
  for (size_t n = 0; n < 200; n++) {
    const auto [kind, p] = list_of (n);
    CHECK (holds (std::as_const (watches) (kind, p), expected[n]));
  }
  CHECK (watches.storage ().free_slots () > 0);

  // Truncating frees the tail, erasing keeps the order.
  {
    const auto [kind, p] = list_of (3);
    watches.truncate (kind, p, 5);
    expected[3].resize (5);
    watches.erase (kind, p, 1);
    expected[3].erase (expected[3].begin () + 1);
    watches.erase (kind, p, 3);
    expected[3].pop_back ();
    CHECK (holds (watches (kind, p), expected[3]));
    const auto [kind0, p0] = list_of (4);
    watches.truncate (kind0, p0, 0);
    expected[4].clear ();
    CHECK (watches (kind0, p0).empty ());
  }
  check_pool (watches);

  // An emptied list can be filled again, and the freed slots are reused.
  for (uint32_t i = 0; i < 30; i++) {
    const auto [kind, p] = list_of (4);
    watches.push (kind, p, mk_watch (next));
    expected[4].push_back (next++);
  }
  check_pool (watches);

  // Compaction leaves no free slot and keeps every list.
  watches.compact ();
  CHECK_EQ (watches.storage ().free_slots (), 0u);
  size_t total = 0;
  for (size_t n = 0; n < 200; n++) {
    const auto [kind, p] = list_of (n);
    CHECK (holds (std::as_const (watches) (kind, p), expected[n]));
    total += expected[n].size ();
  }
  CHECK_EQ (watches.storage ().size (), total);
  check_pool (watches);
  // Lists are laid out in the order of the literals.
  CHECK_EQ (watches.slice (Kind::Clause, Lit{0}).offset, 0u);
  CHECK_EQ (watches.slice (Kind::Cube, Lit{0}).offset, expected[0].size ());

  // After compaction every push has to move its list; still consistent.
  for (size_t n = 0; n < 200; n++) {
    const auto [kind, p] = list_of (n);
    watches.push (kind, p, mk_watch (next));
    expected[n].push_back (next++);
  }
  check_pool (watches);
  for (size_t n = 0; n < 200; n++) {
    const auto [kind, p] = list_of (n);
    CHECK (holds (std::as_const (watches) (kind, p), expected[n]));
  }
  // Packing only when enough of the pool is free.
  const size_t before = watches.storage ().size ();
  watches.compact (99);
  CHECK_EQ (watches.storage ().size (), before);
  watches.compact (10);
  CHECK_EQ (watches.storage ().free_slots (), 0u);
}

static void test_watches () {
  Arena arena (16);
  const Lit a = mk_lit (0), b = mk_lit (1), c = mk_lit (2);
  const Lit pair[2] = {a, b};
  std::vector<Ref> refs;
  for (uint64_t i = 0; i < 6; i++)
    refs.push_back (alloc_constraint (arena, pair, Kind::Clause, false, i));

  Watches watches;
  watches.resize (3);
  CHECK_EQ (watches.size (), 3u);
  for (Kind kind : {Kind::Clause, Kind::Cube})
    for (Ref r : refs)
      watches.push (kind, c, Watch{r, a});
  CHECK (watches (Kind::Clause, ~c).empty ());
  CHECK_EQ (watches (Kind::Clause, c).size (), 6u);

  // Resizing moves the records and keeps the lists and the flags.
  watches.smudge (Kind::Cube, ~c);
  watches.resize (1000);
  CHECK_EQ (watches.size (), 1000u);
  CHECK_EQ (watches (Kind::Clause, c).size (), 6u);
  CHECK (watches (Kind::Cube, c)[0].ref == refs[0]);
  CHECK (watches.dirty (Kind::Cube, ~c));
  CHECK (!watches.dirty (Kind::Clause, ~c));
  CHECK (watches (Kind::Clause, mk_lit (999)).empty ());
  CHECK (!watches.dirty (Kind::Cube, mk_lit (999)));

  // Without smudging, lookup returns the list as it is.
  deref (arena, refs[1]).set_garbage (true);
  CHECK_EQ (watches.lookup (Kind::Clause, c, arena).size, 6u);

  // Smudging (twice, harmlessly) makes lookup drop garbage entries, in one
  // kind only and keeping the order of the rest.
  watches.smudge (Kind::Clause, c);
  watches.smudge (Kind::Clause, c);
  CHECK (watches.dirty (Kind::Clause, c));
  CHECK (!watches.dirty (Kind::Cube, c));
  CHECK_EQ (watches.lookup (Kind::Clause, c, arena).size, 5u);
  const std::span<Watch> cleaned = watches (Kind::Clause, c);
  CHECK (!watches.dirty (Kind::Clause, c));
  CHECK_EQ (cleaned.size (), 5u);
  CHECK (cleaned[0].ref == refs[0] && cleaned[1].ref == refs[2]);
  CHECK (cleaned[0].blocker == a);
  CHECK_EQ (watches (Kind::Cube, c).size (), 6u);

  // clean_all handles every dirty list, also after an early lookup.
  deref (arena, refs[0]).set_garbage (true);
  deref (arena, refs[5]).set_garbage (true);
  watches.smudge (Kind::Clause, c);
  watches.smudge (Kind::Cube, c);
  watches.clean_all (arena);
  for (Lit p : {c, ~c})
    for (Kind kind : {Kind::Clause, Kind::Cube})
      CHECK (!watches.dirty (kind, p));
  CHECK_EQ (watches (Kind::Clause, c).size (), 3u);
  CHECK_EQ (watches (Kind::Cube, c).size (), 3u);
  for (const Watch &w : watches (Kind::Cube, c))
    CHECK (!deref (arena, w.ref).garbage ());

  // A list that was not smudged keeps its garbage, as documented.
  deref (arena, refs[2]).set_garbage (true);
  watches.clean_all (arena);
  CHECK_EQ (watches (Kind::Clause, c).size (), 3u);

  // clean_every_list does not need the flags, and clears them.
  watches.smudge (Kind::Clause, a);
  watches.clean_every_list (arena);
  CHECK_EQ (watches (Kind::Clause, c).size (), 2u);
  CHECK_EQ (watches (Kind::Cube, c).size (), 2u);
  CHECK (!watches.dirty (Kind::Clause, a));

  watches.smudge (Kind::Cube, b);
  watches.clear_all ();
  CHECK (watches (Kind::Clause, c).empty ());
  CHECK (watches (Kind::Cube, c).empty ());
  CHECK (!watches.dirty (Kind::Cube, b));
  // The dirty flags are gone too: a new entry is not cleaned unasked.
  watches.push (Kind::Clause, c, Watch{refs[1], a});
  CHECK_EQ (watches.lookup (Kind::Clause, c, arena).size, 1u);
  // And so is the list of dirty literals: clean_all does not clean it.
  watches.clean_all (arena);
  CHECK_EQ (watches (Kind::Clause, c).size (), 1u);
}

int main () {
  test_growth ();
  test_watches ();
  return test_result ();
}
