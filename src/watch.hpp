#ifndef MINIQU_WATCH_HPP_INCLUDED
#define MINIQU_WATCH_HPP_INCLUDED

#include "arena.hpp"
#include "constraint.hpp"
#include "lit.hpp"
#include "message.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <cinttypes>
#include <cstdint>
#include <cstdlib>
#include <span>
#include <type_traits>
#include <vector>

namespace miniqu {

// A watch is eight bytes: the watched constraint and the other watched
// literal as blocker, which is tested before the constraint is loaded
// (ARCHITECTURE 6.1).
struct Watch {
  Ref ref;
  Lit blocker;
};
static_assert (sizeof (Watch) == 8);
static_assert (std::is_trivially_copyable_v<Watch>);

// All watch lists live in one array, the pool (after the watch stacks of
// Kissat; OPTIMIZATIONS 1.1).  A list is a slice of it, given by an
// offset, a size and a capacity: twelve bytes per list and no allocation
// of its own.  With one 'realloc' block and a 16-byte header per list, a
// formula of 35 million gate variables, whose lists hold two watches on
// average, spent 4 GB on 0.84 GB of watches.
//
// A list that is full moves to the end of the pool with twice its
// capacity (the last list of the pool grows where it is) and leaves a
// hole.  'compact' packs all lists without holes or spare capacity, in
// the order of the literals.  (Kissat marks unused slots in place instead
// of storing a capacity, which makes a list eight bytes; here that was 3
// to 5 percent slower on some instances, for the marking of the slots
// that propagation frees.)
//
// A push may move the pool ('realloc') and the list pushed to, never
// another list.  Code that walks one list while pushing to others works
// with offsets into the pool and reloads 'pool ()' after a push
// ('propagate.hpp').  The order of the watches in a list is that of the
// pushes, whatever moves happened.
struct WatchSlice {
  uint32_t offset = 0, size = 0, capacity = 0;
};

class WatchPool {
  Watch *data = nullptr;
  size_t size_ = 0, capacity_ = 0;

  void reserve (size_t min_capacity) {
    if (min_capacity <= capacity_)
      return;
    size_t capacity = capacity_ + capacity_ / 2 + 1024;
    if (capacity < min_capacity)
      capacity = min_capacity;
    if (capacity > UINT32_MAX)
      capacity = UINT32_MAX;
    if (capacity < min_capacity)
      fatal ("out of memory: more than 2^32 watches");
    void *p = std::realloc (data, sizeof (Watch) * capacity);
    if (!p)
      fatal ("out of memory: watch pool of %zu watches", capacity);
    data = static_cast<Watch *> (p);
    capacity_ = capacity;
  }

public:
  WatchPool () = default;
  WatchPool (const WatchPool &) = delete;
  WatchPool &operator= (const WatchPool &) = delete;
  ~WatchPool () { std::free (data); }

  Watch *base () { return data; }
  const Watch *base () const { return data; }
  size_t size () const { return size_; }

  void push (WatchSlice &l, Watch w) {
    if (l.size == l.capacity) [[unlikely]]
      grow (l);
    data[(size_t) l.offset + l.size++] = w;
  }

  void grow (WatchSlice &l) {
    const size_t end = (size_t) l.offset + l.capacity;
    const size_t room = l.capacity ? 2 * (size_t) l.capacity : 2;
    if (l.capacity && end == size_) {
      // Last in the pool: grows where it is.
      reserve (size_ + room - l.capacity);
    } else {
      reserve (size_ + room);
      std::copy (data + l.offset, data + l.offset + l.size, data + size_);
      l.offset = static_cast<uint32_t> (size_);
    }
    size_ = (size_t) l.offset + room;
    l.capacity = static_cast<uint32_t> (room);
  }

  // Keeps the first 'size' watches.
  void truncate (WatchSlice &l, uint32_t size) {
    assert (size <= l.size);
    l.size = size;
  }

  // The pool without free slots, the lists in the given order ('lists'
  // is a range of arrays of slices).
  template <class Lists> void compact (Lists &lists) {
    size_t live = 0;
    for (auto &pair : lists)
      for (WatchSlice &l : pair)
        live += l.size;
    Watch *fresh = nullptr;
    if (live) {
      fresh = static_cast<Watch *> (std::malloc (sizeof (Watch) * live));
      if (!fresh)
        fatal ("out of memory: watch pool of %zu watches", live);
    }
    size_t next = 0;
    for (auto &pair : lists)
      for (WatchSlice &l : pair) {
        std::copy (data + l.offset, data + l.offset + l.size,
                   fresh + next);
        l.offset = static_cast<uint32_t> (next);
        l.capacity = l.size;
        next += l.size;
      }
    std::free (data);
    data = fresh;
    size_ = capacity_ = live;
  }

  void clear () { size_ = 0; }

  // Lays out empty lists with the capacities they were given, in the
  // given order, in a pool of exactly that size ('Watches::connect').
  template <class Lists> void layout (Lists &lists) {
    size_t next = 0;
    for (auto &pair : lists)
      for (WatchSlice &l : pair) {
        assert (!l.size);
        l.offset = static_cast<uint32_t> (next);
        next += l.capacity;
      }
    if (next > UINT32_MAX)
      fatal ("out of memory: more than 2^32 watches");
    size_ = 0;
    reserve (next);
    size_ = next;
  }
};

// One list of watches per literal and kind.  The list at '(kind, p)' is
// the one visited when 'p' becomes true.  Clause and cube lists are
// separate so that each propagation loop is specialised for its kind.
//
// Deleting a constraint does not search the lists it is watched in; it only
// 'smudge's them.  A dirty list is cleaned of garbage constraints before
// propagation reads it ('lookup'), or all at once before garbage collection
// ('clean_all').  Garbage keeps its memory until collection, so a stale
// watch can still be dereferenced.
class Watches {
  // The slices of a literal by kind: 16 bytes, so the four of a variable
  // are adjacent, and so are their watches after 'compact'.
  std::vector<std::array<WatchSlice, 2>> lits;
  WatchPool pool_;

  // The dirty flags by literal and kind, apart from the lists: 'lookup'
  // reads one per propagated literal and kind, and two bytes per literal
  // put 32 literals on a cache line instead of widening the record.
  std::vector<std::array<uint8_t, 2>> dirty_flags;
  std::array<std::vector<Lit>, 2> dirty_lits; // flag set, once each

  void remove_garbage (WatchSlice &l, const Arena &arena) {
    Watch *const begin = pool_.base () + l.offset;
    Watch *const kept =
        std::remove_if (begin, begin + l.size, [&arena] (const Watch &w) {
          return deref (arena, w.ref).garbage ();
        });
    pool_.truncate (l, static_cast<uint32_t> (kept - begin));
  }

  void clear_dirty_flags () {
    std::fill (dirty_flags.begin (), dirty_flags.end (),
               std::array<uint8_t, 2>{});
    for (auto &d : dirty_lits)
      d.clear ();
  }

public:
  // Adds empty, clean lists for new variables, keeping the existing ones.
  void resize (Var vars) {
    lits.resize (2 * (size_t) vars);
    dirty_flags.resize (2 * (size_t) vars, std::array<uint8_t, 2>{});
  }
  Var size () const { return static_cast<Var> (lits.size () / 2); }

  // The list of a literal and kind, for 'pool ()', 'push' and 'truncate'.
  WatchSlice &slice (Kind kind, Lit p) {
    return lits[index (p)][index (kind)];
  }
  const WatchSlice &slice (Kind kind, Lit p) const {
    return lits[index (p)][index (kind)];
  }
  // The array the slices refer to; a push may move it.
  Watch *pool () { return pool_.base (); }
  const WatchPool &storage () const { return pool_; }

  // Raw access; may contain garbage entries.  Valid until the next push.
  std::span<Watch> operator() (Kind kind, Lit p) {
    const WatchSlice &l = slice (kind, p);
    return {pool_.base () + l.offset, l.size};
  }
  std::span<const Watch> operator() (Kind kind, Lit p) const {
    const WatchSlice &l = slice (kind, p);
    return {pool_.base () + l.offset, l.size};
  }

  void push (Kind kind, Lit p, Watch w) { pool_.push (slice (kind, p), w); }
  void truncate (Kind kind, Lit p, size_t size) {
    pool_.truncate (slice (kind, p), static_cast<uint32_t> (size));
  }
  // Removes the watch at 'position', keeping the order of the others.
  void erase (Kind kind, Lit p, size_t position) {
    const std::span<Watch> list = (*this) (kind, p);
    assert (position < list.size ());
    std::copy (list.begin () + (ptrdiff_t) position + 1, list.end (),
               list.begin () + (ptrdiff_t) position);
    truncate (kind, p, list.size () - 1);
  }

  bool dirty (Kind kind, Lit p) const {
    return dirty_flags[index (p)][index (kind)];
  }

  void smudge (Kind kind, Lit p) {
    uint8_t &d = dirty_flags[index (p)][index (kind)];
    if (d)
      return;
    d = 1;
    dirty_lits[index (kind)].push_back (p);
  }

  void clean (Kind kind, Lit p, const Arena &arena) {
    uint8_t &d = dirty_flags[index (p)][index (kind)];
    if (!d)
      return;
    remove_garbage (slice (kind, p), arena);
    d = 0;
  }

  // The list propagation reads: clean of garbage.
  WatchSlice &lookup (Kind kind, Lit p, const Arena &arena) {
    clean (kind, p, arena);
    return slice (kind, p);
  }

  void clean_all (const Arena &arena) {
    for (Kind kind : {Kind::Clause, Kind::Cube}) {
      for (Lit p : dirty_lits[index (kind)])
        clean (kind, p, arena);
      dirty_lits[index (kind)].clear ();
    }
  }

  // Removes garbage from every list, dirty or not.  Mode 2 needs it before
  // garbage collection: its stale entries (propagate_ldq.cpp) may refer to
  // a deleted constraint from a list that deleting did not smudge.
  void clean_every_list (const Arena &arena) {
    for (auto &l : lits)
      for (WatchSlice &list : l)
        remove_garbage (list, arena);
    clear_dirty_flags ();
  }

  // Drops all watches, to reconnect after a pass that rewrites many
  // constraints (ARCHITECTURE 10.2).
  void clear_all () {
    for (auto &l : lits)
      l = {};
    pool_.clear ();
    clear_dirty_flags ();
  }

  // Filling the lists in one step, when the watches are known in advance
  // (the original constraints): 'count' every push to come, 'layout',
  // then push.  No list moves and the pool has no hole and no spare
  // capacity, as after 'compact'.  All lists must be empty.
  void count (Kind kind, Lit p) { slice (kind, p).capacity++; }
  void layout () { pool_.layout (lits); }

  // The slots of the pool outside every list: what moved lists left.
  size_t holes () const {
    size_t owned = 0;
    for (const auto &l : lits)
      owned += (size_t) l[0].capacity + l[1].capacity;
    return pool_.size () - owned;
  }

  // Packs the pool if more than 'percent' of it is holes (always with 0,
  // which also drops the spare capacity).  Not while a list is walked.
  void compact (unsigned percent = 0) {
    if (percent && holes () * 100 <= pool_.size () * percent)
      return;
    pool_.compact (lits);
  }
};

} // namespace miniqu

#endif
