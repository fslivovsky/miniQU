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

// All watch lists live in one array, the pool (as the watch stacks of
// Kissat; OPTIMIZATIONS 1.1).  A list is a slice of it, given by an offset
// and a size: eight bytes per list and no allocation of its own.  With one
// 'realloc' block and a 16-byte header per list, a formula of 35 million
// gate variables, whose lists hold two watches on average, spent 4 GB on
// 0.84 GB of watches.
//
// A slot of the pool that belongs to no list holds 'free_watch'.  The
// capacity of a list is implicit: the free slots right after it.  A push
// takes the slot after the list if it is free (or is the end of the pool),
// and otherwise moves the list to the end of the pool with room to double,
// leaving its old slots free; whichever list ends before those slots can
// grow into them.  Shrinking a list frees its tail.  'compact' packs all
// lists without free slots, in the order of the literals.
//
// A push may move the pool ('realloc') and the list pushed to, never
// another list.  Code that walks one list while pushing to others works
// with offsets into the pool and reloads 'pool ()' after a push
// ('propagate.hpp'); the slots of the list being walked are not free, so
// no push can take them.  The order of the watches in a list is that of
// the pushes, whatever moves happened.
struct WatchSlice {
  uint32_t offset = 0, size = 0;
};

inline constexpr Watch free_watch{Ref::none, Lit{}};

class WatchPool {
  Watch *data = nullptr;
  size_t size_ = 0, capacity_ = 0;
  size_t free_ = 0; // free slots below 'size_'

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

  bool is_free (size_t slot) const { return data[slot].ref == Ref::none; }

public:
  WatchPool () = default;
  WatchPool (const WatchPool &) = delete;
  WatchPool &operator= (const WatchPool &) = delete;
  ~WatchPool () { std::free (data); }

  Watch *base () { return data; }
  const Watch *base () const { return data; }
  size_t size () const { return size_; }
  size_t free_slots () const { return free_; }

  void push (WatchSlice &l, Watch w) {
    assert (w.ref != Ref::none);
    const size_t end = (size_t) l.offset + l.size;
    if (l.size && end == size_) {
      reserve (size_ + 1);
      size_++;
    } else if (end < size_ && is_free (end)) {
      free_--;
    } else {
      // To the end of the pool, with as many free slots as it has
      // watches (one for an empty list: most lists stay at two watches).
      const size_t room = l.size ? 2 * (size_t) l.size : 2;
      reserve (size_ + room);
      std::copy (data + l.offset, data + end, data + size_);
      std::fill (data + l.offset, data + end, free_watch);
      std::fill (data + size_ + l.size + 1, data + size_ + room,
                 free_watch);
      free_ += room - 1;
      l.offset = static_cast<uint32_t> (size_);
      size_ += room;
      data[(size_t) l.offset + l.size++] = w;
      return;
    }
    data[end] = w;
    l.size++;
  }

  // Keeps the first 'size' watches.
  void truncate (WatchSlice &l, uint32_t size) {
    assert (size <= l.size);
    std::fill (data + l.offset + size, data + l.offset + l.size,
               free_watch);
    free_ += l.size - size;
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
        next += l.size;
      }
    std::free (data);
    data = fresh;
    size_ = capacity_ = live;
    free_ = 0;
  }

  void clear () { size_ = free_ = 0; }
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

  // Packs the pool if more than 'percent' of it is free slots.  Not while
  // a list is being walked.
  void compact (unsigned percent = 0) {
    if (pool_.free_slots () * 100 <= pool_.size () * percent &&
        (percent || !pool_.free_slots ()))
      return;
    pool_.compact (lits);
  }
};

} // namespace miniqu

#endif
