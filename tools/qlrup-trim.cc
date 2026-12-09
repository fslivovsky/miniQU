// qlrup-trim: backward trimming of QLRUP proofs (miniQU proof format).
//
// Usage: qlrup-trim [--binary|--text] [--keep-ids|--renumber] [--quiet]
//                   [--formula FILE.qcir] INPUT OUTPUT
//
// The tool is purely syntactic.  Pass 1 reads the proof, remembers for every
// original / derived step only (id, kind, antecedents as step indices) and
// finds the first derived step without literals (the conclusion).  A backward
// sweep marks everything the conclusion depends on.  Pass 2 streams the input a
// second time and writes the marked steps, each followed by a deletion step for
// the antecedents that it uses for the last time.  Literals are never kept in
// memory.
//
// Lazy expansion (doc/proof-format.md, "Instantiation").  An instance (i) is
// treated like a derived step whose one antecedent is its premise.  Extension
// steps (x) are all kept: which copies an instance or another copy needs can
// only be told by computing images, and they are few.  An assignment (e) is
// kept if an extension step or a kept instance refers to it, i.e. comes before
// the next assignment.
//
// With --formula FILE.qcir the extension steps are trimmed as well.  The tool
// then computes the images of gates under the assignments as a checker does
// (always by folding the inputs and looking the result up among the copies),
// and records which extension steps each computation used: the copies of
// variables that were found, and the copies of gates that a folded gate turned
// out to be.  An extension step is kept if a kept constraint mentions its
// variable, if a kept instance used it, or if a kept extension step used it.
// Removing the others cannot change a computation that is kept: a lookup that
// found nothing still finds nothing.  If something does not go as expected, all
// extension steps are kept.
//
// Identifier reuse: pass 1 keeps a hash table id -> index of the live step
// defining it; derived steps resolve their antecedents through it at the moment
// they are read (i.e. to the most recent earlier definition), a definition
// overwrites the entry and a deletion of the input removes it.  Antecedents are
// stored as step indices, so later reuse of an id is harmless.

#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <stdexcept>
#include <algorithm>
#include <string>
#include <unordered_map>
#include <vector>

#include <unistd.h>

namespace {

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;

const char MAGIC[8] = {'Q', 'L', 'R', 'U', 'P', 'b', '1', '\n'};
const u64 MAX_ID = (u64(1) << 62);   // ids and gate numbers must be below this
const u64 MAX_VAR = (u64(1) << 62);  // literal magnitudes must be below this

struct ParseError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

// ---------------------------------------------------------------- input ----

class Input {
 public:
  explicit Input(const std::string& path) : buf_(1 << 20) {
    f_ = fopen(path.c_str(), "rb");
    if (!f_) throw std::runtime_error("cannot open '" + path + "': " + strerror(errno));
  }
  ~Input() {
    if (f_) fclose(f_);
  }
  Input(const Input&) = delete;
  Input& operator=(const Input&) = delete;

  int get() {
    if (pos_ == len_ && !refill()) return -1;
    return buf_[pos_++];
  }
  int peek() {
    if (pos_ == len_ && !refill()) return -1;
    return buf_[pos_];
  }
  u64 offset() const { return base_ + pos_; }

 private:
  bool refill() {
    base_ += len_;
    pos_ = len_ = 0;
    len_ = fread(buf_.data(), 1, buf_.size(), f_);
    if (len_ == 0) {
      if (ferror(f_)) throw std::runtime_error("read error");
      return false;
    }
    return true;
  }
  FILE* f_ = nullptr;
  std::vector<unsigned char> buf_;
  size_t pos_ = 0, len_ = 0;
  u64 base_ = 0;
};

enum Kind : u8 { ORIG = 0, DER = 1, DEL = 2, ASSIGN = 3, EXT = 4, INST = 5 };

struct Step {
  Kind kind = ORIG;
  u64 id = 0;
  int term = 0;  // 0 clause, 1 term
  u64 gate = 0;  // ORIG: the gate; EXT: the new variable
  u64 base = 0;  // EXT
  std::vector<i64> lits;
  std::vector<u64> ants;  // antecedents for DER, the premise for INST, identifiers for DEL
};

class Parser {
 public:
  Parser(const std::string& path, bool binary) : in_(path), binary_(binary) {
    if (binary_) {
      for (int i = 0; i < 8; i++)
        if (in_.get() != (unsigned char)MAGIC[i]) fail("bad binary header");
    }
  }

  // Returns false at a clean end of file.
  bool next(Step& s) { return binary_ ? nextBinary(s) : nextText(s); }

  u64 offset() const { return in_.offset(); }

 private:
  Input in_;
  bool binary_;
  u64 line_ = 1;
  u64 stepOff_ = 0;

  [[noreturn]] void fail(const std::string& msg) {
    std::string m = "parse error at byte offset " + std::to_string(in_.offset());
    if (!binary_) m += " (line " + std::to_string(line_) + ")";
    m += ": " + msg;
    if (stepOff_ || !binary_) m += " [step starting at byte " + std::to_string(stepOff_) + "]";
    throw ParseError(m);
  }

  // ---- binary ----
  u64 varint() {
    u64 v = 0;
    int shift = 0;
    for (;;) {
      int c = in_.get();
      if (c < 0) fail("unexpected end of file (truncated proof)");
      if (shift == 63 && (c & 0x7f) > 1) fail("number overflows 64 bits");
      v |= u64(c & 0x7f) << shift;
      if (!(c & 0x80)) return v;
      shift += 7;
      if (shift > 63) fail("number overflows 64 bits");
    }
  }
  u64 binId() {
    u64 v = varint();
    if (v == 0) fail("zero identifier");
    if (v >= MAX_ID) fail("identifier too large");
    return v;
  }
  void binLits(std::vector<i64>& lits) {
    for (;;) {
      u64 v = varint();
      if (v == 0) return;
      if (v == 1) fail("invalid literal encoding (variable 0)");
      if ((v >> 1) >= MAX_VAR) fail("literal too large");
      i64 m = (i64)(v >> 1);
      lits.push_back((v & 1) ? -m : m);
    }
  }
  void binIds(std::vector<u64>& ids) {
    for (;;) {
      u64 v = varint();
      if (v == 0) return;
      if (v >= MAX_ID) fail("identifier too large");
      ids.push_back(v);
    }
  }
  bool nextBinary(Step& s) {
    s.lits.clear();
    s.ants.clear();
    stepOff_ = in_.offset();
    int c = in_.get();
    if (c < 0) return false;
    if (c == 'o' || c == 'a') {
      s.kind = c == 'o' ? ORIG : DER;
      s.id = binId();
      u64 t = varint();
      if (t > 1) fail("invalid constraint type (expected 0 or 1)");
      s.term = (int)t;
      s.gate = 0;
      if (c == 'o') {
        s.gate = varint();
        if (s.gate >= MAX_ID) fail("gate number too large");
      }
      binLits(s.lits);
      if (c == 'a') {
        binIds(s.ants);
        if (s.ants.empty()) fail("derived step without antecedents");
      }
    } else if (c == 'd') {
      s.kind = DEL;
      s.id = 0;
      binIds(s.ants);
    } else if (c == 'e') {
      s.kind = ASSIGN;
      s.id = 0;
      binLits(s.lits);
    } else if (c == 'x') {
      s.kind = EXT;
      s.id = 0;
      s.gate = varint();
      s.base = varint();
      if (s.gate >= MAX_VAR || s.base >= MAX_VAR) fail("variable too large");
      binLits(s.lits);
    } else if (c == 'i') {
      s.kind = INST;
      s.id = binId();
      u64 t = varint();
      if (t > 1) fail("invalid constraint type (expected 0 or 1)");
      s.term = (int)t;
      s.gate = 0;
      s.ants.push_back(binId());
      binLits(s.lits);
    } else {
      stepOff_ = in_.offset() - 1;
      fail(std::string("unknown step tag 0x") + hex(c));
    }
    return true;
  }
  static std::string hex(int c) {
    const char* d = "0123456789abcdef";
    std::string r;
    r += d[(c >> 4) & 15];
    r += d[c & 15];
    return r;
  }

  // ---- text ----
  static bool isBlank(int c) { return c == ' ' || c == '\t' || c == '\r'; }
  void skipBlanks() {
    while (isBlank(in_.peek())) in_.get();
  }
  // Reads a possibly signed integer token on the current line.
  // Returns magnitude and sets neg.
  u64 textNumber(bool allowNeg, bool& neg) {
    skipBlanks();
    int c = in_.peek();
    if (c < 0 || c == '\n') fail("unexpected end of line (missing 0 terminator?)");
    neg = false;
    if (c == '-') {
      if (!allowNeg) fail("unexpected '-'");
      neg = true;
      in_.get();
      c = in_.peek();
    }
    if (c < '0' || c > '9') fail("expected a number");
    u64 v = 0;
    while ((c = in_.peek()) >= '0' && c <= '9') {
      in_.get();
      u64 d = (u64)(c - '0');
      if (v > (UINT64_MAX - d) / 10) fail("number overflows 64 bits");
      v = v * 10 + d;
    }
    if (c >= 0 && c != '\n' && !isBlank(c)) fail("unexpected character in number");
    return v;
  }
  u64 textId(bool allowZero = false) {
    bool neg;
    u64 v = textNumber(false, neg);
    if (v == 0 && !allowZero) fail("zero identifier");
    if (v >= MAX_ID) fail("number too large");
    return v;
  }
  void textLits(std::vector<i64>& lits) {
    for (;;) {
      bool neg;
      u64 v = textNumber(true, neg);
      if (v == 0) {
        if (neg) fail("'-0' is not a valid literal");
        return;
      }
      if (v >= MAX_VAR) fail("literal too large");
      lits.push_back(neg ? -(i64)v : (i64)v);
    }
  }
  void textIds(std::vector<u64>& ids) {
    for (;;) {
      u64 v = textId(true);
      if (v == 0) return;
      ids.push_back(v);
    }
  }
  int textType() {
    skipBlanks();
    int c = in_.get();
    if (c != 'c' && c != 't') fail("expected constraint type 'c' or 't'");
    int n = in_.peek();
    if (n >= 0 && n != '\n' && !isBlank(n)) fail("expected constraint type 'c' or 't'");
    return c == 't';
  }
  void expectEol() {
    skipBlanks();
    int c = in_.get();
    if (c == '\n') {
      line_++;
      return;
    }
    if (c >= 0) fail("unexpected trailing characters after step");
  }
  bool nextText(Step& s) {
    s.lits.clear();
    s.ants.clear();
    for (;;) {
      int c = in_.peek();
      if (c < 0) return false;
      if (c == '\n') {
        in_.get();
        line_++;
      } else if (isBlank(c)) {
        in_.get();
      } else if (c == '#') {
        while ((c = in_.peek()) >= 0 && c != '\n') in_.get();
      } else {
        break;
      }
    }
    stepOff_ = in_.offset();
    int c = in_.peek();
    if (c == 'o' || c == 'd' || c == 'e' || c == 'x' || c == 'i') {
      in_.get();
      int n = in_.peek();
      if (n >= 0 && n != '\n' && !isBlank(n)) fail("unknown step type");
      if (c == 'e') {
        s.kind = ASSIGN;
        s.id = 0;
        textLits(s.lits);
      } else if (c == 'x') {
        s.kind = EXT;
        s.id = 0;
        s.gate = textId();
        s.base = textId();
        textLits(s.lits);
      } else if (c == 'i') {
        s.kind = INST;
        s.id = textId();
        s.term = textType();
        s.gate = 0;
        s.ants.push_back(textId());
        textLits(s.lits);
      } else if (c == 'o') {
        s.kind = ORIG;
        s.id = textId();
        s.term = textType();
        s.gate = textId(true);
        textLits(s.lits);
      } else {
        s.kind = DEL;
        s.id = 0;
        textIds(s.ants);
      }
    } else if (c >= '0' && c <= '9') {
      s.kind = DER;
      s.id = textId();
      s.term = textType();
      s.gate = 0;
      textLits(s.lits);
      textIds(s.ants);
      if (s.ants.empty()) fail("derived step without antecedents");
    } else {
      fail("unknown step type (expected 'o', 'd', 'e', 'x', 'i' or a number)");
    }
    expectEol();
    return true;
  }
};

// --------------------------------------------------------------- output ----

class Output {
 public:
  Output(const std::string& path, bool binary) : binary_(binary), buf_(1 << 20) {
    f_ = fopen(path.c_str(), "wb");
    if (!f_) throw std::runtime_error("cannot create '" + path + "': " + strerror(errno));
    if (binary_) write(MAGIC, 8);
  }
  ~Output() {
    if (f_) fclose(f_);
  }
  void close() {
    flush();
    if (fclose(f_) != 0) {
      f_ = nullptr;
      throw std::runtime_error("write error on output file");
    }
    f_ = nullptr;
  }
  u64 bytes() const { return total_ + n_; }

  void step(const Step& s, u64 id, const std::vector<u64>& antIds) {
    // antIds: output identifiers of the antecedents (DER only)
    if (binary_) {
      byte(s.kind == ORIG ? 'o' : 'a');
      varint(id);
      varint((u64)s.term);
      if (s.kind == ORIG) varint(s.gate);
      for (i64 l : s.lits) varint(l < 0 ? (u64(-l) << 1) | 1 : u64(l) << 1);
      varint(0);
      if (s.kind == DER) {
        for (u64 a : antIds) varint(a);
        varint(0);
      }
    } else {
      if (s.kind == ORIG) {
        byte('o');
        byte(' ');
        dec(id);
        byte(' ');
        byte(s.term ? 't' : 'c');
        byte(' ');
        dec(s.gate);
        byte(' ');
      } else {
        dec(id);
        byte(' ');
        byte(s.term ? 't' : 'c');
        byte(' ');
      }
      for (i64 l : s.lits) {
        if (l < 0) {
          byte('-');
          dec(u64(-l));
        } else {
          dec(u64(l));
        }
        byte(' ');
      }
      byte('0');
      if (s.kind == DER) {
        byte(' ');
        for (u64 a : antIds) {
          dec(a);
          byte(' ');
        }
        byte('0');
      }
      byte('\n');
    }
  }
  void lits(const std::vector<i64>& ls) {
    for (i64 l : ls) {
      if (binary_) {
        varint(l < 0 ? (u64(-l) << 1) | 1 : u64(l) << 1);
      } else {
        if (l < 0) {
          byte('-');
          dec(u64(-l));
        } else {
          dec(u64(l));
        }
        byte(' ');
      }
    }
    if (binary_) varint(0);
    else byte('0');
  }
  void num(u64 v) {
    if (binary_) varint(v);
    else {
      dec(v);
      byte(' ');
    }
  }
  void tag(char c) {
    byte(c);
    if (!binary_) byte(' ');
  }
  void eol() {
    if (!binary_) byte('\n');
  }
  void assignment(const Step& s) {
    tag('e');
    lits(s.lits);
    eol();
  }
  void extension(const Step& s) {
    tag('x');
    num(s.gate);
    num(s.base);
    lits(s.lits);
    eol();
  }
  void instance(const Step& s, u64 id, u64 premise) {
    tag('i');
    num(id);
    if (binary_) varint((u64)s.term);
    else {
      byte(s.term ? 't' : 'c');
      byte(' ');
    }
    num(premise);
    lits(s.lits);
    eol();
  }
  void deletion(const std::vector<u64>& ids) {
    if (binary_) {
      byte('d');
      for (u64 a : ids) varint(a);
      varint(0);
    } else {
      byte('d');
      byte(' ');
      for (u64 a : ids) {
        dec(a);
        byte(' ');
      }
      byte('0');
      byte('\n');
    }
  }

 private:
  bool binary_;
  FILE* f_ = nullptr;
  std::vector<char> buf_;
  size_t n_ = 0;
  u64 total_ = 0;

  void flush() {
    if (n_ && fwrite(buf_.data(), 1, n_, f_) != n_) throw std::runtime_error("write error on output file");
    total_ += n_;
    n_ = 0;
  }
  void write(const void* p, size_t k) {
    const char* c = (const char*)p;
    for (size_t i = 0; i < k; i++) byte(c[i]);
  }
  void byte(int c) {
    if (n_ + 32 > buf_.size()) flush();
    buf_[n_++] = (char)c;
  }
  void varint(u64 v) {
    if (n_ + 32 > buf_.size()) flush();
    while (v >= 0x80) {
      buf_[n_++] = (char)(v | 0x80);
      v >>= 7;
    }
    buf_[n_++] = (char)v;
  }
  void dec(u64 v) {
    if (n_ + 32 > buf_.size()) flush();
    char tmp[24];
    int k = 0;
    do {
      tmp[k++] = (char)('0' + v % 10);
      v /= 10;
    } while (v);
    while (k) buf_[n_++] = tmp[--k];
  }
};

// ---------------------------------------------------- id -> step index ----

// Open addressing hash table with linear probing and tombstones.
class IdMap {
 public:
  IdMap() { alloc(1 << 12); }
  void set(u64 id, u32 val) {
    if ((used_ + 1) * 2 > cap_) rehash();
    size_t i = find(id);
    if (keys_[i] == id) {
      vals_[i] = val;
      return;
    }
    // find returns the first tombstone or empty slot on a miss
    if (keys_[i] == EMPTY) used_++;
    keys_[i] = id;
    vals_[i] = val;
    live_++;
  }
  bool get(u64 id, u32& val) const {
    size_t i = find(id);
    if (keys_[i] != id) return false;
    val = vals_[i];
    return true;
  }
  void erase(u64 id) {
    size_t i = find(id);
    if (keys_[i] != id) return;
    keys_[i] = TOMB;
    live_--;
  }

 private:
  static constexpr u64 EMPTY = 0, TOMB = UINT64_MAX;
  std::vector<u64> keys_;
  std::vector<u32> vals_;
  size_t cap_ = 0, used_ = 0, live_ = 0;  // used_ = live + tombstones

  void alloc(size_t cap) {
    cap_ = cap;
    keys_.assign(cap, EMPTY);
    vals_.assign(cap, 0);
    used_ = live_ = 0;
  }
  size_t hash(u64 id) const {
    id *= 0x9E3779B97F4A7C15ull;
    return (size_t)(id >> 20) & (cap_ - 1);
  }
  // Slot holding id, else the first tombstone on the probe path, else the empty slot.
  size_t find(u64 id) const {
    size_t i = hash(id);
    size_t tomb = (size_t)-1;
    for (;;) {
      u64 k = keys_[i];
      if (k == id) return i;
      if (k == EMPTY) return tomb != (size_t)-1 ? tomb : i;
      if (k == TOMB && tomb == (size_t)-1) tomb = i;
      i = (i + 1) & (cap_ - 1);
    }
  }
  void rehash() {
    std::vector<u64> ok;
    std::vector<u32> ov;
    ok.swap(keys_);
    ov.swap(vals_);
    size_t ocap = cap_;
    size_t ncap = cap_;
    if (live_ * 4 > cap_) ncap = cap_ * 2;  // grow only when really full of live ids
    alloc(ncap);
    for (size_t i = 0; i < ocap; i++)
      if (ok[i] != EMPTY && ok[i] != TOMB) {
        size_t j = hash(ok[i]);
        while (keys_[j] != EMPTY) j = (j + 1) & (cap_ - 1);
        keys_[j] = ok[i];
        vals_[j] = ov[i];
        used_++;
        live_++;
      }
  }
};

// -------------------------------------------------------------- formula ----

// The QCIR file with the numbering of the proof: variables in the order of
// the quantifier statements, then gates in the order of their definitions;
// xor and ite are three gates each (doc/proof-format.md).
struct Formula {
  u64 n = 0;
  std::vector<u8> universal;  // per variable (1-based)
  std::vector<u8> isOr;       // per gate index
  std::vector<u64> start;     // inputs of gate i: inputs[start[i] .. start[i+1])
  std::vector<i64> inputs;
  u64 gates() const { return isOr.size(); }

  explicit Formula(const std::string& path) {
    FILE* f = fopen(path.c_str(), "rb");
    if (!f) throw std::runtime_error("cannot open '" + path + "': " + strerror(errno));
    std::string text;
    char buf[1 << 16];
    size_t k;
    while ((k = fread(buf, 1, sizeof buf, f)) > 0) text.append(buf, k);
    fclose(f);
    universal.push_back(0);
    start.push_back(0);
    std::unordered_map<std::string, u64> names;
    size_t pos = 0;
    while (pos < text.size()) {
      size_t end = text.find('\n', pos);
      if (end == std::string::npos) end = text.size();
      std::string line;
      for (size_t i = pos; i < end; i++)
        if (!isspace((unsigned char)text[i])) line += text[i];
      pos = end + 1;
      if (line.empty() || line[0] == '#') continue;
      size_t open = line.find('(');
      if (open == std::string::npos || line.back() != ')') throw std::runtime_error("formula: cannot parse '" + line + "'");
      std::string head = line.substr(0, open);
      std::vector<std::string> args;
      {
        std::string body = line.substr(open + 1, line.size() - open - 2), cur;
        for (char c : body) {
          if (c == ',') {
            args.push_back(cur);
            cur.clear();
          } else cur += c;
        }
        if (!body.empty()) args.push_back(cur);
      }
      std::string lower = head;
      for (char& c : lower) c = (char)tolower((unsigned char)c);
      const auto lit = [&](const std::string& a) -> i64 {
        const bool neg = !a.empty() && a[0] == '-';
        const auto it = names.find(neg ? a.substr(1) : a);
        if (it == names.end()) throw std::runtime_error("formula: '" + a + "' is not defined");
        return neg ? -(i64)it->second : (i64)it->second;
      };
      const auto gate = [&](bool disjunction, const std::vector<i64>& ins) -> i64 {
        isOr.push_back(disjunction);
        inputs.insert(inputs.end(), ins.begin(), ins.end());
        start.push_back(inputs.size());
        return (i64)(n + isOr.size());
      };
      if (lower == "exists" || lower == "forall" || lower == "free") {
        for (const std::string& a : args) {
          names[a] = ++n;
          universal.push_back(lower == "forall");
        }
      } else if (lower == "output") {
      } else {
        size_t eq = head.find('=');
        if (eq == std::string::npos) throw std::runtime_error("formula: cannot parse '" + line + "'");
        std::string name = head.substr(0, eq), kind = head.substr(eq + 1);
        for (char& c : kind) c = (char)tolower((unsigned char)c);
        std::vector<i64> ins;
        for (const std::string& a : args) ins.push_back(lit(a));
        i64 g;
        if (kind == "and" || kind == "or") g = gate(kind == "or", ins);
        else if (kind == "xor" && ins.size() == 2) {
          const i64 x = gate(false, {ins[0], -ins[1]}), y = gate(false, {-ins[0], ins[1]});
          g = gate(true, {x, y});
        } else if (kind == "ite" && ins.size() == 3) {
          const i64 x = gate(false, {ins[0], ins[1]}), y = gate(false, {-ins[0], ins[2]});
          g = gate(true, {x, y});
        } else throw std::runtime_error("formula: cannot parse '" + line + "'");
        names[name] = (u64)g;
      }
    }
  }
};

// ---------------------------------------------------------------- replay ----

// The images of gates under the current assignment, and which extension
// steps were used to compute them.
class Replay {
 public:
  struct Failure {};
  explicit Replay(const Formula& f)
      : f_(f), assigned_(f.n + 1, 0), value_(f.n + 1, 0), prefix_(f.n + 1, 0), stamp_(f.gates(), 0),
        tag_(f.gates(), 0), lit_(f.gates(), 0), hitsBegin_(f.gates(), 0), hitsEnd_(f.gates(), 0),
        seen_(f.gates(), 0) {}

  u32 extensions() const { return (u32)xVar_.size(); }

  void assign(const std::vector<i64>& lits) {
    cur_++;
    pool_.clear();
    term_ = !lits.empty() && !f_.universal[var(lits[0])];
    for (i64 l : lits) {
      const u64 v = var(l);
      assigned_[v] = cur_;
      value_[v] = l > 0;
    }
    u64 h = 1469598103934665603ull;
    for (u64 v = 1; v <= f_.n; v++) {
      if (assigned_[v] == cur_) h = (h ^ (2 * v + value_[v])) * 1099511628211ull;
      prefix_[v] = h;
    }
  }

  // Returns the index of the step; 'deps' are the extension steps it used.
  u32 extension(u64 v, u64 base, std::vector<u32>& deps) {
    deps.clear();
    if (!cur_) throw Failure{};
    const u32 x = (u32)xVar_.size();
    if (base >= 1 && base <= f_.n) {
      copies_[copyKey(base)] = x;
    } else if (base > f_.n && base <= f_.n + f_.gates()) {
      const u64 g = base - f_.n - 1;
      std::vector<u32> own;
      const Img im = fold(g, own, true);
      if (im.tag != DEF) throw Failure{};
      touched(g, own, deps);
      defs_[key_] = {x, (i64)v};
      setMemo(g, {LIT, (i64)v}, {x});
    } else throw Failure{};
    xVar_.push_back(v);
    return x;
  }

  // The extension steps used for the images of the literals.
  void instance(const std::vector<i64>& lits, std::vector<u32>& deps) {
    deps.clear();
    if (!cur_) throw Failure{};
    stampT_++;
    std::vector<u32> hits;
    for (i64 l : lits) {
      const Img im = image(l, hits);
      if (im.tag == UNKNOWN) throw Failure{};
      const u64 v = var(l);
      if (v > f_.n && v <= f_.n + f_.gates()) collect(v - f_.n - 1, hits);
    }
    finish(hits, deps);
  }

 private:
  enum : u8 { FALSE = 0, TRUE = 1, LIT = 2, UNKNOWN = 3, DEF = 4 };
  struct Img {
    u8 tag;
    i64 lit;
  };
  const Formula& f_;
  u32 cur_ = 0, stampT_ = 0;
  bool term_ = false;
  std::vector<u32> assigned_;
  std::vector<u8> value_;
  std::vector<u64> prefix_;
  std::vector<u32> stamp_;
  std::vector<u8> tag_;
  std::vector<i64> lit_;
  std::vector<u32> hitsBegin_, hitsEnd_, seen_;
  std::vector<u32> pool_;
  std::vector<u64> xVar_;
  std::unordered_map<u64, u32> copies_;
  struct Def {
    u32 x;
    i64 v;
  };
  std::unordered_map<std::string, Def> defs_;
  std::string key_;

  static u64 var(i64 l) { return (u64)(l < 0 ? -l : l); }
  u64 copyKey(u64 y) const {
    return (prefix_[y - 1] * 0x9E3779B97F4A7C15ull) ^ (y * 2 + term_);
  }
  void setMemo(u64 g, Img im, const std::vector<u32>& hits) {
    stamp_[g] = cur_;
    tag_[g] = im.tag;
    lit_[g] = im.lit;
    hitsBegin_[g] = (u32)pool_.size();
    pool_.insert(pool_.end(), hits.begin(), hits.end());
    hitsEnd_[g] = (u32)pool_.size();
  }

  // The image of a literal whose gate, if it is one, has been computed.
  Img image(i64 l, std::vector<u32>& hits) {
    const u64 v = var(l);
    Img im;
    if (v <= f_.n) {
      if (assigned_[v] == cur_) im = {(u8)(value_[v] ? TRUE : FALSE), 0};
      else {
        const auto it = copies_.find(copyKey(v));
        if (it == copies_.end()) im = {LIT, (i64)v};
        else {
          im = {LIT, (i64)xVar_[it->second]};
          hits.push_back(it->second);
        }
      }
    } else if (v > f_.n + f_.gates()) {
      im = {LIT, (i64)v};
    } else {
      const u64 g = v - f_.n - 1;
      if (stamp_[g] != cur_) compute(g);
      im = {tag_[g], lit_[g]};
    }
    if (l < 0) {
      if (im.tag == LIT) im.lit = -im.lit;
      else if (im.tag <= TRUE) im.tag ^= 1;
    }
    return im;
  }

  // Folds the gate; with 'declare' the result may be a definition without a
  // copy (left in 'key_'), otherwise that is unknown.
  Img fold(u64 g, std::vector<u32>& hits, bool declare) {
    for (u64 k = f_.start[g]; k < f_.start[g + 1]; k++) {
      const u64 v = var(f_.inputs[k]);
      if (v > f_.n && v <= f_.n + f_.gates() && stamp_[v - f_.n - 1] != cur_) compute(v - f_.n - 1);
    }
    const bool absorb = f_.isOr[g];
    std::vector<i64> ls;
    bool changed = false, absorbed = false, unknown = false;
    for (u64 k = f_.start[g]; k < f_.start[g + 1]; k++) {
      const i64 l = f_.inputs[k];
      const Img im = image(l, hits);
      if (im.tag == UNKNOWN) unknown = true;
      else if (im.tag <= TRUE) {
        changed = true;
        if ((im.tag == TRUE) == absorb) absorbed = true;
      } else {
        if (im.lit != l) changed = true;
        ls.push_back(im.lit);
      }
    }
    if (unknown) return {UNKNOWN, 0};
    if (!changed) return {LIT, (i64)(f_.n + 1 + g)};
    if (absorbed) return {(u8)(absorb ? TRUE : FALSE), 0};
    std::sort(ls.begin(), ls.end());
    ls.erase(std::unique(ls.begin(), ls.end()), ls.end());
    std::vector<i64> mags = ls;
    for (i64& m : mags) m = m < 0 ? -m : m;
    std::sort(mags.begin(), mags.end());
    for (size_t i = 1; i < mags.size(); i++)
      if (mags[i] == mags[i - 1]) return {(u8)(absorb ? TRUE : FALSE), 0};
    if (ls.empty()) return {(u8)(absorb ? FALSE : TRUE), 0};
    if (ls.size() == 1) return {LIT, ls[0]};
    key_.assign(1, absorb ? 'o' : 'a');
    key_.append((const char*)ls.data(), ls.size() * sizeof(i64));
    if (declare) return {DEF, 0};
    const auto it = defs_.find(key_);
    if (it == defs_.end()) return {UNKNOWN, 0};
    hits.push_back(it->second.x);
    return {LIT, it->second.v};
  }

  void compute(u64 root) {
    std::vector<u64> stack = {root};
    std::vector<u32> hits;
    while (!stack.empty()) {
      const u64 g = stack.back();
      if (stamp_[g] == cur_) {
        stack.pop_back();
        continue;
      }
      bool ready = true;
      for (u64 k = f_.start[g]; k < f_.start[g + 1]; k++) {
        const u64 v = var(f_.inputs[k]);
        if (v > f_.n && v <= f_.n + f_.gates() && stamp_[v - f_.n - 1] != cur_) {
          stack.push_back(v - f_.n - 1);
          ready = false;
        }
      }
      if (!ready) continue;
      stack.pop_back();
      hits.clear();
      const Img im = fold(g, hits, false);
      setMemo(g, im, hits);
    }
  }

  // Adds what the gate and the gates below it used.
  void collect(u64 root, std::vector<u32>& hits) {
    std::vector<u64> stack = {root};
    while (!stack.empty()) {
      const u64 g = stack.back();
      stack.pop_back();
      if (seen_[g] == stampT_ || stamp_[g] != cur_) continue;
      seen_[g] = stampT_;
      hits.insert(hits.end(), pool_.begin() + hitsBegin_[g], pool_.begin() + hitsEnd_[g]);
      // A gate that is its own image has nothing below it that changed.
      if (tag_[g] == LIT && lit_[g] == (i64)(f_.n + 1 + g)) continue;
      for (u64 k = f_.start[g]; k < f_.start[g + 1]; k++) {
        const u64 v = var(f_.inputs[k]);
        if (v > f_.n && v <= f_.n + f_.gates()) stack.push_back(v - f_.n - 1);
      }
    }
  }
  void touched(u64 g, const std::vector<u32>& own, std::vector<u32>& deps) {
    stampT_++;
    std::vector<u32> hits = own;
    for (u64 k = f_.start[g]; k < f_.start[g + 1]; k++) {
      const u64 v = var(f_.inputs[k]);
      if (v > f_.n && v <= f_.n + f_.gates()) collect(v - f_.n - 1, hits);
    }
    finish(hits, deps);
  }
  static void finish(std::vector<u32>& hits, std::vector<u32>& deps) {
    std::sort(hits.begin(), hits.end());
    hits.erase(std::unique(hits.begin(), hits.end()), hits.end());
    deps = hits;
  }
};

// ----------------------------------------------------------------- main ----

[[noreturn]] void usage(int code) {
  fprintf(stderr,
          "usage: qlrup-trim [--binary|--text] [--keep-ids|--renumber] [--quiet]\n"
          "                  [--formula FILE.qcir] INPUT OUTPUT\n"
          "  Backward-trims a QLRUP proof: keeps only the steps the first empty derived\n"
          "  constraint depends on and inserts deletion steps after last uses.\n"
          "  With --formula the extension steps of lazy expansion are trimmed as well.\n");
  exit(code);
}

bool detectBinary(const std::string& path) {
  FILE* f = fopen(path.c_str(), "rb");
  if (!f) throw std::runtime_error("cannot open '" + path + "': " + strerror(errno));
  char h[8];
  size_t n = fread(h, 1, 8, f);
  fclose(f);
  return n == 8 && memcmp(h, MAGIC, 8) == 0;
}

int run(int argc, char** argv) {
  int outFmt = -1;  // -1 same as input, 0 text, 1 binary
  bool renumber = false, quiet = false;
  std::vector<std::string> files;
  std::string formulaPath;
  for (int i = 1; i < argc; i++) {
    std::string a = argv[i];
    if (a == "--formula" && i + 1 < argc) formulaPath = argv[++i];
    else if (a == "--binary") outFmt = 1;
    else if (a == "--text") outFmt = 0;
    else if (a == "--keep-ids") renumber = false;
    else if (a == "--renumber") renumber = true;
    else if (a == "--quiet") quiet = true;
    else if (a == "-h" || a == "--help") usage(0);
    else if (a.size() > 1 && a[0] == '-') {
      fprintf(stderr, "qlrup-trim: unknown option '%s'\n", a.c_str());
      usage(2);
    } else files.push_back(a);
  }
  if (files.size() != 2) usage(2);
  const std::string& inPath = files[0];
  const std::string& outPath = files[1];

  bool inBinary = detectBinary(inPath);
  bool outBinary = outFmt < 0 ? inBinary : outFmt == 1;

  // ---- pass 1 ----
  std::vector<u64> ids;        // identifier of step i
  std::vector<u8> flags;       // bit0: derived, bit1: marked
  std::vector<u64> antStart;   // antecedents of step i: ants[antStart[i] .. antStart[i+1])
  std::vector<u32> ants;       // antecedents as step indices
  antStart.push_back(0);
  IdMap map;
  u64 nOrig = 0, nDer = 0, nDel = 0, litsRead = 0, antsRead = 0;
  u64 nAssign = 0, nExt = 0, nInst = 0, keptAssign = 0, keptInst = 0;
  u64 conclusion = UINT64_MAX;
  std::vector<u8> keepAssign;                     // per assignment step, in order
  std::vector<std::pair<u32, u32>> instAssign;  // instance (step index) and its assignment
  {
    Parser p(inPath, inBinary);
    Step s;
    while (p.next(s)) {
      if (s.kind == DEL) {
        nDel++;
        for (u64 d : s.ants) map.erase(d);
        continue;
      }
      if (s.kind == ASSIGN) {
        nAssign++;
        keepAssign.push_back(0);
        continue;
      }
      if (s.kind == EXT) {
        nExt++;
        if (!keepAssign.empty()) keepAssign.back() = 1;
        continue;
      }
      if (ids.size() >= 0xFFFFFFF0ull) throw std::runtime_error("too many steps (more than 2^32)");
      u32 idx = (u32)ids.size();
      if (s.kind == INST) {
        if (keepAssign.empty())
          throw ParseError("error at byte offset " + std::to_string(p.offset()) + ": instance " +
                           std::to_string(s.id) + " without an assignment");
        instAssign.push_back({idx, (u32)(keepAssign.size() - 1)});
      }
      if (s.kind == DER || s.kind == INST) {
        if (s.kind == DER) nDer++;
        else nInst++;
        for (u64 a : s.ants) {
          u32 r;
          if (!map.get(a, r)) {
            throw ParseError("error at byte offset " + std::to_string(p.offset()) + ": step " + std::to_string(s.id) +
                             " uses antecedent " + std::to_string(a) + " which is not defined (or already deleted)");
          }
          ants.push_back(r);
        }
        antsRead += s.ants.size();
      } else {
        nOrig++;
      }
      litsRead += s.lits.size();
      ids.push_back(s.id);
      flags.push_back(s.kind == ORIG ? 0 : 1);
      antStart.push_back(ants.size());
      map.set(s.id, idx);
      if (s.kind != ORIG && s.lits.empty()) {
        conclusion = idx;
        break;
      }
    }
  }
  if (conclusion == UINT64_MAX) {
    fprintf(stderr, "qlrup-trim: error: proof contains no conclusion (no derived constraint without literals)\n");
    return 1;
  }
  u64 nSteps = ids.size();

  // ---- marking ----
  flags[conclusion] |= 2;
  u64 keptOrig = 0, keptDer = 0, litsKept = 0, antsKept = 0;
  for (u64 i = conclusion + 1; i-- > 0;) {
    if (!(flags[i] & 2)) continue;
    if (flags[i] & 1)
      for (u64 k = antStart[i]; k < antStart[i + 1]; k++) flags[ants[k]] |= 2;
  }
  // ---- the extension steps that are needed (--formula) ----
  std::vector<u8> keepExt;  // per extension step, in order; empty: keep all
  u64 keptExt = nExt;
  if (!formulaPath.empty() && nExt) {
    try {
      const Formula formula(formulaPath);
      Replay replay(formula);
      std::vector<u8> keep;
      std::vector<u64> depStart = {0};
      std::vector<u32> depList, deps;
      std::vector<u32> extAssign;
      std::unordered_map<u64, u32> extOf;                 // variable -> extension step
      std::unordered_map<u64, std::vector<i64>> outputs;  // clauses of the output, by id
      const u64 firstExt = formula.n + formula.gates() + 1;
      const auto mention = [&](u64 v) {
        if (v < firstExt) return;
        const auto it = extOf.find(v);
        if (it != extOf.end()) keep[it->second] = 1;
      };
      Parser p(inPath, inBinary);
      Step s;
      u64 idx = 0;
      u32 assign = 0;
      while (idx <= conclusion && p.next(s)) {
        if (s.kind == DEL) {
          for (u64 d : s.ants) outputs.erase(d);
          continue;
        }
        if (s.kind == ASSIGN) {
          for (i64 l : s.lits)
            if (l == 0 || (u64)(l < 0 ? -l : l) > formula.n) throw Replay::Failure{};
          replay.assign(s.lits);
          assign++;
          continue;
        }
        if (s.kind == EXT) {
          if (!assign) throw Replay::Failure{};
          const u32 x = replay.extension(s.gate, s.base, deps);
          extOf[s.gate] = x;
          keep.push_back(0);
          extAssign.push_back(assign - 1);
          depList.insert(depList.end(), deps.begin(), deps.end());
          depStart.push_back(depList.size());
          continue;
        }
        const u64 i = idx++;
        if (s.kind == ORIG && s.gate == 0) outputs[s.id] = s.lits;
        if (!(flags[i] & 2)) continue;
        if (s.kind == ORIG) mention(s.gate);
        for (i64 l : s.lits) mention((u64)(l < 0 ? -l : l));
        if (s.kind == INST) {
          const auto it = outputs.find(s.ants[0]);
          if (it == outputs.end()) throw Replay::Failure{};
          replay.instance(it->second, deps);
          for (u32 d : deps) keep[d] = 1;
        }
      }
      // An extension step only uses earlier ones.
      for (u64 x = keep.size(); x-- > 0;)
        if (keep[x])
          for (u64 k = depStart[x]; k < depStart[x + 1]; k++) keep[depList[k]] = 1;
      // The assignments that are still referred to.
      std::fill(keepAssign.begin(), keepAssign.end(), 0);
      keptExt = 0;
      for (u64 x = 0; x < keep.size(); x++)
        if (keep[x]) {
          keepAssign[extAssign[x]] = 1;
          keptExt++;
        }
      keepExt.swap(keep);
    } catch (const Replay::Failure&) {
      if (!quiet) fprintf(stderr, "qlrup-trim: the expansion steps are not as expected; all extension steps are kept\n");
      keepExt.clear();
      keptExt = nExt;
    }
  }
  for (const auto& [inst, assign] : instAssign)
    if (flags[inst] & 2) keepAssign[assign] = 1;
  std::vector<u32> lastUse(nSteps, UINT32_MAX);
  for (u64 i = 0; i <= conclusion; i++)
    if ((flags[i] & 3) == 3)
      for (u64 k = antStart[i]; k < antStart[i + 1]; k++) lastUse[ants[k]] = (u32)i;
  std::vector<u32> newId;
  if (renumber) newId.assign(nSteps, 0);

  // ---- pass 2 ----
  std::string tmpPath = outPath + ".tmp" + std::to_string((long)getpid());
  u64 outBytes = 0, nDelWritten = 0, delIdsWritten = 0;
  try {
    Output out(tmpPath, outBinary);
    Parser p(inPath, inBinary);
    Step s;
    std::vector<u64> antIds, delIds;
    u64 idx = 0, counter = 0, assign = 0, ext = 0;
    while (idx <= conclusion && p.next(s)) {
      if (s.kind == DEL) continue;
      if (s.kind == ASSIGN) {
        if (keepAssign[assign++]) {
          out.assignment(s);
          keptAssign++;
          litsKept += s.lits.size();
        }
        continue;
      }
      if (s.kind == EXT) {
        if (keepExt.empty() || keepExt[ext]) {
          out.extension(s);
          litsKept += s.lits.size();
        }
        ext++;
        continue;
      }
      if (s.id != ids[idx]) throw std::runtime_error("input file changed between passes");
      u64 i = idx++;
      if (!(flags[i] & 2)) continue;
      u64 oid = renumber ? ++counter : s.id;
      if (renumber) newId[i] = (u32)oid;
      antIds.clear();
      delIds.clear();
      if (s.kind == DER || s.kind == INST) {
        for (u64 k = antStart[i]; k < antStart[i + 1]; k++) {
          u32 a = ants[k];
          antIds.push_back(renumber ? newId[a] : ids[a]);
          if (lastUse[a] == (u32)i) {
            lastUse[a] = UINT32_MAX;  // list each id once
            delIds.push_back(antIds.back());
          }
        }
        if (s.kind == DER) keptDer++;
        else keptInst++;
        antsKept += antIds.size();
      } else {
        keptOrig++;
      }
      litsKept += s.lits.size();
      if (s.kind == INST) out.instance(s, oid, antIds[0]);
      else out.step(s, oid, antIds);
      // No deletion after the conclusion: the proof ends there.
      if (!delIds.empty() && i != conclusion) {
        out.deletion(delIds);
        nDelWritten++;
        delIdsWritten += delIds.size();
      }
    }
    if (idx <= conclusion) throw std::runtime_error("input file changed between passes");
    out.close();
    outBytes = out.bytes();
  } catch (...) {
    unlink(tmpPath.c_str());
    throw;
  }
  if (rename(tmpPath.c_str(), outPath.c_str()) != 0) {
    std::string e = strerror(errno);
    unlink(tmpPath.c_str());
    throw std::runtime_error("cannot rename temporary file to '" + outPath + "': " + e);
  }

  if (!quiet) {
    u64 inBytes = 0;
    try {
      inBytes = std::filesystem::file_size(inPath);
    } catch (...) {
    }
    fprintf(stderr, "qlrup-trim: input  %s, output %s%s\n", inBinary ? "binary" : "text", outBinary ? "binary" : "text",
            renumber ? ", renumbered" : ", ids kept");
    fprintf(stderr, "  steps read (up to conclusion): original %llu, derived %llu (input deletion steps ignored: %llu)\n",
            (unsigned long long)nOrig, (unsigned long long)nDer, (unsigned long long)nDel);
    fprintf(stderr, "  steps kept:                    original %llu, derived %llu (%.2f%% of %llu)\n",
            (unsigned long long)keptOrig, (unsigned long long)keptDer,
            nSteps ? 100.0 * double(keptOrig + keptDer) / double(nSteps) : 0.0, (unsigned long long)nSteps);
    if (nAssign || nExt || nInst)
      fprintf(stderr, "  expansion: assignments %llu of %llu kept, extension steps %llu of %llu kept, instances %llu of %llu kept\n",
              (unsigned long long)keptAssign, (unsigned long long)nAssign, (unsigned long long)keptExt,
              (unsigned long long)nExt,
              (unsigned long long)keptInst, (unsigned long long)nInst);
    fprintf(stderr, "  literals:       read %llu, written %llu\n", (unsigned long long)litsRead,
            (unsigned long long)litsKept);
    fprintf(stderr, "  antecedent ids: read %llu, written %llu\n", (unsigned long long)antsRead,
            (unsigned long long)antsKept);
    fprintf(stderr, "  deletion steps written: %llu (%llu ids)\n", (unsigned long long)nDelWritten,
            (unsigned long long)delIdsWritten);
    fprintf(stderr, "  size: input %llu bytes, output %llu bytes\n", (unsigned long long)inBytes,
            (unsigned long long)outBytes);
  }
  return 0;
}

}  // namespace

int main(int argc, char** argv) {
  try {
    return run(argc, argv);
  } catch (const std::exception& e) {
    fprintf(stderr, "qlrup-trim: %s\n", e.what());
    return 1;
  }
}
