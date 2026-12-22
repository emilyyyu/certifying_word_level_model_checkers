// btor2abc.cpp - Bit-blaster (BTOR2 -> AIGER) and witness lifter (AIGER witness -> BTOR2)
// for certifying word-level hardware model checking with ABC and Cerbtora.
//
// Subcommands:
//   btor2abc bitblast <model.btor2> <out.aig> <out.map>
//   btor2abc lift     <model.btor2> <model.map> <witness.aig> <out_witness.btor2>
//   btor2abc lift-cex <model.btor2> <model.map> <cex.txt> <out_trace.btor2>

#include <algorithm>
#include <cassert>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

[[noreturn]] void die(const std::string &msg) {
  std::cerr << "btor2abc error: " << msg << "\n";
  std::exit(1);
}

// ============================================================================
// Minimal BTOR2 Parser (zero external dependencies)
// ============================================================================

struct BtorSort {
  int64_t id = 0;
  bool is_array = false;
  uint32_t width = 0;          // for bitvec
  int64_t index_sort = 0;      // for array
  int64_t elem_sort = 0;       // for array
};

struct BtorLine {
  int64_t id = 0;
  std::string tag;
  int64_t sort_id = 0;
  std::vector<int64_t> args;   // node IDs (possibly negative) or uext/sext/slice params
  std::string constant;        // for const / constd / consth
  std::string symbol;          // optional symbol
  std::string raw_line;        // original line (for verbatim copy)
};

struct BtorModel {
  std::vector<BtorLine> lines;
  std::unordered_map<int64_t, BtorSort> sorts;
  std::unordered_map<int64_t, size_t> id_to_idx;
  std::vector<int64_t> inputs;
  std::vector<int64_t> states;
  std::unordered_map<int64_t, int64_t> init_of; // state_id -> init_expr_id
  std::unordered_map<int64_t, int64_t> next_of; // state_id -> next_expr_id
  std::vector<int64_t> bads;
  std::vector<int64_t> constraints;
  int64_t max_id = 0;

  uint32_t bv_width(int64_t sort_id) const {
    auto it = sorts.find(sort_id);
    if (it == sorts.end() || it->second.is_array)
      die("expected bitvec sort for sort id " + std::to_string(sort_id));
    return it->second.width;
  }

  const BtorLine &line_of(int64_t id) const {
    auto it = id_to_idx.find(std::abs(id));
    if (it == id_to_idx.end())
      die("unknown BTOR2 node id " + std::to_string(id));
    return lines[it->second];
  }
};

static bool is_unary_tag(const std::string &t) {
  return t == "not" || t == "neg" || t == "inc" || t == "dec" ||
         t == "redand" || t == "redor" || t == "redxor";
}

static bool is_binary_tag(const std::string &t) {
  return t == "add" || t == "sub" || t == "mul" || t == "udiv" || t == "urem" ||
         t == "sdiv" || t == "srem" || t == "smod" || t == "and" || t == "or" ||
         t == "xor" || t == "nand" || t == "nor" || t == "xnor" || t == "iff" ||
         t == "implies" || t == "eq" || t == "neq" || t == "ult" || t == "ulte" ||
         t == "ugt" || t == "ugte" || t == "slt" || t == "slte" || t == "sgt" ||
         t == "sgte" || t == "sll" || t == "srl" || t == "sra" || t == "rol" ||
         t == "ror" || t == "concat" || t == "uaddo" || t == "saddo" ||
         t == "usubo" || t == "ssubo" || t == "umulo" || t == "smulo" ||
         t == "sdivo" || t == "read";
}

static BtorModel parse_btor2_file(const std::string &path) {
  std::ifstream in(path);
  if (!in) die("cannot open BTOR2 file: " + path);
  BtorModel m;
  std::string raw;
  while (std::getline(in, raw)) {
    std::string trimmed = raw;
    auto semi = trimmed.find(';');
    if (semi != std::string::npos) trimmed = trimmed.substr(0, semi);
    std::istringstream iss(trimmed);
    std::vector<std::string> tok;
    std::string w;
    while (iss >> w) tok.push_back(w);
    if (tok.empty()) continue;

    BtorLine l;
    l.id = std::stoll(tok[0]);
    l.tag = tok[1];
    l.raw_line = raw;
    if (l.id > m.max_id) m.max_id = l.id;

    if (l.tag == "sort") {
      BtorSort s;
      s.id = l.id;
      if (tok[2] == "bitvec") {
        s.is_array = false;
        s.width = static_cast<uint32_t>(std::stoul(tok[3]));
      } else if (tok[2] == "array") {
        s.is_array = true;
        s.index_sort = std::stoll(tok[3]);
        s.elem_sort = std::stoll(tok[4]);
      } else {
        die("unsupported sort kind: " + tok[2]);
      }
      m.sorts[s.id] = s;
    } else if (l.tag == "input" || l.tag == "state") {
      l.sort_id = std::stoll(tok[2]);
      if (tok.size() >= 4) l.symbol = tok[3];
      if (l.tag == "input") m.inputs.push_back(l.id);
      else m.states.push_back(l.id);
    } else if (l.tag == "zero" || l.tag == "one" || l.tag == "ones") {
      l.sort_id = std::stoll(tok[2]);
      if (tok.size() >= 4) l.symbol = tok[3];
    } else if (l.tag == "const" || l.tag == "constd" || l.tag == "consth") {
      l.sort_id = std::stoll(tok[2]);
      l.constant = tok[3];
      if (tok.size() >= 5) l.symbol = tok[4];
    } else if (l.tag == "init" || l.tag == "next") {
      l.sort_id = std::stoll(tok[2]);
      l.args.push_back(std::stoll(tok[3]));
      l.args.push_back(std::stoll(tok[4]));
      if (tok.size() >= 6) l.symbol = tok[5];
      if (l.tag == "init") m.init_of[l.args[0]] = l.args[1];
      else m.next_of[l.args[0]] = l.args[1];
    } else if (l.tag == "bad" || l.tag == "constraint" || l.tag == "output") {
      l.args.push_back(std::stoll(tok[2]));
      if (tok.size() >= 4) l.symbol = tok[3];
      if (l.tag == "bad") m.bads.push_back(l.args[0]);
      else if (l.tag == "constraint") m.constraints.push_back(l.args[0]);
    } else if (l.tag == "fair" || l.tag == "justice") {
      die("liveness tag not supported: " + l.tag);
    } else if (l.tag == "slice") {
      l.sort_id = std::stoll(tok[2]);
      l.args.push_back(std::stoll(tok[3]));
      l.args.push_back(std::stoll(tok[4])); // upper
      l.args.push_back(std::stoll(tok[5])); // lower
      if (tok.size() >= 7) l.symbol = tok[6];
    } else if (l.tag == "uext" || l.tag == "sext") {
      l.sort_id = std::stoll(tok[2]);
      l.args.push_back(std::stoll(tok[3]));
      l.args.push_back(std::stoll(tok[4])); // ext width
      if (tok.size() >= 6) l.symbol = tok[5];
    } else if (is_unary_tag(l.tag)) {
      l.sort_id = std::stoll(tok[2]);
      l.args.push_back(std::stoll(tok[3]));
      if (tok.size() >= 5) l.symbol = tok[4];
    } else if (is_binary_tag(l.tag)) {
      l.sort_id = std::stoll(tok[2]);
      l.args.push_back(std::stoll(tok[3]));
      l.args.push_back(std::stoll(tok[4]));
      if (tok.size() >= 6) l.symbol = tok[5];
    } else if (l.tag == "ite" || l.tag == "write") {
      l.sort_id = std::stoll(tok[2]);
      l.args.push_back(std::stoll(tok[3]));
      l.args.push_back(std::stoll(tok[4]));
      l.args.push_back(std::stoll(tok[5]));
      if (tok.size() >= 7) l.symbol = tok[6];
    } else {
      die("unsupported BTOR2 tag: " + l.tag);
    }

    m.id_to_idx[l.id] = m.lines.size();
    m.lines.push_back(std::move(l));
  }
  return m;
}

// ============================================================================
// Structural-Hashed AIG Builder + Binary AIGER Writer/Reader
// ============================================================================

struct AigBuilder {
  // Variable 0 is const 0 (lit 0 = false, lit 1 = true).
  // Variables 1..n_inputs are PIs.
  // Variables (n_inputs+1)..(n_inputs+n_latches) are latches (all init 0).
  // Remaining variables are AND gates.
  // During construction, we allocate variable indices sequentially in two phases:
  // we allow arbitrary var IDs during building and reindex cleanly to standard
  // binary AIGER topological order on write!
  struct Gate {
    uint32_t rhs0;
    uint32_t rhs1;
  };

  uint32_t next_var = 1;
  std::vector<uint32_t> pi_vars;
  std::vector<uint32_t> latch_vars;
  std::vector<uint32_t> latch_nexts; // parallel to latch_vars
  std::unordered_map<uint32_t, Gate> gates;
  std::unordered_map<uint64_t, uint32_t> strash;

  static uint32_t lit_not(uint32_t l) { return l ^ 1u; }
  static bool is_const(uint32_t l) { return l <= 1u; }

  uint32_t new_pi() {
    uint32_t v = next_var++;
    pi_vars.push_back(v);
    return v << 1;
  }

  uint32_t new_latch() {
    uint32_t v = next_var++;
    latch_vars.push_back(v);
    latch_nexts.push_back(0);
    return v << 1;
  }

  void set_latch_next(uint32_t latch_lit, uint32_t next_lit) {
    uint32_t v = latch_lit >> 1;
    for (size_t i = 0; i < latch_vars.size(); ++i) {
      if (latch_vars[i] == v) {
        latch_nexts[i] = next_lit;
        return;
      }
    }
    die("set_latch_next: unknown latch");
  }

  uint32_t mk_and(uint32_t a, uint32_t b) {
    if (a == 0 || b == 0) return 0;
    if (a == 1) return b;
    if (b == 1) return a;
    if (a == b) return a;
    if (a == (b ^ 1u)) return 0;
    if (a > b) std::swap(a, b);
    uint64_t key = (static_cast<uint64_t>(a) << 32) | b;
    auto it = strash.find(key);
    if (it != strash.end()) return it->second;
    uint32_t v = next_var++;
    gates[v] = {a, b};
    uint32_t res = v << 1;
    strash[key] = res;
    return res;
  }

  uint32_t mk_or(uint32_t a, uint32_t b) {
    return lit_not(mk_and(lit_not(a), lit_not(b)));
  }

  uint32_t mk_xor(uint32_t a, uint32_t b) {
    if (a == 0) return b;
    if (b == 0) return a;
    if (a == 1) return lit_not(b);
    if (b == 1) return lit_not(a);
    if (a == b) return 0;
    if (a == (b ^ 1u)) return 1;
    uint32_t t1 = mk_and(a, lit_not(b));
    uint32_t t2 = mk_and(lit_not(a), b);
    return mk_or(t1, t2);
  }

  uint32_t mk_xnor(uint32_t a, uint32_t b) { return lit_not(mk_xor(a, b)); }

  uint32_t mk_ite(uint32_t c, uint32_t t, uint32_t e) {
    if (c == 1) return t;
    if (c == 0) return e;
    if (t == e) return t;
    return mk_or(mk_and(c, t), mk_and(lit_not(c), e));
  }

  static void encode_u32(std::ostream &os, uint32_t x) {
    while (x & ~0x7Fu) {
      os.put(static_cast<char>((x & 0x7Fu) | 0x80u));
      x >>= 7;
    }
    os.put(static_cast<char>(x));
  }

  // Write canonical binary AIGER (aig M I L O A) with O = 1 (single output bad_lit).
  void write_binary_aiger(const std::string &path, uint32_t bad_lit) const {
    // Reindex:
    //   const 0 -> var 0
    //   PIs     -> 1 .. I
    //   Latches -> I+1 .. I+L
    //   ANDs    -> I+L+1 .. I+L+A (in DFS postorder of reachable gates)
    std::unordered_map<uint32_t, uint32_t> old2new;
    old2new[0] = 0;
    uint32_t cur = 1;
    for (uint32_t v : pi_vars) old2new[v] = cur++;
    for (uint32_t v : latch_vars) old2new[v] = cur++;

    std::vector<std::pair<uint32_t, uint32_t>> ordered_ands;
    std::function<uint32_t(uint32_t)> remap = [&](uint32_t lit) -> uint32_t {
      uint32_t v = lit >> 1;
      uint32_t sign = lit & 1u;
      auto it = old2new.find(v);
      if (it != old2new.end()) return (it->second << 1) | sign;
      auto git = gates.find(v);
      if (git == gates.end()) die("internal error: dangling AIG var");
      uint32_t r0 = remap(git->second.rhs0);
      uint32_t r1 = remap(git->second.rhs1);
      if (r0 < r1) std::swap(r0, r1);
      uint32_t nv = cur++;
      old2new[v] = nv;
      ordered_ands.push_back({r0, r1});
      return (nv << 1) | sign;
    };

    std::vector<uint32_t> new_latch_nexts(latch_vars.size());
    for (size_t i = 0; i < latch_vars.size(); ++i)
      new_latch_nexts[i] = remap(latch_nexts[i]);
    uint32_t new_bad = remap(bad_lit);

    uint32_t I = static_cast<uint32_t>(pi_vars.size());
    uint32_t L = static_cast<uint32_t>(latch_vars.size());
    uint32_t O = 1;
    uint32_t A = static_cast<uint32_t>(ordered_ands.size());
    uint32_t M = I + L + A;

    std::ofstream os(path, std::ios::binary);
    if (!os) die("cannot write AIGER file: " + path);
    os << "aig " << M << " " << I << " " << L << " " << O << " " << A << "\n";
    for (uint32_t nl : new_latch_nexts) os << nl << "\n";
    os << new_bad << "\n";
    for (uint32_t i = 0; i < A; ++i) {
      uint32_t lhs = (I + L + 1 + i) << 1;
      uint32_t r0 = ordered_ands[i].first;
      uint32_t r1 = ordered_ands[i].second;
      assert(lhs > r0 && r0 >= r1);
      encode_u32(os, lhs - r0);
      encode_u32(os, r0 - r1);
    }
  }
};

// ============================================================================
// Bit-vector helpers over AigBuilder
// ============================================================================

using BV = std::vector<uint32_t>; // LSB at index 0

struct BitBlaster {
  const BtorModel &m;
  AigBuilder aig;

  // Values: either a single bit-vector, or a flattened array of bit-vectors.
  struct Val {
    bool is_array = false;
    BV bv;
    std::vector<BV> arr;
  };

  std::unordered_map<int64_t, Val> env;

  // Mapping records to write to .map file
  std::vector<std::string> map_lines;
  bool has_f_init = false;
  uint32_t f_init_lit = 0;
  uint32_t f_init_latch_idx = 0;

  explicit BitBlaster(const BtorModel &model) : m(model) {}

  BV bv_zero(uint32_t w) { return BV(w, 0); }
  BV bv_one(uint32_t w) {
    BV r(w, 0);
    if (w > 0) r[0] = 1;
    return r;
  }
  BV bv_ones(uint32_t w) { return BV(w, 1); }

  BV bv_not(const BV &a) {
    BV r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = AigBuilder::lit_not(a[i]);
    return r;
  }

  BV bv_and(const BV &a, const BV &b) {
    BV r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = aig.mk_and(a[i], b[i]);
    return r;
  }

  BV bv_or(const BV &a, const BV &b) {
    BV r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = aig.mk_or(a[i], b[i]);
    return r;
  }

  BV bv_xor(const BV &a, const BV &b) {
    BV r(a.size());
    for (size_t i = 0; i < a.size(); ++i) r[i] = aig.mk_xor(a[i], b[i]);
    return r;
  }

  BV bv_ite(uint32_t c, const BV &t, const BV &e) {
    BV r(t.size());
    for (size_t i = 0; i < t.size(); ++i) r[i] = aig.mk_ite(c, t[i], e[i]);
    return r;
  }

  uint32_t bv_eq(const BV &a, const BV &b) {
    uint32_t acc = 1;
    for (size_t i = 0; i < a.size(); ++i)
      acc = aig.mk_and(acc, aig.mk_xnor(a[i], b[i]));
    return acc;
  }

  // Ripple-carry adder returning {sum, carry_out}
  std::pair<BV, uint32_t> bv_add_carry(const BV &a, const BV &b, uint32_t cin = 0) {
    size_t w = a.size();
    BV s(w);
    uint32_t c = cin;
    for (size_t i = 0; i < w; ++i) {
      uint32_t axb = aig.mk_xor(a[i], b[i]);
      s[i] = aig.mk_xor(axb, c);
      c = aig.mk_or(aig.mk_and(a[i], b[i]), aig.mk_and(axb, c));
    }
    return {s, c};
  }

  BV bv_add(const BV &a, const BV &b) { return bv_add_carry(a, b, 0).first; }
  BV bv_neg(const BV &a) { return bv_add_carry(bv_not(a), bv_zero(a.size()), 1).first; }
  BV bv_sub(const BV &a, const BV &b) { return bv_add_carry(a, bv_not(b), 1).first; }

  uint32_t bv_ult(const BV &a, const BV &b) {
    // a < b iff borrow out of a - b (i.e. carry out of a + ~b + 1 is 0)
    return AigBuilder::lit_not(bv_add_carry(a, bv_not(b), 1).second);
  }

  uint32_t bv_ulte(const BV &a, const BV &b) {
    return AigBuilder::lit_not(bv_ult(b, a));
  }

  uint32_t bv_slt(const BV &a, const BV &b) {
    size_t w = a.size();
    uint32_t sa = a[w - 1], sb = b[w - 1];
    // If signs differ: a < b iff sa == 1 && sb == 0
    // If signs equal: compare unsigned
    uint32_t u = bv_ult(a, b);
    uint32_t diff = aig.mk_xor(sa, sb);
    return aig.mk_ite(diff, sa, u);
  }

  uint32_t bv_slte(const BV &a, const BV &b) {
    return AigBuilder::lit_not(bv_slt(b, a));
  }

  BV bv_mul(const BV &a, const BV &b) {
    size_t w = a.size();
    BV acc(w, 0);
    for (size_t i = 0; i < w; ++i) {
      BV shifted(w, 0);
      for (size_t j = 0; j + i < w; ++j)
        shifted[j + i] = aig.mk_and(a[j], b[i]);
      acc = bv_add(acc, shifted);
    }
    return acc;
  }

  // Unsigned division & remainder (restoring division).
  // SMT-LIB semantics: udiv(a, 0) = all-ones, urem(a, 0) = a.
  std::pair<BV, BV> bv_udiv_urem(const BV &a, const BV &b) {
    size_t w = a.size();
    BV q(w, 0);
    BV rem(w, 0);
    for (size_t idx = w; idx-- > 0;) {
      // shift rem left by 1 and bring in a[idx]
      BV rem_next(w, 0);
      rem_next[0] = a[idx];
      for (size_t j = 1; j < w; ++j) rem_next[j] = rem[j - 1];
      uint32_t overflow = rem[w - 1]; // bit shifted out
      auto [diff, cout] = bv_add_carry(rem_next, bv_not(b), 1);
      uint32_t ge = aig.mk_or(overflow, cout);
      q[idx] = ge;
      rem = bv_ite(ge, diff, rem_next);
    }
    uint32_t b_is_zero = bv_eq(b, bv_zero(w));
    q = bv_ite(b_is_zero, bv_ones(w), q);
    rem = bv_ite(b_is_zero, a, rem);
    return {q, rem};
  }

  BV bv_sdiv(const BV &a, const BV &b) {
    size_t w = a.size();
    uint32_t sa = a[w - 1], sb = b[w - 1];
    BV ua = bv_ite(sa, bv_neg(a), a);
    BV ub = bv_ite(sb, bv_neg(b), b);
    auto [uq, _] = bv_udiv_urem(ua, ub);
    uint32_t neg_res = aig.mk_xor(sa, sb);
    BV res = bv_ite(neg_res, bv_neg(uq), uq);
    uint32_t b_is_zero = bv_eq(b, bv_zero(w));
    BV div0 = bv_ite(sa, bv_one(w), bv_ones(w));
    return bv_ite(b_is_zero, div0, res);
  }

  BV bv_srem(const BV &a, const BV &b) {
    size_t w = a.size();
    uint32_t sa = a[w - 1], sb = b[w - 1];
    BV ua = bv_ite(sa, bv_neg(a), a);
    BV ub = bv_ite(sb, bv_neg(b), b);
    auto [_, urem] = bv_udiv_urem(ua, ub);
    BV res = bv_ite(sa, bv_neg(urem), urem);
    uint32_t b_is_zero = bv_eq(b, bv_zero(w));
    return bv_ite(b_is_zero, a, res);
  }

  BV bv_smod(const BV &a, const BV &b) {
    size_t w = a.size();
    uint32_t sa = a[w - 1], sb = b[w - 1];
    BV ua = bv_ite(sa, bv_neg(a), a);
    BV ub = bv_ite(sb, bv_neg(b), b);
    auto [_, urem] = bv_udiv_urem(ua, ub);
    uint32_t urem_zero = bv_eq(urem, bv_zero(w));
    // SMT-LIB bvsmod cases:
    // !sa && !sb -> urem
    //  sa && !sb -> urem==0 ? 0 : b - urem
    // !sa &&  sb -> urem==0 ? 0 : b + urem
    //  sa &&  sb -> -urem
    BV c00 = urem;
    BV c10 = bv_ite(urem_zero, bv_zero(w), bv_sub(b, urem));
    BV c01 = bv_ite(urem_zero, bv_zero(w), bv_add(b, urem));
    BV c11 = bv_neg(urem);
    BV res = bv_ite(sb, bv_ite(sa, c11, c01), bv_ite(sa, c10, c00));
    uint32_t b_is_zero = bv_eq(b, bv_zero(w));
    return bv_ite(b_is_zero, a, res);
  }

  BV bv_shift(const BV &a, const BV &b, int kind) {
    // kind: 0 = sll, 1 = srl, 2 = sra
    size_t w = a.size();
    uint32_t fill = (kind == 2) ? a[w - 1] : 0;
    BV cur = a;
    size_t logw = 0;
    while ((size_t{1} << logw) < w) ++logw;
    for (size_t k = 0; k < logw && k < w; ++k) {
      size_t sh = size_t{1} << k;
      BV nxt(w, fill);
      if (kind == 0) {
        for (size_t i = sh; i < w; ++i) nxt[i] = cur[i - sh];
      } else {
        for (size_t i = 0; i + sh < w; ++i) nxt[i] = cur[i + sh];
      }
      cur = bv_ite(b[k], nxt, cur);
    }
    // Check if b >= w (any bit >= logw set, or b >= w for non-power-of-2 w)
    BV w_const(w, 0);
    uint32_t ge_w = 0;
    if (w == 0) ge_w = 1;
    else {
      // Build constant w in width w if w fits; if log2(w) >= w then b can never >= w
      bool fits = true;
      for (size_t i = 0; i < w; ++i) {
        if (i < 63) w_const[i] = ((w >> i) & 1u) ? 1u : 0u;
      }
      if (w < 63 && (size_t{1} << w) <= w) fits = false;
      if (fits) ge_w = bv_ulte(w_const, b);
    }
    return bv_ite(ge_w, BV(w, fill), cur);
  }

  BV bv_rotate(const BV &a, const BV &b, bool left) {
    size_t w = a.size();
    if (w <= 1) return a;
    // Compute shift amount = b mod w
    BV w_bv(w, 0);
    for (size_t i = 0; i < w && i < 63; ++i) w_bv[i] = ((w >> i) & 1u) ? 1u : 0u;
    BV sh_bv = (w < 63 && (size_t{1} << w) > w) ? bv_udiv_urem(b, w_bv).second : b;
    BV cur = a;
    size_t logw = 0;
    while ((size_t{1} << logw) < w) ++logw;
    for (size_t k = 0; k < logw && k < w; ++k) {
      size_t sh = (size_t{1} << k) % w;
      BV nxt(w);
      for (size_t i = 0; i < w; ++i) {
        size_t src = left ? ((i + w - sh) % w) : ((i + sh) % w);
        nxt[i] = cur[src];
      }
      cur = bv_ite(sh_bv[k], nxt, cur);
    }
    return cur;
  }

  // Parse decimal string (possibly negative) into w-bit BV
  BV parse_constd(const std::string &s, uint32_t w) {
    bool neg = false;
    std::string d = s;
    if (!d.empty() && d[0] == '-') {
      neg = true;
      d = d.substr(1);
    }
    // Repeatedly divide decimal string by 2 to extract LSB-first bits
    std::vector<uint8_t> digits;
    for (char c : d) {
      if (std::isdigit(static_cast<unsigned char>(c)))
        digits.push_back(static_cast<uint8_t>(c - '0'));
    }
    BV res(w, 0);
    for (uint32_t bit = 0; bit < w; ++bit) {
      uint32_t carry = 0;
      bool any = false;
      for (auto &dig : digits) {
        uint32_t val = carry * 10 + dig;
        dig = static_cast<uint8_t>(val / 2);
        carry = val % 2;
        if (dig) any = true;
      }
      res[bit] = carry ? 1u : 0u;
      if (!any) break;
    }
    if (neg) res = bv_neg(res);
    return res;
  }

  BV parse_consth(const std::string &s, uint32_t w) {
    BV res(w, 0);
    uint32_t bit = 0;
    for (auto it = s.rbegin(); it != s.rend() && bit < w; ++it) {
      char c = *it;
      int v = 0;
      if (c >= '0' && c <= '9') v = c - '0';
      else if (c >= 'a' && c <= 'f') v = 10 + (c - 'a');
      else if (c >= 'A' && c <= 'F') v = 10 + (c - 'A');
      else die("invalid hex digit in consth: " + s);
      for (int k = 0; k < 4 && bit < w; ++k, ++bit)
        res[bit] = ((v >> k) & 1) ? 1u : 0u;
    }
    return res;
  }

  BV parse_constb(const std::string &s, uint32_t w) {
    BV res(w, 0);
    uint32_t bit = 0;
    for (auto it = s.rbegin(); it != s.rend() && bit < w; ++it, ++bit) {
      if (*it == '1') res[bit] = 1u;
      else if (*it == '0') res[bit] = 0u;
      else die("invalid binary digit in const: " + s);
    }
    return res;
  }

  // Evaluate a node ID (possibly negative) in the given env
  Val eval_node(int64_t id, std::unordered_map<int64_t, Val> &cur_env) {
    bool neg = id < 0;
    int64_t aid = std::abs(id);
    auto it = cur_env.find(aid);
    if (it != cur_env.end()) {
      if (!neg) return it->second;
      Val v = it->second;
      if (v.is_array) die("cannot negate array node " + std::to_string(aid));
      v.bv = bv_not(v.bv);
      return v;
    }
    const BtorLine &l = m.line_of(aid);
    Val v = eval_line(l, cur_env);
    cur_env[aid] = v;
    if (neg) {
      if (v.is_array) die("cannot negate array node " + std::to_string(aid));
      v.bv = bv_not(v.bv);
    }
    return v;
  }

  Val eval_line(const BtorLine &l, std::unordered_map<int64_t, Val> &cur_env) {
    Val res;
    if (l.tag == "zero") {
      res.bv = bv_zero(m.bv_width(l.sort_id));
      return res;
    }
    if (l.tag == "one") {
      res.bv = bv_one(m.bv_width(l.sort_id));
      return res;
    }
    if (l.tag == "ones") {
      res.bv = bv_ones(m.bv_width(l.sort_id));
      return res;
    }
    if (l.tag == "const") {
      res.bv = parse_constb(l.constant, m.bv_width(l.sort_id));
      return res;
    }
    if (l.tag == "constd") {
      res.bv = parse_constd(l.constant, m.bv_width(l.sort_id));
      return res;
    }
    if (l.tag == "consth") {
      res.bv = parse_consth(l.constant, m.bv_width(l.sort_id));
      return res;
    }
    if (l.tag == "slice") {
      Val a = eval_node(l.args[0], cur_env);
      int64_t hi = l.args[1], lo = l.args[2];
      res.bv.assign(a.bv.begin() + lo, a.bv.begin() + hi + 1);
      return res;
    }
    if (l.tag == "uext") {
      Val a = eval_node(l.args[0], cur_env);
      res.bv = a.bv;
      res.bv.resize(a.bv.size() + static_cast<size_t>(l.args[1]), 0);
      return res;
    }
    if (l.tag == "sext") {
      Val a = eval_node(l.args[0], cur_env);
      uint32_t sgn = a.bv.back();
      res.bv = a.bv;
      res.bv.resize(a.bv.size() + static_cast<size_t>(l.args[1]), sgn);
      return res;
    }
    if (is_unary_tag(l.tag)) {
      Val a = eval_node(l.args[0], cur_env);
      if (l.tag == "not") res.bv = bv_not(a.bv);
      else if (l.tag == "neg") res.bv = bv_neg(a.bv);
      else if (l.tag == "inc") res.bv = bv_add(a.bv, bv_one(a.bv.size()));
      else if (l.tag == "dec") res.bv = bv_sub(a.bv, bv_one(a.bv.size()));
      else if (l.tag == "redand") {
        uint32_t acc = 1;
        for (uint32_t b : a.bv) acc = aig.mk_and(acc, b);
        res.bv = {acc};
      } else if (l.tag == "redor") {
        uint32_t acc = 0;
        for (uint32_t b : a.bv) acc = aig.mk_or(acc, b);
        res.bv = {acc};
      } else if (l.tag == "redxor") {
        uint32_t acc = 0;
        for (uint32_t b : a.bv) acc = aig.mk_xor(acc, b);
        res.bv = {acc};
      }
      return res;
    }
    if (l.tag == "read") {
      Val arr = eval_node(l.args[0], cur_env);
      Val idx = eval_node(l.args[1], cur_env);
      if (!arr.is_array) die("read on non-array");
      size_t n = arr.arr.size();
      uint32_t idx_w = static_cast<uint32_t>(idx.bv.size());
      res.bv = arr.arr[0];
      for (size_t i = 1; i < n; ++i) {
        BV ci(idx_w, 0);
        for (uint32_t k = 0; k < idx_w; ++k) ci[k] = ((i >> k) & 1u) ? 1u : 0u;
        uint32_t sel = bv_eq(idx.bv, ci);
        res.bv = bv_ite(sel, arr.arr[i], res.bv);
      }
      return res;
    }
    if (l.tag == "write") {
      Val arr = eval_node(l.args[0], cur_env);
      Val idx = eval_node(l.args[1], cur_env);
      Val val = eval_node(l.args[2], cur_env);
      if (!arr.is_array) die("write on non-array");
      res.is_array = true;
      res.arr.resize(arr.arr.size());
      uint32_t idx_w = static_cast<uint32_t>(idx.bv.size());
      for (size_t i = 0; i < arr.arr.size(); ++i) {
        BV ci(idx_w, 0);
        for (uint32_t k = 0; k < idx_w; ++k) ci[k] = ((i >> k) & 1u) ? 1u : 0u;
        uint32_t sel = bv_eq(idx.bv, ci);
        res.arr[i] = bv_ite(sel, val.bv, arr.arr[i]);
      }
      return res;
    }
    if (l.tag == "ite") {
      Val c = eval_node(l.args[0], cur_env);
      Val t = eval_node(l.args[1], cur_env);
      Val e = eval_node(l.args[2], cur_env);
      if (t.is_array) {
        res.is_array = true;
        res.arr.resize(t.arr.size());
        for (size_t i = 0; i < t.arr.size(); ++i)
          res.arr[i] = bv_ite(c.bv[0], t.arr[i], e.arr[i]);
      } else {
        res.bv = bv_ite(c.bv[0], t.bv, e.bv);
      }
      return res;
    }
    if (is_binary_tag(l.tag)) {
      Val a = eval_node(l.args[0], cur_env);
      Val b = eval_node(l.args[1], cur_env);
      if (l.tag == "eq") {
        if (a.is_array) {
          uint32_t acc = 1;
          for (size_t i = 0; i < a.arr.size(); ++i)
            acc = aig.mk_and(acc, bv_eq(a.arr[i], b.arr[i]));
          res.bv = {acc};
        } else {
          res.bv = {bv_eq(a.bv, b.bv)};
        }
      } else if (l.tag == "neq") {
        if (a.is_array) {
          uint32_t acc = 1;
          for (size_t i = 0; i < a.arr.size(); ++i)
            acc = aig.mk_and(acc, bv_eq(a.arr[i], b.arr[i]));
          res.bv = {AigBuilder::lit_not(acc)};
        } else {
          res.bv = {AigBuilder::lit_not(bv_eq(a.bv, b.bv))};
        }
      } else if (l.tag == "and") res.bv = bv_and(a.bv, b.bv);
      else if (l.tag == "or") res.bv = bv_or(a.bv, b.bv);
      else if (l.tag == "xor") res.bv = bv_xor(a.bv, b.bv);
      else if (l.tag == "nand") res.bv = bv_not(bv_and(a.bv, b.bv));
      else if (l.tag == "nor") res.bv = bv_not(bv_or(a.bv, b.bv));
      else if (l.tag == "xnor" || l.tag == "iff") res.bv = bv_not(bv_xor(a.bv, b.bv));
      else if (l.tag == "implies") res.bv = bv_or(bv_not(a.bv), b.bv);
      else if (l.tag == "concat") {
        // BTOR2 concat(hi, lo): lo at LSB, hi at MSB
        res.bv = b.bv;
        res.bv.insert(res.bv.end(), a.bv.begin(), a.bv.end());
      } else if (l.tag == "add") res.bv = bv_add(a.bv, b.bv);
      else if (l.tag == "sub") res.bv = bv_sub(a.bv, b.bv);
      else if (l.tag == "mul") res.bv = bv_mul(a.bv, b.bv);
      else if (l.tag == "udiv") res.bv = bv_udiv_urem(a.bv, b.bv).first;
      else if (l.tag == "urem") res.bv = bv_udiv_urem(a.bv, b.bv).second;
      else if (l.tag == "sdiv") res.bv = bv_sdiv(a.bv, b.bv);
      else if (l.tag == "srem") res.bv = bv_srem(a.bv, b.bv);
      else if (l.tag == "smod") res.bv = bv_smod(a.bv, b.bv);
      else if (l.tag == "ult") res.bv = {bv_ult(a.bv, b.bv)};
      else if (l.tag == "ulte") res.bv = {bv_ulte(a.bv, b.bv)};
      else if (l.tag == "ugt") res.bv = {bv_ult(b.bv, a.bv)};
      else if (l.tag == "ugte") res.bv = {bv_ulte(b.bv, a.bv)};
      else if (l.tag == "slt") res.bv = {bv_slt(a.bv, b.bv)};
      else if (l.tag == "slte") res.bv = {bv_slte(a.bv, b.bv)};
      else if (l.tag == "sgt") res.bv = {bv_slt(b.bv, a.bv)};
      else if (l.tag == "sgte") res.bv = {bv_slte(b.bv, a.bv)};
      else if (l.tag == "sll") res.bv = bv_shift(a.bv, b.bv, 0);
      else if (l.tag == "srl") res.bv = bv_shift(a.bv, b.bv, 1);
      else if (l.tag == "sra") res.bv = bv_shift(a.bv, b.bv, 2);
      else if (l.tag == "rol") res.bv = bv_rotate(a.bv, b.bv, true);
      else if (l.tag == "ror") res.bv = bv_rotate(a.bv, b.bv, false);
      else if (l.tag == "uaddo") res.bv = {bv_add_carry(a.bv, b.bv, 0).second};
      else if (l.tag == "usubo") res.bv = {bv_ult(a.bv, b.bv)};
      else if (l.tag == "saddo") {
        auto s = bv_add(a.bv, b.bv);
        uint32_t sa = a.bv.back(), sb = b.bv.back(), ss = s.back();
        res.bv = {aig.mk_and(aig.mk_xnor(sa, sb), aig.mk_xor(sa, ss))};
      } else if (l.tag == "ssubo") {
        auto s = bv_sub(a.bv, b.bv);
        uint32_t sa = a.bv.back(), sb = b.bv.back(), ss = s.back();
        res.bv = {aig.mk_and(aig.mk_xor(sa, sb), aig.mk_xor(sa, ss))};
      } else if (l.tag == "umulo") {
        size_t w = a.bv.size();
        BV ea = a.bv; ea.resize(2 * w, 0);
        BV eb = b.bv; eb.resize(2 * w, 0);
        BV p = bv_mul(ea, eb);
        uint32_t ov = 0;
        for (size_t i = w; i < 2 * w; ++i) ov = aig.mk_or(ov, p[i]);
        res.bv = {ov};
      } else if (l.tag == "smulo") {
        size_t w = a.bv.size();
        BV ea = a.bv; ea.resize(2 * w, a.bv.back());
        BV eb = b.bv; eb.resize(2 * w, b.bv.back());
        BV p = bv_mul(ea, eb);
        uint32_t sgn = p[w - 1];
        uint32_t ov = 0;
        for (size_t i = w; i < 2 * w; ++i) ov = aig.mk_or(ov, aig.mk_xor(p[i], sgn));
        res.bv = {ov};
      } else if (l.tag == "sdivo") {
        // Signed division overflow iff a == -2^(w-1) and b == -1
        size_t w = a.bv.size();
        BV min_s(w, 0); min_s[w - 1] = 1;
        res.bv = {aig.mk_and(bv_eq(a.bv, min_s), bv_eq(b.bv, bv_ones(w)))};
      } else {
        die("unhandled binary tag: " + l.tag);
      }
      return res;
    }
    die("cannot evaluate tag: " + l.tag);
  }

  static bool is_const_bv(const BV &v) {
    for (uint32_t l : v)
      if (!AigBuilder::is_const(l)) return false;
    return true;
  }

  void ensure_f_init() {
    if (!has_f_init) {
      has_f_init = true;
      f_init_latch_idx = static_cast<uint32_t>(aig.latch_vars.size());
      f_init_lit = aig.new_latch();
      aig.set_latch_next(f_init_lit, 1); // next(f_init) = 1
      map_lines.push_back("latch " + std::to_string(f_init_latch_idx) + " f_init");
    }
  }

  void run(const std::string &aig_path, const std::string &map_path) {
    // 1. Allocate PIs for all BTOR2 inputs
    for (int64_t id : m.inputs) {
      const BtorLine &l = m.line_of(id);
      const BtorSort &s = m.sorts.at(l.sort_id);
      Val v;
      if (s.is_array) {
        uint32_t idx_w = m.bv_width(s.index_sort);
        uint32_t elem_w = m.bv_width(s.elem_sort);
        if (idx_w > 10) die("array index width > 10 not supported for bit-blasting");
        size_t n = size_t{1} << idx_w;
        v.is_array = true;
        v.arr.resize(n);
        for (size_t e = 0; e < n; ++e) {
          v.arr[e].resize(elem_w);
          for (uint32_t b = 0; b < elem_w; ++b) {
            uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
            v.arr[e][b] = aig.new_pi();
            map_lines.push_back("pi " + std::to_string(pi_idx) + " input_arr " +
                                std::to_string(id) + " " + std::to_string(e) + " " +
                                std::to_string(b));
          }
        }
      } else {
        v.bv.resize(s.width);
        for (uint32_t b = 0; b < s.width; ++b) {
          uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
          v.bv[b] = aig.new_pi();
          map_lines.push_back("pi " + std::to_string(pi_idx) + " input " +
                              std::to_string(id) + " " + std::to_string(b));
        }
      }
      env[id] = std::move(v);
    }

    // 2. Evaluate initial values of states (stratified/topological order).
    // First create init_env containing inputs, then resolve states' cycle-0 values.
    std::unordered_map<int64_t, Val> init_env = env;
    std::unordered_map<int64_t, Val> state_init_val;
    std::unordered_set<int64_t> state_is_const_init;
    std::unordered_set<int64_t> state_is_uninit;
    std::unordered_set<int64_t> state_is_free; // no init and no next

    // Helper to resolve cycle-0 value of a state (with memoization)
    std::unordered_set<int64_t> resolving;
    std::function<void(int64_t)> resolve_state_init = [&](int64_t sid) {
      if (init_env.count(sid)) return;
      if (resolving.count(sid)) die("cyclic state initialization involving state " + std::to_string(sid));
      resolving.insert(sid);

      const BtorLine &l = m.line_of(sid);
      const BtorSort &s = m.sorts.at(l.sort_id);
      bool has_init = m.init_of.count(sid) > 0;
      bool has_next = m.next_of.count(sid) > 0;

      if (!has_init && !has_next) {
        // Free state (behaves like an input)
        state_is_free.insert(sid);
        Val v;
        if (s.is_array) {
          uint32_t idx_w = m.bv_width(s.index_sort);
          uint32_t elem_w = m.bv_width(s.elem_sort);
          if (idx_w > 10) die("array index width > 10 not supported");
          size_t n = size_t{1} << idx_w;
          v.is_array = true;
          v.arr.resize(n);
          for (size_t e = 0; e < n; ++e) {
            v.arr[e].resize(elem_w);
            for (uint32_t b = 0; b < elem_w; ++b) {
              uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
              v.arr[e][b] = aig.new_pi();
              map_lines.push_back("pi " + std::to_string(pi_idx) + " state_free_arr " +
                                  std::to_string(sid) + " " + std::to_string(e) + " " +
                                  std::to_string(b));
            }
          }
        } else {
          v.bv.resize(s.width);
          for (uint32_t b = 0; b < s.width; ++b) {
            uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
            v.bv[b] = aig.new_pi();
            map_lines.push_back("pi " + std::to_string(pi_idx) + " state_free " +
                                std::to_string(sid) + " " + std::to_string(b));
          }
        }
        init_env[sid] = v;
        env[sid] = v;
        resolving.erase(sid);
        return;
      }

      if (!has_init) {
        // Uninitialized state with next -> arbitrary cycle-0 PI
        state_is_uninit.insert(sid);
        Val v;
        if (s.is_array) {
          uint32_t idx_w = m.bv_width(s.index_sort);
          uint32_t elem_w = m.bv_width(s.elem_sort);
          if (idx_w > 10) die("array index width > 10 not supported");
          size_t n = size_t{1} << idx_w;
          v.is_array = true;
          v.arr.resize(n);
          for (size_t e = 0; e < n; ++e) {
            v.arr[e].resize(elem_w);
            for (uint32_t b = 0; b < elem_w; ++b) {
              uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
              v.arr[e][b] = aig.new_pi();
              map_lines.push_back("pi " + std::to_string(pi_idx) + " init_pi_arr " +
                                  std::to_string(sid) + " " + std::to_string(e) + " " +
                                  std::to_string(b));
            }
          }
        } else {
          v.bv.resize(s.width);
          for (uint32_t b = 0; b < s.width; ++b) {
            uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
            v.bv[b] = aig.new_pi();
            map_lines.push_back("pi " + std::to_string(pi_idx) + " init_pi " +
                                std::to_string(sid) + " " + std::to_string(b));
          }
        }
        init_env[sid] = v;
        state_init_val[sid] = v;
        resolving.erase(sid);
        return;
      }

      // Has init expression: make sure any referenced states are resolved first!
      int64_t init_expr_id = m.init_of.at(sid);
      std::function<void(int64_t)> ensure_deps = [&](int64_t nid) {
        int64_t aid = std::abs(nid);
        if (init_env.count(aid)) return;
        const BtorLine &nl = m.line_of(aid);
        if (nl.tag == "state") {
          resolve_state_init(aid);
          return;
        }
        size_t n_node_args = nl.args.size();
        if (nl.tag == "slice") n_node_args = 1;
        else if (nl.tag == "uext" || nl.tag == "sext") n_node_args = 1;
        for (size_t i = 0; i < n_node_args; ++i) ensure_deps(nl.args[i]);
      };
      ensure_deps(init_expr_id);

      Val iv = eval_node(init_expr_id, init_env);
      if (s.is_array && !iv.is_array) {
        // Constant-array init: broadcast scalar iv.bv to all array entries
        uint32_t idx_w = m.bv_width(s.index_sort);
        if (idx_w > 10) die("array index width > 10 not supported");
        size_t n = size_t{1} << idx_w;
        Val av;
        av.is_array = true;
        av.arr.assign(n, iv.bv);
        iv = std::move(av);
      }

      bool all_const = true;
      if (iv.is_array) {
        for (const auto &ebv : iv.arr)
          if (!is_const_bv(ebv)) { all_const = false; break; }
      } else {
        all_const = is_const_bv(iv.bv);
      }
      if (all_const && has_next) state_is_const_init.insert(sid);
      init_env[sid] = iv;
      state_init_val[sid] = iv;
      resolving.erase(sid);
    };

    for (int64_t sid : m.states) resolve_state_init(sid);

    // 3. Allocate latches for states with next (and f_init if needed)
    // Track latch literals for each state so we can wire next() after building env.
    struct StateLatches {
      bool is_const_init = false;
      bool is_array = false;
      BV lits;                  // raw AIGER latch lits (init 0)
      BV invs;                  // 0 or 1 per bit (only for is_const_init)
      std::vector<BV> arr_lits;
      std::vector<BV> arr_invs;
    };
    std::unordered_map<int64_t, StateLatches> state_latches;

    for (int64_t sid : m.states) {
      if (state_is_free.count(sid)) continue;
      const BtorLine &l = m.line_of(sid);
      const BtorSort &s = m.sorts.at(l.sort_id);
      bool has_next = m.next_of.count(sid) > 0;

      if (state_is_const_init.count(sid)) {
        // Constant init + has next -> direct latches (no f_init needed!)
        StateLatches sl;
        sl.is_const_init = true;
        sl.is_array = s.is_array;
        const Val &iv = state_init_val.at(sid);
        Val v;
        if (s.is_array) {
          v.is_array = true;
          v.arr.resize(iv.arr.size());
          sl.arr_lits.resize(iv.arr.size());
          sl.arr_invs.resize(iv.arr.size());
          for (size_t e = 0; e < iv.arr.size(); ++e) {
            uint32_t w = static_cast<uint32_t>(iv.arr[e].size());
            v.arr[e].resize(w);
            sl.arr_lits[e].resize(w);
            sl.arr_invs[e].resize(w);
            for (uint32_t b = 0; b < w; ++b) {
              uint32_t lidx = static_cast<uint32_t>(aig.latch_vars.size());
              uint32_t lit = aig.new_latch();
              uint32_t inv = iv.arr[e][b]; // 0 or 1
              sl.arr_lits[e][b] = lit;
              sl.arr_invs[e][b] = inv;
              v.arr[e][b] = inv ? AigBuilder::lit_not(lit) : lit;
              map_lines.push_back("latch " + std::to_string(lidx) + " state_const_arr " +
                                  std::to_string(sid) + " " + std::to_string(e) + " " +
                                  std::to_string(b) + " " + std::to_string(inv));
            }
          }
        } else {
          uint32_t w = s.width;
          v.bv.resize(w);
          sl.lits.resize(w);
          sl.invs.resize(w);
          for (uint32_t b = 0; b < w; ++b) {
            uint32_t lidx = static_cast<uint32_t>(aig.latch_vars.size());
            uint32_t lit = aig.new_latch();
            uint32_t inv = iv.bv[b]; // 0 or 1
            sl.lits[b] = lit;
            sl.invs[b] = inv;
            v.bv[b] = inv ? AigBuilder::lit_not(lit) : lit;
            map_lines.push_back("latch " + std::to_string(lidx) + " state_const " +
                                std::to_string(sid) + " " + std::to_string(b) + " " +
                                std::to_string(inv));
          }
        }
        env[sid] = std::move(v);
        state_latches[sid] = std::move(sl);
      } else {
        // Needs f_init: either uninitialized with next, non-const init with next,
        // or initialized without next.
        ensure_f_init();
        const Val &iv = state_init_val.at(sid);
        if (m.init_of.count(sid)) {
          map_lines.push_back("nonconst_init " + std::to_string(sid) + " " +
                              std::to_string(m.init_of.at(sid)));
        }
        Val v;
        if (has_next) {
          StateLatches sl;
          sl.is_const_init = false;
          sl.is_array = s.is_array;
          if (s.is_array) {
            v.is_array = true;
            v.arr.resize(iv.arr.size());
            sl.arr_lits.resize(iv.arr.size());
            for (size_t e = 0; e < iv.arr.size(); ++e) {
              uint32_t w = static_cast<uint32_t>(iv.arr[e].size());
              v.arr[e].resize(w);
              sl.arr_lits[e].resize(w);
              for (uint32_t b = 0; b < w; ++b) {
                uint32_t lidx = static_cast<uint32_t>(aig.latch_vars.size());
                uint32_t lit = aig.new_latch();
                sl.arr_lits[e][b] = lit;
                v.arr[e][b] = aig.mk_ite(f_init_lit, lit, iv.arr[e][b]);
                map_lines.push_back("latch " + std::to_string(lidx) + " state_finit_arr " +
                                    std::to_string(sid) + " " + std::to_string(e) + " " +
                                    std::to_string(b));
              }
            }
          } else {
            uint32_t w = s.width;
            v.bv.resize(w);
            sl.lits.resize(w);
            for (uint32_t b = 0; b < w; ++b) {
              uint32_t lidx = static_cast<uint32_t>(aig.latch_vars.size());
              uint32_t lit = aig.new_latch();
              sl.lits[b] = lit;
              v.bv[b] = aig.mk_ite(f_init_lit, lit, iv.bv[b]);
              map_lines.push_back("latch " + std::to_string(lidx) + " state_finit " +
                                  std::to_string(sid) + " " + std::to_string(b));
            }
          }
          state_latches[sid] = std::move(sl);
        } else {
          // Initialized state without next: free PI for cycles >= 1
          if (s.is_array) {
            v.is_array = true;
            v.arr.resize(iv.arr.size());
            for (size_t e = 0; e < iv.arr.size(); ++e) {
              uint32_t w = static_cast<uint32_t>(iv.arr[e].size());
              v.arr[e].resize(w);
              for (uint32_t b = 0; b < w; ++b) {
                uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
                uint32_t pi = aig.new_pi();
                v.arr[e][b] = aig.mk_ite(f_init_lit, pi, iv.arr[e][b]);
                map_lines.push_back("pi " + std::to_string(pi_idx) + " state_free_arr " +
                                    std::to_string(sid) + " " + std::to_string(e) + " " +
                                    std::to_string(b));
              }
            }
          } else {
            uint32_t w = s.width;
            v.bv.resize(w);
            for (uint32_t b = 0; b < w; ++b) {
              uint32_t pi_idx = static_cast<uint32_t>(aig.pi_vars.size());
              uint32_t pi = aig.new_pi();
              v.bv[b] = aig.mk_ite(f_init_lit, pi, iv.bv[b]);
              map_lines.push_back("pi " + std::to_string(pi_idx) + " state_free " +
                                  std::to_string(sid) + " " + std::to_string(b));
            }
          }
        }
        env[sid] = std::move(v);
      }
    }

    // 4. Wire next-state functions for all states with next
    for (int64_t sid : m.states) {
      if (!m.next_of.count(sid)) continue;
      Val nv = eval_node(m.next_of.at(sid), env);
      const StateLatches &sl = state_latches.at(sid);
      if (sl.is_array) {
        for (size_t e = 0; e < sl.arr_lits.size(); ++e) {
          for (size_t b = 0; b < sl.arr_lits[e].size(); ++b) {
            uint32_t nl = nv.arr[e][b];
            if (sl.is_const_init && sl.arr_invs[e][b]) nl = AigBuilder::lit_not(nl);
            aig.set_latch_next(sl.arr_lits[e][b], nl);
          }
        }
      } else {
        for (size_t b = 0; b < sl.lits.size(); ++b) {
          uint32_t nl = nv.bv[b];
          if (sl.is_const_init && sl.invs[b]) nl = AigBuilder::lit_not(nl);
          aig.set_latch_next(sl.lits[b], nl);
        }
      }
    }

    // 5. Evaluate bads and constraints
    uint32_t bad_or = 0;
    for (int64_t bid : m.bads) {
      Val bv = eval_node(bid, env);
      bad_or = aig.mk_or(bad_or, bv.bv[0]);
    }

    uint32_t final_bad = bad_or;
    if (!m.constraints.empty()) {
      uint32_t c_and = 1;
      for (int64_t cid : m.constraints) {
        Val cv = eval_node(cid, env);
        c_and = aig.mk_and(c_and, cv.bv[0]);
      }
      uint32_t lidx = static_cast<uint32_t>(aig.latch_vars.size());
      uint32_t c_viol = aig.new_latch();
      aig.set_latch_next(c_viol, aig.mk_or(c_viol, AigBuilder::lit_not(c_and)));
      map_lines.push_back("latch " + std::to_string(lidx) + " c_viol");
      final_bad = aig.mk_and(AigBuilder::lit_not(c_viol), aig.mk_and(c_and, bad_or));
    }

    // 6. Write AIGER and mapping file
    aig.write_binary_aiger(aig_path, final_bad);

    std::ofstream mf(map_path);
    if (!mf) die("cannot write map file: " + map_path);
    mf << "header " << aig.pi_vars.size() << " " << aig.latch_vars.size() << "\n";
    for (const auto &ml : map_lines) mf << ml << "\n";
  }
};

// ============================================================================
// Binary & ASCII AIGER Reader (for witness.aig)
// ============================================================================

struct AigerCircuit {
  uint32_t M = 0, I = 0, L = 0, O = 0, A = 0, B = 0, C = 0;
  std::vector<uint32_t> pi_lits;
  struct Latch {
    uint32_t lit = 0;
    uint32_t next = 0;
    uint32_t reset = 0; // 0, 1, or lit (undef)
  };
  std::vector<Latch> latches;
  std::vector<uint32_t> outputs;
  std::vector<uint32_t> bads;
  std::vector<uint32_t> constraints;
  struct AndGate {
    uint32_t lhs = 0;
    uint32_t rhs0 = 0;
    uint32_t rhs1 = 0;
  };
  std::vector<AndGate> ands;
  std::unordered_map<uint32_t, size_t> var_to_and;
};

static uint32_t decode_u32(std::istream &is) {
  uint32_t x = 0;
  int shift = 0;
  while (true) {
    int ch = is.get();
    if (ch == EOF) die("unexpected EOF in binary AIGER");
    uint8_t b = static_cast<uint8_t>(ch);
    x |= static_cast<uint32_t>(b & 0x7Fu) << shift;
    if ((b & 0x80u) == 0) break;
    shift += 7;
  }
  return x;
}

static AigerCircuit read_aiger(const std::string &path) {
  std::ifstream is(path, std::ios::binary);
  if (!is) die("cannot open AIGER file: " + path);
  std::string hdr;
  if (!std::getline(is, hdr)) die("empty AIGER file: " + path);
  std::istringstream iss(hdr);
  std::string magic;
  iss >> magic;
  bool binary = (magic == "aig");
  if (!binary && magic != "aag") die("unsupported AIGER header: " + magic);

  AigerCircuit a;
  iss >> a.M >> a.I >> a.L >> a.O >> a.A;
  if (iss >> a.B) {
    if (iss >> a.C) {}
  }

  auto read_line_tokens = [&]() -> std::vector<uint32_t> {
    std::string ln;
    if (!std::getline(is, ln)) die("unexpected EOF in AIGER");
    std::istringstream ls(ln);
    std::vector<uint32_t> vals;
    uint32_t x;
    while (ls >> x) vals.push_back(x);
    return vals;
  };

  if (binary) {
    for (uint32_t i = 0; i < a.I; ++i) a.pi_lits.push_back((i + 1) << 1);
    for (uint32_t i = 0; i < a.L; ++i) {
      auto t = read_line_tokens();
      AigerCircuit::Latch lt;
      lt.lit = (a.I + 1 + i) << 1;
      lt.next = t[0];
      lt.reset = (t.size() >= 2) ? t[1] : 0;
      a.latches.push_back(lt);
    }
  } else {
    for (uint32_t i = 0; i < a.I; ++i) a.pi_lits.push_back(read_line_tokens()[0]);
    for (uint32_t i = 0; i < a.L; ++i) {
      auto t = read_line_tokens();
      AigerCircuit::Latch lt;
      lt.lit = t[0];
      lt.next = t[1];
      lt.reset = (t.size() >= 3) ? t[2] : 0;
      a.latches.push_back(lt);
    }
  }

  for (uint32_t i = 0; i < a.O; ++i) a.outputs.push_back(read_line_tokens()[0]);
  for (uint32_t i = 0; i < a.B; ++i) a.bads.push_back(read_line_tokens()[0]);
  for (uint32_t i = 0; i < a.C; ++i) a.constraints.push_back(read_line_tokens()[0]);

  if (binary) {
    for (uint32_t i = 0; i < a.A; ++i) {
      uint32_t lhs = (a.I + a.L + 1 + i) << 1;
      uint32_t d0 = decode_u32(is);
      uint32_t d1 = decode_u32(is);
      uint32_t rhs0 = lhs - d0;
      uint32_t rhs1 = rhs0 - d1;
      a.var_to_and[lhs >> 1] = a.ands.size();
      a.ands.push_back({lhs, rhs0, rhs1});
    }
  } else {
    for (uint32_t i = 0; i < a.A; ++i) {
      auto t = read_line_tokens();
      a.var_to_and[t[0] >> 1] = a.ands.size();
      a.ands.push_back({t[0], t[1], t[2]});
    }
  }
  return a;
}

// ============================================================================
// Mapping File Representation
// ============================================================================

struct MapEntry {
  std::string kind;
  int64_t btor_id = 0;
  uint32_t elem_idx = 0;
  uint32_t bit_idx = 0;
  uint32_t inv = 0;
};

struct BitBlastMap {
  uint32_t n_pis = 0;
  uint32_t n_latches = 0;
  std::vector<MapEntry> pis;
  std::vector<MapEntry> latches;
  std::vector<std::pair<int64_t, int64_t>> nonconst_inits; // (state_id, init_expr_id)
};

static BitBlastMap read_map(const std::string &path) {
  std::ifstream in(path);
  if (!in) die("cannot open map file: " + path);
  BitBlastMap bm;
  std::string line;
  while (std::getline(in, line)) {
    std::istringstream iss(line);
    std::string rec;
    if (!(iss >> rec)) continue;
    if (rec == "header") {
      iss >> bm.n_pis >> bm.n_latches;
      bm.pis.resize(bm.n_pis);
      bm.latches.resize(bm.n_latches);
    } else if (rec == "pi") {
      uint32_t idx;
      MapEntry e;
      iss >> idx >> e.kind;
      if (e.kind == "input" || e.kind == "state_free" || e.kind == "init_pi") {
        iss >> e.btor_id >> e.bit_idx;
      } else if (e.kind == "input_arr" || e.kind == "state_free_arr" || e.kind == "init_pi_arr") {
        iss >> e.btor_id >> e.elem_idx >> e.bit_idx;
      }
      if (idx < bm.pis.size()) bm.pis[idx] = e;
    } else if (rec == "latch") {
      uint32_t idx;
      MapEntry e;
      iss >> idx >> e.kind;
      if (e.kind == "state_const") {
        iss >> e.btor_id >> e.bit_idx >> e.inv;
      } else if (e.kind == "state_const_arr") {
        iss >> e.btor_id >> e.elem_idx >> e.bit_idx >> e.inv;
      } else if (e.kind == "state_finit") {
        iss >> e.btor_id >> e.bit_idx;
      } else if (e.kind == "state_finit_arr") {
        iss >> e.btor_id >> e.elem_idx >> e.bit_idx;
      }
      if (idx < bm.latches.size()) bm.latches[idx] = e;
    } else if (rec == "nonconst_init") {
      int64_t sid, expr;
      iss >> sid >> expr;
      bm.nonconst_inits.push_back({sid, expr});
    }
  }
  return bm;
}

// ============================================================================
// Witness Lifter: (model.btor2, model.map, witness.aig) -> witness.btor2
// ============================================================================

static void lift_witness(const std::string &model_path,
                         const std::string &map_path,
                         const std::string &wit_aig_path,
                         const std::string &out_btor_path) {
  BtorModel m = parse_btor2_file(model_path);
  BitBlastMap bm = read_map(map_path);
  AigerCircuit wa = read_aiger(wit_aig_path);

  std::ofstream out(out_btor_path);
  if (!out) die("cannot write witness BTOR2 file: " + out_btor_path);

  int64_t next_id = m.max_id + 1;
  auto alloc_id = [&]() -> int64_t { return next_id++; };

  // Find or create 1-bit sort
  int64_t bool_sort = 0;
  for (const auto &kv : m.sorts) {
    if (!kv.second.is_array && kv.second.width == 1) {
      bool_sort = kv.first;
      break;
    }
  }

  // 1. Copy the original model verbatim (except `bad` lines, which we replace
  //    with the strengthened witness `bad`, and tagging inputs/states with =ID).
  for (const auto &l : m.lines) {
    if (l.tag == "bad") continue;
    if (l.tag == "input" || l.tag == "state") {
      out << l.id << " " << l.tag << " " << l.sort_id << " =" << l.id << "\n";
    } else {
      // Strip comments/trailing whitespace and emit clean line
      std::string clean = l.raw_line;
      auto semi = clean.find(';');
      if (semi != std::string::npos) clean = clean.substr(0, semi);
      while (!clean.empty() && std::isspace(static_cast<unsigned char>(clean.back())))
        clean.pop_back();
      out << clean << "\n";
    }
  }

  if (bool_sort == 0) {
    bool_sort = alloc_id();
    out << bool_sort << " sort bitvec 1\n";
  }

  int64_t zero1 = alloc_id();
  out << zero1 << " zero " << bool_sort << "\n";
  int64_t one1 = alloc_id();
  out << one1 << " one " << bool_sort << "\n";

  // Cache for bit-slices of word-level inputs/states and array reads
  std::map<std::pair<int64_t, uint32_t>, int64_t> bit_cache;
  std::map<std::pair<int64_t, uint32_t>, int64_t> arr_read_cache;
  std::unordered_map<uint32_t, int64_t> idx_sort_cache;
  for (const auto &kv : m.sorts) {
    if (!kv.second.is_array) idx_sort_cache[kv.second.width] = kv.first;
  }

  auto get_bv_bit = [&](int64_t btor_id, uint32_t bit_idx) -> int64_t {
    const BtorLine &l = m.line_of(btor_id);
    uint32_t w = m.bv_width(l.sort_id);
    if (w == 1) return btor_id;
    auto key = std::make_pair(btor_id, bit_idx);
    auto it = bit_cache.find(key);
    if (it != bit_cache.end()) return it->second;
    int64_t sid = alloc_id();
    out << sid << " slice " << bool_sort << " " << btor_id << " " << bit_idx << " " << bit_idx << "\n";
    bit_cache[key] = sid;
    return sid;
  };

  auto get_arr_elem_bit = [&](int64_t arr_id, uint32_t elem_idx, uint32_t bit_idx) -> int64_t {
    const BtorLine &l = m.line_of(arr_id);
    const BtorSort &s = m.sorts.at(l.sort_id);
    int64_t read_id = 0;
    auto rkey = std::make_pair(arr_id, elem_idx);
    auto rit = arr_read_cache.find(rkey);
    if (rit != arr_read_cache.end()) {
      read_id = rit->second;
    } else {
      int64_t c_id = alloc_id();
      out << c_id << " constd " << s.index_sort << " " << elem_idx << "\n";
      read_id = alloc_id();
      out << read_id << " read " << s.elem_sort << " " << arr_id << " " << c_id << "\n";
      arr_read_cache[rkey] = read_id;
    }
    uint32_t ew = m.bv_width(s.elem_sort);
    if (ew == 1) return read_id;
    auto bkey = std::make_pair(read_id, bit_idx);
    auto bit = bit_cache.find(bkey);
    if (bit != bit_cache.end()) return bit->second;
    int64_t sid = alloc_id();
    out << sid << " slice " << bool_sort << " " << read_id << " " << bit_idx << " " << bit_idx << "\n";
    bit_cache[bkey] = sid;
    return sid;
  };

  // Check if f_init is present in map; if so, emit unmapped state f_init (init 0, next 1)
  int64_t f_init_btor = 0;
  for (uint32_t i = 0; i < bm.latches.size(); ++i) {
    if (bm.latches[i].kind == "f_init") {
      f_init_btor = alloc_id();
      out << f_init_btor << " state " << bool_sort << "\n";
      int64_t init_id = alloc_id();
      out << init_id << " init " << bool_sort << " " << f_init_btor << " " << zero1 << "\n";
      int64_t nxt_id = alloc_id();
      out << nxt_id << " next " << bool_sort << " " << f_init_btor << " " << one1 << "\n";
      break;
    }
  }

  // Map AIGER variables (var = lit >> 1) in witness.aig to BTOR2 node IDs.
  // var 0 -> zero1.
  std::unordered_map<uint32_t, int64_t> var2btor;
  var2btor[0] = zero1;

  // Lazy resolution for PIs and latches so we only emit slices actually used by witness COI!
  std::unordered_map<uint32_t, uint32_t> pi_var_to_idx;
  for (uint32_t i = 0; i < wa.pi_lits.size(); ++i) pi_var_to_idx[wa.pi_lits[i] >> 1] = i;

  std::unordered_map<uint32_t, uint32_t> latch_var_to_idx;
  for (uint32_t i = 0; i < wa.latches.size(); ++i) latch_var_to_idx[wa.latches[i].lit >> 1] = i;

  // Extra unmapped latches in witness.aig (beyond bm.latches) if any
  std::vector<uint32_t> extra_latch_indices;

  std::function<int64_t(uint32_t)> translate_lit = [&](uint32_t lit) -> int64_t {
    uint32_t v = lit >> 1;
    bool neg = (lit & 1u) != 0;
    if (v == 0) return neg ? one1 : zero1;
    auto it = var2btor.find(v);
    if (it != var2btor.end()) return neg ? -it->second : it->second;

    int64_t res_id = 0;
    if (auto pit = pi_var_to_idx.find(v); pit != pi_var_to_idx.end()) {
      uint32_t idx = pit->second;
      if (idx < bm.pis.size()) {
        const auto &e = bm.pis[idx];
        if (e.kind == "input" || e.kind == "state_free") {
          res_id = get_bv_bit(e.btor_id, e.bit_idx);
        } else if (e.kind == "input_arr" || e.kind == "state_free_arr") {
          res_id = get_arr_elem_bit(e.btor_id, e.elem_idx, e.bit_idx);
        } else {
          // init_pi or aux PI
          res_id = alloc_id();
          out << res_id << " input " << bool_sort << "\n";
        }
      } else {
        // Extra unmapped PI in witness.aig
        res_id = alloc_id();
        out << res_id << " input " << bool_sort << "\n";
      }
    } else if (auto lit_it = latch_var_to_idx.find(v); lit_it != latch_var_to_idx.end()) {
      uint32_t idx = lit_it->second;
      if (idx < bm.latches.size()) {
        const auto &e = bm.latches[idx];
        if (e.kind == "f_init") {
          res_id = f_init_btor;
        } else if (e.kind == "c_viol") {
          // Substitute c_viol = 0!
          res_id = zero1;
        } else if (e.kind == "state_const") {
          int64_t b = get_bv_bit(e.btor_id, e.bit_idx);
          res_id = e.inv ? -b : b;
        } else if (e.kind == "state_const_arr") {
          int64_t b = get_arr_elem_bit(e.btor_id, e.elem_idx, e.bit_idx);
          res_id = e.inv ? -b : b;
        } else if (e.kind == "state_finit") {
          int64_t b = get_bv_bit(e.btor_id, e.bit_idx);
          res_id = alloc_id();
          out << res_id << " and " << bool_sort << " " << f_init_btor << " " << b << "\n";
        } else if (e.kind == "state_finit_arr") {
          int64_t b = get_arr_elem_bit(e.btor_id, e.elem_idx, e.bit_idx);
          res_id = alloc_id();
          out << res_id << " and " << bool_sort << " " << f_init_btor << " " << b << "\n";
        } else {
          die("unknown latch map kind: " + e.kind);
        }
      } else {
        // Extra auxiliary latch introduced by witness.aig
        res_id = alloc_id();
        out << res_id << " state " << bool_sort << "\n";
        extra_latch_indices.push_back(idx);
      }
    } else if (auto ait = wa.var_to_and.find(v); ait != wa.var_to_and.end()) {
      const auto &g = wa.ands[ait->second];
      int64_t r0 = translate_lit(g.rhs0);
      int64_t r1 = translate_lit(g.rhs1);
      // Constant folding when c_viol = 0 simplifies cubes cleanly!
      if (r0 == zero1 || r1 == zero1 || r0 == -one1 || r1 == -one1) {
        res_id = zero1;
      } else if (r0 == one1 || r0 == -zero1) {
        res_id = r1;
      } else if (r1 == one1 || r1 == -zero1) {
        res_id = r0;
      } else if (r0 == r1) {
        res_id = r0;
      } else if (r0 == -r1) {
        res_id = zero1;
      } else {
        res_id = alloc_id();
        out << res_id << " and " << bool_sort << " " << r0 << " " << r1 << "\n";
      }
    } else {
      die("dangling AIGER variable in witness: " + std::to_string(v));
    }

    var2btor[v] = res_id;
    return neg ? -res_id : res_id;
  };

  // Collect witness.aig bad/output literals
  std::vector<uint32_t> wit_bad_lits;
  if (!wa.bads.empty()) wit_bad_lits = wa.bads;
  else wit_bad_lits = wa.outputs;

  std::vector<int64_t> bad_terms;
  for (int64_t mb : m.bads) bad_terms.push_back(mb);
  for (uint32_t wl : wit_bad_lits) {
    int64_t tb = translate_lit(wl);
    if (tb != zero1 && tb != -one1) bad_terms.push_back(tb);
  }

  // Emit init/next for any extra unmapped latches in witness.aig
  for (size_t k = 0; k < extra_latch_indices.size(); ++k) {
    uint32_t idx = extra_latch_indices[k];
    const auto &lt = wa.latches[idx];
    int64_t st_id = var2btor.at(lt.lit >> 1);
    if (lt.reset == 0) {
      int64_t iid = alloc_id();
      out << iid << " init " << bool_sort << " " << st_id << " " << zero1 << "\n";
    } else if (lt.reset == 1) {
      int64_t iid = alloc_id();
      out << iid << " init " << bool_sort << " " << st_id << " " << one1 << "\n";
    }
    int64_t nl = translate_lit(lt.next);
    int64_t nid = alloc_id();
    out << nid << " next " << bool_sort << " " << st_id << " " << nl << "\n";
  }

  // Add non-const init guards: (~f_init) /\ (s != init_expr)
  if (f_init_btor != 0) {
    for (const auto &[sid, expr_id] : bm.nonconst_inits) {
      const BtorLine &sl = m.line_of(sid);
      const BtorSort &s = m.sorts.at(sl.sort_id);
      if (s.is_array) {
        // Check if expr_id has scalar sort (constant-array init) or array sort
        const BtorLine &el = m.line_of(expr_id);
        const BtorSort &es = m.sorts.at(el.sort_id);
        if (!es.is_array) {
          uint32_t idx_w = m.bv_width(s.index_sort);
          size_t n = size_t{1} << idx_w;
          for (size_t e = 0; e < n; ++e) {
            int64_t c_id = alloc_id();
            out << c_id << " constd " << s.index_sort << " " << e << "\n";
            int64_t rd = alloc_id();
            out << rd << " read " << s.elem_sort << " " << sid << " " << c_id << "\n";
            int64_t neq_id = alloc_id();
            out << neq_id << " neq " << bool_sort << " " << rd << " " << expr_id << "\n";
            int64_t g_id = alloc_id();
            out << g_id << " and " << bool_sort << " " << -f_init_btor << " " << neq_id << "\n";
            bad_terms.push_back(g_id);
          }
        } else {
          int64_t neq_id = alloc_id();
          out << neq_id << " neq " << bool_sort << " " << sid << " " << expr_id << "\n";
          int64_t g_id = alloc_id();
          out << g_id << " and " << bool_sort << " " << -f_init_btor << " " << neq_id << "\n";
          bad_terms.push_back(g_id);
        }
      } else {
        int64_t neq_id = alloc_id();
        out << neq_id << " neq " << bool_sort << " " << sid << " " << expr_id << "\n";
        int64_t g_id = alloc_id();
        out << g_id << " and " << bool_sort << " " << -f_init_btor << " " << neq_id << "\n";
        bad_terms.push_back(g_id);
      }
    }
  }

  // Emit final bad
  int64_t final_bad = zero1;
  if (!bad_terms.empty()) {
    final_bad = bad_terms[0];
    for (size_t i = 1; i < bad_terms.size(); ++i) {
      int64_t or_id = alloc_id();
      out << or_id << " or " << bool_sort << " " << final_bad << " " << bad_terms[i] << "\n";
      final_bad = or_id;
    }
  }
  if (final_bad < 0) {
    int64_t pos_bad = alloc_id();
    out << pos_bad << " not " << bool_sort << " " << -final_bad << "\n";
    final_bad = pos_bad;
  }
  int64_t bad_line_id = alloc_id();
  out << bad_line_id << " bad " << final_bad << "\n";
}

// ============================================================================
// Counterexample Lifter: ABC CEX -> BTOR2 witness trace (for btorsim)
// ============================================================================
// ABC's `write_cex -n <file>` outputs one line per PI/frame or `write_cex <file>`
// outputs a flat bitstring: <nRegs init bits> <frame0 PIs> <frame1 PIs> ...
// We parse the binary/text output of `write_cex -a <file>` (ASCII bitstring).

static void lift_cex(const std::string &model_path,
                     const std::string &map_path,
                     const std::string &cex_path,
                     const std::string &out_trace_path) {
  BtorModel m = parse_btor2_file(model_path);
  BitBlastMap bm = read_map(map_path);

  std::ifstream in(cex_path);
  if (!in) die("cannot open CEX file: " + cex_path);

  // Parse AIGER 1.9 witness trace produced by `write_cex -a`:
  //   1
  //   b0
  //   <init latch line (may be empty if L==0)>
  //   <frame 0 PI line>
  //   ...
  //   .
  std::vector<std::string> lines;
  std::string ln;
  while (std::getline(in, ln)) {
    while (!ln.empty() && (ln.back() == '\r' || ln.back() == '\n')) ln.pop_back();
    lines.push_back(ln);
  }
  size_t pos = 0;
  // Skip "1" and "b..." lines
  while (pos < lines.size() && (lines[pos] == "1" || (!lines[pos].empty() && lines[pos][0] == 'b')))
    ++pos;
  // Next line is initial latch state
  if (pos < lines.size() && lines[pos] != ".") ++pos;

  std::vector<std::string> frame_pis;
  while (pos < lines.size() && lines[pos] != ".") {
    frame_pis.push_back(lines[pos]);
    ++pos;
  }
  if (frame_pis.empty()) frame_pis.push_back(std::string(bm.n_pis, '0'));

  // Index inputs and states in BTOR2 order (0-based position among inputs/states)
  std::unordered_map<int64_t, size_t> input_pos, state_pos;
  for (size_t i = 0; i < m.inputs.size(); ++i) input_pos[m.inputs[i]] = i;
  for (size_t i = 0; i < m.states.size(); ++i) state_pos[m.states[i]] = i;

  std::ofstream out(out_trace_path);
  if (!out) die("cannot write BTOR2 trace: " + out_trace_path);

  out << "sat\n";
  // Emit b0 (or all bad indices; btorsim checks the violated bad)
  out << "b0\n";

  // Frame 0 initial state (#0) for uninitialized states (if any)
  std::map<size_t, std::string> init_state_vals;
  const std::string &f0 = frame_pis[0];
  for (uint32_t p = 0; p < bm.n_pis && p < f0.size(); ++p) {
    const auto &e = bm.pis[p];
    if (e.kind == "init_pi" || e.kind == "state_free") {
      size_t spos = state_pos.at(e.btor_id);
      uint32_t w = m.bv_width(m.line_of(e.btor_id).sort_id);
      if (!init_state_vals.count(spos)) init_state_vals[spos] = std::string(w, '0');
      char bit = (f0[p] == '1') ? '1' : '0';
      init_state_vals[spos][w - 1 - e.bit_idx] = bit;
    }
  }
  if (!init_state_vals.empty()) {
    out << "#0\n";
    for (const auto &[spos, val] : init_state_vals) {
      out << spos << " " << val << "\n";
    }
  }

  // Input assignments per frame (@0, @1, ...)
  for (size_t f = 0; f < frame_pis.size(); ++f) {
    out << "@" << f << "\n";
    const std::string &fp = frame_pis[f];
    std::map<size_t, std::string> in_vals;
    for (uint32_t p = 0; p < bm.n_pis && p < fp.size(); ++p) {
      const auto &e = bm.pis[p];
      if (e.kind == "input") {
        size_t ipos = input_pos.at(e.btor_id);
        uint32_t w = m.bv_width(m.line_of(e.btor_id).sort_id);
        if (!in_vals.count(ipos)) in_vals[ipos] = std::string(w, '0');
        char bit = (fp[p] == '1') ? '1' : '0';
        in_vals[ipos][w - 1 - e.bit_idx] = bit;
      }
    }
    for (const auto &[ipos, val] : in_vals) {
      out << ipos << " " << val << "\n";
    }
  }
  out << ".\n";
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 2) {
    std::cerr << "Usage:\n"
              << "  btor2abc bitblast <model.btor2> <out.aig> <out.map>\n"
              << "  btor2abc lift     <model.btor2> <model.map> <witness.aig> <out_witness.btor2>\n"
              << "  btor2abc lift-cex <model.btor2> <model.map> <cex.txt> <out_trace.btor2>\n";
    return 1;
  }
  std::string cmd = argv[1];
  if (cmd == "bitblast") {
    if (argc != 5) die("bitblast requires 3 arguments: <model.btor2> <out.aig> <out.map>");
    BtorModel m = parse_btor2_file(argv[2]);
    BitBlaster bb(m);
    bb.run(argv[3], argv[4]);
    return 0;
  }
  if (cmd == "lift") {
    if (argc != 6) die("lift requires 4 arguments: <model.btor2> <model.map> <witness.aig> <out_witness.btor2>");
    lift_witness(argv[2], argv[3], argv[4], argv[5]);
    return 0;
  }
  if (cmd == "lift-cex") {
    if (argc != 6) die("lift-cex requires 4 arguments: <model.btor2> <model.map> <cex.txt> <out_trace.btor2>");
    lift_cex(argv[2], argv[3], argv[4], argv[5]);
    return 0;
  }
  die("unknown subcommand: " + cmd);
}
