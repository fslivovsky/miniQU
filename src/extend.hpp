#ifndef MINIQU_EXTEND_HPP_INCLUDED
#define MINIQU_EXTEND_HPP_INCLUDED

#include "constraint.hpp"
#include "lit.hpp"

#include <cstdint>
#include <vector>

namespace miniqu {

// The extension stack ('extend.cpp'): what is needed to give a replaced
// decision variable a value, or to make it a variable of the solver again.
struct Extender {
  // 'var' was replaced by 'repr' in the constraints of 'kind'.  'ids' are
  // the proof ids of the constraints (repr, ~var) and (~repr, var) of that
  // kind, which stay in the proof as long as the entry is live.
  struct Entry {
    Var var; // 'no_var' once the variable was restored
    Lit repr;
    Kind kind;
    uint64_t ids[2];
  };
  std::vector<Entry> stack;    // in the order of the replacements
  std::vector<uint32_t> entry; // per variable: one plus its live entry
};

} // namespace miniqu

#endif
