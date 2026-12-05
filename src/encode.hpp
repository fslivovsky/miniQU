#ifndef MINIQU_ENCODE_HPP_INCLUDED
#define MINIQU_ENCODE_HPP_INCLUDED

#include "circuit.hpp"
#include "miniqu.hpp"
#include "parse.hpp"

namespace miniqu {

// Hand a formula to the solver through the public interface only: first all
// variables in prefix order, then all constraints.

// The dual Plaisted-Greenbaum encoding of a circuit (ARCHITECTURE 4.4). The
// circuit must have been through 'parse_qcir', that is, be resolved with
// redundant gates removed and polarities computed.  With 'early_tseitin'
// the variables of a gate are placed right after the innermost block of the
// variables it depends on, otherwise innermost.
// A non-negative 'cone_limit' gives the gate variables the dependencies of
// their cones ('Solver::set_dependencies', '--conedeps'), with lists of at
// most that many variables.
void encode (const Circuit &, Solver &, bool early_tseitin,
             int cone_limit = -1, bool expansion = false);

// Quantifier prefix and clauses of a QDIMACS file.
void encode_qdimacs (const Qdimacs &, Solver &);

} // namespace miniqu

#endif
