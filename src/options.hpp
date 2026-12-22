#ifndef MINIQU_OPTIONS_HPP_INCLUDED
#define MINIQU_OPTIONS_HPP_INCLUDED

#include <cstdio>
#include <span>
#include <string>
#include <string_view>

namespace miniqu {

// All options are integers and are declared here and nowhere else
// (ARCHITECTURE 9.1).  Fractions are percent or per mille.  The low end of
// every interval is the smallest value the code can run with, so that
// stress configurations can make every scheduled event fire on small
// instances.
//
//      name         default  low  high  description
#define OPTIONS \
  OPTION (mode, 0, 0, 2, \
          "0=Q-resolution, 1=QU-resolution, 2=long-distance") \
  OPTION (dl, 1, 0, 1, "dependency learning") \
  OPTION (cert, 0, 0, 1, "print the certificate (V line)") \
  OPTION (qcir, 0, 0, 1, "read QCIR even if the file is not recognised") \
  OPTION (earlytseitin, 1, 0, 1, "early Tseitin variable introduction") \
  OPTION (verb, 1, 0, 3, "verbosity level") \
  OPTION (ccminmode, 3, 0, 3, \
          "learnt minimisation: 0=none 1=basic 2=deep 3=deep+reduction") \
  OPTION (legacyanalyze, 0, 0, 1, "analysis as in the old solver") \
  OPTION (conedeps, 1, 0, 1, \
          "gate variables depend only on the cone of their gate (QCIR " \
          "input, mode 0; off with legacyanalyze, cert and trace)") \
  OPTION (conelimit, 64, 0, 1000000000, \
          "largest set of variables stored per gate, with conedeps") \
  OPTION (phasesaving, 2, 0, 2, "0=none, 1=limited, 2=full") \
  OPTION (luby, 1, 0, 1, "Luby restart sequence (else geometric)") \
  OPTION (rfirst, 100, 1, 1000000000, "first restart interval") \
  OPTION (rinc, 200, 100, 1000000000, "restart increase in percent") \
  OPTION (vardecay, 950, 1, 999, "variable score decay in per mille") \
  OPTION (gcfrac, 20, 0, 100, \
          "wasted arena percent that triggers collection, 0=always") \
  OPTION (minlearnts, 0, 0, 1000000000, "minimum learnt limit") \
  OPTION (proofbinary, 0, 0, 1, "write proofs in binary format") \
  OPTION (cpulim, 0, 0, 1000000000, "CPU time limit in seconds, 0=none") \
  OPTION (memlim, 0, 0, 1000000000, "memory limit in MB, 0=none") \
  OPTION (check, 0, 0, 1, "check every learnt constraint internally") \
  OPTION (log, 0, 0, 1, "print LOG lines (needs MINIQU_LOGGING)") \
  OPTION (seed, 0, 0, 1000000000, "random initial scores if nonzero") \
  OPTION (reduceint, 300, 0, 1000000000, \
          "reduce every n-th (arithmetically growing) conflict " \
          "interval, 0=never") \
  OPTION (reducetarget, 75, 10, 100, \
          "percent of the reduction candidates deleted") \
  OPTION (reducesize, 0, 0, 1, \
          "also reduce when the learnt constraints exceed the MiniSat " \
          "size limit") \
  OPTION (tiers, 1, 0, 1, \
          "recently used learnt constraints survive reduction") \
  OPTION (glueupdate, 1, 0, 1, \
          "recompute the glue of learnt constraints used in analysis") \
  OPTION (tier1glue, 2, 0, 1000000000, \
          "learnt constraints up to this glue are kept") \
  OPTION ( \
      tier2glue, 6, 0, 1000000000, \
      "learnt constraints up to this glue are used for two reductions") \
  OPTION (recomputetier, 0, 0, 1, \
          "tier limits per kind from the usage of learnt constraints") \
  OPTION (tier1limit, 50, 0, 100, \
          "percent of the uses that tier 1 covers, with recomputetier") \
  OPTION (tier2limit, 90, 0, 100, \
          "percent of the uses that tier 2 covers, with recomputetier") \
  OPTION (tier1minglue, 0, 0, 100, \
          "lowest tier 1 limit, with recomputetier") \
  OPTION (tier2minglue, 0, 0, 100, \
          "lowest tier 2 limit, with recomputetier") \
  OPTION (rootsimp, 1, 0, 1, \
          "root-level simplification (modes 0 and 1; off in mode 2)") \
  OPTION (rootsimpdelay, 1, 0, 1, \
          "simplify at the root only after as many propagations as " \
          "stored literals") \
  OPTION (depreset, 5, 1, 1000000000, \
          "reset dependencies every n restarts, with restartmode=0") \
  OPTION (depresetmax, 100, 0, 1000000000, \
          "skip a due dependency reset while the dependencies learnt " \
          "since the last one exceed this percent of the learnt " \
          "constraints, 0=never skip") \
  OPTION (restartmode, 0, 0, 1, \
          "0=Luby/geometric schedule, 1=glue averages per kind") \
  OPTION (restartint, 2, 1, 1000000000, \
          "minimum conflicts between two restarts, with restartmode=1") \
  OPTION (restartmargin, 10, 0, 100, \
          "percent the fast glue average must exceed the slow one by") \
  OPTION (emagluefast, 33, 1, 1000000000, \
          "window of the fast glue average") \
  OPTION (emaglueslow, 100000, 1, 1000000000, \
          "window of the slow glue average") \
  OPTION (depresetint, 5000, 1, 1000000000, \
          "reset dependencies every n conflicts, with restartmode=1") \
  OPTION (reusetrail, 1, 0, 1, \
          "keep the trail prefix whose decisions a restart would redo") \
  OPTION (elim, 1, 0, 1, \
          "bounded variable elimination (QCIR input, modes 0 and 1)") \
  OPTION ( \
      elimclause, 1, 0, 1, \
      "eliminate existential variables by clause resolution, with elim") \
  OPTION (elimcube, 1, 0, 1, \
          "eliminate universal variables by cube resolution, with elim") \
  OPTION (elimpre, 1, 0, 1, "eliminate before the search, with elim") \
  OPTION (eliminp, 1, 0, 1, "eliminate in inprocessing rounds, with elim") \
  OPTION (elimint, 2000, 1, 1000000000, \
          "conflicts between elimination rounds (growing arithmetically)") \
  OPTION (elimbound, 0, 0, 1000000000, \
          "additional constraints an elimination may add") \
  OPTION (elimboundmax, 16, 0, 1000000000, \
          "largest bound on additional constraints, with elim") \
  OPTION ( \
      elimsubsume, 1, 0, 1, \
      "do not add resolvents subsumed by a stored constraint, with elim") \
  OPTION (elimocclim, 100, 1, 1000000000, \
          "occurrence limit per literal of an eliminated variable") \
  OPTION (elimclslim, 100, 2, 1000000000, "size limit of a resolvent") \
  OPTION (elimticks, 100000000, 0, 1000000000, \
          "literal visits one elimination round may spend") \
  OPTION ( \
      vivify, 1, 0, 1, \
      "vivify learnt constraints in inprocessing rounds (modes 0 and 1)") \
  OPTION (vivifyclause, 1, 0, 1, "vivify learnt clauses, with vivify") \
  OPTION (vivifycube, 1, 0, 1, "vivify learnt cubes, with vivify") \
  OPTION ( \
      vivifyint, 2000, 1, 1000000000, \
      "conflicts between vivification rounds (growing arithmetically)") \
  OPTION (vivifyticks, 2000000, 0, 1000000000, \
          "propagation ticks one vivification round may spend") \
  OPTION (vivifyonce, 1, 0, 1, \
          "do not retry constraints that vivification left unchanged") \
  OPTION (vivifytier, 2, 1, 3, \
          "vivify learnt constraints of tier 1, up to tier 2, or all") \
  OPTION (probe, 1, 0, 1, \
          "failed literal probing in inprocessing rounds (modes 0 and 1)") \
  OPTION (probeclause, 1, 0, 1, "probe on the clauses, with probe") \
  OPTION (probecube, 1, 0, 1, "probe on the cubes, with probe") \
  OPTION (probepre, 1, 0, 1, "probe before the search, with probe") \
  OPTION (probeint, 2000, 1, 1000000000, \
          "conflicts between probing rounds (growing arithmetically)") \
  OPTION (probeticks, 10000000, 0, 1000000000, \
          "propagation ticks one probing round may spend") \
  OPTION (probehbr, 1, 0, 1, \
          "learn hyper binary resolvents while probing, with probe") \
  OPTION (decompose, 0, 0, 1, \
          "replace variables by equivalent literals (modes 0 and 1)") \
  OPTION (decomposeclause, 1, 0, 1, \
          "replace existential variables in the clauses, with decompose") \
  OPTION (decomposecube, 1, 0, 1, \
          "replace universal variables in the cubes, with decompose") \
  OPTION (decomposedecision, 1, 0, 1, \
          "also replace decision variables (extension stack; this is " \
          "what makes decompose apply to QDIMACS input)") \
  OPTION (decomposeouter, 1, 0, 1, \
          "also replace a variable by an equivalent literal of the " \
          "other quantifier that it depends on") \
  OPTION (decomposepre, 1, 0, 1, \
          "a round before the search, with decompose") \
  OPTION (decomposeint, 2000, 1, 1000000000, \
          "conflicts between rounds of decompose (growing " \
          "arithmetically); a round also follows every probing round " \
          "that learnt a hyper binary resolvent") \
  OPTION (subsume, 1, 0, 1, \
          "subsumption and strengthening in inprocessing rounds (modes " \
          "0 and 1)") \
  OPTION (subsumeclause, 1, 0, 1, "on the clauses, with subsume") \
  OPTION (subsumecube, 1, 0, 1, "on the cubes, with subsume") \
  OPTION (subsumepre, 1, 0, 1, "a round before the search, with subsume") \
  OPTION (subsumeint, 2000, 1, 1000000000, \
          "conflicts between rounds of subsume (growing arithmetically)") \
  OPTION (subsumeticks, 20000000, 0, 1000000000, \
          "literal and list visits one round of subsume may spend") \
  OPTION (subsumeocclim, 100, 1, 1000000000, \
          "constraints connected per literal, with subsume") \
  OPTION (subsumesize, 1000, 2, 1000000000, \
          "largest constraint that takes part, with subsume") \
  OPTION (expand, 1, 0, 1, \
          "lazy expansion of universal variables (QCIR input, mode 0 " \
          "with conedeps; off with check unless given)") \
  OPTION (expanddual, 1, 0, 1, \
          "lazy expansion of existential variables on the cube side: " \
          "at a cube conflict the negated circuit is copied under the " \
          "values of the existential variables (as expandmode=0)") \
  OPTION (expandmode, 0, 0, 6, \
          "0=copy the circuit under all universal variables and assert " \
          "its output, 1=copy what the blocking gates of a learnt clause " \
          "are computed from and assert the instantiated clause, 2=copy " \
          "the circuit under the universal literals of such a clause " \
          "once they have blocked expandfreq clauses, 3=the same, " \
          "and under them together with the assignments of the copies " \
          "in the blocked clause, every expandfreq-th time, 4=copy the " \
          "circuit under the universal blocks from the outermost one " \
          "that blocks a learnt clause inwards, 5=under the universal " \
          "blocks that have a blocking literal only, 6=instantiate the " \
          "gates with a root value above a conflict under the universal " \
          "variables they depend on") \
  OPTION (expandfreq, 10, 1, 1000000000, \
          "clauses the same universal literals must block before the " \
          "circuit is copied under them, with expandmode=2") \
  OPTION (expandbatch, 50, 1, 1000000000, \
          "clauses waiting for expansion that force a return to the " \
          "root, with expandmode=1") \
  OPTION (expandint, 1, 1, 1000000000, \
          "consider every n-th clause conflict for expansion") \
  OPTION (expanddecide, 1, 0, 1, \
          "copies of existential input variables are decision " \
          "variables (0: they are only assigned by propagation)") \
  OPTION (expandfly, 0, 0, 1, \
          "with expandmode 0 or 6: add the copies where the search is, " \
          "without going back to the root") \
  OPTION (expandlink, 0, 0, 3, \
          "clauses that give a copy the value of what it copies when " \
          "the assignment it was made under holds: 1=copies of input " \
          "variables, 2=also new copies of gates and the output, 3=also " \
          "every gate the assignment changes (expandmode=0)") \
  OPTION (expandphase, 0, 0, 1, \
          "a copy of an input variable starts with the saved phase of " \
          "the input (0: false, as every new variable)") \
  OPTION (expandkeep, 0, 0, 1000000000, \
          "forget the expansions used least when the live variables " \
          "added by expansion exceed this percentage of the original " \
          "ones, 0=never") \
  OPTION (expandmax, 1000, 0, 1000000000, \
          "new variables expansion may add, in percent of the variables") \
  OPTION (profile, 0, 0, 3, "profiling level")

struct Options {
#define OPTION(NAME, DEFAULT, LOW, HIGH, DESCRIPTION) int NAME = DEFAULT;
  OPTIONS
#undef OPTION

  // False if the name is unknown or the value is out of range; the options
  // are left unchanged then.
  bool set (std::string_view name, int value);

  // The value of a known option; unknown names are fatal.
  int get (std::string_view name) const;

  static void print_usage (FILE *);
};

struct OptionInfo {
  const char *name;
  int default_value, low, high;
  const char *description;
};

std::span<const OptionInfo> option_table ();

// Parses one command line argument of the forms '--name=value', '--name'
// (value 1) and '--no-name' (value 0).  One leading dash is accepted too
// and hyphens inside the name are ignored, so '-ccmin-mode=3' sets
// 'ccminmode'. Returns false for anything else, in particular for
// non-integer values such as '--proof=FILE': those are application
// arguments.  The name is not checked against the table; 'Options::set'
// does that.
bool parse_option (const char *arg, std::string &name, int &value);

} // namespace miniqu

#endif
