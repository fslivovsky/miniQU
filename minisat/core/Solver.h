/****************************************************************************************[Solver.h]
Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
Copyright (c) 2007-2010, Niklas Sorensson

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT
OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
**************************************************************************************************/

#ifndef Minisat_Solver_h
#define Minisat_Solver_h

#include <fstream>
#include <memory>
#include <vector>

#include "minisat/mtl/Vec.h"
#include "minisat/mtl/Heap.h"
#include "minisat/mtl/Alg.h"
#include "minisat/mtl/IntMap.h"
#include "minisat/utils/Options.h"
#include "minisat/core/SolverTypes.h"

namespace Minisat {

enum ConstraintTypes { Clauses = 0, Terms = 1 };

// For sorting literals.

struct Lt_Lits {
    bool operator () (Lit x, Lit y) { return var(x) < var(y); }
};

//=================================================================================================
// Solver -- the main class:

class Solver {
public:

    // Constructor/Destructor:
    //
    Solver();
    virtual ~Solver();

    // Problem specification:
    //
    Var     newVar    (Var alias, lbool upol = l_Undef, bool dvar = true); // Add a new variable with parameters specifying variable mode.
    void    releaseVar(Lit l);                                  // Make literal true and promise to never refer to variable again.
    void    setVarType(Var x, bool is_existential, int depth);

    bool    addClause (const vec<Lit>& ps);                     // Add a clause to the solver. 
    bool    addClauseInternal (const vec<Lit>& ps, int proof_gate = 0); // Add a clause to the solver (using internal variables). For proofs, 'proof_gate'
                                                                // is the number of the gate whose definition implies the clause (0: output).
    bool    addEmptyClause();                                   // Add the empty clause, making the solver contradictory.
    bool    addClause (Lit p);                                  // Add a unit clause to the solver. 
    bool    addClause (Lit p, Lit q);                           // Add a binary clause to the solver. 
    bool    addClause (Lit p, Lit q, Lit r);                    // Add a ternary clause to the solver. 
    bool    addClause (Lit p, Lit q, Lit r, Lit s);             // Add a quaternary clause to the solver. 
    bool    addClause_(      vec<Lit>& ps);                     // Add a clause to the solver without making superflous internal copy. Will
                                                                // change the passed vector 'ps'.
    lbool   addTerm(const vec<Lit>& term, int proof_gate = 0);  // Add a term.
    void    setProofVar(Var x, int number);                     // Set the number of a variable in proofs.
                                                    

    // Solving:
    //
    bool    simplify     ();                        // Removes already satisfied clauses.
    bool    solve        (const vec<Lit>& assumps); // Search for a model that respects a given set of assumptions.
    lbool   solveLimited (const vec<Lit>& assumps); // Search for a model that respects a given set of assumptions (With resource constraints).
    bool    solve        ();                        // Search without assumptions.
    bool    solve        (Lit p);                   // Search for a model that respects a single assumption.
    bool    solve        (Lit p, Lit q);            // Search for a model that respects two assumptions.
    bool    solve        (Lit p, Lit q, Lit r);     // Search for a model that respects three assumptions.
    bool    okay         () const;                  // FALSE means solver is in a conflicting state

    bool    implies      (const vec<Lit>& assumps, vec<Lit>& out);

    // Iterate over clauses and top-level assignments:
    ClauseIterator clausesBegin() const;
    ClauseIterator clausesEnd()   const;
    TrailIterator  trailBegin()   const;
    TrailIterator  trailEnd  ()   const;

    void    toDimacs     (FILE* f, const vec<Lit>& assumps);            // Write CNF to file in DIMACS-format.
    void    toDimacs     (const char *file, const vec<Lit>& assumps);
    void    toDimacs     (FILE* f, Clause& c, vec<Var>& map, Var& max);

    // Convenience versions of 'toDimacs()':
    void    toDimacs     (const char* file);
    void    toDimacs     (const char* file, Lit p);
    void    toDimacs     (const char* file, Lit p, Lit q);
    void    toDimacs     (const char* file, Lit p, Lit q, Lit r);
    
    // Variable mode:
    // 
    void    setPolarity    (Var v, lbool b); // Declare which polarity the decision heuristic should use for a variable. Requires mode 'polarity_user'.
    void    setDecisionVar (Var v, bool b);  // Declare if a variable should be eligible for selection in the decision heuristic.

    // QBF specific:
    //
    void    addQuantifierBlock(vec<Var>& variables, bool existential); // Add a quantifier block.
    void    traceVector(const vec<Lit>& lits, bool newline=true);
    void    traceResolvent(Var rightmost_primary, Var pivot, Var r, bool primary_type);
    void    traceReduction(vec<Lit>& lits, bool primary_type);
    void    traceConstraint(uint64_t id, bool constraint_type, const vec<Lit>& lits, const vec<uint64_t>& premise_ids);
    void    traceInitialTerm();
    void    addOriginalWithProof(vec<Lit>& lits, bool ct, int proof_gate);
    void    proofNumber(uint64_t n);
    void    proofLits(const vec<Lit>& lits);
    void    proofOriginal(uint64_t id, bool ct, int gate, const vec<Lit>& lits);
    void    proofDerived(uint64_t id, bool ct, const vec<Lit>& lits, const vec<uint64_t>& premise_ids);
    void    proofDelete(uint64_t id);
    int     computeLBD(vec<Lit>& lits);
    void    reduce(vec<Lit>& lits, bool primary_type);
    int     removeReducible(vec<Lit>& lits, int n, bool ct, int from);
    void    setDependencies(Var x, int bound, const vec<Var>& extra); // Set which secondary variables 'x' depends on (see 'removeReducible').

    // Read state:
    //
    lbool   value      (Var x) const;       // The current value of a variable.
    lbool   value      (Lit p) const;       // The current value of a literal.
    lbool   modelValue (Var x) const;       // The value of a variable in the last model. The last call to solve must have been satisfiable.
    lbool   modelValue (Lit p) const;       // The value of a literal in the last model. The last call to solve must have been satisfiable.
    int     nAssigns   ()      const;       // The current number of assigned literals.
    int     nClauses   ()      const;       // The current number of original clauses.
    int     nLearnts   (bool ct) const;       // The current number of learnt clauses/terms.
    int     nVars      ()      const;       // The current number of variables.
    int     nFreeVars  ()      const;
    void    printStats ()      const;       // Print some current statistics to standard output.

    // Resource contraints:
    //
    void    setConfBudget(int64_t x);
    void    setPropBudget(int64_t x);
    void    budgetOff();
    void    interrupt();          // Trigger a (potentially asynchronous) interruption of the solver.
    void    clearInterrupt();     // Clear interrupt indicator flag.

    // Memory managment:
    //
    virtual void garbageCollect();
    void    checkGarbage(double gf);
    void    checkGarbage();

    // Partial certificate for QBF.
    void getPartialCertificate(vec<Lit>& certificate) const;

    // Extra results: (read-only member variable)
    //
    vec<lbool> model;             // If problem is satisfiable, this vector contains the model (if any).
    LSet       conflict;          // If problem is unsatisfiable (possibly under assumptions),
                                  // this vector represent the final conflict clause expressed in the assumptions.

    // Mode of operation:
    //
    bool      use_dependency_learning;
    int       mode;
    int       verbosity;
    double    var_decay;
    double    clause_decay;
    double    random_var_freq;
    double    random_seed;
    bool      luby_restart;
    int       ccmin_mode;         // Controls conflict clause/term minimization (0=none, 1=basic, 2=deep, 3=deep with reduction).
    bool      legacy_analyze;     // Use the old conflict analysis in mode 0 (it is always used in mode 1).
    int       phase_saving;       // Controls the level of phase saving (0=none, 1=limited, 2=full).
    bool      rnd_pol;            // Use random polarities for branching heuristics.
    bool      rnd_init_act;       // Initialize variable activities with a small random value.
    double    garbage_frac;       // The fraction of wasted memory allowed before a garbage collection is triggered.
    int       min_learnts_lim;    // Minimum number to set the learnts limit to.

    int       restart_first;      // The initial restart limit.                                                                (default 100)
    double    restart_inc;        // The factor with which the restart limit is multiplied in each restart.                    (default 1.5)
    bool      cone_deps;          // Gate variables have dependencies given by the cone of the gate (set by the QCIR front end).
    bool      trace;              // If true, proof tracing is activated.
    bool      proof;              // If true, a QLRUP proof is written (see doc/proof-format.md).
    bool      proof_binary;       // Write the proof in binary format.
    double    learntsize_factor;  // The intitial limit for learnt clauses is a factor of the original clauses.                (default 1 / 3)
    double    learntsize_inc;     // The limit for learnt clauses is multiplied with this factor each restart.                 (default 1.1)

    int       learntsize_adjust_start_confl;
    double    learntsize_adjust_inc;

    std::ofstream trace_file;

    // Statistics: (read-only member variable)
    //
    uint64_t solves, starts, decisions, rnd_decisions, propagations, conflicts, nr_dependencies;
    uint64_t dec_vars, num_clauses, clauses_literals, max_literals, tot_literals;
    uint64_t num_learnts[2];
    uint64_t learnts_literals[2];

protected:

    // Helper structures:
    //
    struct VarData { CRef reason; int level; bool constraint_type; };
    static inline VarData mkVarData(CRef cr, int l, bool constraint_type){ VarData d = {cr, l, constraint_type}; return d; }

    struct Watcher {
        CRef cref;
        Lit  blocker;
        Watcher(CRef cr, Lit p) : cref(cr), blocker(p) {}
        bool operator==(const Watcher& w) const { return cref == w.cref; }
        bool operator!=(const Watcher& w) const { return cref != w.cref; }
    };

    struct WatcherDeleted
    {
        const ClauseAllocator& ca;
        WatcherDeleted(const ClauseAllocator& _ca) : ca(_ca) {}
        bool operator()(const Watcher& w) const { return ca[w.cref].mark() == 1; }
    };

    struct VarOrderLt {
        const IntMap<Var, double>&  activity;
        bool operator () (Var x, Var y) const { return activity[x] > activity[y]; }
        VarOrderLt(const IntMap<Var, double>&  act) : activity(act) { }
    };

    // For clause/term minimization: a literal together with the result of 'minimize()'.
    struct MinimizeKey {
        int bound;
        Lit lit;
        MinimizeKey(int b = 0, Lit l = lit_Undef) : bound(b), lit(l) {}
        bool operator<(const MinimizeKey& other) const { return bound < other.bound; }
    };

    struct ShrinkStackElem {
        uint32_t i;
        Lit      l;
        ShrinkStackElem(uint32_t _i, Lit _l) : i(_i), l(_l){}
    };

    // Solver state:
    //
    vec<CRef>           clauses;          // List of problem clauses.
    vec<CRef>           learnts;          // List of learnt clauses.
    vec<Lit>            trail;            // Assignment stack; stores all assigments made in the order they were made.
    vec<int>            trail_lim;        // Separator indices for different decision levels in 'trail'.
    vec<Lit>            assumptions;      // Current set of assumptions provided to solve by the user.

    VMap<double>        activity;         // A heuristic measurement of the activity of a variable.
    VMap<lbool>         assigns;          // The current assignments.
    VMap<char>          polarity;         // The preferred polarity of each variable.
    VMap<lbool>         user_pol;         // The users preferred polarity of each variable.
    VMap<char>          decision;         // Declares if a variable is eligible for selection in the decision heuristic.
    VMap<VarData>       vardata;          // Stores reason and level for each variable.
    typedef OccLists<Lit, vec<Watcher>, WatcherDeleted, MkIndexLit> WatchLists;
    std::unique_ptr<WatchLists>
                        watches[2];       // '(*watches[ct])[lit]' is a list of constraints of type 'ct' watching 'lit' (will go there if literal becomes true).

    std::vector<std::unique_ptr<Heap<Var,VarOrderLt>>>
                        order_heaps;      // Priority queues of variables ordered with respect to the variable activity
                                          // (one per quantifier block, or a single one with dependency learning).

    bool                ok;               // If FALSE, the constraints are already unsatisfiable. No part of the solver state may be used!
    lbool               input_status;     // l_Undef unless a universal unit clause (l_False) or an existential unit term (l_True) have been added.
    double              cla_inc;          // Amount to bump next clause with.
    double              var_inc;          // Amount to bump next variable with.
    int                 qhead;            // Head of queue (as index into the trail -- no more explicit propagation queue in MiniSat).
    int                 simpDB_assigns;   // Number of top-level assignments since last execution of 'simplify()'.
    int64_t             simpDB_props;     // Remaining number of propagations that must be made before next execution of 'simplify()'.
    double              progress_estimate;// Set by 'search()'.
    bool                remove_satisfied; // Indicates whether possibly inefficient linear scan for satisfied clauses should be performed in 'simplify'.
    Var                 next_var;         // Next variable to be created.
    ClauseAllocator     ca;

    vec<Var>            released_vars;
    vec<Var>            free_vars;

    // Temporaries (to reduce allocation overhead). Each variable is prefixed by the method in which it is
    // used, exept 'seen' wich is used in several places.
    //

    vec<char>           seen;
    vec<int>            removable_if;
    vec<Var>            minimize_seen;
    vec<MinimizeKey>    minimize_keys;
    vec<Lit>            analyze_lits;     // Literals added to the resolvent during 'analyzeQ()'.
    vec<int>            dep_bound;        // 'x' depends on the secondary variables below 'dep_bound[x]' ...
    vec<vec<Var> >      dep_extra;        // ... and on those in 'dep_extra[x]'.
    vec<char>           dep_mark;
    vec<Lit>            reduce_tmp;
    vec<int>            level_count;      // Number of primary literals of the resolvent per decision level.
    vec<Var>            level_blocked;    // Leftmost secondary variable of the resolvent per decision level.
    vec<ShrinkStackElem>analyze_stack;
    vec<Lit>            analyze_toclear;
    vec<Lit>            add_tmp;
    double              max_learnts;
    double              learntsize_adjust_confl;
    int                 learntsize_adjust_cnt;

    // QBF specific member variables.
    vec<vec<Var>>       quantifier_blocks;
    vec<vec<Var>>       quantifier_blocks_decision_overflow;
    vec<vec<Var>>       variables_at;
    vec<int>            seen_at;
    //vec<char>           quantifier_blocks_type;
    vec<char>           quantifier_blocks_type;
    vec<int>            quantifier_blocks_unassigned; // Number of unassigned decision variables per block (unused with dependency learning).
    //vec<char>           variable_type;
    vec<char>           variable_type;
    vec<int>            variable_depth;
    vec<char>           in_term;
    vec<int>            variable_names;
    VMap<Var>           alias_to_internal;
    VMap<vec<Var>>      dependencies;
    VMap<vec<Var>>      dependency_watched_variables;
    int                 dqhead;            // Head of queue (as index into the trail) of watched dependencies to update.
    CRef                initial_term_ref;
    vec<CRef>           terms;
    Var                 max_alias;
    CMap<uint64_t>      constraint_ID;    // Constraint IDs for tracing and proofs.
    bool                record_ids;       // Constraint IDs are needed (for tracing or proofs).
    FILE*               proof_file;
    vec<int>            proof_var;        // The number of each variable in proofs.
    vec<Lit>            outermost_assignment;
    uint64_t            running_id;

    // Resource contraints:
    //
    int64_t             conflict_budget;    // -1 means no budget.
    int64_t             propagation_budget; // -1 means no budget.
    bool                asynch_interrupt;

    // Main internal methods:
    //
    Heap<Var,VarOrderLt>&
             orderHeap        (Var x);                                                 // The decision order priority queue of a variable.
    void     insertVarOrder   (Var x);                                                 // Insert a variable in the decision order priority queue.
    Lit      pickBranchLit    ();                                                      // Return the next decision variable.
    void     newDecisionLevel ();                                                      // Begins a new decision level.
    void     uncheckedEnqueue (Lit p, CRef from = CRef_Undef, 
                               bool constraint_type = ConstraintTypes::Clauses);       // Enqueue a literal. Assumes value of literal is undefined.
    bool     enqueue          (Lit p, CRef from = CRef_Undef);                         // Test if fact 'p' contradicts current state, enqueue otherwise.
    CRef     propagate        (bool& ct);                                              // Perform unit propagation. Returns possibly conflicting clause.
    CRef     propagateLDQ     (bool& ct);
    void     cancelUntil      (int level_to);                                          // Backtrack until a certain level.
    void     analyze          (CRef confl, vec<Lit>& out_learnt, int& out_btlevel, 
                               bool& learn_dependency, bool& ct);                      // (bt = backtrack)
    void     analyzeLDQ       (CRef confl, vec<Lit>& out_learnt, int& out_btlevel, 
                               bool& learn_dependency, bool& ct); 
    void     analyzeFinal     (Lit p, LSet& out_conflict);                             // COULD THIS BE IMPLEMENTED BY THE ORDINARIY "analyze" BY SOME REASONABLE GENERALIZATION?
    void     analyzeQ         (CRef confl, vec<Lit>& out_learnt, int& out_btlevel,
                               bool& learn_dependency, bool ct);                       // Conflict analysis for Q-resolution (mode 0).
    void     finishLearnt     (vec<Lit>& out_learnt, int& out_btlevel, bool ct,
                               const vec<uint64_t>& premise_ids);                      // Minimization, reduction, backtrack level.
    bool     litRedundant     (Lit p, bool ct);                                        // (helper method for 'analyze()')
    int      minimize         (Lit lit, int asserting_level, bool ct, int depth = 0);  // (helper method for 'minimize()')
    int      minimize         (vec<Lit>& lits, bool ct);                               // Minimize learnt clause/term.
    lbool    search           (int nof_conflicts);                                     // Search for a given number of conflicts.
    lbool    solve_           ();                                                      // Main solve method (assumptions given in 'assumptions').
    void     reduceDB         ();                                                      // Reduce the set of learnt clauses.
    void     removeSatisfied  (vec<CRef>& cs);                                         // Shrink 'cs' to contain only non-satisfied clauses.
    void     rebuildOrderHeap ();

    // Maintaining Variable/Clause activity:
    //
    void     varDecayActivity ();                      // Decay all variables with the specified factor. Implemented by increasing the 'bump' value instead.
    void     varBumpActivity  (Var v, double inc);     // Increase a variable with the current 'bump' value.
    void     varBumpActivity  (Var v);                 // Increase a variable with the current 'bump' value.
    void     claDecayActivity ();                      // Decay all clauses with the specified factor. Implemented by increasing the 'bump' value instead.
    void     claBumpActivity  (Clause& c);             // Increase a clause with the current 'bump' value.

    // Operations on clauses:
    //
    void     attachClause     (CRef cr);                      // Attach a clause to watcher lists.
    void     detachClause     (CRef cr, bool strict = false); // Detach a clause to watcher lists.
    void     removeClause     (CRef cr);                      // Detach and free a clause.
    bool     isRemoved        (CRef cr) const;                // Test if a clause has been removed.
    bool     locked           (const Clause& c) const;        // Returns TRUE if a clause is a reason for some implication in the current state.
    bool     satisfied        (const Clause& c) const;        // Returns TRUE if a clause is satisfied in the current state.

    // Misc:
    //
    int      decisionLevel    ()      const; // Gives the current decisionlevel.
    uint32_t abstractLevel    (Var x) const; // Used to represent an abstraction of sets of decision levels.
    CRef     reason           (Var x) const;
    int      level            (Var x) const;
    bool     reasonType       (Var x) const;
    bool     isPrimary        (Var x, bool ct) const; // Existential variables are primary for clauses, universal variables for terms.
    double   progressEstimate ()      const; // DELETE THIS ?? IT'S NOT VERY USEFUL ...
    bool     withinBudget     ()      const;
    void     relocAll         (ClauseAllocator& to);

    // QBF specific:
    //
    Lit     decisionLiteral(int level) const;                          // Return decision literal for the given decision level.
    bool    isEligibleDecision(Var x) const;
    void    updateDecisionVars();                                      // Add eligible variables to order heap.
    int     getDecisionBlock();
    void    getInitialTerm();                                          // Compute a hitting set (initial term) for the current trail.
    void    updateDependencyWatchers();
    void    allocInitialTerm();
    lbool   addInitialTerms();
    void    initOrderHeaps();
    void    resetDependencies();
    void    clearSeenAt(int rightmost_depth);
    Var     getAssertingVar(int rightmost_depth, int asserting_level);
    Var     getAssertingVarLDQ(int rightmost_depth, int asserting_level);
    bool    isAsserting(int rightmost_depth, Var asserting_variable, Var& second_watcher_variable);
    Var     nextPivot(int& index) const;
    void    resolveWith(vec<Lit>& lits, const Clause& c, Var pivot) const;
    void    saveOutermostAssignment();
    Var     getBlockedVariable(Var v);

    // Debugging

    void     printClause      (CRef cr)            const;
    void     printClause      (const vec<Lit>& literals) const;
    void     printTrail       ()                    const;
    void     printSeen        (Var rightmost)       const;
    void     printVariablesAt (int rightmost_depth) const;
    Lt_Lits             lt_lits;
    bool     hasDependency    (Var of, Var on)     const;

    // Static helpers:
    //

    // Returns a random float 0 <= x < 1. Seed must never be 0.
    static inline double drand(double& seed) {
        seed *= 1389796;
        int q = (int)(seed / 2147483647);
        seed -= (double)q * 2147483647;
        return seed / 2147483647; }

    // Returns a random integer 0 <= x < size. Seed must never be 0.
    static inline int irand(double& seed, int size) {
        return (int)(drand(seed) * size); }
};


//=================================================================================================
// Implementation of inline methods:

inline CRef Solver::reason(Var x) const { return vardata[x].reason; }
inline int  Solver::level (Var x) const { return vardata[x].level; }
inline bool Solver::reasonType(Var x) const { return vardata[x].constraint_type; }
inline bool Solver::isPrimary (Var x, bool ct) const { return (bool)variable_type[x] == (ct == ConstraintTypes::Clauses); }

inline Heap<Var,Solver::VarOrderLt>& Solver::orderHeap(Var x) { return *order_heaps[use_dependency_learning ? 0 : variable_depth[x]]; }

inline void Solver::insertVarOrder(Var x) {
    Heap<Var,VarOrderLt>& heap = orderHeap(x);
    if (!heap.inHeap(x) && decision[x]) heap.insert(x); }

inline void Solver::varDecayActivity() { var_inc *= (1 / var_decay); }
inline void Solver::varBumpActivity(Var v) { varBumpActivity(v, var_inc); }
inline void Solver::varBumpActivity(Var v, double inc) {
    if ( (activity[v] += inc) > 1e100 ) {
        // Rescale:
        for (int i = 0; i < nVars(); i++)
            activity[i] *= 1e-100;
        var_inc *= 1e-100; }

    // Update order heap with respect to new activity:
    Heap<Var,VarOrderLt>& heap = orderHeap(v);
    if (heap.inHeap(v))
        heap.decrease(v); }

inline void Solver::claDecayActivity() { cla_inc *= (1 / clause_decay); }
inline void Solver::claBumpActivity (Clause& c) {
        if ( (c.activity() += cla_inc) > 1e20 ) {
            // Rescale:
            for (int i = 0; i < learnts.size(); i++)
                ca[learnts[i]].activity() *= 1e-20;
            cla_inc *= 1e-20; } }

inline void Solver::checkGarbage(void){ return checkGarbage(garbage_frac); }
inline void Solver::checkGarbage(double gf){
    if (ca.wasted() > ca.size() * gf)
        garbageCollect(); }

// NOTE: enqueue does not set the ok flag! (only public methods do)
inline bool     Solver::enqueue         (Lit p, CRef from)      { return value(p) != l_Undef ? value(p) != l_False : (uncheckedEnqueue(p, from), true); }
inline bool     Solver::addClause       (const vec<Lit>& ps)    { ps.copyTo(add_tmp); return addClause_(add_tmp); }
inline bool     Solver::addEmptyClause  ()                      { add_tmp.clear(); return addClause_(add_tmp); }
inline bool     Solver::addClause       (Lit p)                 { add_tmp.clear(); add_tmp.push(p); return addClause_(add_tmp); }
inline bool     Solver::addClause       (Lit p, Lit q)          { add_tmp.clear(); add_tmp.push(p); add_tmp.push(q); return addClause_(add_tmp); }
inline bool     Solver::addClause       (Lit p, Lit q, Lit r)   { add_tmp.clear(); add_tmp.push(p); add_tmp.push(q); add_tmp.push(r); return addClause_(add_tmp); }
inline bool     Solver::addClause       (Lit p, Lit q, Lit r, Lit s){ add_tmp.clear(); add_tmp.push(p); add_tmp.push(q); add_tmp.push(r); add_tmp.push(s); return addClause_(add_tmp); }

inline bool     Solver::isRemoved       (CRef cr)         const { return ca[cr].mark() == 1; }
inline bool     Solver::locked          (const Clause& c) const { return value(var(c[0])) != l_Undef && reason(var(c[0])) != CRef_Undef && ca.lea(reason(var(c[0]))) == &c; }
inline void     Solver::newDecisionLevel()                      { trail_lim.push(trail.size()); }

inline int      Solver::decisionLevel ()      const   { return trail_lim.size(); }
inline uint32_t Solver::abstractLevel (Var x) const   { return 1 << (level(x) & 31); }
inline lbool    Solver::value         (Var x) const   { return assigns[x]; }
inline lbool    Solver::value         (Lit p) const   { return assigns[var(p)] ^ sign(p); }
inline lbool    Solver::modelValue    (Var x) const   { return model[x]; }
inline lbool    Solver::modelValue    (Lit p) const   { return model[var(p)] ^ sign(p); }
inline int      Solver::nAssigns      ()      const   { return trail.size(); }
inline int      Solver::nClauses      ()      const   { return num_clauses; }
inline int      Solver::nLearnts      (bool ct) const   { return num_learnts[ct]; }
inline int      Solver::nVars         ()      const   { return next_var; }
// TODO: nFreeVars() is not quite correct, try to calculate right instead of adapting it like below:
inline int      Solver::nFreeVars     ()      const   { return (int)dec_vars - (trail_lim.size() == 0 ? trail.size() : trail_lim[0]); }
inline void     Solver::setPolarity   (Var v, lbool b){ user_pol[v] = b; }
inline void     Solver::setDependencies(Var x, int bound, const vec<Var>& extra){ dep_bound[x] = bound; extra.copyTo(dep_extra[x]); }
inline void     Solver::setProofVar   (Var x, int number){ proof_var.growTo(x + 1, 0); proof_var[x] = number; }
inline void     Solver::setDecisionVar(Var v, bool b) 
{ 
    if      ( b && !decision[v]) dec_vars++;
    else if (!b &&  decision[v]) dec_vars--;

    decision[v] = b;
}

inline Lit      Solver::decisionLiteral(int level) const { return trail[trail_lim[level-1]]; }

inline void     Solver::setConfBudget(int64_t x){ conflict_budget    = conflicts    + x; }
inline void     Solver::setPropBudget(int64_t x){ propagation_budget = propagations + x; }
inline void     Solver::interrupt(){ asynch_interrupt = true; }
inline void     Solver::clearInterrupt(){ asynch_interrupt = false; }
inline void     Solver::budgetOff(){ conflict_budget = propagation_budget = -1; }
inline bool     Solver::withinBudget() const {
    return !asynch_interrupt &&
           (conflict_budget    < 0 || conflicts < (uint64_t)conflict_budget) &&
           (propagation_budget < 0 || propagations < (uint64_t)propagation_budget); }

// FIXME: after the introduction of asynchronous interrruptions the solve-versions that return a
// pure bool do not give a safe interface. Either interrupts must be possible to turn off here, or
// all calls to solve must return an 'lbool'. I'm not yet sure which I prefer.
inline bool     Solver::solve         ()                    { budgetOff(); assumptions.clear(); return solve_() == l_True; }
inline bool     Solver::solve         (Lit p)               { budgetOff(); assumptions.clear(); assumptions.push(p); return solve_() == l_True; }
inline bool     Solver::solve         (Lit p, Lit q)        { budgetOff(); assumptions.clear(); assumptions.push(p); assumptions.push(q); return solve_() == l_True; }
inline bool     Solver::solve         (Lit p, Lit q, Lit r) { budgetOff(); assumptions.clear(); assumptions.push(p); assumptions.push(q); assumptions.push(r); return solve_() == l_True; }
inline bool     Solver::solve         (const vec<Lit>& assumps){ budgetOff(); assumps.copyTo(assumptions); return solve_() == l_True; }
inline lbool    Solver::solveLimited  (const vec<Lit>& assumps){ assumps.copyTo(assumptions); return solve_(); }
inline bool     Solver::okay          ()      const   { return ok; }

inline ClauseIterator Solver::clausesBegin() const { return ClauseIterator(ca, &clauses[0]); }
inline ClauseIterator Solver::clausesEnd  () const { return ClauseIterator(ca, &clauses[clauses.size()]); }
inline TrailIterator  Solver::trailBegin  () const { return TrailIterator(&trail[0]); }
inline TrailIterator  Solver::trailEnd    () const { 
    return TrailIterator(&trail[decisionLevel() == 0 ? trail.size() : trail_lim[0]]); }

inline void     Solver::toDimacs     (const char* file){ vec<Lit> as; toDimacs(file, as); }
inline void     Solver::toDimacs     (const char* file, Lit p){ vec<Lit> as; as.push(p); toDimacs(file, as); }
inline void     Solver::toDimacs     (const char* file, Lit p, Lit q){ vec<Lit> as; as.push(p); as.push(q); toDimacs(file, as); }
inline void     Solver::toDimacs     (const char* file, Lit p, Lit q, Lit r){ vec<Lit> as; as.push(p); as.push(q); as.push(r); toDimacs(file, as); }

inline void     Solver::addQuantifierBlock(vec<Var>& variables, bool existential) {
    quantifier_blocks_decision_overflow.push();
    quantifier_blocks.push();
    variables_at.push();
    variables.copyTo(quantifier_blocks.last());
    quantifier_blocks_type.push(existential);
    // Only decision variables have to be assigned before moving on to the next block.
    int nr_decision_vars = 0;
    for (int i = 0; i < variables.size(); i++)
        nr_decision_vars += (bool)decision[variables[i]];
    quantifier_blocks_unassigned.push(nr_decision_vars);
}
inline void     Solver::clearSeenAt(int rightmost_depth) {
    for (int d = 0; d <= rightmost_depth; d++) {
        for (int i = 0; i < variables_at[d].size(); i++) {
            int v = variables_at[d][i];
            seen_at[v] = -1;
        }
        variables_at[d].clear();
    }
}

inline Var Solver::getAssertingVarLDQ(int rightmost_depth, int asserting_level) {
    bool primary_type = quantifier_blocks_type[rightmost_depth];
    for (int d = 0; d <= rightmost_depth; d++) {
        if (quantifier_blocks_type[d] != primary_type)
            continue;
        for (int i = 0; i < variables_at[d].size(); i++) {
            Var v = (mode == 2) ? var(toLit(variables_at[d][i])) : variables_at[d][i];
            if (level(v) == asserting_level) {
                return v;
            }
        }
    }
    return var_Undef;
}

inline Var Solver::getAssertingVar(int rightmost_depth, int asserting_level) {
    for (int d = 0; d <= rightmost_depth; d++) {
        for (int i = 0; i < variables_at[d].size(); i++) {
            Var v = variables_at[d][i];
            if (level(v) == asserting_level) {
                return v;
            }
        }
    }
    return var_Undef;
}

inline Var Solver::getBlockedVariable(Var v) {
    auto primary_type = quantifier_blocks_type[variable_depth[v]];
    for (int d = 0; d < variable_depth[v]; d++) {
        if (quantifier_blocks_type[d] == primary_type)
            continue;
        for (int i = 0; i < variables_at[d].size(); i++) {
            auto literal = toLit(variables_at[d][i]);
            if (value(literal) == l_Undef || level(var(literal)) >= level(v)) {
                return var(literal);
            }
        }
    }
    return var_Undef;
}

//=================================================================================================
// Debug etc:


//=================================================================================================
}

#endif
