/* A small unit-propagation engine (two watched literals) for RUP checks.
 *
 * Clauses are only ever added.  Root-level units are propagated when they are added; a check
 * assigns the negation of a clause on top of the root level, propagates, and backtracks.
 * Literals are DIMACS integers; variables are created on demand. */
#include <stdlib.h>
#include <string.h>

typedef struct { int *d; int n, cap; } vec;

static void push(vec *v, int x) {
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 4; v->d = realloc(v->d, v->cap * sizeof(int)); }
    v->d[v->n++] = x;
}

typedef struct {
    int nvars;
    signed char *val;      /* index by literal code: 2*v + (lit<0) ; 1 true, -1 false, 0 unassigned */
    vec *watch;            /* literal code -> clause offsets watching the negation becoming true */
    vec arena;             /* clauses: size, lits... (lits as codes) */
    vec trail;
    int root;              /* trail size at root */
    int qhead;
    int inconsistent;
    long long props;
} up_t;

static inline int code(int lit) { return lit > 0 ? 2 * lit : -2 * lit + 1; }
static inline int neg(int c) { return c ^ 1; }

static void grow(up_t *s, int var) {
    if (var <= s->nvars) return;
    int nv = s->nvars ? s->nvars : 16;
    while (nv < var) nv *= 2;
    int old = s->val ? 2 * (s->nvars + 1) : 0, sz = 2 * (nv + 1);
    s->val = realloc(s->val, sz * sizeof(signed char));
    memset(s->val + old, 0, (sz - old) * sizeof(signed char));
    s->watch = realloc(s->watch, sz * sizeof(vec));
    memset(s->watch + old, 0, (sz - old) * sizeof(vec));
    s->nvars = nv;
}

up_t *up_new(void) { up_t *s = calloc(1, sizeof(up_t)); grow(s, 1); return s; }

void up_free(up_t *s) {
    for (int i = 0; i < 2 * (s->nvars + 1); i++) free(s->watch[i].d);
    free(s->watch); free(s->val); free(s->arena.d); free(s->trail.d); free(s);
}

static inline void assign(up_t *s, int c) { s->val[c] = 1; s->val[neg(c)] = -1; push(&s->trail, c); }

/* returns 1 on conflict */
static int propagate(up_t *s) {
    while (s->qhead < s->trail.n) {
        int p = s->trail.d[s->qhead++];     /* p true: visit clauses watching neg(p) */
        int fl = neg(p);
        vec *ws = &s->watch[fl];
        int i, j;
        for (i = j = 0; i < ws->n; i++) {
            int off = ws->d[i];
            int *c = &s->arena.d[off + 1];
            int sz = s->arena.d[off];
            if (c[0] == fl) { c[0] = c[1]; c[1] = fl; }
            if (s->val[c[0]] == 1) { ws->d[j++] = off; continue; }
            int k;
            for (k = 2; k < sz; k++)
                if (s->val[c[k]] != -1) {
                    c[1] = c[k]; c[k] = fl;
                    push(&s->watch[c[1]], off);
                    break;
                }
            if (k < sz) continue;
            ws->d[j++] = off;
            if (s->val[c[0]] == -1) {   /* conflict */
                for (i++; i < ws->n; i++) ws->d[j++] = ws->d[i];
                ws->n = j;
                return 1;
            }
            s->props++;
            assign(s, c[0]);
        }
        ws->n = j;
    }
    return 0;
}

static void backtrack(up_t *s) {
    while (s->trail.n > s->root) { int c = s->trail.d[--s->trail.n]; s->val[c] = 0; s->val[neg(c)] = 0; }
    s->qhead = s->root;
}

void up_add(up_t *s, const int *lits, int n) {
    if (s->inconsistent) return;
    int mx = 0;
    for (int i = 0; i < n; i++) { int v = abs(lits[i]); if (v > mx) mx = v; }
    grow(s, mx);
    /* simplify w.r.t. root: drop false literals, skip satisfied clauses */
    int buf_n = 0;
    int *buf = malloc((n + 1) * sizeof(int));
    for (int i = 0; i < n; i++) {
        int c = code(lits[i]);
        if (s->val[c] == 1) { free(buf); return; }
        if (s->val[c] == -1) continue;
        int dup = 0;
        for (int k = 0; k < buf_n; k++) { if (buf[k] == c) dup = 1; if (buf[k] == neg(c)) { free(buf); return; } }
        if (!dup) buf[buf_n++] = c;
    }
    if (buf_n == 0) { s->inconsistent = 1; free(buf); return; }
    if (buf_n == 1) {
        assign(s, buf[0]);
        if (propagate(s)) s->inconsistent = 1;
        s->root = s->trail.n;
        free(buf);
        return;
    }
    int off = s->arena.n;
    push(&s->arena, buf_n);
    for (int k = 0; k < buf_n; k++) push(&s->arena, buf[k]);
    push(&s->watch[buf[0]], off);
    push(&s->watch[buf[1]], off);
    free(buf);
}

/* 1 if the clause is RUP (assigning its negation yields a conflict), 0 otherwise */
int up_rup(up_t *s, const int *lits, int n) {
    if (s->inconsistent) return 1;
    int mx = 0;
    for (int i = 0; i < n; i++) { int v = abs(lits[i]); if (v > mx) mx = v; }
    grow(s, mx);
    int confl = 0;
    for (int i = 0; i < n && !confl; i++) {
        int c = neg(code(lits[i]));
        if (s->val[c] == -1) confl = 1;
        else if (s->val[c] == 0) assign(s, c);
    }
    if (!confl) confl = propagate(s);
    backtrack(s);
    return confl;
}

int up_inconsistent(up_t *s) { return s->inconsistent; }

/* root-level value of a literal: 1 true, -1 false, 0 unassigned */
int up_root_value(up_t *s, int lit) {
    if (abs(lit) > s->nvars) return 0;
    return s->val[code(lit)];
}

long long up_props(up_t *s) { return s->props; }
