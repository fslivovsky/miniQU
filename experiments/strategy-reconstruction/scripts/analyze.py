#!/usr/bin/env python3
"""Analyse results of run_experiments.py: CSV files, markdown summary tables, plots."""
import argparse
import collections
import csv
import json
import math
import os
import statistics

ap = argparse.ArgumentParser()
ap.add_argument('results')
ap.add_argument('--out', required=True)
ap.add_argument('--timeout', type=float, default=200)
a = ap.parse_args()
os.makedirs(a.out, exist_ok=True)

rows = [json.loads(l) for l in open(a.results)]
metas = {m['instance']: m for m in json.load(open(a.results + '.instances.json'))}
for r in rows:
    r.pop('counterexample', None)

# ---- CSV ------------------------------------------------------------------------------
keys = sorted({k for r in rows for k in r})
with open(os.path.join(a.out, 'results.csv'), 'w', newline='') as f:
    w = csv.DictWriter(f, keys)
    w.writeheader()
    w.writerows(rows)
mkeys = sorted({k for m in metas.values() for k in m})
with open(os.path.join(a.out, 'instances.csv'), 'w', newline='') as f:
    w = csv.DictWriter(f, mkeys)
    w.writeheader()
    w.writerows(metas.values())

orig = [r for r in rows if r['variant'] == 'orig']
R = collections.defaultdict(dict)  # instance -> config -> row
for r in orig:
    R[r['instance']][r['config']] = r
insts = sorted(R)
configs = ['B0', 'B1', 'R0', 'R0+', 'R1', 'R2', 'R3', 'R4', 'R4-noET', 'R4-noinc',
           'R5-short', 'R5-unassigned', 'R5-invalidated', 'R6-batch']
# any other configuration in the data (e.g. R7-R10) is appended rather than silently dropped
_known = set(configs)
configs += sorted({r['config'] for r in orig if r['config'] not in _known and
                   not r['config'].endswith('+cert')},
                  key=lambda c: (c[0], int(''.join(ch for ch in c[1:] if ch.isdigit()) or 0), c))
configs += sorted({r['config'] for r in orig if r['config'].endswith('+cert')})
configs = [c for c in configs if any(c in R[i] for i in insts)]
T = a.timeout


def ok(r):
    return r is not None and r.get('status') == 'VALID'


def t(r):
    return r['time'] if ok(r) else 2 * T


def gmean(xs):
    xs = [max(x, 1e-4) for x in xs]
    return math.exp(sum(map(math.log, xs)) / len(xs)) if xs else float('nan')


def fam(i):
    f = i.split('_')[0]
    return f if not f.startswith('ci') else '_'.join(i.split('_')[:2])


out = []
P = out.append
P(f"# Results summary\n\n{len(insts)} instances with validated proofs "
  f"({sum(1 for i in insts if metas[i].get('truth', 'false') == 'false')} false, "
  f"{sum(1 for i in insts if metas[i].get('truth') == 'true')} true); timeout {T:.0f}s "
  f"per run.  Times are validation times in seconds (strategy extraction and file loading "
  f"excluded).\n")
P("## Per configuration (original strategies)\n")
P("| config | valid | timeout | recon. failure | other | PAR2 | gmean time (common) | "
  "speed-up vs B0 (gmean) | SAT calls | failed checks | RUP succ. | cache hits | conflicts |")
P("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
common = [i for i in insts if all(ok(R[i].get(c)) for c in configs)]
for c in configs:
    rs = [R[i].get(c) for i in insts]
    st = collections.Counter(r['status'] if r else 'MISSING' for r in rs)
    oth = sum(v for k, v in st.items() if k not in ('VALID', 'TIMEOUT', 'RECONSTRUCTION_FAILURE'))
    par2 = sum(t(r) for r in rs)
    gm = gmean([R[i][c]['time'] for i in common])
    both = [i for i in insts if ok(R[i].get(c)) and ok(R[i].get('B0'))]
    sp = gmean([R[i]['B0']['time'] / max(R[i][c]['time'], 1e-4) for i in both])
    s = lambda k: sum(r.get(k, 0) or 0 for r in rs if ok(r))
    P(f"| {c} | {st['VALID']} | {st['TIMEOUT']} | {st['RECONSTRUCTION_FAILURE']} | {oth} | "
      f"{par2:.0f} | {gm:.3f} | {sp:.2f} | {s('sat_calls')} | {s('failed_checks')} | "
      f"{s('rup_success')} | {s('cache_hits')} | {s('conflicts')} |")
P(f"\n'common' = the {len(common)} instances solved by every configuration.\n")

# ---- by truth value (QCIR: true formulas are validated through the dual) -------------------
truths = sorted({metas[i].get('truth', 'false') for i in insts})
if len(truths) > 1 or truths != ['false']:
    P("## By truth value\n")
    P("| config | " + " | ".join(f"{tv}: valid / n | {tv}: speed-up vs B0" for tv in truths) + " |")
    P("|---|" + "---|---|" * len(truths))
    for c in configs:
        cells = []
        for tv in truths:
            I = [i for i in insts if metas[i].get('truth', 'false') == tv]
            nv = sum(1 for i in I if ok(R[i].get(c)))
            both = [i for i in I if ok(R[i].get(c)) and ok(R[i].get('B0'))]
            sp = gmean([R[i]['B0']['time'] / max(R[i][c]['time'], 1e-4) for i in both])
            cells += [f"{nv} / {len(I)}", f"{sp:.2f}"]
        P(f"| {c} | " + " | ".join(cells) + " |")
    P("")

# ---- per family ------------------------------------------------------------------------
P("## Per family: median validation time (s) and proof statistics\n")
fcfg = [c for c in configs if not c.endswith('+cert') and c not in ('R0', 'R4-noET', 'R4-noinc')][:12]
P("| family | n | proof steps (med) | reductions (med) | res/red | DL rules (med) | Tseitin clauses (med) | "
  + " | ".join(fcfg) + " |")
P("|---|---|---|---|---|---|---|" + "---|" * len(fcfg))
fams = collections.defaultdict(list)
for i in insts:
    fams[fam(i)].append(i)
for f in sorted(fams):
    I = fams[f]
    med = lambda xs: (statistics.median([x for x in xs if x is not None])
                      if any(x is not None for x in xs) else float("nan"))
    cells = []
    for c in fcfg:
        rs = [R[i].get(c) for i in I]
        nto = sum(1 for r in rs if not ok(r))
        m = med([t(r) for r in rs])
        cells.append(f"{m:.3g}" + (f" ({nto}✗)" if nto else ""))
    P(f"| {f} | {len(I)} | {med([metas[i]['proof_steps'] for i in I]):.0f} | "
      f"{med([metas[i]['proof_reductions'] for i in I]):.0f} | "
      f"{med([metas[i]['res_red_ratio'] for i in I]):.2f} | {med([metas[i]['dl_rules'] for i in I]):.0f} | "
      f"{med([R[i]['B0'].get('enc_clauses', float('nan')) for i in I if 'B0' in R[i]]):.0f} | "
      + " | ".join(cells) + " |")
P("\n(k✗) = runs not validated within the limit (PAR2 time used for the median).\n")

# ---- research questions ----------------------------------------------------------------
P("## Research-question metrics\n")
# Q1
win = sum(1 for i in insts if ok(R[i].get('R0')) and t(R[i]['R0']) < t(R[i].get('B0')))
for c in ['R0', 'R4', 'R5-short']:
    if c in configs:
        better = sum(1 for i in insts if ok(R[i].get(c)) and t(R[i][c]) < t(R[i].get('B0')))
        P(f"- Q1: {c} faster than B0 on {better}/{len(insts)} instances.")
# Q2
for c in [c for c in configs if c.startswith('R') and c not in ('R0', 'R0+') and not c.endswith('+cert')]:
    if c in configs and 'R0+' in configs:
        xs = [t(R[i][c]) / max(t(R[i]['R0+']), 1e-4) for i in insts if ok(R[i].get(c)) and ok(R[i].get('R0+'))]
        P(f"- Q2: time {c} / R0+ (R0+: known order, RUP-first): gmean {gmean(xs):.2f}, "
          f"median {statistics.median(xs):.2f}, max {max(xs):.1f}" if xs else f"- Q2: {c}: n/a")
# Q3
if 'R0+' in configs:
    fr = collections.defaultdict(list)
    for i in insts:
        r = R[i].get('R0+')
        if ok(r) and r['rules_processed']:
            fr[fam(i)].append(r['rup_success'] / r['rules_processed'])
    P("- Q3: fraction of processed reduction premises established by unit propagation alone "
      "(R0+, original order; per family mean): " +
      ", ".join(f"{f} {statistics.mean(v):.3f}" for f, v in sorted(fr.items())))
    allf = [x for v in fr.values() for x in v]
    P(f"  overall mean {statistics.mean(allf):.3f}, min {min(allf):.3f}.")
if 'R4' in configs:
    xs = [R[i]['R4']['rup_success'] / R[i]['R4']['rules_processed'] for i in insts
          if ok(R[i].get('R4')) and R[i]['R4']['rules_processed']]
    P(f"  Under greedy reconstruction (R4): mean {statistics.mean(xs):.3f}, min {min(xs):.3f}.")
# Q4
if 'R4-noinc' in configs:
    xs, ys = [], []
    for i in insts:
        a4, an = R[i].get('R4'), R[i].get('R4-noinc')
        if ok(a4) and ok(an):
            xs.append(t(an) / max(t(a4), 1e-4))
            ys.append((an['conflicts'] + 1) / (a4['conflicts'] + 1))
    to = sum(1 for i in insts if ok(R[i].get('R4')) and not ok(R[i].get('R4-noinc')))
    if xs:
        P(f"- Q4: without retaining learned clauses (R4-noinc vs R4): time ratio gmean {gmean(xs):.2f}, "
          f"conflict ratio gmean {gmean(ys):.2f}; {to} instances validated by R4 but not by R4-noinc.")
# Q5
if 'R4' in configs:
    xs = [R[i]['R4']['rules_processed_frac'] for i in insts if ok(R[i].get('R4'))]
    P(f"- Q5: R4 processed on average {statistics.mean(xs):.3f} of all rules (min {min(xs):.3f}); "
      f"{sum(1 for x in xs if x >= 1)} of {len(xs)} instances needed every rule.")
    xs = [R[i]['R4']['clauses_added'] / metas[i]['proof_steps'] for i in insts if ok(R[i].get('R4'))]
    P(f"  Reconstructed lemmas per proof step (R4 clauses added / proof steps): mean {statistics.mean(xs):.3f}.")
# Q6
def spearman(x, y):
    def rk(v):
        o = sorted(range(len(v)), key=lambda k: v[k])
        r = [0] * len(v)
        for p, k in enumerate(o):
            r[k] = p
        return r
    rx, ry = rk(x), rk(y)
    n = len(x)
    mx, my = sum(rx) / n, sum(ry) / n
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return num / den if den else float('nan')


for c in ['R0', 'R4']:
    if c in configs:
        I = [i for i in insts if ok(R[i].get(c)) and ok(R[i].get('B0')) and metas[i].get('res_red_ratio')]
        x = [metas[i]['res_red_ratio'] for i in I]
        y = [math.log(R[i]['B0']['time'] / max(R[i][c]['time'], 1e-4)) for i in I]
        y2 = [R[i][c]['sat_calls'] / max(1, R[i][c]['rules_processed']) for i in I]
        P(f"- Q6: Spearman rho(res/red ratio, log speed-up B0/{c}) = {spearman(x, y):.2f} (n={len(I)}); "
          f"rho(res/red ratio, CDCL calls per rule in {c}) = {spearman(x, y2):.2f}.")
# Q7
for c in configs:
    if c.startswith('R'):
        I = [i for i in insts if not ok(R[i].get('B0')) and ok(R[i].get(c))]
        if I:
            P(f"- Q7: {c} validates {len(I)} instances on which B0 fails/times out: {', '.join(I)}")
I = [i for i in insts if not ok(R[i].get('B0'))]
P(f"- Q7: B0 fails on {len(I)} instances" + (f": {', '.join(I)}" if I else "") + ".")
# Q8
for CC in [c for c in configs if c.endswith('+cert')]:
        I = [i for i in insts if ok(R[i].get(CC))]
        good = [i for i in I if R[i][CC].get('cert_ok')]
        bad = [(i, R[i][CC].get('cert_error')) for i in I if not R[i][CC].get('cert_ok')]
        P(f"- Q8: certificates ({CC}): {len(good)}/{len(I)} checked successfully" +
          (f"; failures: {bad}" if bad else "") + ".")
        if good:
            lem = [R[i][CC]['cert_lemmas'] for i in good]
            rat = [R[i][CC]['cert_lemmas'] / metas[i]['proof_steps'] for i in good]
            rat2 = [(R[i][CC]['cert_literals']) / max(1, metas[i]['proof_literals']) for i in good]
            ct = [R[i][CC]['cert_check_time'] / max(R[i]['B0']['time'], 1e-4) for i in good if ok(R[i].get('B0'))]
            P(f"  CDCL lemmas per certificate: median {statistics.median(lem):.0f}; lemmas / proof steps: "
              f"median {statistics.median(rat):.3f}; lemma literals / proof literals: median "
              f"{statistics.median(rat2):.3f}; certificate check time / B0 time: gmean {gmean(ct):.2f}.")

# ---- negative tests --------------------------------------------------------------------
neg = [r for r in rows if r['variant'] != 'orig']
N = collections.defaultdict(dict)
for r in neg:
    N[(r['instance'], r['variant'])][r['config']] = r['status']
viol = [(k, v) for k, v in N.items() if v.get('B0') != 'VALID' and
        any(s == 'VALID' for c, s in v.items() if c != 'B0')]
P(f"\n## Negative tests (corrupted decision lists)\n\n{len(N)} corrupted strategies. "
  f"Soundness violations (reconstruction VALID although B0 says the strategy is not winning): "
  f"**{len(viol)}**.\n")
ncfg = sorted({c for v in N.values() for c in v if c not in ('B0', 'R0')})  # R0 needs order metadata
P("| corruption | B0 verdict | n | " + " | ".join(f"{c} VALID" for c in ncfg) + " |")
P("|---|---|---|" + "---|" * len(ncfg))
G = collections.defaultdict(list)
for (i, var), v in N.items():
    G[(var.split(':')[1], v.get('B0'))].append(v)
for (k, b0), vs in sorted(G.items(), key=lambda x: (x[0][0], str(x[0][1]))):
    P(f"| {k} | {b0} | {len(vs)} | " + " | ".join(str(sum(1 for v in vs if v.get(c) == 'VALID')) for c in ncfg) + " |")
P("")
with open(os.path.join(a.out, 'summary.md'), 'w') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(out))

# ---- plots -----------------------------------------------------------------------------
try:
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
except ImportError:
    raise SystemExit
BLUE, ORANGE, AQUA, YELLOW, MAGENTA = '#257de0', '#f47230', '#00b894', '#f2a600', '#ee7fac'
TXT, TXT2 = '#191919', '#666666'
plt.rcParams.update({'font.size': 10, 'axes.edgecolor': TXT2, 'axes.labelcolor': TXT,
                     'xtick.color': TXT2, 'ytick.color': TXT2, 'axes.spines.top': False,
                     'axes.spines.right': False})

fig, ax = plt.subplots(figsize=(5.5, 5.2), dpi=150)
lo, hi = 1e-3, 2 * T
ax.plot([lo, hi], [lo, hi], color=TXT2, lw=1, ls='--', zorder=1)
ax.text(hi * 0.5, hi * 0.8, 'equal time', color=TXT2, ha='right', fontsize=8)
for c, col, mk in (('R0', BLUE, 'o'), ('R4', ORANGE, 's')):
    if c not in configs:
        continue
    xs = [min(t(R[i].get('B0')), hi) for i in insts]
    ys = [min(t(R[i].get(c)), hi) for i in insts]
    ax.scatter(xs, ys, s=22, color=col, marker=mk, label=c, edgecolors='white', linewidths=0.8, zorder=2)
ax.set_xscale('log')
ax.set_yscale('log')
ax.set_xlim(lo, hi * 1.2)
ax.set_ylim(lo, hi * 1.2)
ax.set_xlabel('B0: direct SAT validation time (s)')
ax.set_ylabel('reconstruction time (s)')
ax.set_title('Validation time per instance (below the diagonal: reconstruction faster)',
             fontsize=9, color=TXT, loc='left')
ax.legend(frameon=False, loc='upper left')
ax.grid(color='#e6e6e6', lw=0.6)
fig.tight_layout()
fig.savefig(os.path.join(a.out, 'scatter_b0_vs_recon.png'))

fig, ax = plt.subplots(figsize=(6.5, 4.2), dpi=150)
for c, col in (('B0', BLUE), ('B1', ORANGE), ('R0', AQUA), ('R1', YELLOW), ('R4', MAGENTA)):
    if c not in configs:
        continue
    ts = sorted(R[i][c]['time'] for i in insts if ok(R[i].get(c)))
    ax.plot(range(1, len(ts) + 1), ts, color=col, lw=2, label=c)
    if ts:
        ax.text(len(ts) + 0.5, ts[-1], c, color=TXT, fontsize=8, va='center')
ax.set_yscale('log')
ax.set_xlabel('instances validated')
ax.set_ylabel('time limit (s)')
ax.set_title('Instances validated within a given time', fontsize=9, color=TXT, loc='left')
ax.legend(frameon=False, loc='upper left')
ax.grid(color='#e6e6e6', lw=0.6)
fig.tight_layout()
fig.savefig(os.path.join(a.out, 'cactus.png'))
