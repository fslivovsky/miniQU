# Results summary

35 false instances with validated proofs; timeout 200s per run.  Times are validation times in seconds (strategy extraction and file loading excluded).

## Per configuration (original strategies)

| config | valid | timeout | recon. failure | other | PAR2 | gmean time (common) | speed-up vs B0 (gmean) | SAT calls | failed checks | RUP succ. | cache hits | conflicts |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| B0 | 30 | 5 | 0 | 0 | 2592 | 0.313 | 1.00 | 30 | 0 | 0 | 0 | 1436739 |
| B1 | 30 | 5 | 0 | 0 | 2501 | 0.292 | 1.09 | 30 | 0 | 0 | 0 | 1306941 |
| R0 | 35 | 0 | 0 | 0 | 32 | 0.058 | 11.18 | 741014 | 0 | 0 | 0 | 73565 |
| R0+ | 35 | 0 | 0 | 0 | 36 | 0.060 | 10.82 | 57061 | 0 | 683953 | 0 | 52237 |
| R1 | 35 | 0 | 0 | 0 | 188 | 0.122 | 4.30 | 1115186 | 374172 | 0 | 0 | 428304 |
| R2 | 35 | 0 | 0 | 0 | 226 | 0.130 | 3.85 | 456958 | 374172 | 658228 | 0 | 414476 |
| R3 | 35 | 0 | 0 | 0 | 576 | 0.369 | 1.37 | 1098897 | 1033352 | 675469 | 0 | 672592 |
| R4 | 35 | 0 | 0 | 0 | 240 | 0.275 | 2.09 | 362203 | 296658 | 675469 | 6282075 | 306009 |
| R4-noET | 35 | 0 | 0 | 0 | 244 | 0.267 | 2.14 | 362203 | 296658 | 675469 | 6282075 | 306009 |
| R4-noinc | 24 | 11 | 0 | 0 | 5002 | 2.505 | 0.13 | 86757 | 72122 | 144196 | 1123904 | 240277 |
| R5-short | 35 | 0 | 0 | 0 | 288 | 0.255 | 2.14 | 282738 | 217731 | 676007 | 4545449 | 254893 |
| R5-unassigned | 35 | 0 | 0 | 0 | 299 | 0.284 | 1.97 | 282738 | 217731 | 676007 | 4545449 | 254893 |
| R5-invalidated | 35 | 0 | 0 | 0 | 225 | 0.248 | 2.31 | 361106 | 294547 | 674455 | 5481109 | 303410 |
| R6-batch | 34 | 1 | 0 | 0 | 1259 | 0.502 | 0.88 | 105709 | 87654 | 583141 | 1694276 | 629243 |
| R4+cert | 25 | 10 | 0 | 0 | 4602 | 3.928 | 0.12 | 217811 | 176921 | 399472 | 3990527 | 213324 |

'common' = the 19 instances solved by every configuration.

## Per family: median validation time (s) and proof statistics

| family | n | proof steps (med) | reductions (med) | res/red | DL rules (med) | Tseitin clauses (med) | B0 | B1 | R0 | R0+ | R1 | R2 | R4 | R5-short | R6-batch |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| ci3_10-10-30 | 7 | 2354 | 928 | 1.37 | 928 | 12252 | 0.0438 | 0.0522 | 0.0213 | 0.0184 | 0.0403 | 0.0399 | 0.0925 | 0.0899 | 0.125 |
| ci3_15-15-40 | 10 | 8044 | 3504 | 1.24 | 3504 | 52416 | 0.798 | 0.546 | 0.0905 | 0.101 | 0.208 | 0.201 | 0.447 | 0.493 | 0.931 |
| ci3_20-20-60 | 11 | 46819 | 21109 | 1.16 | 21109 | 354333 | 19.9 | 19 | 0.732 | 0.747 | 2.29 | 2.67 | 4.21 | 4.68 | 14.3 |
| ci3_25-25-80 | 7 | 148218 | 67432 | 1.15 | 67432 | nan | 400 (5✗) | 400 (5✗) | 3.49 | 4.04 | 26.2 | 28.2 | 26.4 | 36.1 | 122 (1✗) |

(k✗) = runs not validated within the limit (PAR2 time used for the median).

## Research-question metrics

- Q1: R0 faster than B0 on 35/35 instances.
- Q1: R4 faster than B0 on 27/35 instances.
- Q1: R5-short faster than B0 on 26/35 instances.
- Q2: time R1 / R0+ (same RUP-first checks, known order): gmean 2.84, median 2.90, max 7.0
- Q2: time R2 / R0+ (same RUP-first checks, known order): gmean 3.19, median 3.33, max 9.9
- Q2: time R4 / R0+ (same RUP-first checks, known order): gmean 5.39, median 6.03, max 8.1
- Q2: time R5-short / R0+ (same RUP-first checks, known order): gmean 5.45, median 5.76, max 10.0
- Q3: fraction of processed reduction premises established by unit propagation alone (R0+, original order; per family mean): ci3_10-10-30 0.860, ci3_15-15-40 0.899, ci3_20-20-60 0.923, ci3_25-25-80 0.924
  overall mean 0.903, min 0.843.
  Under greedy reconstruction (R4): mean 0.897, min 0.841.
- Q4: without retaining learned clauses (R4-noinc vs R4): time ratio gmean 11.25, conflict ratio gmean 4.02; 11 instances validated by R4 but not by R4-noinc.
- Q5: R4 processed on average 1.000 of all rules (min 1.000); 35 of 35 instances needed every rule.
  Reconstructed lemmas per proof step (R4 clauses added / proof steps): mean 0.438.
- Q6: Spearman rho(res/red ratio, log speed-up B0/R0) = -0.82 (n=30); rho(res/red ratio, CDCL calls per rule in R0) = 0.82.
- Q6: Spearman rho(res/red ratio, log speed-up B0/R4) = -0.82 (n=30); rho(res/red ratio, CDCL calls per rule in R4) = 0.62.
- Q7: R0 validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R0+ validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R1 validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R2 validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R3 validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R4 validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R4-noET validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R5-short validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R5-unassigned validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R5-invalidated validates 5 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R6-batch validates 4 instances on which B0 fails/times out: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: R4+cert validates 4 instances on which B0 fails/times out: ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04
- Q7: B0 fails on 5 instances: ci3_25-25-80_c560_s00, ci3_25-25-80_c560_s01, ci3_25-25-80_c560_s02, ci3_25-25-80_c560_s03, ci3_25-25-80_c560_s04.
- Q8: certificates (R4): 25/25 checked successfully.
  CDCL lemmas per certificate: median 1415; lemmas / proof steps: median 0.178; lemma literals / proof literals: median 0.168; certificate check time / B0 time: gmean 0.14.

## Negative tests (corrupted decision lists)

91 corrupted strategies. Soundness violations (reconstruction VALID although B0 says the strategy is not winning): **0**.

| corruption | B0 verdict | n | R1 VALID | R4 VALID | R5-short VALID | R6-batch VALID |
|---|---|---|---|---|---|---|
| default | VALID | 13 | 13 | 13 | 13 | 13 |
| drop | INVALID | 2 | 0 | 0 | 0 | 0 |
| drop | VALID | 11 | 10 | 10 | 10 | 10 |
| flip | INVALID | 2 | 0 | 0 | 0 | 0 |
| flip | VALID | 11 | 3 | 3 | 3 | 3 |
| illegal | ILLEGAL_DEPENDENCY | 13 | 0 | 0 | 0 | 0 |
| strengthen | INVALID | 2 | 0 | 0 | 0 | 0 |
| strengthen | VALID | 11 | 9 | 9 | 9 | 9 |
| swap | VALID | 13 | 13 | 13 | 13 | 13 |
| weaken | INVALID | 1 | 0 | 0 | 0 | 0 |
| weaken | VALID | 12 | 7 | 7 | 7 | 7 |

