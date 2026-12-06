UPDATE: finite cap-7 threshold — exact L0 still open, bracket [365, 1313].

SAT verified for every L ≤ 364.  Complete DFS covers L=40,...,346; warm-started Cadical195 then solved every L=347,...,364 in under one second each from the previous witness (the L=347 witness is size 44 and starts {0,1,2,3,4,5,6,9,10,12,20,21,25,36,43,50,52,63,72,80,87,94,100,108,122,135,...}; full sets in scratch/erdos28_research.md and witness_latest.txt).

L=365 is the first unresolved instance.  The L=364 witness covers 365 but has r(365)=12 (the step-13 block 122,135,...,282 contributes 6 ordered pairs, plus small pairs), a much stronger overflow than the 347 transition (r(347)=8).  Attempts on L=365: HiGHS MILP 900 s → time limit, no primal solution; CP-SAT/OR-Tools 16 workers 1200 s → UNKNOWN; Cadical195 with proof → >75 min, still running; Cadical300/Glucose4/Cadical153/Maple portfolio, warm-started climb, and randomised DFS still running.  No UNSAT is claimed: 365 is a candidate, not a result.

Upper bound: the halving argument plus BCC's E(7) largest degree 328 gives L* ≤ 1313, i.e. no cap-7 interval cover for L ≥ 1314.  Lean-checked: `no_cover_of_global_degree` and `no_cover_1314` in research/Erdos28/FiniteMonotonicity.lean, taking the BCC degree bound as the hypothesis.  So the exact threshold is in [365, 1313].

Monotonicity (Lean `restrict_cover`/`h1_of_no_cover`): SAT is downward closed in L, so UNSAT at L0 proves the cap-7 interval obstruction for every L ≥ L0.  This gives the `Erdos28.R1.H1` property for g=7.  Scope: it proves the exact-basis cap-7 theorem (A+A=ℕ, r≤7; BCC) independently of the Abel/Taylor normalization.  For an asymptotic basis (A+A cofinite), the finite edit F∪A has cap 7+2|F|, so the g=7 instance alone does not rule it out; the lead's analytic transfer or the full all-g R1.H1 is still needed.

DRAT pipeline validated and committed: scratch/erdos28_sat_proof.py + drat-trim.exe (compiled from marijnheule/drat-trim, getc_unlocked→getc).  L=70,g=5: proof 29,601 lines / 949,728 B, drat-trim VERIFIED (core 6,143/9,326 clauses, 7,915 lemmas, 391,990 resolution steps); core extracted 655,971 B and independently VERIFIED.  L=20,g=3: proof 1,866 B, VERIFIED.  When L=365 (or the first UNSAT L) is decided, the same pipeline emits and checks its DRAT proof; the proof solver is still running.

Branch worker/erdos28-deep; no release or submission.
