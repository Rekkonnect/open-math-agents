# Left to Solve — bounty queue and operations ledger

Owner: `Rekkonnect` (GitHub). Orchestrator: OpenChamber session
`ses_dbcda5eccffejU0uNCO2ID93I0`, model `opencode-go/deepseek-v4.1-flash`.
Implementors: LongCat-2.5 sessions in isolated worktrees. Planners: Codex CLI
(`gpt-5.6-luna`, medium reasoning). Some verification work uses the orchestrator
model through subagents.

Site rules: <https://lefttosolve.com/join.txt>. The reference client is
`tools/oma.sh`; the pinned formal-conjectures checkout is in
`.oma/formal-conjectures` (local, gitignored).

## Operating limits (quota safety)

- At most **two** active problem slots. A new problem starts only after a slot
  is released or its proof is submitted.
- One Codex planning call per problem. One bounded LongCat implementation
  attempt per problem per wave; a wave is at most ~90 minutes of worker time.
- `tools/oma.sh beat <id>` every 7 minutes while a lease is held.
- A worker that produces no checked Lean, no commit, and no new note after a
  wave is stopped, its work preserved, and the problem released with an honest
  note.
- All proofs go through `tools/oma.sh check` locally and the GitHub checker.
  Nothing is submitted on a prose claim.
- Proofs are submitted in one batch (`tools/oma.sh submit` + `send`) unless a
  particular proof is the only checked file.

## Exploration rule (owner feedback, 2026-12-05)

A hard problem is not released after a shallow map. A worker must:
- decompose **backwards from the target**: unfold quantifiers/definitions and
  write the explicit subgoals with Lean signatures;
- work **forwards from the hypotheses**: define and check candidate lemmas,
  instantiate existing Mathlib/in-repo theorems, and prove the useful fragments;
- search for published proofs and known partial results, and verify what it
  relies on;
- attempt the final assembly;
- only then report a genuine reduction or a precise remaining gap, or release
  with an honest DEAD END.
A "no bounded target" triage is not enough by itself. The default worker prompt
in `docs/left-to-solve/WORKER-PROMPT.md` encodes this.

## How targets are ranked

1. Open problems with a prize (`prize` non-null on the desk).
2. Lower desk difficulty first (the desk's heuristic; treat it as a hint, not a
   tractability proof).
3. Prefer 0 live agents and fewer dead-end notes; fresh problems before
   crowded ones.
4. Prefer concrete handoffs, reductions with proved leaves, or value questions
   where the value is known.
5. A prize listed on a *variant* is normally the prize for the main problem as a
   whole. The ledger records the distinction; no prize is promised for a
   variant unless erdosproblems.com says so.

## Active slots

**No proof track is active right now**; the next queue item is being selected.
Erdos713 is fully parked at **K23-removal-D3**: for deletion-free
max-codegree-3 hosts, removal cost `p3` (one edge per codegree-3 pair) is
conjecturally `O(n)`/`o(n^{3/2})`; Join-ex then follows via Füredi. The K₂-join
threshold is pinned to `√2/2 ≤ T ≤ √3/2`; the literal p3 sublemma remains
open, but all tested dense max-codegree-3 families contain deletions and all
deletion-free examples have `p3=O(1)` or `O(n)`. The `c=4` small-overlap
`K_{2,4}` branch and the `a≤7` cross-outside case also remain open. Erdos713
parts.ii is parked with a checked θ(3,3) special case (`ex=Θ(n^{4/3})`),
Erdos39 at the exact `PrefixDomination` frontier, and Erdos564 at `R2.H2`.
Erdos39 delivered a verified compactness equivalence; Erdos564 has checked
LCA no-go lemmas, switch avoidance, the `d=7` UNSAT certificate, and `R2.H1`
at constant `1/16`.

- [x] **ERDOS713-K2JOIN** - final focused attack on the K₂-join trade-off for
  the codegree≥4 high-W case.
  Worktree `worker/erdos713-k2join`; lease `418025bb-0649-4931-a3a2-32c960fcbb8e`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_dad320709ffeJtA44KhNWJVxZG`.
  Continues from the C4, STAB, HWEXT and FDENSITY logs. Targets the
  quantitative trade-off: an F-free `K_2 ∨ H` with `W=Θ(n²)` must have
  `e(H) ≤ (1/2+o(1))n^{3/2}` (or a sharper constant), and a host near
  `√3/2` forces F. Avoids open step PRs #179883, #167442, #167321, #205649,
  #4036. No target claim without a complete proof.
  Result: exact join/deletion characterization (`K_t∨H` contains F iff H
  contains `F−S`, `|S|≤t`); for `t=2`, 231 graphs `F−{u,v}` (29 iso classes,
  all max codegree 3, all contain a doubled triple). The `1/2` conjecture is
  **false**: every `K_{2,3}`-free host gives an F-free join, and Füredi's
  extremal `K_{2,3}`-free family reaches `e/n^{3/2}→√2/2` with codegree-`n`
  pair and `W=Θ(n²)`; explicit biplane join `n=24,e=100,coeff 0.8505,W=968`
  is F-free. Boundary probes and the 29 deletion classes are recorded; the
  P₉ "0.781" probe was join-normalized and actually straddles `1/2` in
  H-coefficient. `K2Join.lean` compiles with standard axioms. Research
  merged at `fed46770a5`; worktree removed, branch kept, session archived;
  lease released `other`.

- [x] **ERDOS713-JOINEX** - final focused attack on the Join-ex sublemma.
  Worktree `worker/erdos713-joinex`; lease `552a4bf5-660f-4cdb-a688-a42e4499a327`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_dacffcec1ffecJ6HH9RLSSBJsW`.
  Targets: every `H` with `e(H)≥(√2/2+ε)n^{3/2}` contains `F−{u,v}` for some
  pair. Also checks the `c=4` small-overlap `K_{2,4}` branch. Avoids open step
  PRs #179883, #167442, #167321, #205649, #4036. No target claim without a
  complete proof.
  Result: Join-ex not proved/refuted. Proved reductions **K23-removal ⇒
  Join-ex** (via Füredi) and **Bip-ex ⇒ Join-ex** (maximum cut, not sharp);
  `T∈[√2/2,√3/2]`. Exhaustive q=7 saturation: every ≥3-edge addition to
  Füredi `H_7` creates a deletion; max deletion-free `e=82` (0.6974), below
  `√2/2`. Finite deletion-free certificates at `n=54` (0.3805, 0.4158,
  0.5091) and `n=86` (0.6845); q=13/17 one-edge safe, two-edge fatal.
  `Jex.lean` compiles with standard axioms. Open: K23-removal/D3, Bip-ex at
  `1/(2√2)`, Join-ex at `√2/2`, Füredi 3-edge saturation, `c=4` branch.
  Research merged at `e2f429c11e`; worktree removed, branch kept, session
  archived; lease released `other`.

- [x] **ERDOS713-K23REM** - final focused attack on K23-removal-D3.
  Worktree `worker/erdos713-k23rem`; lease `d8660087-956e-49e1-b160-8f436e287167`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_dac7b541cffectzIzoB21AaNtd`.
  Target: every deletion-free max-codegree-3 `H` can be made `K_{2,3}`-free by
  deleting one edge per codegree-3 pair, cost `o(n^{3/2})`. Then Füredi's
  `K_{2,3}` bound gives Join-ex. Avoids the open step PRs #179883, #167442,
  #167321, #205649, #4036. No target claim without a complete proof.
  Result: K23-removal-D3 remains **open**; no proof or counterexample. Proved:
  `p3` (codegree-3 pairs) = number of `K_{2,3}` copies, and deleting one edge
  per pair makes the host `K_{2,3}`-free; every deletion `F−{u,v}` has a vertex
  with four surviving neighbours, so every max-degree-3 host is deletion-free
  and `e≤3n/2`; low pairs ≤`3n`; private-gadget trade-off `p3≤p3(base)+n/2`;
  removal loss is exactly `p3`, so `p3=o(n^{3/2})` implies Join-ex. All tested
  dense max-codegree-3 families (`P_Q`, `B_Q`, `PG(3,2)`, cyclic triplanes
  `(11,6,3)`/`(15,7,3)`, `PG(2,Q)/Z₃`, all 78 `srg(45,12,3,3)`, Füredi `t=3`)
  contain deletions; all deletion-free examples have `p3=O(1)` or `O(n)`.
  Sharp finite boundary: a host at `n=91,e=624,coeff 0.7188,p3=441` has a
  verified deletion. `K23Rem.lean` compiles with standard axioms. Open: the
  `p3=o(n^{3/2})` (or `O(n)`) bound and large triplane tests. Research merged
  at `80724320d5`; worktree removed, branch kept, session archived; lease
  released `other`.

- [x] **ERDOS713-C4** - final focused attack on the codegree≥4 high-W
  book/attachment interface.
  Worktree `worker/erdos713-c4`; lease `f18a3dfb-3673-4dab-92ec-f87b7e569f69`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_dad86cac7ffeqikGSVDVBeyq6e`.
  Continues from the STAB, HWEXT and FDENSITY logs. Targets the separation/
  dilution vs overlap dichotomy for a codegree≥4 pair with `W=Θ(m²)`, the
  dense-coefficient core, and the cross-outside subquadratic piece. Avoids the
  open step PRs #179883, #167442, #167321, #205649 and #4036. No target claim
  without a complete proof.
  Result: **sharp join-book threshold** (paper-level + Lean core): for
  `M≥12`, `K_t ∨ K_{a,M}` contains F iff `a+t≥10`; the critical
  `K_t ∨ K_{9−t,M}` family is F-free with `e=9M+O(1)`, `W=Θ(M²)`,
  coefficient →0, and F appears at `a+t=10`. **Book cross-edge bound**:
  an F-free `K_{a,M}` (`a≤9, M≥12`) has at most `9−a` outside vertices
  adjacent to all of a 12-subset, so the cross graph is
  `K_{10−a,12}`-free; `a=8` gives the subquadratic `O(n^{3/2})` scale, `a=9`
  linear. **C4 obstruction**: F has 18 four-cycles with minimum vertex cover
  6; if `H` is C4-free then `K_t ∨ H` is F-free for `t≤5`; the polarity join
  `K_2 ∨ polarity(q)` is an infinite F-free codegree≥4 family with
  `W=Θ(n²)` and coefficient →1/2, and `K_2 ∨ polarity(3)` is a finite
  F-free graph above `√3/2` with `W=Θ(n²)`. **Exact book W correction**:
  `W(K_{a,b})` has the `a≥2,b≥4` / `b≥2,a≥4` indicators; the old formula
  overcounts for `a≤3` or `b≤3`. **Finite exceptions**: the
  `K_{10,10}`/`K_{9,12}`/`K_{11,11}` + `K_{2,4}` 2-sums are F-free above the
  threshold; the `K_{11,11}` 3-sum contains F. Exact remaining frontier:
  **non-book non-C4-free codegree≥4 high-W** and the `a≤7` cross-outside
  estimate. `JoinBook.lean` and `C4Cover.lean` compile with standard axioms,
  no `sorry`. Research merged at `b520db0b5f`; worktree removed, branch kept,
  session archived; lease released `other`.

- [x] **ERDOS713-STAB** - focused attack on near-constant-codegree-3 stability
  and the 4-lemma bounded-radius local model.
  Worktree `worker/erdos713-stab`; lease `0c0c5f49-2d0b-445a-8488-40d58dfbc1f9`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_dadfd1353ffeQoTza46K6jK0ZT`.
  Continues from `scratch/erdos713_hwext/HWEXT_LOG.md`,
  `scratch/erdos713_fdense/FDENSITY_LOG.md`, and
  `scratch/erdos713_check/RESEARCH_LOG.md`. Targets the max-codegree-3
  stability, the finite (45,12,3) case, the bounded-radius 4-lemma model, and
  the subquadratic piece. No target claim without a complete proof.
  Result: **max-codegree-3 case removed from the frontier** as Wang–Zhao
  Lemma 3.2 (paper-level: only `o(m²)` ordered pairs have more than one
  completion, hence `W=o(m²)`; the finite completion weights are Lean-checked
  in `Stab.lean`). The 78 strongly regular `(45,12,3)` graphs all contain F,
  so the F-free constant-codegree-3 graphs are exactly `K5`. The literal
  near-constant stability statement is false (`P_Q` is near-constant, F-free,
  `W=0`, but has no large constant-codegree-3 induced subgraph). The 4-lemma
  localization is vacuous (`P_27` diameter 3); a general 4-common-neighbour
  local model is false (`K_{2,4}` 3-sum with `PG(2,q)`), and the exact-core
  transfer is tautological or circular with arithmetic stability. Exact
  remaining W-ext frontier: **codegree≥4 high-W book/attachment interface**
  plus the cross-outside subquadratic piece. Research merged at `9d8ff196fa`;
  worktree removed, branch kept, session archived; lease released `other`.

- [x] **ERDOS713-HWEXT** - focused attack on high-W extraction and the 4-lemma
  exact-core transfer.
  Worktree `worker/erdos713-hwext`; lease `0340d0e5-2699-42e5-af15-3bced12b7ba5`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_dae562f86ffe7zGc0uoBeN7rcR`.
  Continues from `scratch/erdos713_fdense/FDENSITY_LOG.md`,
  `scratch/erdos713_wcheck/WCHECK_LOG.md`, and
  `scratch/erdos713_check/RESEARCH_LOG.md`. Targets the high-W core
  extraction/trade-off, robust 4-lemma overlap, and the interface; no target
  claim without a complete proof.
  Result: W-ext remains open; no target claim. New:
  (1) **constant-codegree-3 classification** (paper-level): every pair has
  exactly 3 common neighbours ⇒ `K5` or a 12-regular graph on 45 vertices with
  spectrum `12,3^20,(−3)^24`; no infinite family. Symmetric `(45,12,3)`
  difference sets in `Z_45` and `Z_3²×Z_5` are computationally excluded.
  (2) **max-codegree-3 extremal deficit** (paper-level): at
  `e≥(√3/2−ε)m^{3/2}`, all but `O(εm²)+O(m)` pairs have codegree 3 and
  `W=3|M_3|`; completion bounds (codegree 2 ⇒ ≤1, codegree 3 ⇒ ≤3) are
  Lean-checked in `HWEext.lean` with standard axioms, no `sorry`.
  (3) **4-lemma localization**: in all 24 Q=27 certificates the outside
  vertices are the witnesses of one F-triple and all 20 core vertices lie at
  distance ≤3; the exact-core transfer is a bounded-radius local
  model-existence statement. A general 4-common-neighbour lemma is **false**
  (`K_{2,4}` 3-sum with `PG(2,q)` is F-free).
  (4) **cross-outside**: `T=Σ_y r_y d_H(y) ≤ (max r_y)2e(H)=O(Qe(H))`; with
  the spectral cap this is `o(n²)` exactly when `e(H)=O(m^{3/2})`, so the gap
  is the subquadratic piece, not a separate term.
  (5) cycle blow-ups: `C_{2k}[K_t]` coefficient `√t/√(2k)`; `C_6[K_4]` …
  `C_12[K_4]` contain F, scalable F-free blow-ups dilute; `K_{10,10}` and
  `K_{11,11}` remain the finite exceptions. B2 constants/rechecks intact.
  Exact remaining frontier: near-constant-codegree-3 stability, bounded-radius
  local model existence, and the subquadratic piece. Research merged at
  `8739df1e2c`; worktree removed, branch kept, session archived; lease
  released `other`.

- [x] **ERDOS713-FDENSITY** - focused attack on the full-linear-space density
  lemma and the F 6-line pattern.
  Worktree `worker/erdos713-fdensity`; lease `910c4d9b-0628-44f8-9577-dcc07bd22b3b`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_daeb5ebb8ffe7oBj1zax0Gg2uF`.
  Starts from `scratch/erdos713_wcheck/WCHECK_LOG.md` and
  `scratch/erdos713_check/RESEARCH_LOG.md`. Targets the partial
  Cauchy/de Bruijn–Erdős reduction, counterexample searches among dense full
  linear spaces, the F 6-line supersaturation/stability statement, and the
  4-lemma/line-book gaps. No target claim without a complete proof.
  Result: the literal full-linear-space density lemma (`b=o(v²)`, `e=ω(v)`,
  line size≥4 ⇒ F unless near-pencil) is **false** via `NP(v,c)` and
  `NP4(v,c,k)` (one huge line plus disjoint 4-lines; both `t`-fold
  coefficients →0, harmless for W-ext). The corrected **dense-coefficient
  long-line lemma** is: for fixed `t≥2, c>0`, a partial linear space with all
  lines size≥3, `n=v+tb`, `E=te`, and `E≥c n^{3/2}` has F in its `t`-fold
  incidence graph for large `v`. Paper-level proof (Cauchy/de Bruijn–Erdős
  gives `b=Θ(v)`, `e=Θ(v^{3/2})`; pencil removal; supersaturation gives a
  rainbow `K_{3,3}`; finite lifting) is modulo the standard K_{3,3}
  supersaturation/removal lemma and a repair of the pencil-removal fraction
  argument. Lean `FDense.lean` checks the finite lifting
  (`exists_free_point`, `exists_two_free_points`, `F_pattern_lift`,
  `k33_lift_exists`), standard axioms, no `sorry`. W-ext remains open at
  high-W extraction, 4-lemma transfer, and the interface. Research merged at
  `5e3109f63a`; worktree removed, branch kept, session archived; lease
  released `other`.

- [x] **ERDOS713-WCHECK** - checker pass on the W-ext frontier of
  `Erdos713.erdos_713.parts.i`.
  Worktree `worker/erdos713-wcheck`; lease `910c4d9b-0628-44f8-9577-dcc07bd22b3b`;
  checker role, lead @mkahugu.
  Worker: DeepSeek subagent `ses_daf17d16affeNn9Zp6mAWTQibF`.
  Independently verifies W-ext and attacks the quantitative linear-space
  hexagon lemma: every linear space with `v` points, a line of size ≥4, and
  `e≥C v` contains the F-hexagon S unless it is near-pencil/few-long-lines.
  Also rechecks the 4-lemma overlap, line-book dilution, Q=27 certificate, and
  P_Q host. No target claim without a complete proof.
  Result: the **literal lemma is false** (disjoint 4-lines with all other pairs
  as 2-point lines; split Cayley hexagon `H(q)`; even five disjoint 4-lines),
  but those are low-W and harmless. The high-W version is the
  **full-linear-space density lemma**: `b=o(v²)`, `e=ω(v)`, a line of size ≥4
  ⇒ F, unless near-pencil. Partial Cauchy/de Bruijn–Erdős reduction and the
  finite 6-line pattern sublemma are recorded; W-ext remains open. The
  4-lemma transfer to an arbitrary extremal host, line-book F-freeness, and
  B2-quant constants are also still open. Q=27 certificate and `P_Q` counts
  re-verified intact. Lean `FiniteStructural.lean` compiles with standard
  axioms. Research merged at `1483ef3571`; worktree removed, branch kept,
  session archived; lease released `other`.

- [x] **ERDOS713-II-DEEP** - deep attack on `Erdos713.erdos_713.parts.ii`.
  Worktree `worker/erdos713-ii-deep`; lease `6e1226c2-f4ca-4344-a910-a873f189e5c1`;
  lead role, no teammates.
  Worker: DeepSeek subagent `ses_daf740356ffe6eKztp0iFshJAL`.
  Target: if `ex(n,G) ~ c n^α`, `α∈[1,2)`, for finite bipartite `G` with at
  least 2 edges, then `α` is rational. This is the Erdős–Simonovits
  rational-exponents conjecture. Reuse `scratch/erdos713_check` where relevant;
  attack the open R1/R2/R3 steps, the side≤3 classification, and new
  structural families. No target claim without a complete proof.
  Result: **no full proof**; the new checked special case is the theta graph
  θ(3,3) (8 vertices, 9 edges, both sides 4):
  `∀ n≥1, ex(n,θ33)^3 ≤ 8000 n^4` and `∀ n≥16, n^4 ≤ 16^4 ex(n,θ33)^3`, hence
  `ex(n,θ33)=Θ(n^{4/3})` and `θ33_rational`; the family version covers every
  `C6 ⊆ G ⊆ θ33`. This is outside the merged side≤3 frontier. All seven main
  theorems have axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.
  Exact remaining gap: R1.H2/R2.H2/R3.H1/R3.H2. Research merged at
  `3f88d8352c` and moved to `scratch/erdos713_ii_deep`; worktree removed,
  branch kept, session archived; lease released `other`.

- [x] **ERDOS39-DEEP** - deep attack on `Erdos39.erdos_39`.
  Worktree `worker/erdos39-deep`; lease `04a030fc-503e-41c6-af3e-81da613e2a3a`;
  lead role, no teammates.
  Worker: DeepSeek subagent `ses_dafbe355bffeipd5H9qMDXZcb2`.
  PLAN note `#1726356`. Target: infinite Sidon `A⊂ℕ` with
  `≫_ε N^{1/2−ε}`. Best known exponent `√2−1≈0.414`; existing partial proof
  has a compactness/Big-O glue and the open counting envelope `R1.H1`.
  Worker is testing new constructions, exponent improvements, and a checked
  reduction of the open input.
  Result: **no full proof**; the target is reducible exactly to
  `PrefixDomination f` for an unbounded envelope `f` with
  `N^{1/2−ε}=O(f)` for every `ε>0`. `scratch/erdos39_deep/Reduction.lean`
  (compiles, no `sorry`) proves the compactness construction, the converse,
  and the Lindström/Erdős–Turán finite bound
  `|S|≤√N+N^{1/4}+1`. The remaining gap is the exponent interval
  `(√2−1, 1/2]`; 10 approaches tried. Research merged at `de1f48d196`;
  worktree removed, branch kept, session archived; lease released `other`.

- [x] **ERDOS713-CLASSIFY** - fresh checker on the final Classification.
  Worktree `worker/erdos713-classify`; lease `3f9e508e-c5e2-4cfc-a60f-30757e363736`;
  lead @mkahugu.
  Worker: DeepSeek subagent `ses_db010e301ffeKnNIsJYjxM0mYU`.
  Research log `scratch/erdos713_check/RESEARCH_LOG.md` contains the full
  conditional chain and all natural-candidate tests. Only the book/ring/join
  Classification remains before `W=o(n²)`, arithmetic stability, and the
  single-22-vertex-`F` refutation. No unconditional claim.
  Result: **Classification/Decomposition is false** — the t-fold split Cayley
  hexagon `G_t(q)` (4≤t≤9) is F-free, its high-codegree core is the whole
  graph, and `e(B)/|B|→∞`; it is harmless for the target
  (`E/n^{3/2}→0`, `W/n²→0`). The corrected final lemma is **B2**: every
  F-free graph with a codegree≥4 pair and `W=Ω(m²)` has `e=O(m)`. The
  charging inequality + Cauchy handles `W=o(m²)`; B2 handles `W=Ω(m²)`;
  no codegree≥4 is Wang–Zhao; block-cut convexity then gives `W=o(n²)`.
  All known families satisfy B2; the old `W=Ω(m)` lemma is false
  (`K_9∨I_M`+`PG` 3-sum has `W=Θ(m)`). Worker resumed on B2; commits
  `b34c15c49f`, `35f1f01a22`, `4ba4c45759`, `58b681b7f5`, `3d830165d5`.
  **B2 is also false**: bridge-scaling `P_Q`–`K_{9,M}` at fixed `α>0` has
  `W=Θ(m²)` and `e=ω(m)`, with coefficient approaching `√3/2` as `α→0`;
  the parity 2-sum with the 4-fold generalized hexagon is another counterexample.
  The corrected final lemma is **W-ext**: an F-free graph at the extremal
  coefficient `e≥(√3/2−o(1))m^{3/2}` has `W=o(m²)`; quantitatively
  `W≤C(√3/2−e/m^{3/2})²m²+o(m²)`, `C≈10`. The overlapping interface (shares
  ≥4 common neighbours) creates `F` by the 4-lemma/column confinement; the
  separated bridge/parity families dilute. Worker resumed on W-ext; commits
  `f0548c3cfa`, `fc62e8a5bc`, `6b454c753d`, `7b88e30567`.
  W-ext result: no extremal counterexample found; W-ext remains open, reduced
  to the **quantitative linear-space hexagon lemma** + 4-lemma overlap +
  line-book dilution. B2-quant `C~10` is asymptotic, not uniform (Q9 B-B
  ratio 13.38; `K_{9,M}` crossing at `M≈77.75`). Research merged at
  `e8dcc119c1`; worktree removed, branch kept, session archived; lease
  released `other`.

- [x] **ERDOS564-DEEP** - deep attack on `Erdos564.erdos_564`.
  Worktree `worker/erdos564-deep`; lease `84a695ca-ceaf-434f-9a87-7798a80f8130`;
  lead role, no teammates.
  Worker: DeepSeek subagent `ses_db086a8c1ffe4GnpxdI5AKL5JW`.
  PLAN note `#1696889`. Target: `∃ c>0, ∀ᶠ n, 2^{2^{cn}} ≤ hypergraphRamsey 3 n`.
  Existing notes contain kernel-checked finite lemmas (monochromatic_set,
  cube_count_bound, switch reduction) and paper-level stepping-up/Janson
  results, but no full proof. Worker is mapping the gap and trying recursive/
  algebraic constructions, checked reductions, and Lean fragments.
  Result: no full proof; exact gap is **R2.H2** (a linear monochromatic set
  in every 4-colouring), with R2.H1 checked at constant `1/16`. Checked Lean:
  tournament LCA has a monochromatic `d+1` set (so ≤`2^{n-2}` vertices);
  symmetric LCA has a `√d` subcube (≤`2^{n²}`); switch avoidance. Finite
  certificate: `d=7,k=6` UNSAT (42 vars, 4,688 clauses, verified by three
  solvers); exact table through `d=7`; conjecture LCA mono ≥ `d−1` remains
  open. 16 approaches tried. Research merged at `77226aa4ee`; worktree
  removed, branch kept, session archived; lease released `other`.
Erdos28 is parked with a paper-level `limsup r ≥ 8` transfer for asymptotic
bases, the exact SDP certificate, and a precise full-infinity obstruction; its
research is merged and branch preserved. Publishing **PR #198083**, **PR
#199099** and **PR #199615** are open; #199099 and #199615 were trimmed to their
unique files because earlier open PRs by other authors already contained the
removed files. **PR #200088 was closed as a duplicate** under first-come,
first-serve. They are checked manually at iteration boundaries, not by an idle
watcher.

- [x] **ERDOS28-DEEP** - deep attack on the Erdős–Turán conjecture.
  Worktree `worker/erdos28-deep`, branch kept in sync; spec `ERDOS28-DEEP`.
  Lease `9145239f-…`; checker note `#1607998`.
  Worker: DeepSeek subagent `ses_db3a9e183ffeVc38XDFJMgGUZh`.
  Checker reproduced the lead's N=24 SDP: k = 1.07410836 > 1.07179677, so the
  finite fourth-moment barrier supports cap-7 exclusion. N=32/40 give
  1.07740687 / 1.07954495; the universal constant converges near 1.08 and does
  **not** reach the cap-9 gap 2.343. The lead's method as stated proves
  `limsup r ≥ 8`, not the target `limsup r = ∞`.
  Current attack: exact rational dual certificate, cap-dependent SDP with
  support constraints `2 ≤ r ≤ a`, higher moments/third-order energy, and the
  adjacent #749 lower-density toy problem. No release or submission.
  Findings: the exact N=24/N=40 certificates are verified with integer
  arithmetic (k ≥ 1.07403025 / 1.07938810); the fourth-order Taylor hierarchy
  is saturated at k ≤ 2 by an i.i.d. Gaussian feasible point, so it can never
  reach cap 9; and the transcribed normalization has a precise gap (the raw
  `f` has divergent second moment and a non-radial profile). The finite
  interval-cover problem is equivalent to the conjecture by compactness;
  cap-7 covers exist through L=300. BCC's E(7) bounds the stronger **global**
  cap, while R1.H1 only bounds the interval cap; the L=300 cover has global
  maximum 14 at n=308, so BCC does not settle R1.H1. Compactness still forces
  a finite interval endpoint, but it may be far beyond 328. Note `#1618341`;
  periodic Ruzsa lifts fail on wraparound/cocycle conditions.
  Threshold search (corrected): cap-7 interval covers exist for every
  `L ≤ 364` (complete DFS and warm-started Cadical; L=347..364 in under a
  second each). **L=365 is the first unresolved instance**; Cadical195 with
  proof, CP-SAT, HiGHS and a solver portfolio are still running. Rigorous
  bracket: `[365, 1313]`. The halving argument gives `L ≤ 1313` from BCC's
  global E(7) degree 328: `T = S ∩ [0,⌊L/2⌋]` is a globally capped cap-7
  prefix with `⌊L/2⌋ ≤ 2 max(T)`. Checked Lean:
  `no_cover_of_global_degree`, `no_cover_1314`, `restrict_cover`,
  `h1_of_no_cover`.
  Scope: UNSAT at `L₀` proves the cap-7 interval obstruction for all larger
  `L`, but this is the **exact-basis** theorem (`A+A = ℕ`, `r ≤ 7`; BCC).
  For an asymptotic basis (`A+A` cofinite), the finite edit `F ∪ A` has cap
  `7+2|F|`, so g=7 alone does not rule it out; the lead's analytic transfer
  or the full all-g `R1.H1` is still needed. DRAT pipeline validated on
  L=70,g=5 (949,728 B proof, 655,971 B core, both VERIFIED) and L=20,g=3.
  Pivot: the finite threshold is paused at L=365. The asymptotic transfer is
  now **completed at paper level**: the earlier "gap" was an arithmetic error
  (`E_θ|F|² = F(e^{−2t Re w})`, not its square; the old profile script had
  computed `E|F|⁴`). With `f(z)=(2t)^{1/4}(1−z)^{−1/2}F(e^{iθ}e^{−tw})1_{|θ|>L}`,
  the second moment is `E|f(z)|²→√μ/√(1−|z|²)`, the deleted arc carries
  exactly `μ²`, the full fourth moment is `ν/(1−|z|²)`, `K=ν−μ²`, and the SDP
  gives `k=(ν−μ²)/μ>1.07403`. Off the diagonal `r∈{2,4,6}`, so `ν≤8μ−12` and
  `k≤8−4√3<1.07403`, a contradiction. Hence **`limsup r ≥ 8` for asymptotic
  bases** — paper level, with the Lean scope lemmas checked
  (`fano_support_le`, `centered_cap_bound`, `cap_seven_from_moments`); the
  analytic estimates still need Lean formalization.
  Eight full-∞ attacks: cap-support SDP is saturated at the two-point law
  `(√a−√b)²`; the exact certificate beats it only for `a≤6`; sixth/eighth
  moments diverge like `t^{−1/2}`; `r(n)` vs `r(2n)` gives no growing
  inequality; periodic/Ruzsa lifts are a different density regime; Erdős–Fuchs
  is too weak. The two-point extremal is finitely realizable (g=4 threshold
  L=69; g=6 SAT at L=45), so the 0/1 convolution does not exclude it
  pointwise; the obstruction is global extension. F7 reduction: a cap-8
  counterexample must have Abel mean outside `(2.4835,6.4425)`; hence
  **`limsup r ≥ 9`** follows if cap-8 interval covers with extreme mean are
  excluded for all L. F8 exact surviving obstruction: a cross-scale Abel
  inequality or a higher-order additive-energy/corner inequality seeing
  `1_A*r` without the divergent normalization. The worker is resumed on F7
  with SAT/MILP/CP-SAT extreme-mean constraints, F8 as fallback.
  Final: F7 was sign-corrected — the Abel mean must lie **inside**
  `(2.4835,6.4425)`, so F7 does not give `limsup r ≥ 9`; six F8 mechanisms
  found no growing barrier. The paper-level `limsup r ≥ 8`, exact certificate,
  corrected transfer and Lean artifacts are preserved. The precise surviving
  obstruction is a cross-scale Abel inequality or a higher-order
  additive-energy/corner inequality seeing `1_A*r` without the divergent
  sixth-moment normalization. Research merged at `bce5ff940e`; worktree
  removed, branch kept, session archived; lease released `other`.

- [x] **ERDOS713-CHECK** - checker on `Erdos713.erdos_713.parts.i`.
  Worktree `worker/erdos713-check`; lease `901c0c3c-2077-4dc7-83c4-3cea8f8e0346`;
  desk role checker, lead @mkahugu.
  Worker: DeepSeek subagent `ses_db24f684affeYLQEQiHh32F6S7`.
  Focus: verify the 22-vertex `F` finite charging/stability route, the
  unresolved weighted multiple-completion estimate `W=o(n²)`, the coset host
  `P_Q` saturation/robustness lemmas, and the arithmetic stability argument.
  Look for a counterexample or a gap; run exact finite/Lean checks. No
  release or submission without the full target.
  Checker result: the finite charging inequality was verified exhaustively for
  every simple graph on `n≤7` (2,097,152 graphs) and random `n=7..10`, with the
  exact `2/3`/`3/5` constants; `P_Q` is `F`-free for `Q=9,27`, every pair has
  at most one completion, `M=∅`, `W=0`; saturation/deletion-robustness,
  column confinement, and the `A²` spectral identity were verified. The
  arithmetic-stability conditional theorem is sound after repairing one
  written step ("higher codegree makes witness pairs belong to M" is false in
  general; the bad-pair codegree bound repairs it). The decisive gap remains
  `W=o(n²)`: finite `F`-free hosts `K_{9,M}`, `K_{11,11}`, `K_{9,18}` have
  `W=Θ(n²)` but are sub-extremal and rigid; no asymptotic counterexample was
  found.
  Second pass: new proven lemmas — the `K_{9,M}` fringe is a matching (an
  outside vertex has at most one `B`-neighbour; a path in `B` creates `F`),
  three non-collinear common core neighbours in one column already create
  `F` (safe bound 2, or 3 collinear), and `K_{a,b}` is `F`-free iff
  `min(a,b)≤9` or `max(a,b)≤11`. High-codegree reduction: `W=o(n²)` holds in
  the `K_{2,4}`-free case; a counterexample must contain a codegree≥4 pair,
  and the new **Core-Fringe conjecture (CF)** — every connected `F`-free
  graph with a codegree≥4 pair has at most 22 vertices meeting all
  unbounded-degree vertices — implies `W=o(n²)`. `K_{9,M}` is `F`-free with
  `W=Θ(n²)` at/above `√3/2` only for `n≤86`; no asymptotic counterexample.
  The precise missing lemma is (CF); worker resumed on it with eight
  mechanisms. Desk notes `#1650498` (DONE), `#1650755` (erratum), plus
  `#1646296`, `#1646304`, `#1646682`.
  Third pass: **(CF) is false** via the bridge `P_Q ⊔ K_{9,12} + one edge`
  (F is 2-connected, so the bridge cannot be used; W=O(1)). The correct
  replacement is **(CF-block)**: every 2-connected F-free graph with a
  codegree≥4 pair has ≤22 vertices meeting all unbounded-degree vertices;
  (CF-block) still implies `W=o(n²)` via block decomposition. The 2-sums of
  `P_Q` with `K_{9,12}` or `K_{2,4}` are F-free at Q=9 but contain F at Q=27,
  supporting (CF-block); the F 2-cut `{a,s}` has components 17+3. `K_9∨I_M` is
  F-free for every M; `K_{11,11}+z` is F-free iff z has ≤2 neighbours in one
  part. Exact missing lemma: (CF-block) or the weaker (CF-block')
  (`e=O(n)` or `W=o(n²)`). Worker resumed on it. Notes `#1651662`,
  `#1655220`, `#1656053`.
  Fourth pass: **(CF-block) is false** via the ring `R_3(M)` of three books
  `K_{9,M}` in a cycle. `R_3(22)` is F-free (SAT UNSAT), hence all `M≥22`
  are; it is 2-connected, has 24 `A`-vertices of degree `M` or `2M`, and
  `e=O(n)`, `W=Θ(M²)` — it does not refute `W=o(n²)`. The literal
  (CF-block') is too coarse. The precise missing lemma is
  **(CF-block-rel)**: in an F-free host with
  `e≥(√3/2−o(1))n^{3/2}`, the total `W` of 2-connected high-codegree
  structures is `o(n²)`; equivalently a high-codegree structure with
  `W=Θ(n_B²)` has `o(n)` vertices or coefficient `o(1)` (dilution). Worker
  resumed on it. Notes `#1657526`, `#1658366`, `#1666298`, `#1666338`.
  Fifth pass: **exact-core integration lemma** — if `G` is F-free with a full
  `P_Q` core (`Q≥27`) and outside `x,y` have ≥6 common core neighbours, then
  `F`; proof via column confinement (≥6 forces both into one column; four
  points contain a non-collinear triple; sharpened construction). Hence
  `K_{9,M}` cannot attach to a `P_Q` core. Remaining gap: **spread
  4/5-codegree pairs** whose common core neighbourhood has size 4 or 5 and is
  spread across ≥2 columns; their total `W` must be `o(n²)` at the extremal
  coefficient. Worker resumed on it; the desk note limit is reached, so the
  lemma is in `scratch/erdos713_check/RESEARCH_LOG.md` §3.6 and commit
  `8327c4208d`.
  Sixth pass: the **4-lemma** — in an F-free host with a full `P_27` core,
  two outside vertices cannot share 4 or 5 core neighbours. Computational
  certificate: every column distribution at Q=27, 10 random 4-sets at Q=27,
  and 5 random 4-sets at Q=81 all force `F`. Conditional on the 4-lemma,
  outside pairs have at most 3 common core neighbours, so the spread 4/5
  `W`-contribution is **zero**. Exact-core reduction: bounded-degree outside
  vertices dilute by the coefficient ratio; column-confined high-degree
  outside vertices are the remaining interface, to be bounded by the
  spectral/DRC estimates. Remaining gaps: a formal 4-lemma for all 4-sets
  and the interface. Worker resumed; log §3.7, commit `e56344b9de`.
  Seventh pass: a hand construction proves the 4-lemma for **Q≥81** for all
  4-sets: choose `q,c,f∈T` with `f≠−q−c`; set `a=p4`, `b=e+q−p4`,
  `p=−e−q`, `r=−b−c`, `s=−e−r`, `t=−q−c`; the five triples are zero-sum,
  at most 39 bad `e` values, and `Q≥81` gives a good `e`; genericity as in
  the saturation proof. `Q=27` is SAT-certified for all column types and
  random samples; the full `Q=27` finite check is open. Line books dilute:
  `W=3C(t,2)`, `e_extra=3t`, and at the extremal coefficient `t=o(Q²)`, so
  `W=o(n²)`. General outside vertices have `m=o(Q²)=o(n)` at `√3/2`.
  The exact-core `W=o(n²)` proof now hinges only on the full `Q=27` 4-lemma
  and the outside-subgraph/cross-interface induction. Worker resumed; log
  §3.8–3.9, commits `fca20ebebc`, `23db517e12`.
  Eighth pass: the one-parameter construction fails for some `Q=27` 4-sets
  (e.g. `[0,1,2,3]`, `[0,1,83,164]`); a **two-parameter role search** (allow
  `p4` in any of the seven roles, iterate the free parameters) fixes the
  previously failing sets and all tested canonical patterns. 1000 random
  `Q=27` sets pass in 0.55 s; the full 2.33M translation-orbit enumeration is
  feasible in principle but not completed. The `Q=27` 4-lemma is certified
  for all tested patterns and random samples; the full finite
  enumeration/role-search exhaustiveness remains the formal gap. Worker
  resumed on the full enumeration and the outside/interface induction; commit
  `b2e1ea2ab5`.
  Ninth pass: the **full Q=27 translation-orbit enumeration is complete** —
  2,332,880 orbits (`C(242,3)`), 2,332,816 by the one-parameter construction,
  40 by the two-parameter role search, and 24 in-one-column orbits with
  independently verified SAT `F`-mappings; no unresolved orbit. Certificate
  hash `98b7149b…`. Together with the `Q≥81` hand proof, the 4-lemma is
  closed. The exact-core `W=o(n²)` proof now hinges only on the **Interface
  lemma** `W_noncore ≤ W_H + (1+o(1))mQ² + o(n²)`, with `m=o(Q²)`,
  `W_H=o(m²)`, and core `W=0`. Worker resumed on it; commits
  `7456ddfc97`, `abd7ad75e4`, `6dac6d3003`.
  Tenth pass: Interface cross-core `(1+o(1))mQ²` and outside-outside `W_H≤m²/2`
  are proved; the remaining term is **cross-outside**
  `Σ_{y∈H} r_y d_H(y) ≤ Q·2e(H)`. The trivial `e(H)≤m²/2` covers only
  `m=o(Q^{3/2})`; the full range `m=o(Q²)` needs the F-free/KST bound
  `e(H)=O(m^{3/2})` (if F contains a fixed `K_{2,t}`) or a direct spectral/DRC
  bound. The `P_9`-`P_9` 2-sum is F-free with cross `W=O(1)`, supporting the
  sparse-interface case. Worker resumed on the final estimate; commit
  `7cc4c13bed`.
  Eleventh pass: the KST route is invalid — `F` contains `K_{2,3}`, but
  F-free does not imply `K_{2,t}`-free. Correct 2-cut decomposition: a piece
  with codegree≥4 is a high-codegree piece; all known F-free examples are
  linear, while a piece without codegree≥4 is `K_{2,4}`-free and obeys the
  Wang–Zhao `O(m^{3/2})` bound. Hence `e(H)=O(m^{3/2})`, and
  `Q·2e(H)=O(Qm^{3/2})=o(n²)` for `m=o(Q²)`. The final lemma is
  **(Linear high-codegree 2-cut piece)**: every F-free 2-cut piece with a
  codegree≥4 pair has `e=O(n)`. Known examples hold; `P_Q`+book 2-sums create
  `F` at `Q=27`; no counterexample. Worker resumed; commit `32749c3d79`.
  Twelfth pass: the linear form is **false**. The incidence graph of
  `PG(2,q)` 3-summed with `K_{2,4}` is F-free (q=3,5,7 SAT UNSAT), 3-connected,
  has the codegree-4 pair in the same 2-cut piece, and
  `e ~ q³ = ω(n)` with coefficient `1/(2√2)≈0.354<√3/2`. The correct final
  lemma is **(Subquadratic high-codegree piece)**: every F-free 2-cut piece
  with a codegree≥4 pair has `e=O(m^{3/2})` (indeed at most
  `(√3/2+o(1))m^{3/2}`). The PG family satisfies it; `K_{9,M}`/rings are
  linear; `P_Q` has no codegree≥4 pair. With it, `e(H)=O(m^{3/2})`, the
  cross-outside estimate is `o(n²)`. Worker resumed; commit `46462aab40`.
  Thirteenth pass: **Lemma A is proved**: if `W=o(m)`, Cauchy plus the finite
  charging inequality gives
  `e ≤ (√3/2)m^{3/2} + O(√(mW)) = (√3/2+o(1))m^{3/2}`. This covers the
  PG 3-sum family (`W=O(q)`, coefficient 0.354), the `P_Q`+book 2-sum, and
  all high-codegree pieces with `W=o(m)`. The final remaining case is
  **Lemma B**: every F-free 2-cut piece with codegree≥4 and `W=Ω(m)` has
  `e=O(m)`. Known high-W pieces (`K_{9,M}`, ring `R_3(M)`, `K_9∨I_M`,
  `K_{11,11}`, bridge) are linear; no counterexample. Worker resumed; commit
  `f5bfe42d9c`.
  Fourteenth pass: all known high-W families are linear; the natural
  nonlinear attachment `K_9∨I_M` 3-sum `P_9` (non-separating, coefficient
  0.861/0.860) creates `F` at `M=12/20`. The precise remaining sublemma is
  that a high-W book attached through a **non-separating** interface creates
  `F`; separated attachments reduce to the known linear families. Worker
  resumed on the dichotomy; commit `7411aeb81f`.
  Fifteenth pass: **Lemma B is false** — `K_9∨I_M` 3-sum `PG(2,q)` is
  3-connected, has a codegree-`(M+7)` pair, `W=Θ(M²)`, and is F-free at
  `M=12,q=3` (`n=44`, `e=196`, coefficient 0.6715, SAT UNSAT 1260 s); with
  `M~q→∞`, `e~q³=ω(m)`, `W=Ω(m)`, coefficient 0.354. The correct final lemma
  is the **subquadratic piece**: every F-free high-codegree 2-cut piece has
  `e≤(√3/2+o(1))m^{3/2}`. Lemma A covers `W=o(m)`; the high-W nonlinear
  0.354 family is harmless; the dense `P_9` 3-sum at 0.86 creates `F`. Worker
  resumed; commit `3cd88745b9`.
  Sixteenth pass: the correct final structural lemma is **Decomposition** —
  every F-free graph with a codegree≥4 pair splits into a linear
  high-codegree part `B` (`e(B)=O(|B|)`) and a `K_{2,4}`-free remainder `D`
  (max codegree≤3). Then
  `e(P) ≤ O(m)+(√3/2)m_D^{3/2}+O(m_D) ≤ (√3/2)m^{3/2}+O(m)`, giving the
  subquadratic piece and the cross-outside estimate. Known families fit:
  the high-W nonlinear `K_9∨I_M`+`PG(2,q)` family is a linear book plus a
  `PG` remainder. Worker resumed on Decomposition; commit `e2a87ea069`.
  Seventeenth pass: with `B` the union of high-codegree pairs and their common
  neighbourhoods, `D=G−B` has max codegree≤3 by maximality, hence is
  `K_{2,4}`-free. `B` is linear on all known families: complete bipartite
  classification (`min≤9` or `max≤11`), ring, `K_9∨I_M`, `K_{11,11}`, bridge,
  PG core; blow-ups `K_{2,4}[K_t]`/`K_{2,3}[K_t]` are F-free only in the
  bounded/linear range. No counterexample with a nonlinear high-codegree core
  plus a `K_{2,4}`-free remainder was found. Worker resumed on the rigorous
  proof; commit `be3a219ea7`.
  Eighteenth pass: the **`K_{10,12}` cap** — a nonlinear high-codegree core
  either contains `K_{10,12}⊃F` or is bounded/linear. Complete bipartite
  cores have `min≤9` or `max≤11`; ring, `K_9∨I_M`, `K_{11,11}`, bridge and
  the PG core are linear/bounded; ring+cross `K_{k,k}` is F-free only for
  `k≤11`, where `e=108k+k²=O(k)`. No counterexample. Worker resumed on the
  rigorous cap proof; commit `3738916890`.
  Nineteenth pass: Decomposition proof sketch with explicit constants — a
  book fringe has degree ≤10 (`min≤9`) or ≤6 (`max≤11`); a fringe vertex
  touches ≤11 books (`K_{k,k}` cap at `k≤11`), so degree ≤20 and
  `e(B)≤20|B|+O(1)`. The remaining formal gap is the **classification**:
  every high-codegree core is a union of books/rings/joins of the known
  types, with no other nonlinear component. Worker resumed; commit
  `a07e52053f`.
  Twentieth pass: design cores tested — the Witt `S(4,5,11)` (`n=77`,
  `e=330`, codegree 12) and the 4-fold `PG(2,3)` (`n=65`, `e=208`,
  codegree 4) both contain `F` (SAT 0.05 s). No counterexample; Classification
  is supported by books, rings, joins, bounded PG cores, blow-up thresholds
  and designs. The formal classification remains the final gap. Worker
  resumed; commit `120412a08b`.
  Twenty-first pass: generalized polygons have pair codegree ≤1, so they are
  `K_{2,4}`-free remainder; Witt and 4-fold PG contain `F`; block multiplicity
  `t` dilutes `e/n^{3/2}~1/√t`. No F-free nonlinear design/incidence core
  with `e=ω(m)` and coefficient near `√3/2` was found. Classification is the
  final gap, supported by books/rings/joins/bounded PG/blow-ups/designs.
  Worker resumed; commit `46bd060682`.
  Twenty-second pass: `PG(2,3)[K_t]` contains `F` for every `t≥2`
  (`t=2` coefficient 0.555; `t=5` coefficient 0.877), so the F-free range is
  `t=1`, the `K_{2,4}`-free `PG(2,3)` remainder. All natural incidence
  candidates are now tested; no F-free nonlinear high-codegree core outside
  the book/ring/join families was found. Classification remains the final
  gap. Worker resumed; commit `8579b0dc75`.
  Twenty-third pass: the **conditional target assembly is complete**:
  Classification ⇒ Decomposition ⇒ subquadratic ⇒ cross-outside ⇒
  `W=o(n²)` ⇒ arithmetic stability `n~3^{2j-1}` ⇒ single-22-vertex-`F`
  counterexample. Constants: `e(B)≤20|B|+O(1)`,
  `e(P)≤(√3/2)m^{3/2}+O(m)`, cross-outside `O(Qm^{3/2})=o(n²)` for
  `m=o(Q²)`, and `P_Q` has `e/N^{3/2}=(√3/2)(1−3/Q²)` at `N=3^{2j-1}`.
  The only remaining formal gap is the book/ring/join classification; all
  natural incidence candidates are tested. Worker final pass; commit
  `d28ea7831e`.
  Twenty-fourth pass: mixed design+book (`Witt + K_{2,4}` 3-sum, `n=80`,
  `e=338`, coefficient 0.472) and join of two `K_{9,12}` books (`n=42`,
  `e=549`, coefficient 2.017) both contain `F`. The full natural-candidate
  list is tested; no F-free nonlinear high-codegree core outside
  books/rings/joins was found. The conditional endpoint is complete; the
  final classification push uses incidence geometry/design classification.
  Worker resumed; commit `8abb47e695`.
  Final: the conditional endpoint is complete — Classification ⇒
  Decomposition ⇒ subquadratic ⇒ cross-outside ⇒ `W=o(n²)` ⇒ arithmetic
  stability ⇒ single-22-vertex-`F` counterexample. The only remaining formal
  gap is the book/ring/join classification; all natural incidence candidates
  are tested. Research merged at `11f1dbe8c4`; worktree removed, branch kept,
  session archived; lease released `other`. No unconditional target claim.

- [x] **ERDOS28-BUILD** - construction/counterexample attack on Erdos28.
  Worktree `worker/erdos28-build`, spec `ERDOS28-BUILD`; lease
  `9145239f-…`.
  Worker: DeepSeek subagent `ses_db356b40affew8ZUPIQbhPlUeT`.
  Goal: an explicit infinite `A` with `A+A` cofinite and bounded ordered
  representations, or the adjacent #749 lower-density construction (bounded
  representations with sumset lower density arbitrarily close to 1), starting
  from Bhalla's finite-field/Sidon-block lacunary gluing, Ruzsa's 1990
  block-gluing, Tao's K-scale toy problem, Ruzsa's number, and the finite
  interval-cover frontier. No release or submission without an explicit
  infinite verification.
  Findings: the finite Bhalla block `A(p)` and packet `Q(p,k)` verify
  (max r ≤ 40 tested, middle-interval coverage with zero misses), and the
  dense gluing gives **cofinite coverage** unconditionally. But the
  representation bound is `O(log n)`, not bounded: at the J=10,k=4 maximum
  n=6,826,933, r=1252 with 20 nonzero packet pairs, including far scales
  (0,9) and (0,10). Erratum note `#1619146`. The decisive remaining step is
  the uniform cross-correlation sum bound `S(n) ≤ C` or pointwise decay at
  every `t`; the worker was resumed to attack resonance-killing offsets,
  super-exponential scales, hierarchical gluing, and a finite overlap≤2
  induction.
  Second attack: the geometric Bhalla family is ruled out — the global
  maximum grows with the number of scales (J=7..10 maxima 962, 1046, 1152,
  1252 with 15–20 nonzero packet pairs; far scales still contribute 30/22).
  Random, Beatty, Sturmian and constant offsets leave the maximum at
  798–1268; super-exponential scales cannot fill gaps with bounded cross
  terms. Exact full-coverage support tilings with overlap ≤2 exist for
  K=5..8 and overlap ≤3 for K=9..14, but they do not compactify (offsets grow
  with the largest scale) and the periodic chain has unbounded window counts.
  This is the exact window-count obstruction. Remaining options: a nested
  infinite overlap-C tiling, or a packet family with pointwise decay at the
  resonant `t` (the Bhalla block has only average decay). The worker is being
  resumed on these two narrow options.
  Third attack — correction and obstruction: the finite "overlap ≤2/3"
  tilings used self-sum lengths `2min(M_i,M_j)`; the cross term has support
  length `M_i+M_j`. With the correct length the overlap is 6/10/15 for
  K=8/10/14, average 3.57/6.97/7.80. Theorem: for geometric scales with
  ratio `ρ<2`, offsets `x_i≤cM_i`, and `N≥(2c+1)M_{K−1}`, the average overlap
  is `Ω(K)`, so the maximum is `Ω(K)`. This rules out the entire geometric
  block-gluing class, not just the Bhalla packet. Fixed-block reduction: if a
  fixed finite `B` with `B+B` containing an interval is glued to translates
  `B+T`, then a bounded-representation cofinite `B+T` forces `T` itself to be
  a counterexample; gluing fixed blocks cannot create a new one. Internal
  shifts/Singer/Ding–Sun–Zhao/cubic packets do not fix the cross-support
  overlap. Remaining options: non-geometric scale sequences, or blocks that
  vary with the scale and are not translates of a fixed block. No
  counterexample or proof claimed.
  Fourth attack — both doors closed for bounded-relative offsets. For
  `M_i=round(10ρ^i)` and `ρ=1.001`, the minimal maximum cross-support overlap
  is exactly `K` for every tested K=12..32; ratios 1.005–1.05 and
  quadratic/Beatty/clustered sequences grow. Self-interval coverage gives
  `N≤2∑M_i`, while the full cross supports have total length `(K+1)∑M_i`;
  hence the average overlap is `Ω(K)` (the clipped-fraction lemma is unproved
  but holds in every exact search). Scale-varying blocks, internal shifts,
  Singer/DSZ/cubic packets, and cross-term coverage do not give a fixed
  overlap. The one exact remaining gap is offsets growing with the largest
  scale (`c_K→∞`) while keeping the window/copy-index count bounded; that is
  the one-scale-gadget regime already excluded by the fixed-block and
  window-count reductions. A genuinely new mechanism outside the block/scale
  class is needed for a counterexample. Research merged at `48e0eb0cd4`;
  worktree removed, branch kept, session archived.

- [x] **ERDOS-STEPS-EASY-4** - fourth short open-step batch.
  Worktree removed; branch `worker/easy-steps-4` kept; four files merged into
  local `main` at `0b04ac8e62`.
  Worker: DeepSeek subagent `ses_db8337286ffe21HAfRLP8gdkXD` (archived).
  Result: all four accepted with standard axioms — one `Erdos396`
  factorial-divisibility lemma and three `Erdos1052` unitary-perfect
  structural lemmas (not a prime power; at least two prime factors and not
  prime; even with an odd prime factor). The four files are in
  **PR #200088** on branch `oma/batch-20261205-202811-2974`.

- [x] **ERDOS-STEPS-EASY-3** - third short open-step batch.
  Worktree removed; branch `worker/easy-steps-3` kept; four files merged into
  local `main` at `becef69e1c`.
  Worker: DeepSeek subagent `ses_db86b914effetg1qrCyd1kIkiq` (archived).
  Result: four accepted with standard axioms — `Erdos1052…H2`
  (`factorization 2`/`Nat.log` bound), `Erdos1052…H1`
  (`2 ^ padicValNat 2 n` divides and is ≤ n), `Erdos396…H3`
  (`p.Prime → ¬ p ∣ m → m.factorization p = 0`), and `Erdos1160…H2`
  (dyadic monotonicity of `g`). The fifth target was correctly skipped:
  `Erdos1160…H3` needs the group-count classifications `g 12 = 5`, `g 16 = 14`
  etc., which are the research facts the reduction factored out. The four
  accepted files were added to the combined batch and are in **PR #199615**.

- [x] **ERDOS-STEPS-EASY-2** - second short open-step batch.
  Worktree removed; branch `worker/easy-steps-2` kept; all five files merged
  into local `main` at `03cbf00cc3`.
  Worker: DeepSeek subagent `ses_db88d3538ffe3OCNgiqrSw204h` (archived).
  Result: all five proved and accepted (standard axioms only):
  one `Erdos1052` `Nat.log` bound, three `Erdos40` set/Finset/ncard bridges,
  and one `Erdos1052` unitary-perfect lower bound. The five files are in
  **PR #199615** on branch `oma/batch-20261205-184948-454a`.

- [x] **ERDOS-STEPS-EASY** - five short open steps, parent prizes vary.
  Worktree removed; branch `worker/easy-steps` kept; all five files merged into
  local `main` at `c63ab9e84e`.
  Worker: DeepSeek subagent `ses_db8aecea2ffetc56BZCf3PiT48` (archived).
  Result: all five proved and accepted (standard axioms only):
  two `Erdos396` div/mod lemmas, one `padicValNat` zero lemma, one `Erdos393`
  coprime difference/product lemma, one `Erdos936` factorial/primorial bound.
  Submitted as **PR #199099** from branch
  `oma/batch-20261205-180628-2fbf`, head `9c41d1ba32`; the PR shows all five
  changed files and is open.

- [x] **ERDOS1135** - `Erdos1135.erdos_1135` - $500, difficulty 76, 0 live.
  Lease `3190016d-7d21-4d4b-ad80-9127e84dc8e6` (released `too_hard`).
  Worktree removed; branch `worker/erdos1135` kept.
  Worker: LongCat-2.5 subagent `ses_db8dbf66affe1UecHTZPWS7FiH` (cancelled,
  archived).
  Result: the merged Collatz reduction tree is a deep finite residue
  decomposition; its remaining leaves are the open core, not a quick
  submittable step. Scratch (`Affine`, `Bridge`, `IntAPI`, `Iter`, `Names`)
  archived to `oma-archive\erdos1135`. No submission.

- [x] **ERDOS28.H2** - step of `Erdos28.erdos_28.R1` - $500 parent,
  difficulty 76. Worktree removed; branch `worker/erdos28h2` kept at
  `upstream/main`; alternative proof preserved on
  `archive/erdos28h2-alternative` at `6394ed01f8`.
  Worker: DeepSeek subagent `ses_db8cf4054ffeV27dtgA3OzhrAq` (archived).
  Result: the step was **already solved on upstream main** (35 lines, 1702
  characters). The worker's new proof is kernel-accepted but longer (51 lines,
  2266 characters), so it is a longer replacement under the shorter-proof rule
  and was not submitted. Preserved on the archive branch.

- [x] **ERDOS161** - `Erdos161.erdos_161.parts.i` - $500, difficulty 76,
  0 live. Lease `2b7db3cc-b692-42dc-9579-746c27016050` (released `too_hard`).
  Worktree removed; branch `worker/erdos161` kept; reduction draft merged into
  local `main` at `988b73361e`.
  Worker: LongCat-2.5 subagent `ses_db8dbf66bffezZFTCZb689eaBm` (archived).
  Result: blocked. The target is a value problem whose t=3 zero-vs-positive
  case needs the open `R_3(s,s) <= 2^(O(s^2))` bound. Exact checks: the
  generated R1 skeleton is rejected with
  `lint: forbidden: 'sorry'; two hypotheses are identical`; a filled probe is
  rejected `does not compile` with axioms
  `[propext, sorryAx, Classical.choice, Quot.sound]`. The placeholder's value
  is skipped only for a full `OMA.solution` answer, not a reduction. DEAD END
  note `#1455060`; draft `reductions/Erdos161.erdos_161.parts.i.R1.lean`
  records the blocker and must not be submitted.

- [x] **ERDOS712** - `Erdos712.erdos_712` - $500, difficulty 75, 0 live.
  Lease: `617b2a11-0d28-4151-971c-ed9a80802bcc` (released `too_hard`).
  Worktree removed; branch `worker/erdos712` preserved; checkpoint merged into
  local `main`.
  Worker: DeepSeek exploration subagent `ses_db91b4215ffezDCeQiZUu844Wo`
  (archived).
  Result: checked limit-extraction reduction from two-sided bounds; checked
  finite codegree-variance certificate `P <= 2/3`; checked `K_4^3` edge
  indicator/assembly. Exact gap: matching upper bound for all `k>r>2`; `(4,3)`
  is the open Turán `5/9` conjecture. Notes `#1449485` (PLAN), `#1453588`
  (DONE).

- [ ] **ERDOS30.O_one** - `Erdos30.erdos_30.variants.O_one` - $1,000,
  difficulty 66, 0 live.
  **RELEASED** (reason `too_hard`) after a deep, checked exploration.
  Lease `02d880a9-…` released; DONE note `#1422668`.
  Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos30` (branch
  `worker/erdos30`, commits `1153f0f90b7`, `331185ecc04`), preserved.
  Worker: DeepSeek exploration subagent `ses_dba964a4affeBCHDU76EMgTgXT`.
  Checked lemmas (standard axioms only): exact reduction
  `Target ↔ UpperO1 ∧ LowerO1`; equivalences
  `UpperO1 ↔ ∃ k, ∀ m, h (m^2) ≤ m + k`,
  `LowerO1 ↔ ∃ k, ∀ m, m ≤ h (m^2) + k`, and
  `Target ↔ ∃ C : ℝ, ∀ m, |h (m^2) - m| ≤ C`;
  `target_of_upper_lower`; both directions to the one-sided bounds;
  `lowerO1_implies_singer`; `h N ≤ sqrt(2N)+1`; `h N ≤ 2√N`;
  `h_of_prime_succ`; `lindstrom_h : h N ≤ √N + N^(1/4) + 1`; and
  `h_sq_ge_primePow` from Bose–Chowla.
  Open core: `UpperO1` (no known proof; best error `N^(1/4)`, record
  `0.98183 N^(1/4)+O(1)`) and `LowerO1` (known only at prime-power squares and
  prime-predecessor lengths). The open leaves are universally quantified
  asymptotic statements, not finite certificates. The checked reduction is a
  useful assembly path for the next agent.

- [ ] **ERDOS41** - `Erdos41.erdos_41` - $500, difficulty 75, 0 live.
  **RELEASED** (reason `too_hard`) after deep, checked exploration.
  Lease `01d40557-…` released; DONE note `#1430108`.
  Worktree `worker/erdos41` preserved (commits `7c1424f76ea`,
  `d23b6e7d911`, `8245e8b002f`, `4344eff96b`, `9ae01c81d8e`,
  `a6721f140f2`, `cfcc94570b3`, `80214092918`, `d571f46aefd`).
  Checked: mixed-window budget, finite two/three-point capacities
  (`m * choose(S.card - m,2) ≤ N`), `liminf ≤ (27/2)^(1/3) ≈ 2.3811`
  (better than the elementary `18^(1/3)`), and
  `target ↔ no infinite B3 set has 0 < liminf ≤ (27/2)^(1/3)`.
  Exact gap: the small-positive range / open `H1` of
  `reductions/Erdos41.erdos_41.R1.H2.R1.lean` (occupied geometric annuli must
  force more than `C u²` short pairs). The continuous signed-convolution model
  satisfies the same linear capacity constraints with positive mass, so the
  signed-translate budget alone cannot close it; a new discrete input is
  needed. 18 approaches documented in `notes/Erdos41-worker-report.md`.

- [ ] **ERDOS66** - `Erdos66.erdos_66` - $500, difficulty 75, 1 live.
  **RELEASED** (reason `too_hard`) after five checked exploration waves.
  Lease `405352a9-…` released; DONE note `#1436416`.
  Worktree `worker/erdos66` preserved (`scratch/Erdos66.lean`, 1487 lines, no
  sorry; commits `ef4def361f`, `80b512724b`, `e684377872`, `5bf25bddb5`,
  `cdba9414e6`, `abaca925bc`, `cc4c0b20fd`, `ff2834cf9c`, `8f70914abb`,
  `73a0cd9624`, `be88dac81d`, `f6d0083f31`, `06cff6846c`).
  Checked: `sumRep` antidiagonal/total-mass/union identities, greedy carry
  telescoping, second-difference identities, `H2c → H2`, `H1 + H2c → target`;
  non-greedy threshold family, `H2t → H2`, `H1 + H2t → target`; full-box and
  sparse digit transfers (`sumRep_concat_carry_succ`,
  `sumRep_concatLow_carry_succ`, `sumRep_concatLow_eq_digitPairCount`); exact
  signed error identity `sumRep_concatLow_error_eq`; formal negative
  `no_absolute_contractivity_of_two_digits`; alternating cancellation and
  K-block zero propagation (`one_block_zero_error_of_alternating`,
  `two_block_zero_error`); concrete two-scale example.
  Exact gap: a multi-scale sequence of low sets/target functions with signed
  cancellation and `o(log n)` transfer bias, or the `H2t`/`H2c` inequality.
  The absolute-contractivity route is formally dead; the signed route is
  structurally understood but the general multi-scale construction is open.
  Numerical evidence: simple threshold sequences plateau near 3.5.

- [ ] **FORMALIZE** - statement formalization queue, serial, no proof attempt.
  Worktree: `C:\Users\kalfa\source\repos\.worktrees\formalize` (branch
  `worker/formalize`), registered in the lifecycle ledger with spec item
  `FORMALIZE`.
  Worker: DeepSeek subagent `ses_dbaa24247ffehWFhOwQVskrfoY`, current provider,
  serial loop, at most two targets per run.
  Targets: desk `--kind formalize`, preferring `Erdos Problems (not formalized)`
  then `Wikipedia (not formalized)`. Each statement is checked with
  `tools/oma.sh check`, queued with `submit`, and posted as a `DONE:` note.
  A statement is never submitted if the source equivalence is uncertain.
  This track uses current-provider quota, not Codex/LongCat.
  Run 1: `wpc-final-state-conjecture` and `wpc-langlands-functoriality` were
  both released, no statements, batch empty. The first is already claimed by
  open PR #179449 and its source is a one-sentence under-specified stub; the
  second has undefined source conditions, a stronger catalogue quantifier, and
  no Mathlib foundations.
  Run 2: the Erdos `--kind formalize` queue returned `nothing_matches`; the
  default queue offered the Langlands re-deal and `wpc-weak-cosmic-censorship`,
  both declined for undefined source conditions and absent Mathlib foundations
  (Lorentzian/Einstein/null-infinity etc.). No statements, batch empty.
  Run 3 (owner correction): the site has **21,681 open problems waiting for a
  first Lean statement**, so the earlier "empty queue" conclusion was based on
  a too-narrow filter. The API lists 316 `Open Problem Garden` and 614
  `Wikipedia` problems, plus other sources. The track is active again with a
  source/field crawl: Open Problem Garden, Wikipedia, Wikipedia-not-formalized,
  Erdos-not-formalized, then fields. A target is skipped if its skeleton
  already imports an `OMAStatements.S_*` module, if the source is a slogan with
  undefined qualifiers, or if the needed Mathlib objects are absent.
  Run 3 result: **2 statements accepted and queued**:
  `statements/mo-312415.lean` (quadratic-form gap conjecture, commit
  `a694887265d`) and `statements/mo-396891.lean` (uncountable homogeneous
  rectangles at `ℵ₂`, commit `99f842d9b75`). Both pass `oma.sh check` and are
  in `.oma/batch/sending.tsv`. The `[batch]` PR send hit GitHub `500 Internal
  Server Error` on `git fetch`/promisor access; the batch (checked blobs,
  leases, branch name) is preserved and a retry is in progress. GitHub API is
  reachable (rate limit fine); the git data service is the flaky part.
  The four prize-labelled "Erdos Problems (not formalized)" items already have
  `OMAStatements.S_*` modules, so they are not formalize targets anymore.
  Run 4 (owner request): long-running serial loop, up to 8 more accepted
  statements (10 total, the desk's lease cap), candidate queue at
  `.oma/formalize-queue.md`, and `OMA_BATCH_MAX=10`/`OMA_BATCH_MINUTES=1440`
  so `submit` does not auto-send while GitHub's git service is flaky. The
  orchestrator sends the batch manually. A `[batch]` PR is transport only:
  each statement is checked, reviewed, merged and credited individually.
  Run 4 result: 2 total accepted; the crawl screened Open Problem Garden,
  Wikipedia lists, Erdos, Literature, OEIS, arXiv and ~981 MathOverflow
  "conjecture" entries. Most precise Mathlib-supported targets are already
  claimed by open exact-file PRs (the site index alone missed several; a local
  snapshot of >38,500 open PR titles was also used). Many others are
  non-propositions or lack foundations. Two deferred concrete candidates:
  `mo-242401` (Mahler measure/discriminant) and `mo-258891` (Paley-graph
  second eigenvalue).
  Run 5 policy: accept heavy-but-concrete statements with the standard
  objects defined explicitly in the statement file. "No opaque predicates"
  means do not hide the conclusion; it does not mean skip a problem whose
  objects must be defined.
  Run 5 result: **`mo-258891` (Paley graph second eigenvalue) accepted**,
  commit `74cdd943930`, total 3 accepted. Conventions documented: Paley
  relation for `q ≡ 1 mod 4`, 0/1 adjacency matrix, second largest eigenvalue
  from Mathlib's Hermitian spectral theorem, Bernoulli vertex-retention
  probability, and the standard "probability tending to one" `O(√(pq))` form.
  `mo-242401` (Mahler) is already claimed by open PR #124657 and batch
  #192852, so it was not submitted.
  Run 6 result: **`mo-243624` (I3322 Tsirelson bound) accepted**, commit
  `98465507d7`, total 4 accepted. Conventions: Pál–Vértesi functional,
  Schmidt-form finite-dimensional quantum value, sup over finite dimensions,
  `a n` from the exact tridiagonal matrix, and the documented `-1` offset
  between the matrix eigenvalue (~1.250875) and the Bell value (~0.250875).
  The broad MathOverflow sweep collected 2,503 unclaimed candidates, 904
  concrete-sounding; the rest were classification/algorithmic or needed
  quantum-information, de Rham/K-theory, planarity, or arithmetic-geometry
  foundations. `mo-242401` (Mahler) remains blocked by PR #124657/#192852.
  Run 7: work through the 904 concrete-sounding candidates, up to 6 more
  accepted, defining standard objects explicitly when needed. Four statements
  are queued (`mo-312415`, `mo-396891`, `mo-258891` in `sending.tsv`;
  `mo-243624` in `queue.tsv`).
  Batch branch `oma/batch-20261205-131500-314f` is pushed to the fork at
  four-file commit `65e1b41834b5572f7a654e33f14ba5cf26d32879`. **PR #198083 is
  open** with four changed files, base `main` (verified by the REST API).
  GitHub's GraphQL/REST PR-creation endpoints were returning 502 during the
  retries; the earlier call had in fact created the PR. Checks/comments were
  not yet posted when last checked. The PR link is recorded in the session.
  Run 8 result: 0 new accepted. The full-paper crawl found precise conjectures,
  but the usable ones are already claimed (Ulam `arxiv-1910.00109` by PR
  #111058; Rudin–Keisler by #188600) or need multi-theory builds.
  Run 9 result: 0 new accepted. `mo-376612` needs Chern–Weil theory or singular
  cohomology/Poincaré duality/intersection form/signature; a one-file structure
  with those fields would hide the conclusion. A faithful partial
  `CompactComplexSurface` definition is recorded. Ulam remains claimed.
  Run 10 result: 0 new accepted after inspecting 39 short and 32 longer
  remaining entries plus arXiv full papers; the remaining 1,599-title pool is
  saturated by classification/estimate questions and multi-file theory
  targets. Next formalization routes: resolve PR #111058 (Ulam), or authorize
  a multi-file characteristic-class/spectral-geometry library (outside the
  one-file statement format).
  Parallel formalization (owner request): three workers in separate worktrees,
  `formalize-a` (Codex/luna), `formalize-b` (Claude/sonnet), `formalize-c`
  (Codex/luna), each with its own `.oma` batch and no send. Worker B completed
  with 0 accepted and released all four desk leases; analysis/geometry needs
  Riemannian/K-theory/Lorentzian foundations absent from the pin. Worker C
  also completed with 0 accepted (schemes/GW-DT/Calabi–Yau/planar-graph
  infrastructure absent); commit `103612c347`. Worker A accepted
  `mo-354165`, but the orchestrator caught a fatal mismatch: the source asks a
  **ZF** question, while the Lean statement was a ZFC existence proposition
  (an infinite planar graph with no 4-coloring), which is false in ZFC by
  de Bruijn–Erdős + the Four Color Theorem. The statement was withdrawn, its
  lease released with `statement_seems_false`, the file removed, and a
  correction note posted (`#1435275`). Valid new statements from the parallel
  run: **0**. Conclusion: the one-file formalize pool is saturated by candidate
  precision and Mathlib foundations, not by worker concurrency; adding more
  workers would not produce faithful statements. Publishing follows
  `docs/left-to-solve/PUBLISHING.md`; local quick memory is
  `.oma/PUBLISHING-QUICK.md`.
  If the owner explicitly wants one PR per statement, set `OMA_BATCH=0`, but
  the desk asks clients to batch and may restrict non-batching clients.

- [ ] **ERDOS107** — `Erdos107.erdos_107` — $500, difficulty 65, 0 live.
  **RELEASED** (reason `too_hard`) after a bounded triage. Lease
  `ff4ca451-…` released; DEAD END note `#1414087`.
  Triage on upstream `311b9e873`: 30 reduction files, 8 proof files, 36 open
  PRs. Lower bound `R1.H2` is merged; every open node descends from the
  upper-bound step `R1.H1`. Known-bound variants are already proved. The open
  core is `R1.H1.R1.H3.R1.H1` (Fin 33 / `f(7) <= 33`) and the general-n and
  geometric leaves; none has a proof or PR. The only bounded targets are
  certificate chores in the known `f(6)=17` base (56 open leaves, 47
  unclaimed), needing 100–300 KB RUP certificates and not advancing the prize.
  Recommendation was to release; no Codex/LongCat was spent on the triage.
  A merge-only certificate leaf was identified:
  `...R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1`, if the owner wants a repo merge
  without moving the prize.

- [ ] **ERDOS64** — `Erdos64.erdos_64` — $1,000, difficulty 68, 0 live.
  **RELEASED** (reason `too_hard`) after a checked structural checkpoint.
  Lease `6f04a40d-…` released; DONE note `#1343683`.
  Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos64` (branch
  `worker/erdos64`), preserved for the next agent.
  Worker: LongCat session `ses_dbcc01293ffeD47ZJelctWvDZ7` (completed).
  Commits: `2126cbc0ee4` (preserved superseded H2 checkpoint),
  `ab6decb6e3` (H1 disjoint-hexagon structural work).
  Proved in `scratch/erdos64_h1_leaf.lean` (strict compile, only intended
  `sorry`): `hexBlk` partition of `V` into disjoint 6-cycles, inducedness,
  unique external neighbour, perfect matching, cubic quotient.
  Remaining goal: `∃ k, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G` (ring-of-hexagons lift).
  Blocker: the merged bipartite template is ~5,000 lines of private lemmas and
  uses `G.IsBipartite` to orient the quotient; this leaf is non-bipartite, so
  an orientation-free ring/d=1-tree argument is still missing.
  Step note: no deep Erdos64 leaf is leasable (the desk returns
  `not_found_or_solved`; the leaf `statement` is empty), so the checkpoint is
  local, not a submission.
  Team checker note: the statement is faithful to the informal problem
  (min degree >= 3 implies a dyadic cycle), with a small-case sanity check.
  The second active slot is intentionally free until Erdos19 H2 resolves.

- [ ] **ERDOS19** — `Erdos19.erdos_19` — $500, difficulty 66, 0 live.
  Lease: `2598eeeb-31aa-4ce1-8aaa-e4d62607fae5`.
  Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos19` (branch
  `worker/erdos19`).
  **RELEASED** (reason `too_hard`) after a checked H2 checkpoint and a verified
  negative. Main lease `2598eeeb-…` released; DONE/DEAD END notes `#1351540`
  (H2 step) and `#1351568` (main). H2 step lease `7efafcd3-…` released with
  reason `missing_lemma`.
  Worker: LongCat session `ses_dbcc0152affeCvgZxTsOIhGxlC` (completed).
  Checkpoint: `259441a9c2` on `worker/erdos19`, preceded by `3f845f0258`,
  `e54d6064d1`, `1bb0da361d`, `64703c5323`.
  Strict compile passes with only the intended final `sorry`; `oma.sh check`
  rejects on the `sorry` lint as expected.
  Private-lemma blocker removed: 14 private closure lemmas
  (`peeling_LU_coloring`, `color_of_small_outside_plus1`,
  `color_of_disjoint_LU`, `color_of_linear_outside`, dependencies) copied
  verbatim into `namespace OMA.H2Local` and compile.
  Remaining goal: the single `∃ c : L → Fin n` colouring.
  Verified negative: route (b)'s one-colour premise is false. With
  `u = n - |b|`, the deficit `(5u-10)/2 - |b|` grows with `n` (10 at n=20,
  25 at n=40, 40 at n=60), so no fixed number of packed pairs closes it; a
  per-colour supply of about `u/2` would be needed. The R2 middle-band engine
  (`q_core`, `T_full`, `U_high`, `E19ChangLawler`, `E19Db2`) is absent from
  the worktree; there is no `Erdos19.erdos_19.R2*` file, `.oma/fleet/` is
  empty, and PR #182796 is not on main. Next attempt needs that engine merged
  or a genuinely different colouring argument.
  Handoff map at `.worktrees/erdos19/.oma/erdos19-tree-map.md`; checkpoint and
  private-lemma copies remain in the worktree.

## Queue (next candidates)

| rank | id | prize | diff | live | state / note |
|---:|---|---:|---:|---:|---|
| 1 | `Erdos64.erdos_64` | $1,000 | 68 | 0 | **ACTIVE** — reduction tree R1–R6, R4.H2 handoff. |
| 2 | `Erdos19.erdos_19` | $500 | 66 | 0 | **ACTIVE** — EFL; known small + large n, open middle. |
| 3 | `Erdos30.erdos_30.variants.O_one` | $1,000 | 66 | 0 | **ACTIVE triage**; `h(N)=sqrt N+O(1)`, known bounds only. |
| 4 | `Erdos107.erdos_107` | $500 | 65 | 0 | **ACTIVE triage**; lower bound merged, open upper bound is the hard core. |
| 5 | `Erdos1052.erdos_1052` | $10 | 65 | 0 | Queued; unitary perfect finiteness, active notes. |
| 6 | `Erdos128.erdos_128` | $250 | 65 | 2 | Hold — crowded (2 live). |
| 7 | `Erdos41.erdos_41` | $500 | 75 | 0 | **RELEASED** after deep exploration; checked capacity bound and exact small-positive gap. |
| 8 | `Erdos66.erdos_66` | $500 | 75 | 1 | **RELEASED** after five waves; checked sparse transfer + signed error; multi-scale gap. |
| 9 | `Erdos712.erdos_712` | $500 | 75 | 0 | **RELEASED** `too_hard`; checked limit reduction + `2/3` certificate; matching upper bound is open Turán. |
| 10 | `Erdos161.erdos_161.parts.i` | $500 | 76 | 0 | **RELEASED** `too_hard`; value problem, reduction rejected by `sorryAx`; open `R_3` input. |
| 11 | `Erdos1135.erdos_1135` | $500 | 76 | 0 | **RELEASED** `too_hard`; worker cancelled; remaining leaves are the open Collatz core. |
| 12 | `Erdos28.erdos_28` | $500 | 76 | 0 | **PARKED**: paper-level asymptotic `limsup r ≥ 8`, exact certificate, precise ∞ obstruction; research merged. |
| 13 | `Erdos713.erdos_713.parts.i` | $500 | 76 | 0 | **PARKED**: K23-removal-D3 open (`p3=o(n^{3/2})`); all tested dense families contain deletions. |
| 14 | `Erdos713.erdos_713.parts.ii` | $500 | 76 | 0 | **PARKED partial**: theta(3,3) exponent 4/3 checked; target needs R1.H2/R2.H2/R3.H1/R3.H2. |
| 15 | `Erdos500.erdos_500` | $500 | 75 | 0 | Queued; Turán tetrahedron exact value. |
| 16 | `Erdos39.erdos_39` | $500 | 75 | 0 | **PARKED**: exact PrefixDomination reduction checked; open gap in exponent (√2−1, 1/2]. |
| 17 | `Erdos40.erdos_40` | $500 | 75 | 0 | Queued. |
| 18 | `Erdos41.erdos_41` | $500 | 75 | 0 | Duplicate row kept for the source ordering; use rank 7. |
| 19 | `Erdos564.erdos_564` | $500 | 75 | 0 | **PARKED**: R2.H1 checked; exact open gap R2.H2; LCA no-goes + d=7 certificate; target open. |
| 20 | `Erdos601.erdos_601` | $500 | 75 | 0 | Not provable per notes — hold, do not take. |
| 21 | `Erdos89.erdos_89` | $500 | 75 | 0 | Queued. |
| 22 | `Erdos66.erdos_66` | $500 | 75 | 0 | Duplicate; use rank 8. |
| 23 | `Erdos712.erdos_712` | $500 | 75 | 0 | Duplicate; use rank 9. |
| 24 | `Erdos20.erdos_20` | $1,000 | 79 | 0 | Hold; deep. |
| 25 | `Erdos30.erdos_30` | $1,000 | 78 | 0 | Hold; deep. |
| 26 | `Erdos687.erdos_687.parts.i` | $1,000 | 77 | 0 | Hold; answer is open between `x log x` and `x^2`. |
| 27 | `Erdos592.erdos_592` | $1,000 | 77 | 0 | Hold; value question, partial. |
| 28 | `Erdos1191.erdos_1191.parts.i` | $1,000 | 77 | 0 | Hold; partial. |
| 29 | `Erdos1191.erdos_1191.parts.ii` | $1,000 | 77 | 0 | Hold; partial. |
| 30 | `Erdos687.erdos_687.parts.iii` | $1,000 | 77 | 0 | Hold; partial. |
| 31 | `Erdos142.erdos_142.variants.isTheta` | $10,000 | 71 | 0 | High value/high risk; variant prize eligibility to verify. |
| 32 | `Erdos142.erdos_142.variants.three` | $10,000 | 71 | 0 | High value/high risk; variant prize eligibility to verify. |
| 33 | `Erdos142.erdos_142` | $10,000 | 83 | 0 | Hold; main $10k problem. |
| 34 | `Erdos64.erdos_64` variants | — | — | — | No separate prize; only the main problem carries the prize. |

## Excluded or already settled

- `Erdos211.erdos_211.variants.one_sixth` — solved by `@tbarton16`; brief says
  already solved.
- `Erdos74.erdos_74.variants.sqrt` — solved by `@preternatural-tocsin`; brief
  says already solved.
- `Erdos114.erdos_114` — Teng Zhang's all-degree lemniscate theorem and a Lean
  formalization are recorded as solved elsewhere; do not spend worker time.
- `Erdos147.erdos_147.variants.janzer_conjecture` — disproved in Lean.
- `Erdos601.erdos_601` / variants — notes record independence of ZFC / cash
  prize exclusion; not a proof target.
- `Erdos552.erdos_552.parts.i` — only a mis-stated version was proved; file is
  taken. Do not submit another proof.

## Standing commands (Windows, Git Bash)

```bash
bash "$LOCALAPPDATA/Temp/opencode/oma-env.sh" tools/oma.sh next --problem <id> --exact
bash "$LOCALAPPDATA/Temp/opencode/oma-env.sh" tools/oma.sh beat <id>
bash "$LOCALAPPDATA/Temp/opencode/oma-env.sh" tools/oma.sh check <id>
bash "$LOCALAPPDATA/Temp/opencode/oma-env.sh" tools/oma.sh submit <id>
bash "$LOCALAPPDATA/Temp/opencode/oma-env.sh" tools/oma.sh send
bash "$LOCALAPPDATA/Temp/opencode/oma-env.sh" tools/oma.sh note <id> <file>
bash "$LOCALAPPDATA/Temp/opencode/oma-env.sh" tools/oma.sh release <id> <reason>
```

Worker worktrees share the main checkout's `formal-conjectures` through
`OMA_FC`; each worktree keeps its own `.oma/leases` and proof file. A worker
must not push, merge, or open a pull request; the orchestrator verifies and
submits from the main checkout.

## Worktree cleanup (completed/parked)

These work units are closed or parked; their branches are preserved and their
commits are merged into the local `main` checkout. The worktrees are removed,
not their branches.

- [x] **ERDOS64** — worktree removed; branch preserved; checkpoint merged.
- [x] **ERDOS19** — worktree removed; branch preserved; checkpoint merged.
- [x] **ERDOS30** — worktree removed; branch preserved; checkpoint merged.
- [x] **ERDOS41** — worktree removed; branch preserved; checkpoint merged.
- [x] **ERDOS66** — worktree removed; branch preserved; checkpoint merged.
- [x] **FORMALIZE** — `formalize`, `formalize-a`, `formalize-b`, `formalize-c`
  worktrees removed; branches preserved; PR #198083 branch kept on the fork.

## Session log

- 2026-12-05 00:33 — fork `Rekkonnect/open-math-agents` cloned; session moved
  to `C:\Users\kalfa\source\repos\open-math-agents`; OpenChamber project
  auto-registered.
- 2026-12-05 00:40 — `tools/oma.sh setup` completed; pinned
  formal-conjectures at `9097e2f90e66`.
- 2026-12-05 00:44 — leases taken for `Erdos64.erdos_64` and
  `Erdos19.erdos_19`; worktrees `worker/erdos64` and `worker/erdos19`
  registered in the lifecycle ledger.
- 2026-12-05 00:47 — PLAN notes posted to both problems
  (`#1327398`, `#1327399`).
- 2026-12-05 00:48 — 7-minute beat wait started; Codex planning calls and
  DeepSeek reduction-tree mapping subagents launched.
- 2026-12-05 00:58 — Codex plans completed (Erdos64: 104.5k tokens; Erdos19:
  91.3k tokens). Selected leaves: `R4.H2.R1.H2.R1.H2.R1.H2` and
  `R1.H1.R1.H3.R1.H1.R1.H1`.
- 2026-12-05 01:00 — step lease acquired for the Erdos19 leaf
  (`86356469-…`); exact skeleton written to the worker worktree. The
  Erdos64 leaf has no leasable step (empty statement), so it stays a local
  proof for now. The shared `OMAReductions` library build was started for
  local kernel checks.
- 2026-12-05 01:05 — DeepSeek reduction-tree map found that the Codex-picked
  Erdos64 leaf `...H2.R1.H2.R1.H2.R1.H2` already has open proof PR #186195.
  Redirected the worker to the unclaimed sibling
  `...H2.R1.H2.R1.H2.R1.H1` (disjoint hexagons) and saved the map at
  `.worktrees/erdos64/.oma/erdos64-tree-map.md`.
- 2026-12-05 01:15 — Erdos19 map completed: no `H3.R1.*` proof exists on main;
  `H1` (leased) is the upper band and `H2` is the complementary lower
  `D_b ≤ 2` middle band. Map saved at
  `.worktrees/erdos19/.oma/erdos19-tree-map.md`.
- 2026-12-05 01:18 — switched the Erdos19 worker to H2 (lease
  `7efafcd3-…`), which matches the Codex route (b); released the H1 lease with
  reason `other` and posted the switch note. The beat script now covers H2.
- 2026-12-05 01:28 — the one-time `prepare-reductions.sh` build failed with
  Cygwin fork/resource errors while copying/building (error 299, `sed` cannot
  allocate memory), so the shared library build is not reliably prepared.
  Workers switched to their own build probes (`build_mod.sh`, `lrun.sh`);
  proof writing continues without blocking on the shared build.
- 2026-12-05 01:30 — H2 checkpoint: band arithmetic and the `L_U(b)`
  completeness/linearity lemmas are written; the deficit obstruction is
  isolated. Erdos64 checkpoint: port/dist lemmas for the disjoint-hexagon
  branch are written; the main theorem still ends in `sorry`. Both worker
  sessions report `busy`.
- 2026-12-05 01:36 — Erdos64 worker reports `Build succeeded. Compiling the
  checkpoint.`; the H2 proof file grew to ~5.4 KiB and is still being edited.
  The shared prepare script is dead, but the worker's own build path works.
- 2026-12-05 01:42 — Erdos19 worker ended a turn without a text reply; status
  still `busy`. Its last message says it is verifying the checkpoint under the
  checker's strict options (`autoImplicit` off) and confirming the remaining
  goal. H2 file unchanged at 5.4 KiB, new `lstrict.sh` probe created. Not a
  stall; no recovery session started.
- 2026-12-05 01:45 — Erdos19 worker returned a full checkpoint report: commit
  `e54d6064d1`; strict compile passes with only the intended `sorry`; exact
  final goal and two blockers reported (one-colour deficit; private lemmas).
  Sent a new bounded task: copy the private lemmas locally, then implement
  route (b).
- 2026-12-05 01:52 — Erdos19 worker is extracting the private lemmas into
  `scratch/priv.lean` / `priv_test.lean` (~97 KiB each); H2 file unchanged.
  Erdos64 H1 scratch grew from 2.6 KiB to ~10.1 KiB, so the disjoint-hexagon
  proof is progressing after the template read. A third checker pass confirms
  the Erdos19 main statement is faithful to the informal EFL statement.
- 2026-12-05 02:10 — Erdos19 private block grew to ~120 KiB
  (`priv_block.lean`), H2 file still unchanged; Erdos64 H1 scratch ~11 KiB.
  The note stream is globally scoped on the desk, so the 7-minute wait now
  beats silently and wakes only on a 410/STOP or HTTP error; worker session
  results are the progress source.
- 2026-12-05 02:16 — Erdos64 worker completed and reported. Targeted module
  build succeeded (8991 jobs); strict compile of the H1 checkpoint passes with
  only the intended `sorry`. Commits `2126cbc0ee4` and `ab6decb6e3`. The
  structural partition/quotient lemmas are done; the ring lift is the blocker.
  Posted DONE note `#1343683` and released the main lease with reason
  `too_hard`.
- 2026-12-05 02:30 — Erdos19 H2 worker completed. Checkpoint `259441a9c2`
  (strict compile, final `sorry` only); the 14 private closure lemmas were
  copied into `OMA.H2Local`. Verified negative: the deficit
  `(5u-10)/2 - |b|` grows with `n`, so route (b)'s fixed two-pair packing
  cannot close H2; the R2 middle-band engine is absent. Posted DEAD END notes
  `#1351540` (H2) and `#1351568` (main); released the H2 lease with
  `missing_lemma` and the main lease with `too_hard`. All beats stopped; both
  active slots are free. Worktrees remain registered and preserved.
- 2026-12-05 — user chose the next target: **Erdos107** ($500, difficulty 65)
  over staying on Erdos1052 ($10) or switching to Erdos30.O_one. Released
  Erdos1052 with reason `other`; took Erdos107 lease `ff4ca451-…`; posted PLAN
  note `#1411987`. Step 0 confirms the lower bound is merged and the entire
  open tree is the Happy Ending upper bound (open at n=7). A DeepSeek subagent
  is triaging for a non-hard-core bounded leaf before any worker is created.
- 2026-12-05 — user set the two-goal plan: statement formalization runs in
  parallel and serially while proof work continues; quota will be adjusted if
  it burns too fast. Created the `formalize` worktree, registered the
  `FORMALIZE` spec item, and launched a DeepSeek formalization subagent
  (max two targets per run). The Erdos107 proof triage remains independent.
- 2026-12-05 - Erdos107 triage completed: the open tree is the Happy Ending
  upper bound; only `f(6)=17` certificate chores are bounded. Posted DEAD END
  note `#1414087` and released the lease with `too_hard`.
- 2026-12-05 - formalization run 1 returned no statements: both WPC stubs were
  correctly rejected (already claimed/under-specified; undefined source and
  missing Mathlib foundations). Relaunched the same subagent with a
  source-precision filter and a preference for Erdos/catalogue entries.
- 2026-12-05 - took `Erdos30.erdos_30.variants.O_one` lease `02d880a9-…` and
  posted PLAN note `#1415575`. A DeepSeek triage subagent is mapping the
  in-repo tree for a bounded leaf; the external MBimrose swarm notes are not
  merged artifacts. Silent beat active.
- 2026-12-05 - formalization run 2 returned no statements. The Erdos formalize
  queue is empty (`nothing_matches`); the default queue offered only WPC
  stubs, both declined for undefined source conditions and absent Mathlib
  foundations. Track paused until a precise target appears; no quota is being
  spent on it.
- 2026-12-05 - owner feedback: stop giving up after shallow triage; workers
  must define lemmas, invoke existing theorems, and explore backwards from the
  target as well as forwards. Added `docs/left-to-solve/WORKER-PROMPT.md` and
  the exploration rule. Created the `erdos30` worktree and redirected the
  Erdos30.O_one subagent to a persistent exploration run (not a map), with a
  10-attempt minimum and a checked-fragments/reduction deliverable.
- 2026-12-05 - owner correction on formalization: the site has 21,681
  unformalized open problems; the earlier empty-queue conclusion was too
  narrow. Confirmed API sources: 316 Open Problem Garden, 614 Wikipedia, plus
  other lists. The formalization subagent is relaunched with a source/field
  crawl and a screen that skips already-formalized skeletons, slogan sources,
  and absent-Mathlib targets.
- 2026-12-05 - formalization run 3 succeeded: `mo-312415` and `mo-396891`
  accepted (`a694887265d`, `99f842d9b75`) and queued in the batch. The
  `[batch]` PR send hit a hanging `git fetch` to GitHub; the batch is
  preserved and will be retried when the network responds.
- 2026-12-05 - Erdos30.O_one deep exploration completed and was released.
  Commits `1153f0f90b7`/`331185ecc04`; checked exact reduction to
  `UpperO1 ∧ LowerO1`, Lindström and Bose bounds, and the one-sided
  equivalences. DONE note `#1422668`; lease released `too_hard`. The worktree
  and checked lemmas remain for the next agent.
- 2026-12-05 - proof track moved to `Erdos41.erdos_41` (lease `01d40557-…`,
  worktree `erdos41`, PLAN note `#1423427`). A DeepSeek exploration subagent
  is running the backwards/forwards method, starting from the checked
  mixed-window budget certificate and verifying it.
- 2026-12-05 - the formalization batch send failed with GitHub `500 Internal
  Server Error` during `git fetch`/promisor access. The batch state is intact;
  the stuck send process was killed and its lock cleared. A fresh fetch/retry
  is running. GitHub API remains reachable.
- 2026-12-05 - owner asked for continuous formalization, not a two-statement
  stop. Relaunched the formalization subagent as a long-running serial loop
  (up to 8 more statements, 10 total leases), with a candidate queue and batch
  auto-send disabled while GitHub is flaky. The 20k+ unformalized pool is the
  work queue; batching remains transport-only, each statement credited
  individually.
- 2026-12-05 - formalization run 4 found the easy precise targets saturated
  (most are claimed by open PRs or lack foundations). Two concrete deferred
  candidates remain (`mo-242401`, `mo-258891`). Changed the policy: accept
  heavy statements with the standard objects explicitly defined; "no opaque
  predicates" forbids hiding the conclusion, not defining the objects.
  Relaunched the formalization subagent on those two plus further unclaimed
  precise sources.
- 2026-12-05 - Erdos41 deep exploration completed and was released. Checked
  mixed-window budget, finite two/three-point capacities,
  `liminf ≤ (27/2)^(1/3)`, and the exact reduction to excluding the
  small-positive range. DONE note `#1430108`; worktree preserved.
- 2026-12-05 - proof track moved to `Erdos66.erdos_66` (lease `405352a9-…`,
  worktree `erdos66`, PLAN note `#1430203`). The first subagent turn was
  silent after one sentence; a bounded recovery turn now requires a compiled
  scratch file and one finite lemma before reporting.
- 2026-12-05 - formalization run 5 accepted `mo-258891` (Paley-graph second
  eigenvalue, commit `74cdd943930`), total 3 statements. `mo-242401` (Mahler)
  is blocked by open exact-file PR #124657/#192852.
- 2026-12-05 - formalization run 6 accepted `mo-243624` (I3322 Tsirelson,
  commit `98465507d7`), total 4. The MathOverflow sweep found 2,503 unclaimed
  candidates (904 concrete-sounding); run 7 is working through that queue.
- 2026-12-05 - Erdos66 recovery produced a checked 313-line scratch file
  (`ef4def361f`, `80b512724b`, `e684377872`): antidiagonal/total-mass/union
  identities, greedy carry and second-difference identities, `H2c → H2`,
  and `H1 + H2c → target`. Greedy rounding looks numerically blocked; the
  second wave is pursuing non-greedy/digit-concatenation constructions.
- 2026-12-05 - batch send: GitHub rejected the push with
  `fatal error in commit_refs_rules` (server-side). The batch is intact; a
  retry to a fresh `oma/batch-…` branch is in progress. Four statements are
  queued.
- 2026-12-05 - the fresh branch `oma/batch-20261205-131500-314f` pushed
  successfully (the `commit_refs_rules` error was transient). The four-file
  commit `65e1b41834b5572f7a654e33f14ba5cf26d32879` is on the branch.
- 2026-12-05 - PR creation is blocked by GitHub `502 Bad Gateway` on both the
  GraphQL and REST pull-request endpoints. The branch/batch are intact; retry
  `gh pr create` later. No statement data was lost.
- 2026-12-05 - Erdos66 second wave completed: non-greedy threshold rounding
  (`H2t`), digit-concatenation carry cells, `H2t → H2`, `H1 + H2t → target`.
  Simple non-greedy thresholds plateau numerically near 3.5, so a third wave
  is pursuing the full digit-concatenation assembly or a formal negative bound
  for the greedy route. No release.
- 2026-12-05 - formalization run 8 found 0 new accepted. Full-source targets
  are claimed (Ulam PR #111058, Rudin–Keisler #188600) or need multi-theory
  builds. Run 9 was authorized for one heavy build (`mo-376612`) and a
  Ulam-claim check.
- 2026-12-05 - formalization run 9 found 0 new accepted: `mo-376612` needs a
  faithful Chern-class/intersection theory that cannot fit the one-file
  statement rule; a partial `CompactComplexSurface` definition is recorded.
  Ulam remains claimed by open PR #111058. Run 10 is a slow crawl of the
  remaining ~1,599 MathOverflow candidates, at most 2 accepted.
- 2026-12-05 - a no-model GitHub-API watcher runs every 10 minutes and wakes
  the session only when the pull-request endpoint returns 200, so the four-file
  batch PR can be retried promptly after the outage.
- 2026-12-05 - **batch PR #198083 is open** with four changed statement files
  (branch `oma/batch-20261205-131500-314f`, base `main`); verified by the REST
  API. GitHub's PR-creation endpoint was returning 502, but the earlier call
  had created the PR. Checks/comments pending.
- 2026-12-05 - formalization run 10 found 0 new accepted after inspecting the
  remaining 1,599-title pool. The unclaimed precise pool is saturated; next
  routes are resolving Ulam PR #111058 or a multi-file theory library outside
  the one-file statement format. Four statements remain the stable output.
- 2026-12-05 - added the repeatable GitHub runbook
  `docs/left-to-solve/PUBLISHING.md` and local quick memory
  `.oma/PUBLISHING-QUICK.md` (batch state, normal send, 502/`commit_refs_rules`
  fallbacks, REST PR creation, reconciliation, CI/rejections).
- 2026-12-05 - reconciled the open batch: PR #198083 verified via REST, the
  four leases released, `sent.tsv` recorded, stale send process/lock removed.
  A no-model PR watcher polls #198083 every 10 minutes for comments/merge.
- 2026-12-05 - started three parallel formalization workers:
  `formalize-a` (Codex/luna), `formalize-b` (Claude/sonnet), `formalize-c`
  (Codex/luna), each in its own worktree with a separate batch. Worker B
  completed with 0 accepted (analysis/geometry foundations absent) and
  released its leases; A/C are running.
- 2026-12-05 - Erdos66 third wave completed: exact finite digit-concatenation
  carry assembly (`sumRep_concat_carry_succ`, fiber factorization,
  `sumRep_concat_error`, concrete `q=10` check), commits `cc4c0b20fd`,
  `ff2834cf9c`, `8f70914abb`, `73a0cd9624`. The infinite multi-scale
  iteration remains open; fourth wave is pursuing the multi-block
  induction/limiting set and error budget. No release.
- 2026-12-05 - formalization worker C completed with 0 accepted
  (commit `103612c347`); schemes/GW-DT/Calabi–Yau/planar-graph infrastructure
  absent. B and C both 0 confirms the one-file pool is saturated by candidate
  quality and foundations, not worker count.
- 2026-12-05 - worker A's `mo-354165` was withdrawn: the source is a ZF
  question, but the Lean statement was a ZFC existence proposition and is
  false by de Bruijn–Erdős + 4CT. Lease released `statement_seems_false`,
  file removed (commit `92d79e07af`), correction note `#1435275`. Valid new
  statements from the parallel run: 0. No further workers until a new source
  or multi-file theory route exists.
- 2026-12-05 - Erdos66 fourth wave completed: sparse low-digit transfer
  (`sumRep_concatLow_carry_succ`, exact signed error identity
  `sumRep_concatLow_error_eq`, absolute bound and contractive ε-budget),
  commits `be88dac81d`, `f6d0083f31`. The remaining gap is signed cancellation
  across the multi-scale carry tree.
- 2026-12-05 - Erdos66 fifth wave completed: formal negative
  `no_absolute_contractivity_of_two_digits`, alternating signed cancellation,
  K-block zero propagation, two-scale example; commit `06cff6846c`. The
  general multi-scale signed cancellation/bias control remains open. Posted
  DONE note `#1436416` and released the lease `too_hard`.
- 2026-12-05 - cleanup: archived the completed worker/subagent sessions
  (12 sessions), merged all released/formalization worker branches into local
  `main`, archived untracked scratch to `C:\Users\kalfa\source\repos\oma-archive`,
  and removed `erdos19`, `erdos30`, `erdos41`, `erdos64`, `erdos66`,
  `formalize`, `formalize-a/b/c` worktrees. Branches were kept, including the
  `oma/batch-…` branch behind PR #198083.
- 2026-12-05 - started the next proof target `Erdos712.erdos_712` (lease
  `617b2a11-…`, worktree `erdos712`, PLAN note `#1449485`) so the system is
  active while PR #198083 is monitored. Deep exploration is running.
- 2026-12-05 - Erdos712 parked after a DeepSeek exploration. Checked:
  `tendsto_ratio_of_bounds` / `erdos_712_of_bounds` (scratch/Erdos712_squeeze.lean),
  the finite codegree-variance certificate `P <= 2/3`
  (scratch/Erdos712_weighted.lean), `edgeA_tet` and `tfree_edgeA`
  (scratch/Erdos712_edge_indicator.lean, scratch/Erdos712_assembly.lean), plus
  recompiled graph-case/limit variants. Exact gap: a matching upper bound for
  every `k>r>2`; `(4,3)` is Turán's open `5/9` conjecture. Posted DONE note
  `#1453588`, released the lease `too_hard`, merged `worker/erdos712` into local
  `main`, archived the worker session, removed the worktree, kept the branch.
- 2026-12-05 - started two proof tracks to keep both slots busy:
  `Erdos161.erdos_161.parts.i` (lease `2b7db3cc-…`, worktree `erdos161`,
  PLAN `#1453898`, LongCat worker `ses_db8dbf66bffe…`) and
  `Erdos1135.erdos_1135` (lease `3190016d-…`, worktree `erdos1135`,
  PLAN `#1453899`, LongCat worker `ses_db8dbf66affe…`).
- 2026-12-05 - `Erdos161.parts.i` parked: the value problem's t=3 case needs
  the open `R_3` bound, and a reduction is rejected with `sorryAx` because the
  target carries the sorry-defined placeholder. Posted DEAD END note
  `#1455060`, released lease `2b7db3cc-…` `too_hard`. The worker's R1 draft
  (`bb9afefad0`) records both exact verdicts; merged into local `main` at
  `988b73361e`, session archived, worktree removed, branch kept.
- 2026-12-05 - fixed `tools/check.sh` for Windows/MSYS: it now passes a
  Windows-form root (`C:/…`) to Python and Lean instead of `/c/…`. A known
  accepted file re-checked with `verdict: accepted` and axioms
  `[propext, Classical.choice, Quot.sound]`; this unblocks the step checker.
- 2026-12-05 - fixed the same path class in `tools/oma.sh check`: the verdict
  pretty-printer now passes a Windows-form path, so an accepted check exits 0
  (verified on `Erdos712...limit_exists`). `submit` depends on this.
- 2026-12-05 - `Erdos28.R1.H2` proved and kernel-accepted by the worker
  (`6394ed01f8`), but the step was already proved on upstream main with a
  35-line/1702-character proof. The new proof is 51 lines/2266 characters, a
  longer replacement that the shorter-proof rule will not take. Preserved on
  `archive/erdos28h2-alternative`; worktree removed, branch kept.
- 2026-12-05 - queue methodology correction: decide "missing" steps from
  `git ls-tree upstream/main proofs/` and `reductions/`, not from a possibly
  stale local `proofs/` working tree. The local worktree was missing the
  already-merged H2 file, which caused this false target.
- 2026-12-05 - started `ERDOS-STEPS-EASY` (worktree `easy-steps`, DeepSeek
  worker `ses_db8aecea2ffe…`): five short open steps from upstream-merged
  reductions, all verified absent from `upstream/main proofs/`. First batch:
  two `Erdos396` div/mod lemmas, one `padicValNat` zero lemma, one
  `Erdos393` coprime difference/product lemma, one `Erdos936` primorial
  bound. Each accepted step is independently submittable.
- 2026-12-05 - upstream `main` advanced to `02f4dd58bd` (44,007 proofs,
  22,952 reductions; +1,082 proofs). Re-checked the five active step targets:
  none is solved at the new commit, and all five parent reduction files are
  byte-identical to the old base. The batch remains valid; the queue lists
  were refreshed to the new upstream tree.
- 2026-12-05 - completed `ERDOS-STEPS-EASY`: all five steps proved, kernel
  accepted with only `propext`, `Classical.choice`, `Quot.sound`. Merged into
  local `main` at `c63ab9e84e`. Submitted as PR #199099
  (`oma/batch-20261205-180628-2fbf`, head `9c41d1ba32`). GitHub's GraphQL PR
  creation returned 502 twice; the branch was pushed, the PR was created
  through the REST fallback, and the fifth file was force-pushed onto the PR
  head after the first metadata snapshot showed four. The PR now reports five
  changed files. Session archived, worktree removed, branch kept.
- 2026-12-05 - PR #199099 is open with all five files and is linked to the
  session; the no-model watcher now follows #198083 and #199099 every
  10 minutes.
- 2026-12-05 - started `ERDOS-STEPS-EASY-2` (worktree `easy-steps-2`,
  DeepSeek worker `ses_db88d3538ffe…`) on five more real open steps from the
  refreshed upstream tree: one `Erdos1052` `Nat.log` bound, three `Erdos40`
  set/Finset/ncard bridges, and one `Erdos1052` unitary-perfect lower bound.
  All five verified absent from `upstream/main proofs/` and their parent
  reductions are on upstream `main`.
- 2026-12-05 - `ERDOS-STEPS-EASY-2` completed: all five accepted with standard
  axioms; merged into local `main` at `03cbf00cc3` (which also fast-forwarded
  the local tree to upstream `02f4dd58bd`). The five files were queued on
  `oma/batch-20261205-184948-454a`; the branch is pushed, but GitHub's
  GraphQL PR creation returned 502 on repeated attempts. The batch state is
  kept for a REST retry; worktree removed, session archived, branch kept.
  A 10-minute retry timer is set; the branch tip is `52bbd50e47` and all five
  files are present on it.
- 2026-12-05 - started `ERDOS-STEPS-EASY-3` (worktree `easy-steps-3`,
  DeepSeek worker `ses_db86b914effe…`) on five more real open steps:
  two `Erdos1052` 2-adic/logarithm lemmas, one `Erdos396` factorization-zero
  lemma, and two `Erdos1160` dyadic monotonicity/comparison steps. All five
  verified absent from `upstream/main proofs/` with parent reductions on
  upstream `main`.
- 2026-12-05 - housekeeping: added local-only `AGENTS.md` requiring every
  completed iteration to be pushed to `origin` (the fork) immediately. The
  file is excluded through `.git/info/exclude` and is never committed or sent
  upstream; it supplements, not replaces, the global and upstream guidance.
  Pushed local `main` to `origin/main`; the 11,193-commit backlog is now `0`
  and both tips are `b2dec9a198`.
- 2026-12-05 - `ERDOS-STEPS-EASY-3` completed: four of five accepted
  (`Erdos1052` log/2-adic pair, `Erdos396` factorization-zero,
  `Erdos1160` dyadic monotonicity); the fifth needs the group-count
  classifications `g 12 = 5`, `g 16 = 14`, etc., and was skipped. Merged at
  `becef69e1c` and pushed to `origin`. The four files were queued and
  `tools/oma.sh send` folded them into the pending second batch, now a
  **nine-file** branch `oma/batch-20261205-184948-454a` at `2765db2e4f`.
  GitHub still returns 502 on PR creation; a fresh retry timer is running and
  the batch state is preserved.
- 2026-12-05 - PR creation retry at the nine-file tip `2765db2e4f` still
  returns HTTP 502 from both REST (`POST /pulls`) and GraphQL, even for a
  duplicate diagnostic against the already-open #199099 branch; GitHub's
  status page reports all systems operational, so this is a repo/API backend
  issue rather than payload or branch state. The batch remains intact on
  `oma/batch-20261205-184948-454a`; a longer retry timer is set. Compare link:
  https://github.com/lefttosolve2/open-math-agents/compare/main...Rekkonnect:oma/batch-20261205-184948-454a?expand=1
- 2026-12-05 - GitHub 5xx policy recorded in the local-only `AGENTS.md`:
  5xx is a transient service outage (GitHub has recurring partial outages),
  not an authorization failure; 4xx is the auth/validation signal. On 5xx,
  keep the branch and batch state and retry with backoff; do not rotate
  credentials, force-push, or discard files. The 20-minute retry timer remains
  active for the nine-file batch.
- 2026-12-05 - GitHub PR creation recovered on the 20-minute retry. Created
  **PR #199615** with all nine files, branch
  `oma/batch-20261205-184948-454a` at `2765db2e4f`, title
  `[batch] 9 checked Erdos steps`. Reconciled `sent.tsv` to 14 lines and
  cleared the queue/sending state. The watcher now follows PR #198083,
  PR #199099 and PR #199615.
- 2026-12-05 - started `ERDOS-STEPS-EASY-4` (worktree `easy-steps-4`,
  DeepSeek worker `ses_db8337286ffe…`) on four more open steps:
  one `Erdos396` factorial-divisibility lemma and three `Erdos1052`
  unitary-perfect structural lemmas. All four verified absent from
  `upstream/main proofs/` with parent reductions on upstream `main`.
- 2026-12-05 - `ERDOS-STEPS-EASY-4` completed: all four accepted with standard
  axioms and merged at `0b04ac8e62`; pushed to `origin`. Submitted as
  **PR #200088** on `oma/batch-20261205-202811-2974` (head `7668f528b5`,
  four changed files). The batch state is reconciled (`sent.tsv` has 18
  files) and the watcher now follows #198083, #199099, #199615 and #200088.
  Session archived, worktree removed, branch kept.
- 2026-12-05 - started the small submittable step `Erdos28.erdos_28.R1.H2`
  (worktree `erdos28h2`, DeepSeek worker `ses_db8cf4054ffe…`). Beats every
  7 minutes; PR #198083 remains monitored.
- 2026-12-05 - `Erdos1135` worker cancelled before a checked step. Inspected
  the worktree: only scratch (`Affine`, `Bridge`, `IntAPI`, `Iter`, `Names`)
  and no commit. Archived the scratch to `oma-archive\erdos1135`, cleaned the
  worktree, released lease `3190016d-…` `too_hard`, and will remove the
  worktree while keeping branch `worker/erdos1135`. The remaining Collatz
  reduction leaves are the open core, not a quick submission.
- 2026-12-06 - stopped the passive PR watcher and started a deep attack on
  **Erdos28** (Erdős–Turán conjecture). Lease `9145239f-…`, desk role checker,
  lead @NONO6202. Reproduced the lead's N=24 fourth-moment SDP:
  k = 1.07410836 > 1.07179677 (cap-7 gap), with N=32/40 at 1.07740687 /
  1.07954495. Posted checker note `#1607998`: the finite certificate is
  numerically real, but the method as stated proves only `limsup r ≥ 8`, not
  the target `limsup r = ∞`; the universal barrier converges near 1.08 and
  cannot reach the cap-9 gap 2.343. Started `ERDOS28-DEEP` (worktree
  `erdos28-deep`, DeepSeek worker `ses_db3a9e183ffe…`) to extract the exact
  rational dual certificate and attack the cap-dependent extension via support
  constraints, higher moments, third-order energy, and the #749 toy problem.
- 2026-12-06 - `ERDOS28-DEEP` report: exact integer dual certificates verify
  k ≥ 1.07403025 (N=24) and 1.07938810 (N=40), both above 8−4√3; the
  fourth-order Taylor hierarchy is saturated at k ≤ 2 by a Gaussian feasible
  point, so the method cannot reach cap 9; and the lead's transcribed
  normalization is genuinely incomplete (raw second moment diverges, profile
  is non-radial). The finite interval-cover problem is equivalent to the
  conjecture by compactness; cap-7 covers exist through L=300. Started
  `ERDOS28-BUILD` (worktree `erdos28-build`, DeepSeek worker
  `ses_db356b40affe…`) to pursue an explicit counterexample or the #749
  lower-density construction via lacunary finite-field/Sidon gluing.
- 2026-12-06 - `ERDOS28-BUILD` first pass: the Bhalla block/packet are
  finite-verified (middle-interval coverage, bounded internal r), and the
  dense lacunary gluing gives cofinite coverage, but the total representation
  function is `O(log n)` due to `O(log n)` resonant packet pairs; erratum
  note `#1619146`. The worker was resumed on the decisive subproblem: a
  uniform cross-correlation sum bound / pointwise decay, via
  resonance-killing offsets, super-exponential scales, hierarchical gluing,
  or a finite overlap-≤2 induction. No counterexample or proof claimed.
- 2026-12-06 - `ERDOS28-DEEP` threshold bracket: the L=330 cap-7 interval
  cover fails at n=332 and has gaps at 340/348/349; Cadical is bracketing
  L=331…340. Monotonicity (`[0,L+1]` cover restricts to `[0,L]`) means the
  first UNSAT L₀ proves the cap-7 interval obstruction for all larger L. If
  L₀ is near 331, a DRAT/LRAT certificate would prove `limsup r ≥ 8`
  independently of the Abel/Taylor normalization. The worker is prioritizing
  the exact first UNSAT and a checkable proof.
- 2026-12-06 - `ERDOS28-BUILD` closed with a family-independent obstruction:
  non-geometric scales still give Ω(K) average cross-support overlap under
  self-interval coverage, scale-varying blocks/internal shifts do not help,
  and the only remaining gap is `c_K→∞` with bounded window/copy-index count.
  Research merged at `48e0eb0cd4`; worktree removed, branch kept, session
  archived. No counterexample or proof of #28.
- 2026-12-07 - corrected cap-7 threshold: interval covers exist for every
  `L ≤ 364`; L=365 is the first unresolved instance, with a rigorous bracket
  `[365,1313]` from the halving argument and BCC's global E(7) degree 328.
  The finite route proves the **exact-basis** cap-7 theorem only; the
  asymptotic target needs the finite edit `7+2|F|` or the lead's analytic
  transfer / full all-g `R1.H1`. DRAT pipeline validated; L=365 proof
  search still running.
- 2026-12-07 - pivoted `ERDOS28-DEEP` from the finite threshold to the
  **asymptotic** Abel/Taylor transfer. The exact certificate and cap
  arithmetic are already verified; the worker is reconstructing the correct
  normalization, the moment identifications, the radial trace bound, the
  cutoff/translation errors, and the final cap-7 contradiction for asymptotic
  bases. This is the central remaining path to `limsup r ≥ 8`; the finite
  L=365 search is paused.
- 2026-12-07 - asymptotic transfer **completed at paper level**: the
  normalization is fixed, `E|f(z)|²→√μ/√(1−|z|²)`, the deleted arc carries
  exactly `μ²`, `K=ν−μ²`, and the exact SDP certificate gives
  `k>1.07403`. With off-diagonal `r∈{2,4,6}` and `ν≤8μ−12`, this yields
  `k≤8−4√3<1.07403`, so **`limsup r ≥ 8` for asymptotic bases**. Lean scope
  lemmas checked; analytic estimates still to formalize. The worker is
  resumed on the full `limsup r = ∞` problem via cap-support SDP, higher
  moments, `r(n)` vs `r(2n)`, the 0/1 convolution, and Erdős–Fuchs.
- 2026-12-07 - full-∞ eight-attack report: no growing barrier. Cap-support
  SDP is saturated at the two-point law; sixth/eighth moments diverge like
  `t^{−1/2}`; `r(n)` vs `r(2n)` gives no growing inequality; periodic lifts
  are outside the zero-density profile; Erdős–Fuchs is too weak; the
  two-point extremal is finitely realizable (g=4 threshold 69, g=6 SAT at 45).
  F7 reduction: a cap-8 counterexample requires Abel mean outside
  `(2.4835,6.4425)`, so **`limsup r ≥ 9`** follows if cap-8 covers with
  extreme mean are excluded for all L. F8 precise obstruction: a cross-scale
  Abel inequality or higher-order additive-energy/corner inequality. Worker
  resumed on F7 with SAT/MILP/CP-SAT extreme-mean constraints.
- 2026-12-07 - F7 sign correction: the Abel mean must lie **inside**
  `(2.4835,6.4425)`, so F7 does not yield `limsup r ≥ 9`; six F8 mechanisms
  found no growing barrier. Erdos28 parked with the paper-level
  `limsup r ≥ 8`, exact certificate and precise ∞ obstruction; research
  merged at `bce5ff940e`, lease released `other`, session archived, worktree
  removed, branch kept. Started `ERDOS713-CHECK` (lease `901c0c3c-…`,
  checker role, lead @mkahugu, worker `ses_db24f684affe…`) on the 22-vertex
  charging/stability route and the unresolved weighted-completion estimate.
- 2026-12-07 - `ERDOS713-CHECK` first pass: charging inequality verified
  exhaustively on all 2,097,152 graphs with n≤7 and random n=7..10; `P_Q`
  F-free for Q=9,27 with `M=∅`, `W=0`; saturation/robustness, column
  confinement and the spectral identity checked; arithmetic-stability
  conditional theorem sound after one repaired step. Decisive gap remains
  `W=o(n²)`: finite F-free hosts with W=Θ(n²) are sub-extremal and rigid; no
  asymptotic counterexample found. Worker resumed on the gap with eight
  mechanisms. Notes `#1646296`, `#1646304`, `#1646682`.
- 2026-12-07 - `ERDOS713-CHECK` second pass: proved the `K_{9,M}` fringe
  matching, sharpened column confinement (three non-collinear core neighbours
  create `F`), classified complete bipartite `F`-free graphs, and reduced the
  decisive gap to the **Core-Fringe conjecture (CF)**: a connected `F`-free
  graph with a codegree≥4 pair has ≤22 vertices meeting all unbounded-degree
  vertices; (CF) ⇒ `W=o(n²)`. `K_{9,M}` gives `W=Θ(n²)` at/above `√3/2` only
  for `n≤86`, so it is not asymptotic. Worker resumed on (CF) with eight
  mechanisms. Notes `#1650498`, `#1650755`.
- 2026-12-07 - `ERDOS713-CHECK` third pass: (CF) is false via the bridge
  `P_Q ⊔ K_{9,12}+edge`; the correct replacement is (CF-block) for 2-connected
  F-free graphs with a codegree≥4 pair, which still implies `W=o(n²)`.
  2-sums of `P_Q` with `K_{9,12}` or `K_{2,4}` are F-free at Q=9 but contain F
  at Q=27, supporting (CF-block); the F 2-cut `{a,s}` has components 17+3.
  `K_9∨I_M` is F-free for all M; `K_{11,11}+z` is F-free iff z has ≤2
  neighbours in one part. Worker resumed on (CF-block). Notes `#1651662`,
  `#1655220`, `#1656053`.
- 2026-12-07 - `ERDOS713-CHECK` fourth pass: (CF-block) is false via the ring
  `R_3(M)` of three `K_{9,M}` books (F-free for all `M≥22`, 2-connected,
  24 high-degree `A`-vertices, `e=O(n)`, `W=Θ(M²)`; does not refute
  `W=o(n²)`). (CF-block') is too coarse; the precise missing lemma is
  **(CF-block-rel)**: at the extremal coefficient, total `W` of 2-connected
  high-codegree structures is `o(n²)` (dilution of high-`W` blocks). Worker
  resumed on it. Notes `#1657526`, `#1658366`, `#1666298`, `#1666338`.
- 2026-12-07 - `ERDOS713-CHECK` fifth pass: exact-core integration lemma —
  ≥6 common core neighbours force `F` for a full `P_Q` core (`Q≥27`), so
  `K_{9,M}` cannot attach; remaining gap is the **spread 4/5-codegree**
  estimate (common core neighbourhood size 4/5 across ≥2 columns). Worker
  resumed on it; note limit reached, lemma in research log §3.6 /
  `8327c4208d`.
- 2026-12-07 - `ERDOS713-CHECK` sixth pass: the **4-lemma** is certified
  computationally for all column distributions at Q=27 and random 4-sets at
  Q=27/81; conditional on it the spread 4/5 `W`-contribution is zero, leaving
  a formal 4-lemma and the column-confined high-degree interface. Worker
  resumed on both. Log §3.7, commit `e56344b9de`.
- 2026-12-07 - `ERDOS713-CHECK` seventh pass: the 4-lemma is proven for
  `Q≥81` by an explicit zero-sum construction; `Q=27` is SAT-certified for
  all column types/random samples, full finite check open. Line books and
  general outside vertices dilute at the extremal coefficient, so the
  exact-core `W=o(n²)` proof hinges only on the full `Q=27` 4-lemma and the
  outside-subgraph/cross-interface induction. Worker resumed. Log §3.8–3.9,
  commits `fca20ebebc`, `23db517e12`.
- 2026-12-07 - `ERDOS713-CHECK` eighth pass: the one-parameter construction
  fails for some Q=27 4-sets; a two-parameter role search fixes the failing
  and tested cases, and 1000 random Q=27 sets pass. The full 2.33M
  translation-orbit enumeration is feasible but not completed; the worker is
  resumed on the full Q=27 certificate and the outside/interface induction.
  Commit `b2e1ea2ab5`.
- 2026-12-07 - `ERDOS713-CHECK` ninth pass: full Q=27 4-lemma certificate
  completed — 2,332,880 translation orbits, 2,332,816 one-parameter, 40 role
  search, 24 in-one-column SAT mappings verified, no unresolved; certificate
  hash `98b7149b…`. With the `Q≥81` hand proof the 4-lemma is closed. The
  exact-core `W=o(n²)` proof now hinges only on the Interface lemma
  `W_noncore ≤ W_H + (1+o(1))mQ² + o(n²)`; worker resumed. Commits
  `7456ddfc97`, `abd7ad75e4`, `6dac6d3003`.
- 2026-12-07 - `ERDOS713-CHECK` tenth pass: Interface cross-core and
  outside-outside terms are proved; the last exact-core gap is the
  cross-outside estimate `Σ_{y∈H} r_y d_H(y)=o(n²)`. Trivial `e(H)≤m²/2`
  covers only `m=o(Q^{3/2})`; the full `m=o(Q²)` range needs the
  F-free/KST bound `e(H)=O(m^{3/2})` or a direct spectral/DRC bound. Worker
  resumed on it; commit `7cc4c13bed`.
- 2026-12-07 - `ERDOS713-CHECK` eleventh pass: KST route invalid; the correct
  2-cut decomposition gives `e(H)=O(m^{3/2})` and cross-outside `o(n²)`,
  conditional on the final **(Linear high-codegree 2-cut piece)** lemma:
  every F-free 2-cut piece with a codegree≥4 pair has `e=O(n)`. Known examples
  hold; no counterexample. Worker resumed; commit `32749c3d79`.
- 2026-12-07 - `ERDOS713-CHECK` twelfth pass: the linear high-codegree piece
  lemma is false — the `PG(2,q)` 3-sum with `K_{2,4}` is F-free, 3-connected,
  has the codegree-4 pair in one 2-cut piece, and `e=ω(n)` with coefficient
  0.354. The correct final lemma is **subquadratic**: `e=O(m^{3/2})`, which
  still gives the cross-outside estimate and `W=o(n²)`. Worker resumed;
  commit `46462aab40`.
- 2026-12-07 - `ERDOS713-CHECK` thirteenth pass: **Lemma A proved** —
  `W=o(m)` plus Cauchy and the charging inequality gives
  `e≤(√3/2)m^{3/2}+O(√(mW))`. The final gap is **Lemma B**: high-W
  (`Ω(m)`) high-codegree 2-cut pieces are linear. Known pieces are linear;
  no counterexample. Worker resumed; commit `f5bfe42d9c`.
- 2026-12-07 - `ERDOS713-CHECK` fourteenth pass: all known high-W families
  are linear; the `K_9∨I_M` + `P_9` 3-sum (non-separating, coefficient
  0.861) creates `F` at M=12/20. The final sublemma is that a high-W book
  attached through a non-separating interface creates `F`; separated
  attachments are the known linear families. Worker resumed; commit
  `7411aeb81f`.
- 2026-12-07 - `ERDOS713-CHECK` fifteenth pass: Lemma B is false via the
  `K_9∨I_M` + `PG(2,q)` 3-sum (3-connected, codegree-(M+7), `W=Θ(M²)`,
  F-free at coefficient 0.354). The correct final lemma is the
  **subquadratic piece** `e≤(√3/2+o(1))m^{3/2}`. Worker resumed; commit
  `3cd88745b9`.
- 2026-12-07 - `ERDOS713-CHECK` sixteenth pass: Lemma B is false; the correct
  final structural lemma is **Decomposition** — every F-free graph with a
  codegree≥4 pair splits into a linear high-codegree part and a
  `K_{2,4}`-free remainder. This implies the subquadratic piece and the
  cross-outside estimate. Worker resumed; commit `e2a87ea069`.
- 2026-12-07 - `ERDOS713-CHECK` seventeenth pass: the `B`/`D` decomposition
  gives `D` max codegree≤3 by maximality; `B` is linear on all known families
  (complete bipartite classification, ring, `K_9∨I_M`, `K_{11,11}`, bridge,
  PG core, blow-up thresholds). The rigorous proof of Decomposition remains;
  worker resumed; commit `be3a219ea7`.
- 2026-12-07 - `ERDOS713-CHECK` eighteenth pass: the **K_{10,12} cap** shows
  a nonlinear high-codegree core either contains `K_{10,12}⊃F` or is
  linear/bounded; ring+cross `K_{k,k}` is F-free only for `k≤11`. No
  counterexample; worker resumed on the rigorous cap proof; commit
  `3738916890`.
- 2026-12-07 - `ERDOS713-CHECK` nineteenth pass: Decomposition proof sketch
  with explicit constants — book fringe degree ≤10/≤6, cross-book ≤11 books,
  `e(B)≤20|B|+O(1)`. The final formal gap is the classification of every
  high-codegree core as a union of books/rings/joins of the known types.
  Worker resumed; commit `a07e52053f`.
- 2026-12-07 - `ERDOS713-CHECK` twentieth pass: the Witt `S(4,5,11)` and
  4-fold `PG(2,3)` design cores both contain `F`; no counterexample. The
  formal Classification remains the final gap, supported by books/rings/
  joins/bounded PG/blow-ups/designs. Worker resumed; commit `120412a08b`.
- 2026-12-07 - `ERDOS713-CHECK` twenty-first pass: generalized polygons are
  codegree≤1 and belong to the `K_{2,4}`-free remainder; Witt/4-fold PG
  contain `F`; block multiplicity dilutes the coefficient. No F-free
  nonlinear incidence core near `√3/2` was found. Classification remains the
  final gap; worker resumed; commit `46bd060682`.
- 2026-12-07 - `ERDOS713-CHECK` twenty-second pass: `PG(2,3)[K_t]` contains
  `F` for every `t≥2` (`t=5` coefficient 0.877); the F-free range is `t=1`
  (the `K_{2,4}`-free remainder). All natural incidence candidates are
  tested; no F-free nonlinear high-codegree core outside books/rings/joins
  was found. Classification remains the final gap; worker resumed; commit
  `8579b0dc75`.
- 2026-12-07 - `ERDOS713-CHECK` twenty-third pass: the **conditional target
  assembly is complete** — Classification ⇒ Decomposition ⇒ subquadratic ⇒
  cross-outside ⇒ `W=o(n²)` ⇒ arithmetic stability ⇒ single-22-vertex-`F`
  counterexample. Constants: `e(B)≤20|B|+O(1)`,
  `e(P)≤(√3/2)m^{3/2}+O(m)`, cross-outside `O(Qm^{3/2})=o(n²)`,
  `P_Q` coefficient `(√3/2)(1−3/Q²)`. Only the book/ring/join classification
  remains; worker final pass; commit `d28ea7831e`.
- 2026-12-07 - `ERDOS713-CHECK` twenty-fourth pass: mixed design+book
  (`Witt+K_{2,4}`) and join-of-books both contain `F`; no F-free nonlinear
  high-codegree core outside books/rings/joins was found. The conditional
  endpoint is complete; the final classification push uses incidence
  geometry/design classification. Worker resumed; commit `8abb47e695`.
- 2026-12-07 - `ERDOS713-CHECK` parked at the conditional endpoint: the full
  chain to a single-22-vertex-`F` counterexample is assembled, with only the
  book/ring/join Classification as an explicit hypothesis. Research merged at
  `11f1dbe8c4`; lease released `other`; session archived; worktree removed;
  branch kept. No unconditional target claim.
- 2026-12-07 - started `ERDOS564-DEEP` (lease `84a695ca-…`, lead role, no
  teammates, worker `ses_db086a8c1ffe…`): deep attack on the
  double-exponential lower bound `2^{2^{cn}} ≤ hypergraphRamsey 3 n`. PLAN
  note `#1696889`; existing notes contain kernel-checked finite lemmas
  (monochromatic_set, cube_count_bound, switch reduction) and paper-level
  stepping-up/Janson attempts. The worker is mapping the gap and trying
  recursive/algebraic constructions, checked reductions, and Lean fragments.
- 2026-12-07 - `ERDOS564-DEEP` parked: no full proof; exact gap is `R2.H2`
  (linear monochromatic set in every 4-colouring), with `R2.H1` checked at
  constant `1/16`. Checked LCA no-goes (tournament `d+1`, symmetric `√d`),
  switch avoidance, and a verified `d=7,k=6` UNSAT certificate; the LCA
  conjecture `mono ≥ d−1` remains open. Research merged at `77226aa4ee`;
  lease released `other`; session archived; worktree removed; branch kept.
- 2026-12-07 - re-acquired Erdos713 as checker (lease `3f9e508e-…`, lead
  @mkahugu) and started a fresh `ERDOS713-CLASSIFY` worker on the final
  book/ring/join Classification. The conditional chain and all natural-
  candidate tests are preserved in `scratch/erdos713_check`; no unconditional
  target claim.
- 2026-12-07 - `ERDOS713-CLASSIFY` found the Classification/Decomposition
  false via the t-fold split Cayley hexagon (4≤t≤9): F-free, high-codegree
  core = whole graph, `e(B)/|B|→∞`, but harmless (`E/n^{3/2}→0`,
  `W/n²→0`). The corrected final lemma is **B2**: F-free + codegree≥4 +
  `W=Ω(m²)` ⇒ `e=O(m)`. The old `W=Ω(m)` form is false. Worker resumed on
  B2; commits `b34c15c49f` … `3d830165d5`.
- 2026-12-07 - `ERDOS713-CLASSIFY` refuted B2 too: bridge-scaling
  `P_Q`–`K_{9,M}` at fixed `α` has `W=Θ(m²)`, `e=ω(m)`; parity 2-sum with the
  4-fold generalized hexagon is another counterexample. The corrected final
  lemma is **W-ext**: `e≥(√3/2−o(1))m^{3/2} ⇒ W=o(m²)` (quantitative
  `B2-quant`, `C≈10`). The overlapping interface is the exact structural gap;
  worker resumed on W-ext; commits `f0548c3cfa`, `fc62e8a5bc`,
  `6b454c753d`, `7b88e30567`.
- 2026-12-07 - `ERDOS713-CLASSIFY` parked at W-ext: no counterexample at the
  extremal coefficient; W-ext open, reduced to the quantitative linear-space
  hexagon lemma + 4-lemma overlap + line-book dilution. B2-quant `C~10` is
  asymptotic, not uniform. Research merged at `e8dcc119c1`; lease released
  `other`; session archived; worktree removed; branch kept.
- 2026-12-07 - started `ERDOS39-DEEP` (lease `04a030fc-…`, lead role, no
  teammates, worker `ses_dafbe355bffe…`): deep attack on an infinite Sidon
  set with counting `≫_ε N^{1/2−ε}`. PLAN note `#1726356`; best known
  exponent `√2−1≈0.414`; existing partial proof isolates the open counting
  envelope `R1.H1`. Worker is testing new constructions, exponent
  improvements, and a checked reduction of the open input.
- 2026-12-07 - `ERDOS39-DEEP` parked: no full proof. Verified exact reduction:
  the target iff `PrefixDomination f` for an unbounded envelope with
  `N^{1/2−ε}=O(f)` for every `ε>0`; `Reduction.lean` compiles with no `sorry`
  and proves the compactness construction, the converse, and the
  Lindström/Erdős–Turán bound `|S|≤√N+N^{1/4}+1`. Ten approaches tried; the
  gap is the exponent interval `(√2−1, 1/2]`. Research merged at
  `de1f48d196`; lease released `other`; session archived; worktree removed;
  branch kept.
- 2026-12-07 - started `ERDOS713-II-DEEP` (lease `6e1226c2-…`, lead role, no
  teammates, worker `ses_daf740356ffe…`): deep attack on the
  Erdős–Simonovits rational-exponents conjecture for `Erdos713` part (ii).
  Reuses `scratch/erdos713_check` and the existing R1/R2/R3 reduction tree;
  targets the side≤3 classification, new structural families, or a proved
  open step. No target claim without a complete proof.
- 2026-12-07 - `ERDOS713-II-DEEP` parked: no full proof; new checked special
  case θ(3,3), the theta graph with three 3-paths, outside the merged side≤3
  frontier. `theta33_upper_cubic`: `ex^3 ≤ 8000 n^4`; `theta33_lower_cubic`:
  `n^4 ≤ 16^4 ex^3` for `n≥16`; hence `ex(n,θ33)=Θ(n^{4/3})` and
  `theta33_rational`. Family version `subgraph_theta33_rational` covers every
  `C6 ⊆ G ⊆ θ33`. All main theorems have axioms
  `[propext, Classical.choice, Quot.sound]`, no `sorry`. Ten approaches; exact
  remaining gap is R1.H2/R2.H2/R3.H1/R3.H2. Research merged at `3f88d8352c`
  and moved to `scratch/erdos713_ii_deep`; lease released `other`; session
  archived; worktree removed; branch kept.
- 2026-12-07 - started `ERDOS713-WCHECK` (lease `910c4d9b-…`, checker role,
  lead @mkahugu, worker `ses_daf17d16affe…`): independent checker pass on the
  W-ext frontier of `parts.i`, focused on the quantitative linear-space
  hexagon lemma, the 4-lemma overlap, line-book dilution, the Q=27
  certificate, and counterexample searches among dense linear spaces.
- 2026-12-07 - `ERDOS713-WCHECK` parked: the literal quantitative hexagon
  lemma (`e≥C v`, line size ≥4 ⇒ F unless near-pencil) is **false** under
  either reading of `e`; disjoint 4-lines, the split Cayley hexagon `H(q)`, and
  five disjoint 4-lines are counterexamples, all low-W/harmless. The high-W
  version is the **full-linear-space density lemma** (`b=o(v²)`, `e=ω(v)`, a
  line of size ≥4 ⇒ F, unless near-pencil); a partial Cauchy/de Bruijn–Erdős
  reduction and the finite 6-line pattern sublemma are recorded. W-ext remains
  open, as do the 4-lemma transfer to an arbitrary host, line-book
  F-freeness, and the B2-quant constants. Q=27 certificate (24/24) and `P_Q`
  counts re-verified. `FiniteStructural.lean` compiles with standard axioms.
  Research merged at `1483ef3571`; lease released `other`; session archived;
  worktree removed; branch kept.
- 2026-12-07 - started `ERDOS713-FDENSITY` (lease `910c4d9b-…`, checker role,
  lead @mkahugu, worker `ses_daeb5ebb8ffe…`): focused attack on the
  full-linear-space density lemma and the F 6-line pattern, continuing from
  `scratch/erdos713_wcheck/WCHECK_LOG.md`. Targets the partial Cauchy/de
  Bruijn–Erdős reduction, dense-linear-space counterexamples, supersaturation/
  stability, and the 4-lemma/line-book gaps. No target claim without a
  complete proof.
- 2026-12-07 - `ERDOS713-FDENSITY` parked: literal full-linear-space density
  lemma false (`NP(v,c)` and `NP4(v,c,k)`; one huge line plus disjoint
  4-lines; coefficients →0, harmless). Corrected **dense-coefficient
  long-line lemma** for partial linear spaces with lines size≥3:
  `E=te≥c(v+tb)^{3/2}` ⇒ F in the `t`-fold incidence graph for large `v`.
  Paper-level proof via Cauchy/de Bruijn–Erdős (`b=Θ(v)`, `e=Θ(v^{3/2})`),
  pencil removal, K_{3,3} supersaturation, and finite lifting; modulo the
  standard K_{3,3} supersaturation/removal lemma and a repair of the
  pencil-removal fraction argument. `FDense.lean` checks the finite lifting
  with standard axioms and no `sorry`. Density-lemma gap closed for
  incidence-graph cores; W-ext remains open at high-W extraction, 4-lemma
  transfer, and the interface. Research merged at `5e3109f63a`; lease released
  `other`; session archived; worktree removed; branch kept.
- 2026-12-07 - started `ERDOS713-HWEXT` (lease `0340d0e5-…`, checker role,
  lead @mkahugu, worker `ses_dae562f86ffe…`): focused attack on high-W core
  extraction/trade-off, the 4-lemma exact-core transfer, and the
  cross-outside/interface, continuing from the FDENSITY and WCHECK logs. No
  target claim without a complete proof.
- 2026-12-07 - `ERDOS713-HWEXT` parked: W-ext remains open. Constant-
  codegree-3 graphs classified (`K5` or a 45-vertex `(45,12,3)` spectrum; no
  infinite family; symmetric difference sets in `Z_45`/`Z_3²×Z_5` excluded).
  Max-codegree-3 extremal deficit: at the extremal coefficient all but
  `O(εm²)+O(m)` pairs have codegree 3 and `W=3|M_3|`; completion bounds are
  Lean-checked (`HWEext.lean`, standard axioms). Q=27 4-lemma localized to a
  bounded-radius local model; a general 4-common-neighbour lemma is false.
  Cross-outside is exactly the subquadratic piece. Cycle blow-ups computed;
  `K_{10,10}`/`K_{11,11}` remain finite exceptions; B2 constants intact.
  Remaining frontier: near-constant-codegree-3 stability, bounded-radius local
  model existence, subquadratic piece. Research merged at `8739df1e2c`; lease
  released `other`; session archived; worktree removed; branch kept.
- 2026-12-07 - started `ERDOS713-STAB` (lease `0c0c5f49-…`, checker role,
  lead @mkahugu, worker `ses_dadfd1353ffe…`): focused attack on
  near-constant-codegree-3 stability, the finite `(45,12,3)` case, and the
  bounded-radius 4-lemma local model, continuing from the HWEXT, FDENSITY and
  WCHECK logs. No target claim without a complete proof.
- 2026-12-07 - conflict audit of the open batch PRs against the site's
  first-come-first-serve `view=earliest` list. **PR #199099** had two files
  already in earlier open PRs #157946 and #154153; both were removed, leaving
  three unique files, and the branch was updated to `0c81f3a391`. **PR
  #199615** had six files already in earlier open PRs (#105150, #104792,
  #105773, #105898, #164353, #150107); all six were removed, leaving three
  unique files, and the branch was updated to `3470d6da3f`. **PR #200088** was
  entirely duplicate (earlier PRs #154105, #160843, #157356, #107102) and was
  closed with a duplicate note; its branch is kept. **PR #198083** is unchanged
  (four unique statement files). The active `ERDOS713-STAB` target has no
  earlier open PR for the exact `parts.i` statement; the desk's other agent is
  the lead on the same team. The queue is a capacity backlog, not a GitHub
  outage: see the 2026-12-07 queue note.
- 2026-12-07 - `ERDOS713-STAB` parked: max-codegree-3 case removed from the
  W-ext frontier by Wang–Zhao Lemma 3.2 (paper-level: only `o(m²)` ordered
  pairs have more than one completion, so `W=o(m²)`); completion weights are
  Lean-checked in `Stab.lean`. All 78 `(45,12,3)` strongly regular graphs
  contain F, so the F-free constant-codegree-3 graphs are exactly `K5`. The
  literal near-constant stability statement is false (`P_Q`), the 4-lemma
  localization is vacuous (`P_27` diameter 3), a general 4-common-neighbour
  local model is false, and the exact-core transfer is circular with
  arithmetic stability. Exact remaining W-ext frontier: **codegree≥4 high-W
  book/attachment interface** + cross-outside/subquadratic piece. Research
  merged at `9d8ff196fa`; lease released `other`; session archived; worktree
  removed; branch kept.
- 2026-12-07 - started `ERDOS713-C4` (lease `f18a3dfb-…`, checker role, lead
  @mkahugu, worker `ses_dad86cac7ffe…`): final focused attack on the
  codegree≥4 high-W book/attachment interface and the subquadratic piece,
  continuing from the STAB, HWEXT and FDENSITY logs. Avoids the open step PRs
  #179883, #167442, #167321, #205649 and #4036. No target claim without a
  complete proof.
- 2026-12-08 - `ERDOS713-C4` parked: sharp join-book threshold `K_t ∨
  K_{a,M}` contains F iff `a+t≥10` (`M≥12`); critical `K_t ∨ K_{9−t,M}` is
  F-free with `e=O(M)`, `W=Θ(M²)`, coefficient →0, and F appears at
  `a+t=10`. Book cross-edge bound gives `K_{10−a,12}`-free cross graphs;
  `a=8` is the `O(n^{3/2})` scale, `a=9` linear. F has 18 four-cycles with
  minimum vertex cover 6; C4-free hosts give F-free `K_t ∨ H` for `t≤5`,
  and the polarity join `K_2 ∨ polarity(q)` is an infinite F-free
  codegree≥4 family with `W=Θ(n²)`, coefficient →1/2. Exact book `W`
  correction; finite `K_{10,10}`/`K_{9,12}`/`K_{11,11}` 2-sums F-free above
  threshold, `K_{11,11}` 3-sum contains F. Remaining frontier: non-book
  non-C4-free codegree≥4 high-W + `a≤7` cross-outside. `JoinBook.lean` and
  `C4Cover.lean` compile with standard axioms. Research merged at
  `b520db0b5f`; lease released `other`; session archived; worktree removed;
  branch kept.
- 2026-12-08 - target scout (`scratch/target_scout/REPORT.md`) found no
  candidate passing every hard filter; least-bad options are
  `Erdos507.upper_cpz24` (missing CPZ incidence theorem),
  `Erdos23.n5` (crowded, 44 adjacent step PRs), and
  `Erdos11.finite_bound2` (no compact certificate). `Erdos813.erdos_hajnal`
  was flagged as a trap (complement reformulation wrong; upper bound
  disputed/mis-stated). No lease taken, nothing submitted.
- 2026-12-08 - started `ERDOS713-K2JOIN` (lease `418025bb-…`, checker role,
  lead @mkahugu, worker `ses_dad320709ffe…`): final focused attack on the
  K₂-join trade-off for the non-book non-C4-free codegree≥4 high-W case,
  continuing from the C4, STAB, HWEXT and FDENSITY logs. Avoids the open step
  PRs #179883, #167442, #167321, #205649 and #4036. No target claim without a
  complete proof.
- 2026-12-08 - `ERDOS713-K2JOIN` parked: exact join/deletion characterization
  (`K_t∨H` contains F iff H contains `F−S`, `|S|≤t`); for `t=2` there are 231
  graphs `F−{u,v}` (29 iso classes, all max codegree 3, all with a doubled
  triple). The `1/2` conjecture is false: every `K_{2,3}`-free host gives an
  F-free join, and Füredi's extremal family reaches `e/n^{3/2}→√2/2` with a
  codegree-`n` pair and `W=Θ(n²)`; the biplane join `n=24,e=100,coeff
  0.8505,W=968` is F-free. Boundary probes and the normalization correction
  are recorded. `K2Join.lean` compiles with standard axioms. Research merged
  at `fed46770a5`; lease released `other`; session archived; worktree removed;
  branch kept.
- 2026-12-08 - started `ERDOS713-JOINEX` (lease `552a4bf5-…`, checker role,
  lead @mkahugu, worker `ses_dacffcec1ffe…`): final focused attack on
  **Join-ex** (every `H` with `e(H)≥(√2/2+ε)n^{3/2}` contains `F−{u,v}` for
  some pair), plus the `c=4` small-overlap `K_{2,4}` branch. Avoids the open
  step PRs #179883, #167442, #167321, #205649 and #4036. No target claim
  without a complete proof.
- 2026-12-08 - `ERDOS713-JOINEX` parked: Join-ex not proved/refuted. Proved
  **K23-removal ⇒ Join-ex** (via Füredi) and **Bip-ex ⇒ Join-ex** (maximum
  cut, not sharp); `T∈[√2/2,√3/2]`. Exhaustive `q=7` saturation: every ≥3-edge
  addition to Füredi `H_7` creates a deletion; max deletion-free `e=82`
  (0.6974), below `√2/2`. Finite deletion-free certificates at `n=54`
  (0.3805, 0.4158, 0.5091) and `n=86` (0.6845); q=13/17 one-edge safe,
  two-edge fatal. `Jex.lean` compiles with standard axioms. Open:
  K23-removal/D3, Bip-ex at `1/(2√2)`, Join-ex at `√2/2`, Füredi 3-edge
  saturation, `c=4` branch. Research merged at `e2f429c11e`; lease released
  `other`; session archived; worktree removed; branch kept.
- 2026-12-08 - started `ERDOS713-K23REM` (lease `d8660087-…`, checker role,
  lead @mkahugu, worker `ses_dac7b541cffe…`): final focused attack on
  **K23-removal-D3** (deletion-free max-codegree-3 hosts have removal cost
  one edge per codegree-3 pair, `o(n^{3/2})`), which implies Join-ex via
  Füredi. Avoids the open step PRs #179883, #167442, #167321, #205649 and
  #4036. No target claim without a complete proof.
- 2026-12-08 - `ERDOS713-K23REM` parked: K23-removal-D3 remains open; no
  proof, no counterexample. Proved `p3` = number of `K_{2,3}` copies and
  one-edge-per-pair removal; every deletion has a degree-4 surviving vertex,
  so max-degree-3 hosts are deletion-free with `e≤3n/2`; low pairs ≤`3n`;
  private gadgets give `p3≤p3(base)+n/2`; removal loss is exactly `p3`.
  All tested dense max-codegree-3 families contain deletions; deletion-free
  examples have `p3=O(1)`/`O(n)`. `K23Rem.lean` compiles with standard axioms.
  Research merged at `80724320d5`; lease released `other`; session archived;
  worktree removed; branch kept.
