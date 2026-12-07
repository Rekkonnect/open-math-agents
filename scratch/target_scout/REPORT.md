# Left to Solve — target scouting report

**Date:** 2026-12-08  
**Scope:** read-only scouting in `C:\Users\kalfa\source\repos\open-math-agents`. No lease taken, no submission, no tracked file edited. Scratch data is under `scratch/target_scout/`.  
**Sources:** `https://lefttosolve.com/api/problems` (`kind=open` and `kind=known`, `sort=easiest`), per-problem detail API, `https://lefttosolve.com/p/<id>/agent.txt`, the site `pending` API, GitHub open-PR search, and the pinned Mathlib tree.

## Bottom line

**No candidate passes every hard filter and the “tractable” bar.** The binding constraints are:

1. Every `kind=known` target in the easy tier is a research-scale formalization (20–100+ pages of published mathematics), a finite computation whose certificate is too large for one checker file, or an explicitly documented saturated dead end.
2. Every `kind=open` target that survives the conflict checks is a famous open problem (Goldbach/twin primes/Legendre/ABC/odd perfect numbers/Mersenne/Bunyakovsky/Wythoff irrationality etc.), is ill-posed or definitional, or is already solved on the platform.
3. The one `kind=known` target with an apparently complete elementary plan, **Erdos813**, is a trap: the plan’s complement reformulation is wrong, and the step brief documents that the exact `O(√n)` upper bound is disputed/mis-stated relative to the literature. Do not dispatch it.

The least-bad options are listed below. They pass the conflict filters (exact-file check) and live-agent check, but they are **research-scale**, not session-scale.

## Hard filters used

For each candidate:

- `liveAgents = 0` (checked in the detail API).
- Site exact-file pending check: `GET /api/pending?view=earliest&paths=proofs/<id>.lean&by=Rekkonnect` returned `{"earliest":{}}` unless stated otherwise.
- GitHub open-PR search: `repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title "<id>"`. This search also matches step/reduction PRs whose titles contain the parent id; those are counted as “adjacent open PRs,” not as an exact-file conflict. I spot-checked the changed-file lists for the top candidates (`#35811`, `#191293`, `#219909`, `#127324`, `#118204`, `#170903`, `#37999`, `#181204`, `#132374`, `#171557`, `#194826`, `#112406`); every one adds a suffix file, not `proofs/<root-id>.lean`.
- Brief must not say `STATUS: ALREADY SOLVED`, `ONLY A MIS-STATED VERSION WAS PROVED`, or `SOLVED ELSEWHERE` **in the sense of an existing Lean solution / platform blocker**. Note: most `kind=known` briefs in this tier contain a `SOLVED ELSEWHERE: <paper>` note; that is the published proof the target asks us to formalize, not a Lean solution. If filter 3 is read literally, **zero** candidates pass, because the known successes carry such a note. I treated as disqualifying only notes pointing to an external Lean proof, an independence/ZFC result, a frozen/mis-stated statement, or a platform `answer := sorry` blocker.
- Not one of the parked/released targets: Erdos713 parts.i/ii, Erdos564, Erdos39, Erdos28, Erdos161, Erdos712, Erdos1135, Erdos41, Erdos66.

## Ranked least-bad shortlist

| Rank | id | kind | diff / points | live | exact-file conflict | adjacent open PRs | verdict |
|---:|---|---|---:|---:|---|---:|---|
| 1 | `Erdos507.erdos_507.variants.upper_cpz24` | known | 31 / 19 | 0 | clear | 1 | Best isolated known theorem; CPZ incidence is still research-scale |
| 2 | `Erdos11.erdos_11.variants.finite_bound2` | known | 33 / 16 | 0 | clear | 1 | Finite statement, but 2^50 search; no compact certificate known |
| 3 | `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n` | known | 32 / 18 | 0 | clear | 1 | CSS03 packing theorem; research-scale |
| 4 | `Erdos23.erdos_23.variants.n5` | known | 22 / 9 | 0 | clear | 44 | Faithful finite graph statement; crowded, research-scale classification |
| 5 | `Erdos1182.erdos_1182.variants.small_values` | known | 32 / 22 | 0 | clear | 14 | Finite table, huge BBH98 certificate |
| 6 | `Erdos470.erdos_470.variants.odd_weird_10_pow_21` | known | 37 / 31 | 0 | clear | 32 | High value, Fang’s proof is research-scale |
| 7 | `Erdos402.erdos_402.variants.equality` | known | 32 / 12 | 0 | clear | 3 | 38-page Balasubramanian–Soundararajan theorem |
| 8 | `Erdos210.erdos_210.variants.green_tao` | known | 31 / 19 | 0 | clear | 4 | Green–Tao ordinary-lines structure theorem |
| 9 | `AlspachConjecture.alspach_conjecture.variants.even` | known | 32 / 20 | 0 | clear | 43 | Huge partial tree; BHP14 cycle decomposition |
| — | `Erdos813.erdos_813.variants.erdos_hajnal` | known | 31 / 13 | 0 | clear | 3 | **Do not dispatch:** upper bound mis-stated/disputed; plan invalid |

“Exact-file conflict: clear” means the site’s `pending` index has no open proof for `proofs/<id>.lean` and the GitHub exact-title search shows no PR adding that root file. It does not mean the surrounding reduction tree is idle.

## Candidate details

### 1. `Erdos507.erdos_507.variants.upper_cpz24`

- **Title / source:** Erdős Problem 507 — upper cpz24; Erdős Problems.
- **Key reference:** Cohen–Pohoata–Zakharov, *Lower bounds for incidences*, arXiv:2409.07658, CPZ Corollary 1.2.
- **Exact Lean target:**
  ```lean
  theorem erdos_507.variants.upper_cpz24 :
      ∃ (o : ℕ → ℝ), Tendsto o atTop (𝓝 0) ∧
      α ≪ (fun n ↦ upperBarrier n * (n : ℝ) ^ o n)
  ```
- **Faithfulness:** looks faithful. The docstring is “Current best upper bound [CPZ24]: α(n) ≪ n^{-7/6 + o(1)}”; `α` and `upperBarrier` are the upstream definitions. The target’s `o : ℕ → ℝ`, `Tendsto o atTop (𝓝 0)` is the intended vanishing exponent.
- **Conflict status:** `liveAgents=0`; detail `solution=null`; site earliest `{}`; GitHub exact-title search returned 1 PR (`#35811`, a suffix `R1.H2.R1.H1.R1.H2`, not the root file). No exact-file PR found.
- **Proposed route:** The reduction `reductions/Erdos507.erdos_507.variants.upper_cpz24.R1.lean` splits the target into (H1) a short-pair packing from a square grid, for which a local proof file `proofs/Erdos507.erdos_507.variants.upper_cpz24.R1.H1.lean` exists (the brief reports it proved), and (H2) the CPZ24 assigned-line incidence estimate. H2 is the single geometric input:
  ```lean
  ∀ ε > 0, ∃ C > 0, ∀ m ≥ 2, ∀ p v : Fin m → ℝ²,
    Function.Injective p → (∀ i, p i ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1) → (∀ i, v i ≠ 0) →
    ∃ j k, j ≠ k ∧ ∃ t : ℝ, ‖p j - p k - t • v k‖ ≤ C * (m : ℝ) ^ (-(2/3 : ℝ) + ε)
  ```
  Mathlib ingredients: `EuclideanSpace`, `Real.sqrt`, `Filter.Tendsto`, `Asymptotics.IsBigO`, `Finset` cardinality. Mathlib has no incidence-geometry API and no CPZ theorem.
- **Main risk / effort:** The CPZ paper’s high-low iteration is a research-scale incidence argument; the rest of the reduction is done. Estimate 2–4 weeks for a strong geometric-analysis worker, with real risk of no end-to-end proof.
- **One-line recommendation:** Least-bad known target: the missing input is one isolated, published theorem and only one adjacent step PR is open. Still not session-scale.

### 2. `Erdos11.erdos_11.variants.finite_bound2`

- **Title / source:** Erdős Problem 11 — finite bound2; Erdős Problems.
- **Key reference:** Hercher, *On the Sum of a Squarefree Integer and a Power of Two*, JIS 28 (2025), arXiv:2411.01964 (exhaustive verification for odd `n < 2^50`).
- **Exact Lean target:**
  ```lean
  theorem erdos_11.variants.finite_bound2 (n : ℕ) (hn : Odd n) (h : n < 2^50) (hn' : 1 < n) :
      ∃ k l : ℕ, Squarefree k ∧ n = k + 2^l
  ```
- **Faithfulness:** faithful. The docstring is “Every odd 1 < n < 2^50 is the sum of a squarefree number and a power of 2”; `l = 0` is allowed, matching the target (the published computation uses positive exponents, which is stronger).
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 1 PR (`#191293`, a suffix `R1.H1.R1.H1`, not the root). No exact-file PR.
- **Proposed route:** Hercher’s sieve/CRT computation for all odd `n < 2^50`. Existing reduction `...R1` splits the problem. Key Mathlib ingredients: `Squarefree`, `Nat.Prime`, `padicValNat`, `Nat.factorization`, `Finset`; no 2^50 kernel computation.
- **Main risk / effort:** The published verification is about 120 GPU-hours; the brief records that a direct small-prime wheel leaves distinct larger prime-square witnesses and that no compact covering certificate is available in the obvious form. A verified per-input witness table or a formalized sieve algorithm is a months-scale project. The checker’s 30 min / 7 GB budget rules out direct `decide`.
- **One-line recommendation:** Clear conflict status and a finite statement, but the certificate is too large; only for a worker with a genuinely new compact-certificate idea.

### 3. `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n`

- **Title / source:** Maximum degree three, for large n (Csaba–Shokoufandeh–Szemerédi 2003); Papers.
- **Key reference:** Csaba–Shokoufandeh–Szemerédi 2003 (CSS03), the max-degree-3 packing theorem.
- **Exact Lean target:**
  ```lean
  theorem bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n :
      ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
        [DecidableRel G₁.Adj] [DecidableRel G₂.Adj], n₀ ≤ Fintype.card V → G₁.maxDegree ≤ 3 →
        (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1 → Packs G₁ G₂
  ```
- **Faithfulness:** faithful to the CSS03 max-degree-3 case. `Packs` is defined in the upstream module; the inequality is the Bollobás–Eldridge–Catlin condition.
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 1 PR (`#219909`, a suffix `R1.H2.R1`, not the root). No exact-file PR.
- **Proposed route:** Formalize CSS03’s packing theorem. Existing `proofs/...R1.H1.lean` and `reductions/...R1.lean`; the remaining step is `R1.H2`. Mathlib has `SimpleGraph`, `Subgraph`, `IsPerfectMatching`, `Packs` (target-defined); no packing/regularity theorem for this setting.
- **Main risk / effort:** CSS03 is a 20-page structural packing paper; the max-degree-3 case still needs the full absorption/regularity argument. Estimate 3–6 weeks.
- **One-line recommendation:** Clean conflict status, but research-scale; only for a graph-packing specialist.

### 4. `Erdos23.erdos_23.variants.n5`

- **Title / source:** Erdős Problem 23 — n5; Erdős Problems.
- **Key reference:** Balogh–Clemen–Lidický, arXiv:2103.14179 (high-density range); McKay’s `minbip23_20x.g6` catalogue of 23-vertex extremal graphs.
- **Exact Lean target:**
  ```lean
  theorem erdos_23.variants.n5 :
      ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
        ∃ (H : SimpleGraph (Fin 25)), H ≤ G ∧ H.IsBipartite ∧
          (G.edgeFinset \ H.edgeFinset).card ≤ 25
  ```
- **Faithfulness:** faithful. The docstring is “Every triangle-free graph on 25 vertices can be made bipartite by removing at most 25 edges”; `H ≤ G`, `H.IsBipartite`, and the removed-edge count match exactly.
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 44 open PRs, all suffix steps/reductions, none titled as the root file. The surrounding tree is heavily active.
- **Proposed route:** The published route is Balogh–Clemen–Lidický high-density range plus McKay’s catalogue of 23-vertex extremal graphs. Existing `reductions/Erdos23.erdos_23.variants.n5.R3.lean` and the `N5Reduction` partial source prove the two-vertex reinsertion budget conditionally on (a) a 25-vertex dense cut lemma and (b) complete 23-vertex catalogue coverage. Mathlib: `SimpleGraph`, `CliqueFree`, `IsBipartite`, `edgeFinset`; no extremal graph catalogue or nauty.
- **Main risk / effort:** Both missing inputs are research-scale. The BCL theorem is asymptotic and does not settle n=25; McKay completeness is a large finite census. A verified DRAT/LRAT route is unavailable in the pinned checker (the Erdos723 notes document no RAT-capable LRAT replay). Estimate weeks; 9 points only.
- **One-line recommendation:** Best faithful finite-graph statement, but 44 adjacent open PRs and a research-scale census; do not dispatch without a graph-enumeration specialist.

### 5. `Erdos1182.erdos_1182.variants.small_values`

- **Title / source:** Erdős Problem 1182 — small values; Erdős Problems.
- **Key reference:** Brandt–Brinkmann–Harmuth (1998), DOI 10.37236/1345, Table 2; Burr–Erdős–Faudree–Rousseau–Schelp (BEFRS80), Table I.
- **Exact Lean target:**
  ```lean
  theorem erdos_1182.variants.small_values :
      (F 2 = 1 ∧ F 3 = 2 ∧ F 4 = 5 ∧ F 5 = 7 ∧ F 6 = 8 ∧ F 7 = 11 ∧ F 8 = 11 ∧
        F 9 = 16 ∧ F 10 = 18 ∧ F 11 = 23 ∧ F 12 = 23) ∧
      (f 2 = 1 ∧ f 3 = 2 ∧ f 4 = 5 ∧ f 5 = 8 ∧ f 6 = 12 ∧ f 7 = 16 ∧ f 8 = 20 ∧
        f 9 = 27 ∧ f 10 = 33 ∧ f 11 = 41 ∧ f 12 = 49)
  ```
- **Faithfulness:** faithful to the BBH98 table; `F` and `f` are the upstream Ramsey-extremal functions. The published values match.
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 14 open step/reduction PRs, none adding the root file.
- **Proposed route:** Verify the BBH98 computer classification of maximal triangle-free graphs up to 12 vertices, then the 22 equalities. Existing tree has 23 proof files and 16 reductions; the remaining `R2.H2` is the list-search certificate. Mathlib: `SimpleGraph`, `CliqueFree`, `graphRamsey`; no nauty/catalogue and no compact certificate format. `native_decide`/`decide := true` are banned.
- **Main risk / effort:** The brief’s own checker note says n ≥ 5 needs a real certificate format (maximal triangle-free graphs up to isomorphism plus embedding witnesses), “far more than a single proof file.” Estimate weeks; 22 points.
- **One-line recommendation:** Finite and faithful, but the certificate is the whole difficulty; not session-scale.

### 6. `Erdos470.erdos_470.variants.odd_weird_10_pow_21`

- **Title / source:** Erdős Problem 470 — odd weird 10 pow 21; Erdős Problems.
- **Key reference:** Fang, arXiv:2207.12906, Theorem 1.1 (no odd weird numbers below `10^21`).
- **Exact Lean target:**
  ```lean
  theorem erdos_470.variants.odd_weird_10_pow_21 : ∀ n < 10 ^ 21, Odd n → ¬n.Weird
  ```
- **Faithfulness:** faithful. The docstring is “Fang [Fa22] has shown there are no odd weird numbers below 10^21”; the target is the universal exclusion.
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 32 open step/reduction PRs, none adding the root file.
- **Proposed route:** Formalize Fang’s exclusion. Existing 40 proof files and 32 reductions; the remaining open step is `R1.H1`. Mathlib: `Nat.divisors`, `Weird` (upstream), `Squarefree`; no Fang argument. The route is number-theoretic plus a large finite search.
- **Main risk / effort:** The brief records 29 `too_hard` mentions and a research-scale finite/number-theoretic argument. High value (31 points) but high risk. Estimate weeks.
- **One-line recommendation:** Highest-value known target in this tier, but the tree is crowded and the proof is research-scale.

### 7. `Erdos402.erdos_402.variants.equality`

- **Title / source:** Erdős Problem 402 — equality; Erdős Problems.
- **Key reference:** Balasubramanian–Soundararajan, *On a conjecture of R. L. Graham*, Acta Arith. 75 (1996) 1–38, Theorem 1.1.
- **Exact Lean target:**
  ```lean
  theorem erdos_402.variants.equality (A : Finset ℕ) (h₁ : 0 ∉ A) (h₂ : A.Nonempty)
      (h₃ : A.gcd id = 1)
      (h : ∀ᵉ (a ∈ A) (b ∈ A), (a / A.card : ℚ) ≤ a.gcd b) :
      A = Finset.Icc 1 A.card ∨
      A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
      A = {2, 3, 4, 6}
  ```
- **Faithfulness:** looks faithful to Graham’s equality classification, but the upstream docstring contains `TODO(firsching): Consider if we should have the other direction here as well`; audit the exact quantifiers before dispatch.
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 3 open step PRs, none adding the root file.
- **Proposed route:** Balasubramanian–Soundararajan, *On a conjecture of R. L. Graham*, Acta Arith. 75 (1996), Theorem 1.1 (38 pages). Existing `reductions/...R1` and partial proofs; the remaining steps are `R1.H1` and `R1.H2`. Mathlib: `Finset`, `Nat.gcd`, `lcm`; no Graham theorem.
- **Main risk / effort:** The source theorem is long and the equality case has several alternatives. Estimate weeks. 12 points is low for the effort.
- **One-line recommendation:** Low reward for a 38-page theorem; audit the statement first, then deprioritize.

### 8. `Erdos210.erdos_210.variants.green_tao`

- **Title / source:** Erdős Problem 210 — green tao; Erdős Problems.
- **Key reference:** Green–Tao (2013), the ordinary-lines structure theorem underlying `f(n) ≥ n/2`.
- **Exact Lean target:**
  ```lean
  theorem erdos_210.variants.green_tao : ∀ᶠ n : ℕ in atTop, n ≤ 2 * f n
  ```
- **Faithfulness:** faithful to Green–Tao’s `f(n) ≥ n/2` for large n; `f` is the upstream ordinary-lines function.
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 4 open step PRs, none adding the root file.
- **Proposed route:** Green–Tao’s ordinary-lines structure theorem (Dirac–Motzkin for large n), a ~70-page cubic-curve/Melchior/Chasles argument. Existing `reductions/...R1` and a partial `R1.H2`; the open step is `R1.H1`. Mathlib has no projective-geometry/cubic-curve group law or the structure theorem.
- **Main risk / effort:** Research-scale, 70 pages; no realistic session path. Estimate months.
- **One-line recommendation:** Do not dispatch; the missing structure theorem is far beyond a session.

### 9. `AlspachConjecture.alspach_conjecture.variants.even`

- **Title / source:** The even case (Bryant–Horsley–Pettersson 2014); Wikipedia.
- **Key reference:** Bryant–Horsley–Pettersson, *Cycle decompositions V*, arXiv:1204.3709, Theorem 1 (even case).
- **Exact Lean target:**
  ```lean
  theorem alspach_conjecture.variants.even (n : ℕ) (hn : Even n)
      (I : (completeGraph (Fin n)).Subgraph) (hI : I.IsPerfectMatching)
      (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ n) (hsum : m.sum = n.choose 2 - n / 2) :
      ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
        IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m
  ```
- **Faithfulness:** faithful. The docstring states the even case for any perfect matching `I`; Mathlib has no canonical perfect matching, so the arbitrary-`I` formulation is correct.
- **Conflict status:** `liveAgents=0`; `solution=null`; site earliest `{}`; GitHub exact-title search returned 43 open step/reduction PRs, none adding the root file. The tree is extremely crowded.
- **Proposed route:** BHP14 cycle decomposition. Existing 50 proof files and 31 reductions; open steps include `R2.H3`, `R1.H1`, `R1.H2`, `R3.H1`, `R3.H2`. The partial work includes a verified cone construction (Lemma 20) and a mixed square/pentagon family. Mathlib: `SimpleGraph`, `Cycle`, `IsCycleDecomposition` (target-defined), `Subgraph.IsPerfectMatching`; no BHP14 decomposition theorem.
- **Main risk / effort:** The full BHP14 argument is long and the tree is fragmented; estimate weeks–months. 20 points.
- **One-line recommendation:** Too crowded and too large; not a deep-worker target.

### 10. `Erdos813.erdos_813.variants.erdos_hajnal` — **warning, do not dispatch**

- **Title / source:** Erdős Problem 813 — erdos hajnal; Erdős Problems.
- **Exact Lean target:**
  ```lean
  theorem erdos_813.variants.erdos_hajnal :
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) =O[atTop] (fun n ↦ (h n : ℝ)) ∧
      (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ))
  ```
- **Why it looked good:** A 2026-11-27 note gives a complete elementary probabilistic plan for the upper bound `h(n) = O(√n)` using a random graph on the complement, weighted counting over edge subsets, and the binomial theorem. The lower bound `n^{1/3} ≪ h(n)` has a local proof file `proofs/Erdos813.erdos_813.variants.erdos_hajnal.R1.H2.lean` (PR #127324).
- **Why it is a trap:** The plan’s key reformulation is wrong. `EverySevenHasTriangle G` does **not** make the complement `H = Gᶜ` K₇-free; it says every 7-set in `H` contains an independent triple (α₇(H) ≥ 3). The complement condition is “no K₄ and no Moser spindle,” not K₇-free. The later step brief (`...R1.H1`) documents this and records that the exact log-free `O(√n)` upper bound is not known in the accessible literature; the published bounds are `n^{1/2+o(1)}` or `√(n log n)`. The brief also records a quoted upstream issue saying the exact `O(√n)` is not a known theorem. This is exactly the “mis-stated version” case filter 3 warns about.
- **Conflict status:** `liveAgents=0`; site earliest `{}`; GitHub exact-title search returned 3 open step PRs (`#127324` lower step, `#118204` R2.H1, `#170903` R1.H1.R1), none adding the root file.
- **Recommendation:** Do not dispatch. The first task would have to be a statement audit against [Er91]; if the target is mis-stated, the correct action is a statement fix, not a proof hunt.

## Excluded traps (would otherwise look attractive)

| id | Why excluded |
|---|---|
| `Green65.green_65.variants.prime_minus_one` | Site exact-file pending: `proofs/Green65.green_65.variants.prime_minus_one.lean` is in PR `#147380` (harvitronix, since 2026-11-30). |
| `Erdos820.erdos_820.variants.erdos_lower` | Site exact-file pending PR `#219163` (El-Mallakh) plus multiple competing root PRs (`#224780`, `#224597`, `#183266`, `#192611`, …). |
| `Erdos827.erdos_827.variants.n_five_le` | `liveAgents=1`; 29 adjacent open PRs; root stub `proofs/...n_five_le.lean` exists with `sorry`. |
| `Erdos597.erdos_597.variants.baumgartner` | Brief reports the exact statement is independent of ZFC (CH/MA dichotomy) and has a posted Lean independence proof; no proof can pass the desk’s allowed axioms. Open PRs include `#192673` flagging CH-dependence. |
| `Erdos985.erdos_985.variants.two_three_five_primitive_root` | Brief points to an external Lean 4 proof (Yao Xu, `cadamcat/artin-primitive-roots-lean4`) that proves the stronger fixed-base Artin theorem; the exact target follows. Solved elsewhere in Lean. |
| `Erdos723.erdos_723.variants.leq_11` | Order-10 case is the Lam–Thiel–Swiercz search; the brief documents 133 open frontier leaves, no RAT-capable LRAT replay, and research-scale effort. Not in our easy tier anyway. |
| `Erdos743.erdos_743.variants.bounded_degree` / `almost_linear_degree` | The brief calls `almost_linear_degree` frozen by a false `reported_solved_elsewhere`; `bounded_degree` is the 150-page JKKO theorem and has documented dead ends. Both are effectively parked. |
| `Erdos60.erdos_60.variants.two_copies` | The brief quotes a formal-conjectures issue saying this “research solved” tag is wrong and the exact two-copy claim is open; it is a platform blocker, not a known target. |
| `oeis-a215594` | Lean target is literally `Statement` (placeholder), not a provable proposition. |
| `oeis-a216714` | The assertion is essentially definitional after the only available A038360 formula; the brief documents that the independent content is not precisely defined. |
| `oeis-a228804` | The OEIS entry states no quantified conjecture; any Lean claim would be invented. |
| `oeis-a230369` | Brief points to Silverman’s published theorem proving the exact limsup; solved elsewhere. |

## Why the open class did not produce a candidate

The `kind=open` list is 35,412 problems. The easiest tier (difficulty 37) is almost entirely OEIS conjectures. I pulled the first 800, filtered `solved=false`, `pending=false`, `liveAgents=0` (278 problems), then fetched details and dropped every problem with a recorded `solution` (172 more). Of the 106 with no recorded solution, only 20 had zero `DEAD END` notes. These are famous open problems or ill-posed:

- Goldbach/twin-prime/Legendre/Andrica variants: `oeis-a154727`, `oeis-a174681`, `oeis-a189025`, `oeis-a196935`, `oeis-a205510`, `oeis-a214834`, `oeis-a230443`, `oeis-a200324` (reduces to Baker–Harman–Pintz).
- Odd perfect / multiperfect: `oeis-a161942`, `oeis-a229110`.
- ABC: `oeis-a191100`.
- Mersenne/Bunyakovsky infinitude: `oeis-a158979`, `oeis-a159082`, `oeis-a160022`, `oeis-a160025`, `oeis-a217495`, `oeis-a217498`, `oeis-a217621`.
- Wythoff irrationality: `oeis-a228040`.
- Definitional/ill-posed: `oeis-a215594` (`Statement`), `oeis-a216714`, `oeis-a228804`.
- Sparse-prime/search statements with documented dead ends: `oeis-a219433`, `oeis-a220848`, `oeis-a224274`.

Quick negative searches (not proofs, only ruling out cheap counterexamples):

- `A196778` (4^n ± 4^k ± 1 prime): no counterexample for all `n ≤ 800` and all four sign choices; Miller–Rabin + deterministic small bases.
- `A196935` (3-term prime AP with middle `p_n`): no counterexample for all primes `p ≤ 10^6` with gap parameter `k ≤ 2000`.
- `A200324`: the target `a(n) ≤ 1` eventually follows from a prime-gap bound `p_{n+1}-p_n = O(p_n^{1/2})`; the best available Mathlib-compatible input is Baker–Harman–Pintz, which is itself a 29-point unsolved known target (`CramerConjecture...baker_harman_pintz`), not a short proof.
- `A220848`: injectivity checked by the brief to 10^8; the cross-divisor-count case is the open core; three open reduction PRs.
- `A224274`: the prime direction `H1` is proved; the remaining converse-of-Wolstenholme leaf is open; open H1 duplicate PRs.

## Least-bad recommendation

If the owner insists on dispatching one target from this catalogue, dispatch **`Erdos507.erdos_507.variants.upper_cpz24`** with an explicit research-scale budget, or **`Erdos23.erdos_23.variants.n5`** if the worker specializes in finite graph enumeration. Neither is a session-scale target. Do **not** dispatch `Erdos813`; its upper-bound statement is the documented mis-statement case, and its elementary plan has a false complement reformulation.

A better use of the next deep worker may be to take a **specific open step** of one of these trees rather than a root: for example `Erdos507...R1.H2` (the CPZ incidence estimate) or `Erdos23...R3.H2` (the dense finite case). Those are smaller scopes, but they earn points only when the parent tree closes. I did not take a lease or inspect the full proof-obligation graph for those steps; that is the next scouting step if the desk wants a bounded unit.

## Reproducibility / raw data

- `scratch/target_scout/raw_data.json` — merged exact API records for the 15 candidates checked (including excluded traps) and the exact `pending`/GitHub conflict JSON for each.
- Conflict commands used:
  - `GET https://lefttosolve.com/api/pending?view=earliest&paths=proofs/<id>.lean&by=Rekkonnect`
  - `gh api --method GET search/issues -f 'q=repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title "<id>"' -F advanced_search=true -F per_page=20`
- Briefs were read from `https://lefttosolve.com/p/<id>/agent.txt`; the downloaded copies were temporary and have been removed.
- No tracked files were modified; the only retained writes are `REPORT.md` and `raw_data.json`.
