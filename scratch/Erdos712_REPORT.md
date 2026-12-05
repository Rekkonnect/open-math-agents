# Erdős 712 — exploration report

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos712`
Branch: `worker/erdos712`
Target: `Erdos712.erdos_712`, the limit of
`Hypergraph.cliqueExtremalNumber n r k / n.choose r` as `n → ∞`, for `k > r > 2`.

Status: **root not closed.** The exact target asks for every hypergraph Turán
density `π(K_k^r)` with `k > r > 2`. No case is known: the first instance
`(k,r) = (4,3)` is Turán's `5/9` conjecture. The work below is a checked
reduction plus checked finite partial results, with the exact gap stated.

## 1. Backwards from the target

Unfolding the definitions in `FormalConjectures/ErdosProblems/712.lean`:

* `Hypergraph.cliqueExtremalNumber n r k` is
  `Hypergraph.extremalNumber n r (fun H => ¬ H.ContainsCompleteHypergraph r k)`,
  the supremum of `H.card` over `r`-uniform `H` on `Fin n` with no complete
  `r`-graph on `k` vertices.
* The theorem is
  `∀ k r, 2 < r → r < k → Tendsto (fun n => (cliqueExtremalNumber n r k : ℝ) / n.choose r) atTop (𝓝 (erdos_712.answer k r))`.
* Since `erdos_712.answer` is an opaque `sorry`-defined function, a proof of the
  root must exhibit the function. No explicit formula is known for all
  `k > r > 2`; the graph case `r = 2` is Turán's theorem, and the first
  hypergraph case `(4,3)` is open.

The subgoals that would suffice, with Lean signatures:

```lean
-- (L) lower bound construction for a candidate c
∀ k r, 2 < r → r < k → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
  (c k r - ε) * (n.choose r : ℝ) ≤ (Hypergraph.cliqueExtremalNumber n r k : ℝ)

-- (U) matching upper bound certificate
∀ k r, 2 < r → r < k → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
  (Hypergraph.cliqueExtremalNumber n r k : ℝ) ≤ (c k r + ε) * (n.choose r : ℝ)

-- (S) extraction of the limit from (L) and (U)
(∀ k r, ... (L) ...) → (∀ k r, ... (U) ...) →
  ∀ k r, 2 < r → r < k →
    Tendsto (fun n => (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 (c k r))
```

`(S)` is proved; `(L)` is proved for `(4,3)` with `c = 5/9`; `(U)` is open.

## 2. Checked artifacts

All files are under `scratch/` in the worktree. They compile with
`cmd /c ".oma\lean.cmd <absolute path>"`.

### A. `scratch/Erdos712_squeeze.lean` (checked)

```lean
theorem OMA.Erdos712.tendsto_ratio_of_bounds (c : ℕ → ℕ → ℝ)
    (hlower : ∀ k r, 2 < r → r < k → ∀ ε > 0, ∀ᶠ n,
      (c k r - ε) * (n.choose r : ℝ) ≤ (Hypergraph.cliqueExtremalNumber n r k : ℝ))
    (hupper : ∀ k r, 2 < r → r < k → ∀ ε > 0, ∀ᶠ n,
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) ≤ (c k r + ε) * (n.choose r : ℝ)) :
    ∀ k r, 2 < r → r < k →
      Tendsto (fun n => (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 (c k r))

theorem OMA.Erdos712.erdos_712_of_bounds (c : ℕ → ℕ → ℝ)
    (hans : Erdos712.erdos_712.answer = c)
    (hlower : ...) (hupper : ...) :
    type_of% @Erdos712.erdos_712
```

This is the exact limit-extraction step. `hans` only names the candidate; the
mathematical content is the two bounds.

### B. `scratch/Erdos712_weighted.lean` (checked)

A finite weighted `K_4^3`-free 3-graph is represented by
`A : ι → ι → ι → ℝ` (edge indicator, symmetric, zero on repeated vertices) and
`w : ι → ℝ` (nonnegative weights summing to 1), with the local tetrahedron
condition `A_XYZ = 1 → A_XYV + A_XZV + A_YZV ≤ 2`.

Definitions: `P`, `C`, `Q`, `S`, `V`, and the structure `TFree`.

Proved:

```lean
theorem OMA.Erdos712.TFree.P_mul_two_thirds_sub (h : TFree A w) :
    P A w * (2 / 3 - P A w) = V A w + S A w / 3

theorem OMA.Erdos712.TFree.P_le_two_thirds (h : TFree A w) : P A w ≤ 2 / 3
```

The proof expands `S` into the three codegree cross terms, proves each equals
`Q` by a checked fourfold-sum permutation, uses `S ≥ 0` from the tetrahedron
condition and `V ≥ 0` from the variance, and concludes
`P² ≤ Q ≤ 2P/3`.

This is the classical codegree-variance `2/3` upper bound for the tetrahedron,
formalized as a finite certificate. It is weaker than the known numerical
bounds (`0.557789` per the brief), but it is a genuine unrestricted finite
inequality.

### C. `scratch/Erdos712_edge_indicator.lean` (checked)

* `card_three_of_ne`, `three_subset_of_four`: a 3-subset of a 4-element set is
  one of the four triples.
* `edgeA H i j k`: the indicator of `{i,j,k} ∈ H` with distinctness.
* `edgeA_01`, `edgeA_zero_of_eq`, `edgeA_symm12`, `edgeA_symm13`,
  `edgeA_symm23`, `edgeA_eq_one_iff`, `sum_unif_inv`.
* `edgeA_tet`: if `H` is `K_4^3`-free, then the edge indicator satisfies the
  local tetrahedron condition.

### C'. `scratch/Erdos712_assembly.lean` (checked)

This file concatenates the weighted certificate and the edge-indicator file and
proves the assembled instance:

```lean
lemma OMA.Erdos712.tfree_edgeA {n : ℕ} (hn : 0 < n)
    (H : Finset (Finset (Fin n)))
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    TFree (Test2.edgeA H) (fun _ => (n : ℝ)⁻¹)
```

Thus every `K_4^3`-free `H` has the weighted certificate
`P (edgeA H) (fun _ => (n : ℝ)⁻¹) ≤ 2/3`. The only unformalized step left in
this route is the counting identity `P = 6 * H.card / n³`.

### D. Existing checked proofs reused

* `proofs/Erdos712.erdos_712.variants.limit_exists.lean` — full proof of
  `erdos_712.variants.limit_exists` (limit exists in `[0,1]`). Compiles.
* `proofs/Erdos712.erdos_712.variants.graph_case.lean` — full proof of the
  graph case `r = 2` (`1 - 1/(k-1)`). Compiles.
* `proofs/Erdos712.erdos_712.variants.graph_case_div_sq.lean` — full proof of
  the `n²` normalization. Compiles.
* `proofs/Erdos500.erdos_500.variants.lower_bound.lean` — full proof of Turán's
  `(5/9 - ε)` lower bound for `K_4^3`. Compiles.

## 3. Assembly attempt

The natural assembly is:

1. Take an extremal `K_4^3`-free `H` on `Fin n` (or any admissible `H`).
2. Set `A = edgeA H` and `w i = 1/n`.
3. From `edgeA_tet`, `TFree A w`.
4. From `P_le_two_thirds`, `P A w ≤ 2/3`.
5. From the counting identity `P A w = 6 * H.card / n^3`, conclude
   `H.card ≤ n^3/9`.
6. Use `exists_extremal_hypergraph` (or the sup definition) and the squeeze
   reduction with `c = 5/9` once the matching upper bound is available.

Steps 1–4 are checked: `tfree_edgeA` in `scratch/Erdos712_assembly.lean` gives
the `TFree` instance and `P_le_two_thirds` gives `P ≤ 2/3`. Step 5 is the
remaining finite bridge.

## 4. Exact remaining gap

**Mathematical gap.** For the root, every `k > r > 2` needs the matching upper
bound `π(K_k^r) ≤ c(k,r)`. No explicit `c` is known; `(4,3)` is Turán's
`5/9` conjecture, with the best known upper bound strictly above `5/9` per the
brief. Even a proof of the `(4,3)` case would not close the root, because the
root quantifies over all `k > r > 2`.

**Formal gap in the present reduction.**

```lean
-- Counting bridge, not yet formalized:
lemma sum_edgeA_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : ∀ e ∈ H, e.card = 3) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, edgeA H i j k) = 6 * (H.card : ℝ)

-- Consequence, not yet formalized:
theorem cliqueExtremalNumber_le_cube_div_nine (n : ℕ) (hn : 0 < n) :
    (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤ (n : ℝ) ^ 3 / 9
```

The first is a finite `6`-to-`1` count of the ordered permutations of each
3-edge. The second follows from `P_le_two_thirds` and the first.

The asymptotic statement that would complete the `(4,3)` instance is

```lean
∀ ε > 0, ∀ᶠ n : ℕ in atTop,
  (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)
```

and it is exactly the open upper half of Turán's conjecture.

## 5. Approaches tried (at least 10)

1. Explicit answer function for all `k > r > 2` — no known formula; blocked.
2. Graph case `r = 2` — known and checked (`graph_case`).
3. Limit existence (Katona–Nemetz–Simonovits) — checked.
4. Squeeze/extraction from two-sided bounds — checked.
5. Weighted codegree-variance `2/3` certificate — checked.
6. Turán's `5/9` lower construction for `(4,3)` — checked (existing file).
7. Four-set classification for the edge indicator — checked.
8. Apply the weighted certificate to `cliqueExtremalNumber` — reduced to the
   counting bridge above.
9. Flag-algebra finite certificates from notes `#1080795`, `#1081540`,
   `#1081604`, `#1081753`, `#1082863` — inspected as data; the exact finite
   replays are not available as Lean source and were not formalized.
10. Local-maximum PSD/Gram certificate from note `#1449021` — analytic and
    spectral; not formalized.
11. Direct double counting for `2/3` — considered; the weighted certificate
    already gives it with less bookkeeping.
12. Link-graph/Mantel bound for `K_4^3` — gives only `1/2`; weaker.
13. Per-instance reduction to lower and upper hypotheses (`H1`, `H2`) in the
    style of the existing `Erdos500` reduction — checked as a schema.
14. General `k,r` upper bound via links — not attempted beyond `(4,3)`; the
    constants do not reach the conjectured values.

## 6. Commands and results

```
cmd /c ".oma\lean.cmd C:\...\scratch\Erdos712_squeeze.lean"          -- no errors
cmd /c ".oma\lean.cmd C:\...\scratch\Erdos712_weighted.lean"         -- no errors
cmd /c ".oma\lean.cmd C:\...\scratch\Erdos712_edge_indicator.lean"   -- no errors
cmd /c ".oma\lean.cmd C:\...\scratch\Erdos712_assembly.lean"         -- no errors
```

Existing proofs, compiled with `lake env lean` in the pinned
`formal-conjectures` checkout:

```
proofs/Erdos712.erdos_712.variants.limit_exists.lean          EXIT=0
proofs/Erdos712.erdos_712.variants.graph_case.lean            EXIT=0
proofs/Erdos712.erdos_712.variants.graph_case_div_sq.lean     EXIT=0
proofs/Erdos500.erdos_500.variants.lower_bound.lean           EXIT=0
```

The target itself (`Erdos712.erdos_712`) was run through the checker
(`tools/check.sh`, the same checker behind `.oma\oma.cmd check`) and was
rejected by lint with `forbidden: 'sorry'`, because the provided skeleton still
contains the placeholder answer and the `sorry` in `OMA.solution`. No explicit
answer function is known. No submission, release, push, or pull request was
made.

## 7. Blocker

The blocker is mathematical, not formal: the root asks for the hypergraph Turán
densities `π(K_k^r)` for all `k > r > 2`, and no case is known. The first open
instance is Turán's `5/9` conjecture. The checked work above isolates the open
input as a matching upper bound and supplies a checked finite `2/3` certificate,
the limit-extraction reduction, and the edge-indicator/4-set classification.

## 8. Commits on `worker/erdos712`

* `5128b7accf` — limit-extraction reduction.
* `d59a135438` — finite weighted certificate (checkpoint; its file was later
  re-written without a BOM and is superseded by the next commit).
* `283785d7c0` — clean weighted certificate, edge-indicator classification, and
  the first version of this report.
* `b3c3a45baa` — target-check verdict and commit list in the report.
* `66eebfff5f` — assembled `TFree` instance for `K_4^3`-free edge indicators.

