# Erdos41.erdos_41 — worker exploration report

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos41`
Branch: `worker/erdos41`
Target: `Erdos41.erdos_41` (B3 set, `liminf |A ∩ [1,N]| / N^(1/3) = 0`).
Role: exploration worker. No submission, no release, no push.

## 1. Target, unfolded

Upstream statement:

```lean
theorem erdos_41 (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0
```

`NtupleCondition A n` says that an `n`-element multiset of elements of `A` is
determined by its sum.  For `n = 3`, this is B3 with repeated summands
allowed.  The quotient is a real number; the limit inferior is over
`Filter.atTop` on `ℕ`.

The target is equivalent to: for every `c > 0`, there are arbitrarily large
`N` with `|A ∩ [1,N]| < c N^(1/3)`.  The negation (a positive liminf) says
there is `c > 0` with `|A ∩ [1,N]| ≥ c N^(1/3)` eventually.

## 2. Checked artifacts

All files are under `scratch/` and compile with
`cmd /c ".oma\lean.cmd <absolute path>"`.  Axiom audits show only
`propext`, `Classical.choice`, `Quot.sound`.

### 2.1 `scratch/MixedWindow.lean`

Verified from notes #573731/#573737 (xdaybreakerx), with the dependency
`Erdos241SignedTriples` reconstructed in the same file:

```lean
theorem Erdos241SignedTriples.signedTriple_injective
    (A : Finset ℕ) (hA : UniqueTripleSums A) :
    Set.InjOn signedTriple (markedTriples A : Set (ℕ × ℕ × ℕ))

theorem Erdos241SignedTriples.interval_capacity
    (A : Finset ℕ) (hA : UniqueTripleSums A) (l u : ℤ) :
    ((markedTriples A).filter fun t => signedTriple t ∈ Icc l u).card ≤ (Icc l u).card

theorem Erdos41MixedWindows.mixed_window_budget {ι : Type*} (A : Finset ℕ)
    (hA : Erdos41.NtupleCondition (A : Set ℕ) 3) (I : Finset ι)
    (P B : ι → Finset ℕ) ... :
    ∑ i ∈ I, (P i).card * (B i).card.choose 2 ≤ N
```

The certificate is genuine: signed translates `p + b - a` from different
disjoint tail blocks inject into one integer interval `[1,N]`.  Repeated
summands are covered by the multiset definition.  The exact source in the
desk note needed one repair: the note's `hN` proof silently assumed
`L ≤ N`; the repaired statement uses `L + (N - L) ≤ N` only in the case
`L ≤ N` (or an explicit `L ≤ N` hypothesis).

Three-point specialization (same file):

```lean
theorem Erdos41MixedWindows.three_point_capacity (S : Finset ℕ)
    (hS : Erdos41.NtupleCondition (S : Set ℕ) 3)
    (L₁ L₂ N : ℕ) (h₁₂ : L₁ ≤ L₂) (h₂N : L₂ ≤ N) :
    (S.filter (fun x => x ≤ L₁)).card *
        ((S.filter (fun x => L₁ < x ∧ x ≤ L₂)).card.choose 2) +
      (S.filter (fun x => x ≤ L₂)).card *
        ((S.filter (fun x => L₂ < x ∧ x ≤ N)).card.choose 2) ≤ N
```

Two-point specialization (same file):

```lean
theorem Erdos41MixedWindows.two_point_capacity (S : Finset ℕ)
    (hS : Erdos41.NtupleCondition (S : Set ℕ) 3) (L N : ℕ) (hLN : L ≤ N) :
    (S.filter (fun x => x ≤ L)).card *
      ((S.filter (fun x => L < x ∧ x ≤ N)).card.choose 2) ≤ N
```

Finite counting form:

```lean
theorem Erdos41MixedWindows.finite_capacity_bound (S : Finset ℕ)
    (hS : Erdos41.NtupleCondition (S : Set ℕ) 3)
    (hpos : ∀ x ∈ S, 0 < x) (N : ℕ) (hN : ∀ x ∈ S, x ≤ N) :
    ∀ m : ℕ, m ≤ S.card → m * ((S.card - m).choose 2) ≤ N

theorem Erdos41MixedWindows.count_capacity (A : Set ℕ)
    (hA : Erdos41.NtupleCondition A 3) (N : ℕ) :
    ∀ m : ℕ, m ≤ (A ∩ Set.Icc 1 N).ncard →
      m * (((A ∩ Set.Icc 1 N).ncard - m).choose 2) ≤ N
```

This is the key new finite inequality.  It improves the elementary cubic
counting bound: for `m ≈ n/3` it gives `n³ ≤ (27/2) N + O(n²)`, i.e.
`n ≤ (27/2)^(1/3) N^(1/3) ≈ 2.3811 N^(1/3)`, versus the old
`n ≤ (18 N)^(1/3) ≈ 2.6207 N^(1/3)`.

Quantitative liminf bound:

```lean
theorem Erdos41MixedWindows.liminf_le_cube_root_const (A : Set ℕ)
    (hA : Erdos41.NtupleCondition A 3) (hinf : A.Infinite) :
    Filter.atTop.liminf (fun N : ℕ =>
      ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)) ≤
      Real.rpow (27/2) (1/3)
```

Reduction:

```lean
theorem Erdos41MixedWindows.erdos_41_iff_no_small_positive_liminf :
    (type_of% @Erdos41.erdos_41) ↔
      ∀ A : Set ℕ, Erdos41.NtupleCondition A 3 → A.Infinite →
        ¬ (0 < Filter.atTop.liminf (fun N : ℕ =>
              ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)) ∧
           Filter.atTop.liminf (fun N : ℕ =>
              ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)^(1/3 : ℝ)) ≤
             Real.rpow (27/2) (1/3))
```

This is the best assembly produced.  It is a genuine reduction: the capacity
bound already excludes every positive liminf larger than
`(27/2)^(1/3) ≈ 2.3811`.  The remaining obligation is exactly:

> exclude `0 < liminf r ≤ (27/2)^(1/3)` for an infinite B3 set.

### 2.2 `scratch/SignedPacking.lean`

Verified external partial results of @tharunekam (Lean source at
`tharunekam/math-work`, commit `1cb41df2...`):

```lean
theorem Erdos41.short_difference_packing ...
theorem Erdos41.translated_difference_window ...
theorem Erdos41.positive_differences_uniformly_sparse
    (hA : NtupleCondition A 3) (hinf : A.Infinite) (K : ℕ) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ D : ℕ, ∀ t : Finset ℕ,
      (∀ d ∈ t, D < d ∧ d ≤ D + H ∧ ∃ a ∈ A, a + d ∈ A) → K * t.card ≤ H
theorem Erdos41.cubic_enumeration_translated_window ...
```

All compile with standard axioms.  The uniform difference-set sparsity is
true but too weak asymptotically to improve the `2.3811` constant: its
threshold `H₀(K)` grows like `K⁴` in the worst case, and balancing against
`K · t.card ≤ H` gives no contradiction for a positive cubic density.

### 2.3 Existing in-repo steps verified

These files compile directly against the pinned Mathlib and the generated
`OMAReductions` modules:

- `proofs/Erdos41.erdos_41.R1.H1.lean` — smooth-gap case.
- `proofs/Erdos41.erdos_41.R2.H1.lean` — regular case (Helm).
- `proofs/Erdos41.erdos_41.R1.H2.R1.H2.lean` — `finite_packing`.
- `proofs/Erdos41.erdos_41.variants.pairwise.lean` — the B2 variant.

Note: `cmd /c ".oma\oma.cmd check ..."` is blocked in this worktree by a
harness issue: `tools/check.sh` has CRLF line endings, `python3` on `PATH` is a
native Windows Python that does not understand the MSYS `/c/...` root path,
and the checker's `timeout lake` subprocess does not inherit the elan `PATH`.
A temporary LF copy with `ROOT` set to `C:/Users/kalfa/source/repos/.worktrees/erdos41`
and `PATH` including `~/.elan/bin` was used instead.  With those fixes the
official checker accepted all four existing steps:

```text
Erdos41.erdos_41.R1.H1:             accepted (propext, Classical.choice, Quot.sound)
Erdos41.erdos_41.R2.H1:             accepted (propext, Classical.choice, Quot.sound)
Erdos41.erdos_41.R1.H2.R1.H2:       accepted (propext, Classical.choice, Quot.sound)
Erdos41.erdos_41.variants.pairwise: accepted (propext, Classical.choice, Quot.sound)
```

The target file `proofs/Erdos41.erdos_41.lean` still contains `sorry` and was
not modified.  Running the same fixed checker on it returns:

```text
rejected | lint: forbidden: 'sorry'
```

Direct `lean.cmd` compilation plus `#print axioms` is the evidence for the new
partial lemmas above.

## 3. Derivation of the liminf bound

Let `a(N) = |A ∩ [1,N]|`.  For any `L < N`, the two-point capacity gives

```text
a(L) * C(a(N) - a(L), 2) ≤ N.
```

Assume `liminf a(N)/N^(1/3) > c`.  For large `N = k³`, choose
`m = floor(c k / 3)`.  Since `a(N) > c k`, there is a cut `L` with
`a(L) = m`; the tail has at least `a(N) - m > 2ck/3` elements.  Then

```text
m * C(a(N) - m, 2) > (ck/3 - 1) * (2ck/3 - 1)² / 2.
```

For large `k` the right side exceeds `k³ = N` when `2c³/27 > 1`, i.e.
`c³ > 27/2`.  Hence `c ≤ (27/2)^(1/3)`.  The Lean proof uses
`exists_large_k` to choose `k` past both the polynomial threshold and the
eventual lower-bound threshold, and `Nat.cast_choose_two` for the binomial.

## 4. Attempts and outcomes (distinct approaches)

1. **Signed-triple injectivity** (#573740/#573743): verified.  Standard axioms.
2. **Mixed-window budget** (#573731/#573737): verified after repairing the
   implicit `L ≤ N` step.  Standard axioms.
3. **Two-point capacity**: proved from the budget by a singleton index.
4. **Finite counting bound** `m·C(n−m,2) ≤ N`: proved via a first-cut lemma
   (`exists_prefix_card`).  This is new and improves the cubic count.
5. **Quantitative liminf bound** `≤ (27/2)^(1/3)`: proved by the cube-scale
   argument above.
6. **Reduction to no small positive liminf**: proved as an equivalence with
   the target, using the existing `upper_ratio` boundedness lemma.
7. **Smooth-gap subcase** (`R1.H1`): recompiled; correct.
8. **Regular subcase** (`R2.H1`): recompiled; correct.
9. **Finite packing step** (`R1.H2.R1.H2`): recompiled; correct.
10. **Pairwise B2 variant**: recompiled; correct.  It does not imply the
    target because `N^(1/3) < N^(1/2)`.
11. **Tharunekam signed packing** (external): verified; standard axioms.
    Too weak asymptotically (threshold `K⁴`).
12. **Three-point / multi-block improvement**: the three-point shared-budget
    inequality is formalized (`three_point_capacity`).  The numerical optimum
    of `∑ u_{i−1}(Δu_i)²` is about `0.1547` versus `4/27 ≈ 0.1481` for two
    points; the resulting constant improves only from 2.3811 to about 2.347.
    The improvement is marginal and was not pushed through the asymptotic
    argument.
13. **B2/pair-sum strengthening**: the pairwise condition is already implied
    by B3.  The B2 capacity `|P|·|B| ≤ L+W` is weaker than the B3 capacity
    `|P|·C(|B|,2) ≤ L+W` for blocks of size ≥ 3, and adds nothing
    asymptotically.
14. **Direct pigeonhole lower bound from annuli**: fails.  An annulus of
    length `q^(3j+3)` with `q^j` elements admits a configuration with one
    element per bin of length `q^(2j+3)`, so no short pair is forced.
15. **Difference-set sparsity + counting**: fails asymptotically; the
    threshold `H₀(K) ~ K⁴` balances to no contradiction.
16. **Gap-moment / majority obstruction** (`R1.majority_obstruction`,
    `R1.gap_moment_frequently`): already exploited by the R1 reduction.
    B3 *forces* the unbounded gap moments; the open R1.H2 is the remaining
    irregular case, and the capacity bound does not add a new contradiction.
17. **Modular/residue collision**: distinct integers may share residues;
    B3 does not forbid residue collisions, and there are enough sum values
    for `c < 18^(1/3)`.  No contradiction.
18. **Continuous-model barrier**: the notes of @jeanfelixM (#1010129/#1010130)
    report a singular measure with mass `~R^(1/3)` and bounded signed triple
    convolution density.  This shows any proof using only the linear
    signed-translate capacity cannot reach zero.  The Lean sources could not
    be fetched here (GitHub 429), and they are not used in any proof above.

Two materially identical failures with no changed idea (annuli pigeonhole;
difference-set balancing) were stopped, per the exploration budget.

## 5. Exact remaining gap

The capacity route is exhausted at a positive constant.  The remaining
statement is precisely the reduction's hypothesis:

```text
∀ A : Set ℕ, B3 A → A.Infinite →
  ¬ (0 < liminf |A ∩ [1,N]| / N^(1/3) ≤ (27/2)^(1/3)).
```

Equivalently, one must prove the open `H1` of
`reductions/Erdos41.erdos_41.R1.H2.R1.lean` (the file already proves
`target ↔ H1` as `erdos41_iff_finite_short_pairs`):

```lean
def H1 : Prop :=
  ∀ q C b u₀ : ℕ, 4 ≤ q → 0 < C → ∃ h : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, x ≤ (q^(b+h+1))^3) →
    Erdos41.NtupleCondition (S : Set ℕ) 3 →
    (∀ j : ℕ, b ≤ j → j ≤ b+h → q^j ≤
      (S.filter (fun x => 8*(q^j)^3 < x ∧ x ≤ (q^(j+1))^3)).card) →
    ∃ u : ℕ, u₀ ≤ u ∧ u ≤ q^(b+h+1) ∧
      C*u^2 < ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1+u^3)).card
```

The capacity lemmas give the opposite direction (an upper bound on
signed translates); the hard direction is a density-increment / pair-forcing
statement that is not implied by counting alone.  The finite packing half
`H2` of the same reduction is already proved (`finite_packing`).

The obstruction is structural, not a missing constant: the continuous
signed-convolution model satisfies the same linear capacity constraints with
positive cubic mass.  A proof of the target must use a genuinely discrete
input (integrality of the sums, a parity/residue obstruction, or a new
nonlinear energy) beyond the signed-translate budget.

## 6. Blocker

The problem is open; the root target still contains `sorry`.  No proof or
disproof was found.  The checked artifacts are a genuine reduction, a new
finite capacity inequality, a new quantitative liminf bound
`≤ (27/2)^(1/3)`, and verified partial results.  The worker did not release,
submit, push, or open a PR.

## 7. Commit log (this session)

- `7c1424f76ea` Verify mixed-window signed-translate budget certificate
- `d23b6e7d911` Prove finite two-point capacity and liminf bound (27/2)^(1/3)
- `8245e8b002f` Verify tharunekam signed-packing partial results
- `4344eff96b2` Reduce target to excluding small positive liminf below capacity constant
- `9ae01c81d8e` Add checked three-point shared-budget inequality
