# Erdos30.erdos_30.variants.O_one — worker report

Base: worktree `C:\Users\kalfa\source\repos\.worktrees\erdos30`, branch
`worker/erdos30`, merged with `upstream/main` at `1c0dc481ca` (the tree also
contains the earlier `311b9e873` state). No push, no PR.

## Checked artifacts

All files compile with `cmd /c ".oma\lean.cmd <file>"`; every reported theorem
depends only on `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).

- `worker/erdos30/WorkerLemmas.lean`
  - exact reduction: `Target ↔ UpperO1 ∧ LowerO1`, where
    `UpperO1 := ∃ C : ℕ, ∀ N, h N ≤ Nat.sqrt N + C` and
    `LowerO1 := ∃ C : ℕ, ∀ N, Nat.sqrt N ≤ h N + C`;
  - `UpperO1 ↔ ∃ k, ∀ m, h (m^2) ≤ m + k` and
    `LowerO1 ↔ ∃ k, ∀ m, m ≤ h (m^2) + k`;
  - `Target ↔ ∃ C : ℝ, ∀ m, |h (m^2) - m| ≤ C`;
  - `target_of_upper_lower : UpperO1 → LowerO1 → type_of% @...O_one`;
  - `target_implies_upperO1`, `target_implies_lowerO1` (so the reduction is
    exact, not one-way);
  - `lowerO1_implies_singer`;
  - checked weak upper bounds `h N ≤ Nat.sqrt (2*N)+1` and `h N ≤ 2√N`;
  - `h_of_prime_succ : (m+1).Prime → m ≤ h (m^2+m)` (Ruzsa).
- `worker/erdos30/KnownUpper.lean`
  - `lindstrom_h (N) : h N ≤ √N + N^(1/4) + 1` (checked copy of the
    Lindström/Erdős–Turán proof already in `proofs/`).
- `worker/erdos30/Bose.lean`
  - `bose_primePow_sidon_public` and
    `h_sq_ge_primePow : IsPrimePow q → q ≤ h (q^2)` (Bose–Chowla construction
    extracted from the merged `R1.H1.R1` reduction).

These are partial results only. None proves `UpperO1` or `LowerO1`.

## Main-tree status

`git cat-file -e upstream/main:proofs/<id>.lean`:

| node | kind on main | status |
|---|---|---|
| `Erdos30.erdos_30.variants.O_one` | target | open |
| `O_one.R1` | reduction | merged; `H1`, `H2` open |
| `O_one.R2` | reduction | merged; `H1`, `H2` open |
| `O_one.R3` | reduction | merged; `H1` proved (`proofs/...R3.H1.lean`), `H2` open |
| `O_one.R1.H1.R1` | reduction | merged 2026-12-05; `H1`, `H2` open |
| `O_one.R1.H2.R1` | reduction | merged 2026-12-05; `H1`, `H2` open |
| `O_one.R2.H1.R1` | reduction | merged 2026-12-05; `H1`, `H2` open |
| `O_one.R2.H2.R1` | reduction | merged 2026-12-05; `H1`, `H2` open |

`proofs/Erdos30.erdos_30.variants.O_one.R3.H1.lean` is the only O_one proof on
main. Exact-title GitHub PR searches for `O_one.R1.H1.R1.H1`, `...H2`,
`O_one.R1.H2.R1.H1/H2`, `O_one.R2.H1.R1.H1/H2`, `O_one.R2.H2.R1.H1/H2`,
`O_one.R3.H2` returned no open PRs. (The four 2026-12-05 reductions were merged
into main; the worktree was behind `311b9e873` until the merge.)

## Most specific open leaves

From `reductions/...O_one.R1.H1.R1.lean`:

```lean
def H1 : Prop :=
  ∃ d c : ℕ, ∀ m : ℕ, Squarefree m →
    (∀ q : ℕ, m ≤ q → q ≤ m + d → ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m ^ 2 + c * m) ∧
      IsSidon (A : Set ℕ) ∧ A.card = m

def H2 : Prop :=
  ∃ d c : ℕ, ∀ m : ℕ, ¬ Squarefree m →
    (∀ q : ℕ, m ≤ q → q ≤ m + d → ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m ^ 2 + c * m) ∧
      IsSidon (A : Set ℕ) ∧ A.card = m
```

From `...R1.H2.R1.lean`:

```lean
def H1 : Prop :=
  ∃ c : ℕ, ∀ M k : ℕ, 441 ≤ k → M < 4 * k ^ 2 →
    (∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧ IsSidon (B : Set ℕ) ∧
      B.card = 2 * k ∧ 1 ∈ B ∧ M ∈ B ∧
      2 * (B.filter (· ≤ M / 2)).card < 3 * k ∧
      2 * (B.filter (M / 2 < ·)).card < 3 * k ∧
      (B.filter (fun x ↦ M / 4 < x ∧ x ≤ 3 * M / 4)).card ≤ k) →
    4 * k ^ 2 ≤ M + c * (2 * k)

def H2 : Prop :=
  ∃ c : ℕ, ∀ M k : ℕ, 441 ≤ k → M < 4 * k ^ 2 →
    (∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧ IsSidon (B : Set ℕ) ∧
      B.card = 2 * k ∧ 1 ∈ B ∧ M ∈ B ∧
      2 * (B.filter (· ≤ M / 2)).card < 3 * k ∧
      2 * (B.filter (M / 2 < ·)).card < 3 * k ∧
      k < (B.filter (fun x ↦ M / 4 < x ∧ x ≤ 3 * M / 4)).card) →
    4 * k ^ 2 ≤ M + c * (2 * k)
```

`...R2.H1.R1.lean` and `...R2.H2.R1.lean` contain the analogous
`H1`/`H2` for `m = 6 * k` in joint prime-predecessor/prime-power deserts and
for `[1, (6*s)^2]` at `s ≥ 150`; the exact types are in those files.

None of these leaves has a proof file on main or an open PR. They are
universally quantified over all `m`/`M`/`k`, so none is a finite check or a
bounded certificate.

## Bounded target?

No. The only bounded/known pieces are already proved or are the known
frontier:

- Bose prime-power construction: `q ≤ h (q^2)` for prime powers `q`
  (`Bose.lean`), and Ruzsa's `m ≤ h (m^2+m)` when `m+1` is prime.
- Erdős–Turán/Lindström upper bound: `h N ≤ √N + N^(1/4) + 1`
  (`KnownUpper.lean`), plus the record `0.98183 N^(1/4)+O(1)` in the literature.

The open core is exactly the unconditional `O(1)` Sidon bound: `UpperO1`
(no known proof; the best known error is `N^(1/4)`) and `LowerO1` (known only
at prime-power squares and prime-predecessor lengths, not for all `m`).
Neither is a finite computation, a certificate, or a formalization of a known
published theorem. No bounded target in this tree closes the gap.

## Recommendation

No bounded target exists. The single best assembly path is the checked exact
reduction `Target ↔ UpperO1 ∧ LowerO1` (equivalently the bounded error at
squares). The first edit would be a proof of `UpperO1` (or `LowerO1`) in
`WorkerLemmas.lean`, but there is no known route; the remaining gap is the open
O(1) problem itself.

Recommend releasing `too_hard`. I have not released it.
