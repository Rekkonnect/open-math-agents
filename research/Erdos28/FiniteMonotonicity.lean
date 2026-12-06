/-
Erdős 28 — finite monotonicity bridge.

If there is no cap-g cover of `[0,L₀]`, then every cap-g cover of a longer
interval `[0,L]` (L ≥ L₀) restricts to one of `[0,L₀]`, a contradiction.
Consequently the finite obstruction at a single length `L₀` settles the
`Erdos28.R1.H1` property for that `g` at every `L ≥ L₀`.

This file is the logical bridge between a finite UNSAT certificate (SAT/DRAT,
outside Lean) and the `R1.H1` reduction.  It does not itself prove the UNSAT;
it takes the absence of a cap-g cover at `L₀` as a hypothesis.
-/
import FormalConjectures.ErdosProblems.«28»

/-!
# Finite monotonicity for the cap-`g` interval obstruction

If a cap-`g` cover of `[0,L]` exists, its restriction to `[0,L₀]` (`L₀ ≤ L`)
is a cap-`g` cover of `[0,L₀]`.  Hence a single UNSAT at length `L₀` settles
the `Erdos28.R1.H1` property for this budget at every `L ≥ L₀`.
-/

open AdditiveCombinatorics

namespace Erdos28Finite

/-- `sumRep` is monotone in the set. -/
theorem sumRep_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    sumRep A n ≤ sumRep B n := by
  simp only [sumRep_def]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2.1, h hp.2.2⟩

/-- Restriction of a cap-g cover of `[0,L]` to `[0,L₀]` for `L₀ ≤ L`. -/
theorem restrict_cover {S : Finset ℕ} {L L₀ g : ℕ} (hL : L₀ ≤ L)
    (hcover : ∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n)
    (hcap : ∀ n ≤ L, sumRep (S : Set ℕ) n ≤ g) :
    ∃ T : Finset ℕ, T ⊆ Finset.Iic L₀ ∧
      (∀ n ≤ L₀, ∃ a ∈ T, ∃ b ∈ T, a + b = n) ∧
      (∀ n ≤ L₀, sumRep (T : Set ℕ) n ≤ g) := by
  refine ⟨S.filter (· ≤ L₀), ?_, ?_, ?_⟩
  · intro a ha
    exact Finset.mem_Iic.mpr (Finset.mem_filter.mp ha).2
  · intro n hn
    obtain ⟨a, ha, b, hb, hab⟩ := hcover n (le_trans hn hL)
    have ha' : a ≤ L₀ := by omega
    have hb' : b ≤ L₀ := by omega
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha'⟩,
      b, Finset.mem_filter.mpr ⟨hb, hb'⟩, hab⟩
  · intro n hn
    have hsub : (S.filter (· ≤ L₀) : Set ℕ) ⊆ (S : Set ℕ) := by
      intro a ha
      exact (Finset.mem_filter.mp ha).1
    exact (sumRep_mono hsub n).trans (hcap n (le_trans hn hL))

/-- If no cap-g cover of `[0,L₀]` exists, then for every `L ≥ L₀` every
cap-g cover of `[0,L]` must exceed the cap at some `n ≤ L`.  This is the
`Erdos28.R1.H1` conclusion for the fixed budget `g`, at every threshold
`L ≥ L₀`. -/
theorem h1_of_no_cover {g L₀ : ℕ}
    (h : ¬ ∃ S : Finset ℕ, S ⊆ Finset.Iic L₀ ∧
      (∀ n ≤ L₀, ∃ a ∈ S, ∃ b ∈ S, a + b = n) ∧
      (∀ n ≤ L₀, sumRep (S : Set ℕ) n ≤ g)) :
    ∀ L, L₀ ≤ L → ∀ S : Finset ℕ, S ⊆ Finset.Iic L →
      (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) →
      ∃ n ≤ L, g < sumRep (S : Set ℕ) n := by
  intro L hL S hS hcover
  by_contra hle
  push Not at hle
  have hcap : ∀ n ≤ L, sumRep (S : Set ℕ) n ≤ g := by
    intro n hn
    exact hle n hn
  obtain ⟨T, hT, hTcover, hTcap⟩ := restrict_cover hL hcover hcap
  exact h ⟨T, hT, hTcover, hTcap⟩

/-- A set contained in `[0,M]` has no representations of `n > 2M`. -/
theorem sumRep_eq_zero_of_le {A : Set ℕ} {M n : ℕ}
    (hA : ∀ a ∈ A, a ≤ M) (hn : 2 * M < n) : sumRep A n = 0 := by
  classical
  rw [sumRep_def]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hant, ha, hb⟩ := hp
  have hab : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hant
  have h1 : p.1 ≤ M := hA p.1 ha
  have h2 : p.2 ≤ M := hA p.2 hb
  omega

/-- Halving bound.  If every globally capped cap-g prefix has largest
element at most `D`, then there is no cap-g interval cover of length
`4D+2` or more.  (In the application `D = 328`, `g = 7`, from the
Borwein–Choi–Chu `E(7)` computation.) -/
theorem no_cover_of_global_degree (D g : ℕ)
    (hD : ∀ T : Finset ℕ, (∀ n, sumRep (T : Set ℕ) n ≤ g) →
      (∀ n ≤ T.sup id, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
      T.sup id ≤ D) :
    ∀ L : ℕ, 4 * D + 2 ≤ L →
      ¬ ∃ S : Finset ℕ, S ⊆ Finset.Iic L ∧
        (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) ∧
        (∀ n ≤ L, sumRep (S : Set ℕ) n ≤ g) := by
  intro L hL h
  obtain ⟨S, hS, hcover, hcap⟩ := h
  let M := L / 2
  let T := S.filter (· ≤ M)
  have hTM : T.sup id ≤ M := by
    apply Finset.sup_le
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hTcover : ∀ n ≤ M, ∃ a ∈ T, ∃ b ∈ T, a + b = n := by
    intro n hn
    have hnL : n ≤ L := by
      have : M ≤ L := Nat.div_le_self L 2
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := hcover n hnL
    have ha' : a ≤ M := by omega
    have hb' : b ≤ M := by omega
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha'⟩,
      b, Finset.mem_filter.mpr ⟨hb, hb'⟩, hab⟩
  have hTsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hTcap : ∀ n, sumRep (T : Set ℕ) n ≤ g := by
    intro n
    by_cases hn : n ≤ L
    · exact (sumRep_mono hTsub n).trans (hcap n hn)
    · have hzero : sumRep (T : Set ℕ) n = 0 := by
        apply sumRep_eq_zero_of_le (M := M)
        · intro a ha
          exact (Finset.mem_filter.mp ha).2
        · have h2M : 2 * M ≤ L := Nat.mul_div_le L 2
          omega
      omega
  have hsup : T.sup id ≤ D :=
    hD T hTcap (fun n hn => hTcover n (le_trans hn hTM))
  have hM : M ≤ 2 * T.sup id := by
    obtain ⟨a, ha, b, hb, hab⟩ := hTcover M le_rfl
    have h1 : a ≤ T.sup id := Finset.le_sup (f := id) ha
    have h2 : b ≤ T.sup id := Finset.le_sup (f := id) hb
    omega
  have hLbound : L ≤ 4 * D + 1 := by
    have h2M : 2 * M ≤ L := Nat.mul_div_le L 2
    have hM2 : M ≤ 2 * D := le_trans hM (Nat.mul_le_mul_left 2 hsup)
    have hL2 : L ≤ 2 * M + 1 := by
      have hmod : L % 2 < 2 := Nat.mod_lt L (by norm_num)
      have hdiv : L / 2 * 2 + L % 2 = L := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      dsimp [M] at *
      omega
    omega
  omega

/-- The cap-7 specialization of the halving bound with BCC's degree bound
`D = 328`: no cap-7 interval cover exists for `L ≥ 1314`. -/
theorem no_cover_1314
    (hBCC : ∀ T : Finset ℕ, (∀ n, sumRep (T : Set ℕ) n ≤ 7) →
      (∀ n ≤ T.sup id, ∃ a ∈ T, ∃ b ∈ T, a + b = n) →
      T.sup id ≤ 328) :
    ∀ L : ℕ, 1314 ≤ L →
      ¬ ∃ S : Finset ℕ, S ⊆ Finset.Iic L ∧
        (∀ n ≤ L, ∃ a ∈ S, ∃ b ∈ S, a + b = n) ∧
        (∀ n ≤ L, sumRep (S : Set ℕ) n ≤ 7) :=
  no_cover_of_global_degree 328 7 hBCC

end Erdos28Finite
