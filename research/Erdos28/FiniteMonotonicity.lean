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

end Erdos28Finite
