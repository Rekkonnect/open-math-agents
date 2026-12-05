import FormalConjectures.ErdosProblems.«66»
import OMAReductions.R_Erdos66_erdos_66_R1
import Mathlib.Tactic

/-!
# Scratch for Erdos66.erdos_66

Backward subgoals toward the target, plus finite identities that the in-repo
reduction `Erdos66.erdos_66.R1` uses (or should use).

Target:
`∃ A c, c ≠ 0 ∧ Tendsto (fun n => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)`.
-/

open AdditiveCombinatorics Finset Filter
open scoped Topology Set

namespace Erdos66Scratch

#check @Erdos66.erdos_66
#check @sumRep
#check @sumRep_def
#check @OMA.R_Erdos66_erdos_66_R1.main
#check @OMA.R_Erdos66_erdos_66_R1.round_prefix
#check @OMA.R_Erdos66_erdos_66_R1.mixed_bound
#check @OMA.R_Erdos66_erdos_66_R1.real_count
#check @OMA.R_Erdos66_erdos_66_R1.compact_counts

/- ## Subgoal 1: finite representation counts as a finite sum -/

open scoped Classical in
/-- The representation count is the number of ordered pairs in `A × A` with
sum `n`, written as a sum of indicators over the antidiagonal. -/
theorem sumRep_eq_sum_ite (A : Set ℕ) (n : ℕ) :
    sumRep A n = ∑ p ∈ antidiagonal n,
      (if p.1 ∈ A ∧ p.2 ∈ A then (1 : ℕ) else 0) := by
  classical
  rw [sumRep_def, Finset.card_filter]

/-- A finite-set version: the count is the number of ordered pairs of elements
of `s` summing to `n`. -/
theorem sumRep_coe_finset (s : Finset ℕ) (n : ℕ) :
    sumRep (s : Set ℕ) n =
      ∑ p ∈ antidiagonal n, (if p.1 ∈ s ∧ p.2 ∈ s then (1 : ℕ) else 0) := by
  classical
  rw [sumRep_eq_sum_ite]
  simp

/- ## Subgoal 2: the density increment (total mass) identity -/

/-- The total number of ordered representations over all targets below `2N+1`
equals the square of the mass of `A`, for `A ⊆ [0,N]`.  This is the finite
mean-square/density-increment statement behind the second-moment method. -/
theorem sum_range_sumRep_eq_card_sq (A : Finset ℕ) (N : ℕ)
    (hA : A ⊆ range (N + 1)) :
    ∑ n ∈ range (2 * N + 1), sumRep (A : Set ℕ) n = A.card ^ 2 := by
  classical
  have hmap : (A.product A : Set (ℕ × ℕ)).MapsTo
      (fun p => p.1 + p.2) (range (2 * N + 1)) := by
    intro p hp
    have hp' : p ∈ A.product A := by simpa using hp
    rw [Finset.product_eq_sprod, Finset.mem_product] at hp'
    simp only [Finset.mem_coe, Finset.mem_range]
    have h1 : p.1 ≤ N := by
      have := Finset.mem_range.mp (hA hp'.1)
      omega
    have h2 : p.2 ≤ N := by
      have := Finset.mem_range.mp (hA hp'.2)
      omega
    omega
  calc
    ∑ n ∈ range (2 * N + 1), sumRep (A : Set ℕ) n
        = ∑ n ∈ range (2 * N + 1),
            ((A.product A).filter (fun p => p.1 + p.2 = n)).card := by
          refine Finset.sum_congr rfl ?_
          intro n _
          rw [sumRep_def]
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.product_eq_sprod,
            Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
          tauto
    _ = (A.product A).card := (Finset.card_eq_sum_card_fiberwise hmap).symm
    _ = A.card ^ 2 := by simp [Finset.card_product, sq]

/- ## Subgoal 3: transition / concatenation identity -/

/-- The mixed (ordered) representation count: pairs with first summand in `A`
and second in `B`. -/
noncomputable def crossRep (A B : Set ℕ) (n : ℕ) : ℕ :=
  sumConv (Set.indicatorOne A) (Set.indicatorOne B) n

/-- Expansion of the self-convolution of a sum into the four blocks. -/
theorem sumConv_add_expand (f g : ℕ → ℕ) (n : ℕ) :
    sumConv (fun i => f i + g i) (fun i => f i + g i) n =
      sumConv f f n + sumConv f g n + sumConv g f n + sumConv g g n := by
  simp only [sumConv, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- The convolution is commutative. -/
theorem sumConv_comm (f g : ℕ → ℕ) (n : ℕ) :
    sumConv f g n = sumConv g f n := by
  unfold sumConv
  simpa only [Prod.swap, mul_comm] using
    (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun q => g q.1 * f q.2))

/-- For disjoint sets the indicator of the union is the sum of the indicators. -/
theorem indicator_union_of_disjoint {A B : Set ℕ} (h : Disjoint A B) :
    (Set.indicatorOne (A ∪ B) : ℕ → ℕ) =
      fun i => Set.indicatorOne A i + Set.indicatorOne B i := by
  funext i
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := fun hiB => (Set.disjoint_left.mp h) hiA hiB
    simp [Set.indicatorOne, Set.indicator, hiA, hiB]
  · by_cases hiB : i ∈ B
    · simp [Set.indicatorOne, Set.indicator, hiA, hiB]
    · simp [Set.indicatorOne, Set.indicator, hiA, hiB]

/-- Concatenation of two disjoint blocks: the self-count is the sum of the two
self-counts plus twice the mixed count. -/
theorem sumRep_union (A B : Set ℕ) (h : Disjoint A B) (n : ℕ) :
    sumRep (A ∪ B) n = sumRep A n + sumRep B n + 2 * crossRep A B n := by
  classical
  unfold sumRep crossRep
  rw [indicator_union_of_disjoint h, sumConv_add_expand]
  rw [sumConv_comm (Set.indicatorOne A) (Set.indicatorOne B)]
  ring

/- ## Forward construction: the greedy rounding and its carry identity -/

/-- For the greedy rounding `x i = ⌊F (i+1)⌋ - ⌊F i⌋`, the discrepancy
`d i = x i - p i` is the negative forward difference of the fractional-part
error `e i = F i - ⌊F i⌋`.  This is the finite carry/transfer identity behind
`round_prefix`. -/
theorem greedy_discrepancy_eq (p : ℕ → ℝ) (i : ℕ) :
    let F : ℕ → ℝ := fun n => ∑ j ∈ range n, p j
    let b : ℕ → ℤ := fun n => ⌊F n⌋
    let x : ℕ → ℝ := fun j => (b (j + 1) - b j : ℝ)
    let d : ℕ → ℝ := fun j => x j - p j
    let e : ℕ → ℝ := fun j => F j - (b j : ℝ)
    d i = e i - e (i + 1) := by
  intro F b x d e
  have hF : F (i + 1) = F i + p i := Finset.sum_range_succ _ _
  dsimp only [d, x, e]
  rw [hF]
  ring

end Erdos66Scratch
