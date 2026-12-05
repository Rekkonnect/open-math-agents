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

/-- Exact second-difference identity for the greedy discrepancy: the centered
self-convolution is the second difference of the autocorrelation `c` of the
fractional-part errors.  This turns the remaining H2 estimate into a statement
about `c` alone. -/
theorem sumConv_diff_eq_second_diff (e : ℕ → ℝ) (he0 : e 0 = 0) (n : ℕ) :
    sumConv (fun i => e i - e (i + 1)) (fun i => e i - e (i + 1)) n =
      (∑ i ∈ range (n + 1), e i * e (n - i)) -
        2 * (∑ i ∈ range (n + 2), e i * e (n + 1 - i)) +
        (∑ i ∈ range (n + 3), e i * e (n + 2 - i)) := by
  let E : PowerSeries ℝ := PowerSeries.mk e
  let D : PowerSeries ℝ := PowerSeries.mk (fun i => e i - e (i + 1))
  have hD : PowerSeries.X * D = (PowerSeries.X - 1) * E := by
    ext k
    cases k with
    | zero => simp [D, E, he0]
    | succ k => simp [D, E, PowerSeries.coeff_succ_X_mul, sub_mul]
  have hsq : PowerSeries.X ^ 2 * (D * D) =
      (PowerSeries.X - 1) ^ 2 * (E * E) := by
    calc
      PowerSeries.X ^ 2 * (D * D) =
          (PowerSeries.X * D) * (PowerSeries.X * D) := by ring
      _ = ((PowerSeries.X - 1) * E) * ((PowerSeries.X - 1) * E) := by rw [hD]
      _ = (PowerSeries.X - 1) ^ 2 * (E * E) := by ring
  have hEE (k : ℕ) : PowerSeries.coeff k (E * E) =
      ∑ i ∈ range (k + 1), e i * e (k - i) := by
    rw [PowerSeries.coeff_mul]
    simpa [E] using
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => e i * e j) k)
  have hDD (k : ℕ) : PowerSeries.coeff k (D * D) =
      sumConv (fun i => e i - e (i + 1)) (fun i => e i - e (i + 1)) k := by
    rw [PowerSeries.coeff_mul, sumConv]
    simp only [D, PowerSeries.coeff_mk]
  have hcoeff := congrArg (fun P : PowerSeries ℝ => PowerSeries.coeff (n + 2) P) hsq
  rw [show PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * (D * D)) =
      PowerSeries.coeff n (D * D) by
    simp] at hcoeff
  rw [hDD n] at hcoeff
  have hX : (PowerSeries.X - 1 : PowerSeries ℝ) ^ 2 =
      PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1 := by ring
  rw [hX] at hcoeff
  have hX2 : (PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1 : PowerSeries ℝ) * (E * E) =
      PowerSeries.X ^ 2 * (E * E) - 2 * (PowerSeries.X * (E * E)) + E * E := by
    ring
  rw [hX2] at hcoeff
  simp only [map_add, map_sub, hEE, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_succ_X_mul, two_mul] at hcoeff
  rw [show n + (1 + 1) = n + 2 by omega,
    show n + (2 + 1) = n + 3 by omega] at hcoeff
  simpa only [two_mul] using hcoeff

/-- Prefix discrepancy of the explicit greedy rounding `x i = ⌊F (i+1)⌋ - ⌊F i⌋`. -/
theorem greedy_prefix_bound (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (N : ℕ) :
    let F : ℕ → ℝ := fun n => ∑ i ∈ range n, p i
    let b : ℕ → ℤ := fun n => ⌊F n⌋
    let S : Finset ℕ := (range (N + 1)).filter (fun i => b i < b (i + 1))
    ∀ n ≤ N,
      |∑ i ∈ range (n + 1), ((if i ∈ S then (1 : ℝ) else 0) - p i)| ≤ 1 := by
  intro F b S
  have hF (i : ℕ) : F (i + 1) = F i + p i := Finset.sum_range_succ _ _
  have hstep (i : ℕ) : b i ≤ b (i + 1) ∧ b (i + 1) ≤ b i + 1 := by
    dsimp only [b]
    rw [hF]
    constructor
    · exact Int.floor_mono (le_add_of_nonneg_right (hp i))
    · rw [← Int.floor_add_one]
      exact Int.floor_mono (add_le_add_right (hp' i) (F i))
  intro n hn
  have hi' (i : ℕ) (hi : i ∈ range (n + 1)) :
      (if i ∈ S then (1 : ℝ) else 0) = (b (i + 1) : ℝ) - b i := by
    have hiN : i ∈ range (N + 1) := mem_range.mpr (by
      have := mem_range.mp hi
      omega)
    have hmem : i ∈ S ↔ b i < b (i + 1) := by simp [S, hiN]
    have := hstep i
    by_cases hlt : b i < b (i + 1)
    · rw [if_pos (hmem.mpr hlt)]
      exact_mod_cast (show (1 : ℤ) = b (i + 1) - b i by omega)
    · rw [if_neg (fun hm => hlt (hmem.mp hm))]
      exact_mod_cast (show (0 : ℤ) = b (i + 1) - b i by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hi',
    Finset.sum_range_sub (fun i => (b i : ℝ)) (n + 1)]
  have hb0 : b 0 = 0 := by simp [b, F]
  rw [hb0, Int.cast_zero, sub_zero]
  change |(⌊F (n + 1)⌋ : ℝ) - F (n + 1)| ≤ 1
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (F (n + 1))]

/- ## Refined gap: the fractional-part autocorrelation inequality -/

/-- The remaining analytic inequality after the greedy rounding.  The only
unknown is the second difference of the autocorrelation of the fractional-part
errors `e i = F i - ⌊F i⌋` of the partial sums of `p`. -/
def H2c : Prop := ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
  let p : ℕ → ℝ := fun i =>
    a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  let F : ℕ → ℝ := fun n => ∑ i ∈ range n, p i
  let b : ℕ → ℤ := fun n => ⌊F n⌋
  let e : ℕ → ℝ := fun i => F i - (b i : ℝ)
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ N : ℕ, ∀ n ≤ N,
      |((∑ i ∈ range (n + 1), e i * e (n - i)) -
          2 * (∑ i ∈ range (n + 2), e i * e (n + 1 - i)) +
          (∑ i ∈ range (n + 3), e i * e (n + 2 - i))) / Real.log n| ≤ err n

/-- The refined inequality implies the finite rounding hypothesis `H2` of the
in-repo reduction, using the explicit greedy rounding and the second-difference
identity. -/
theorem H2c_implies_H2 : H2c → OMA.R_Erdos66_erdos_66_R1.H2 := by
  intro h
  obtain ⟨a, ha0, ha1, err, herr, hbound⟩ := h
  let p : ℕ → ℝ := fun i =>
    a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  let F : ℕ → ℝ := fun n => ∑ i ∈ range n, p i
  let b : ℕ → ℤ := fun n => ⌊F n⌋
  let e : ℕ → ℝ := fun i => F i - (b i : ℝ)
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    dsimp only [p]
    positivity
  have hp1 : ∀ i, p i ≤ 1 := by
    intro i
    dsimp only [p]
    have hx : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hlog : Real.log ((i : ℝ) + 1) ≤ (i : ℝ) := by
      have := Real.log_le_sub_one_of_pos hx
      linarith
    have hratio : (1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hx]
      linarith
    have hsqrt : Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) ≤ 1 := by
      calc
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hratio
        _ = 1 := Real.sqrt_one
    have hsq_nonneg : 0 ≤ Real.sqrt
        ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) := Real.sqrt_nonneg _
    nlinarith [ha0.le, ha1]
  refine ⟨a, ha0, 1, by norm_num, err, herr, ?_⟩
  intro N
  let S : Finset ℕ := (range (N + 1)).filter (fun i => b i < b (i + 1))
  refine ⟨S, Finset.filter_subset _ _, ?_⟩
  change ∀ n ≤ N,
    |∑ i ∈ range (n + 1), ((if i ∈ S then (1 : ℝ) else 0) - p i)| ≤ 1 ∧
      |sumConv (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i)
        (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i) n / Real.log n| ≤ err n
  intro n hn
  have hstep (i : ℕ) : b i ≤ b (i + 1) ∧ b (i + 1) ≤ b i + 1 := by
    dsimp only [b]
    rw [show F (i + 1) = F i + p i from Finset.sum_range_succ _ _]
    constructor
    · exact Int.floor_mono (le_add_of_nonneg_right (hp i))
    · rw [← Int.floor_add_one]
      exact Int.floor_mono (add_le_add_right (hp1 i) (F i))
  have hmem (i : ℕ) (hiN : i ≤ N) : i ∈ S ↔ b i < b (i + 1) := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    omega
  have hx (i : ℕ) (hiN : i ≤ N) :
      (if i ∈ S then (1 : ℝ) else 0) = (b (i + 1) - b i : ℝ) := by
    have hs := hstep i
    by_cases hlt : b i < b (i + 1)
    · rw [if_pos ((hmem i hiN).mpr hlt)]
      exact_mod_cast (show (1 : ℤ) = b (i + 1) - b i by omega)
    · rw [if_neg (fun hm => hlt ((hmem i hiN).mp hm))]
      exact_mod_cast (show (0 : ℤ) = b (i + 1) - b i by omega)
  have hd (i : ℕ) (hi : i ≤ n) :
      (if i ∈ S then (1 : ℝ) else 0) - p i = e i - e (i + 1) := by
    rw [hx i (hi.trans hn)]
    have hg := greedy_discrepancy_eq p i
    simpa only [F, b, e] using hg
  constructor
  · simpa only [S, F, b] using greedy_prefix_bound p hp hp1 N n hn
  · have hconv : sumConv (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i)
        (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i) n =
        sumConv (fun i => e i - e (i + 1)) (fun i => e i - e (i + 1)) n := by
      rw [sumConv, sumConv]
      refine Finset.sum_congr rfl ?_
      intro q hq
      have hq' : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have h1 : q.1 ≤ n := by omega
      have h2 : q.2 ≤ n := by omega
      rw [hd q.1 h1, hd q.2 h2]
    have he0 : e 0 = 0 := by simp [e, F, b]
    rw [hconv, sumConv_diff_eq_second_diff e he0 n]
    exact hbound N n hn

/-- The reduction assembled from the in-repo `R1` chain: `H1` is already proved;
the only remaining input is `H2c`. -/
theorem H2c_implies_target (h1 : OMA.R_Erdos66_erdos_66_R1.H1) (h2 : H2c) :
    type_of% @Erdos66.erdos_66 :=
  OMA.R_Erdos66_erdos_66_R1.main h1 (H2c_implies_H2 h2)

/- ## Non-greedy bounded-discrepancy rounding: time-varying threshold -/

/-- Discrepancy state of the threshold rounding.  At step `i`, a carry is added
exactly when `E i - p i < c i`. -/
noncomputable def threshE (p c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => threshE p c i - p i + (if threshE p c i - p i < c i then 1 else 0)

/-- The carry indicator of the threshold rounding, as a real number. -/
noncomputable def threshX (p c : ℕ → ℝ) (i : ℕ) : ℝ :=
  if threshE p c i - p i < c i then 1 else 0

lemma threshE_zero (p c : ℕ → ℝ) : threshE p c 0 = 0 := rfl

lemma threshE_succ (p c : ℕ → ℝ) (i : ℕ) :
    threshE p c (i + 1) = threshE p c i - p i + threshX p c i := by
  simp [threshE, threshX]

lemma threshX_eq_zero_or_one (p c : ℕ → ℝ) (i : ℕ) :
    threshX p c i = 0 ∨ threshX p c i = 1 := by
  unfold threshX
  split_ifs <;> simp

/-- A threshold in `[-1,0]` keeps the discrepancy state in `[-1,1]`. -/
theorem threshE_bounds (p c : ℕ → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 0) :
    ∀ i, -1 ≤ threshE p c i ∧ threshE p c i ≤ 1 := by
  intro i
  induction i with
  | zero => simp [threshE]
  | succ i ih =>
      rw [threshE_succ]
      set y : ℝ := threshE p c i - p i with hy
      have hy_low : -2 ≤ y := by
        have := ih.1
        have := hp1 i
        dsimp only [y]
        linarith
      have hy_high : y ≤ 1 := by
        have := ih.2
        have := hp0 i
        dsimp only [y]
        linarith
      have hc' := hc i
      by_cases h : y < c i
      · rw [threshX, if_pos h]
        constructor <;> linarith [hc'.1, hc'.2]
      · rw [threshX, if_neg h]
        constructor <;> linarith [hc'.1, hy_high]

lemma thresh_discrepancy (p c : ℕ → ℝ) (i : ℕ) :
    threshX p c i - p i = threshE p c (i + 1) - threshE p c i := by
  rw [threshE_succ]
  ring

/-- The prefix sums of the threshold discrepancies telescope to `threshE`. -/
lemma thresh_prefix (p c : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (threshX p c i - p i) = threshE p c n := by
  induction n with
  | zero => simp [threshE]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, thresh_discrepancy]
      ring

/-- The second-difference identity for an arbitrary forward difference
`d i = E (i+1) - E i` with `E 0 = 0`. -/
theorem sumConv_forward_diff_eq_second_diff (E : ℕ → ℝ) (hE0 : E 0 = 0) (n : ℕ) :
    sumConv (fun i => E (i + 1) - E i) (fun i => E (i + 1) - E i) n =
      (∑ i ∈ range (n + 1), E i * E (n - i)) -
        2 * (∑ i ∈ range (n + 2), E i * E (n + 1 - i)) +
        (∑ i ∈ range (n + 3), E i * E (n + 2 - i)) := by
  have h := sumConv_diff_eq_second_diff (fun i => -E i) (by simp [hE0]) n
  have hfun : (fun i => -E i - -E (i + 1)) = fun i => E (i + 1) - E i := by
    funext i
    ring
  have h1 : (∑ i ∈ range (n + 1), -E i * -E (n - i)) =
      ∑ i ∈ range (n + 1), E i * E (n - i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have h2 : (∑ i ∈ range (n + 2), -E i * -E (n + 1 - i)) =
      ∑ i ∈ range (n + 2), E i * E (n + 1 - i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have h3 : (∑ i ∈ range (n + 3), -E i * -E (n + 2 - i)) =
      ∑ i ∈ range (n + 3), E i * E (n + 2 - i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hfun, h1, h2, h3] at h
  exact h

/-- The weight `p` is nonnegative for nonnegative `a`. -/
lemma weight_nonneg (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) :=
  mul_nonneg ha (Real.sqrt_nonneg _)

/-- The weight `p` is at most one for `0 < a ≤ 1`. -/
lemma weight_le_one (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (i : ℕ) :
    a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) ≤ 1 := by
  have hx : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hlog : Real.log ((i : ℝ) + 1) ≤ (i : ℝ) := by
    have := Real.log_le_sub_one_of_pos hx
    linarith
  have hratio : (1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hx]
    linarith
  have hsqrt : Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) ≤ 1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hratio
      _ = 1 := Real.sqrt_one
  have hsqrt_nonneg :
      0 ≤ Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)) :=
    Real.sqrt_nonneg _
  nlinarith [ha0.le, ha1]

/-- The finite version of the non-greedy threshold rounding hypothesis. -/
def H2t : Prop := ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
  let p : ℕ → ℝ := fun i =>
    a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ N : ℕ, ∃ c : ℕ → ℝ, (∀ i, -1 ≤ c i ∧ c i ≤ 0) ∧
      ∀ n ≤ N,
        |((∑ i ∈ range (n + 1), threshE p c i * threshE p c (n - i)) -
            2 * (∑ i ∈ range (n + 2), threshE p c i * threshE p c (n + 1 - i)) +
            (∑ i ∈ range (n + 3), threshE p c i * threshE p c (n + 2 - i))) /
          Real.log n| ≤ err n

/-- The non-greedy threshold rounding implies the finite rounding hypothesis
`H2` of the in-repo reduction. -/
theorem H2t_implies_H2 : H2t → OMA.R_Erdos66_erdos_66_R1.H2 := by
  intro h
  obtain ⟨a, ha0, ha1, err, herr, hbound⟩ := h
  let p : ℕ → ℝ := fun i =>
    a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  have hp0 : ∀ i, 0 ≤ p i := weight_nonneg a ha0.le
  have hp1 : ∀ i, p i ≤ 1 := weight_le_one a ha0 ha1
  refine ⟨a, ha0, 1, by norm_num, err, herr, ?_⟩
  intro N
  obtain ⟨c, hc, hb⟩ := hbound N
  let S : Finset ℕ := (range (N + 1)).filter (fun i => threshX p c i = 1)
  refine ⟨S, Finset.filter_subset _ _, ?_⟩
  change ∀ n ≤ N,
    |∑ i ∈ range (n + 1), ((if i ∈ S then (1 : ℝ) else 0) - p i)| ≤ 1 ∧
      |sumConv (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i)
        (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i) n / Real.log n| ≤ err n
  intro n hn
  have hxS (i : ℕ) (hiN : i ≤ N) :
      (if i ∈ S then (1 : ℝ) else 0) = threshX p c i := by
    have hmem : i ∈ S ↔ threshX p c i = 1 := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rcases threshX_eq_zero_or_one p c i with h0 | h1
    · rw [if_neg, h0]
      intro hm
      have hval := (hmem.mp hm)
      rw [h0] at hval
      norm_num at hval
    · rw [if_pos (hmem.mpr h1), h1]
  constructor
  · have hsum : ∑ i ∈ range (n + 1),
        ((if i ∈ S then (1 : ℝ) else 0) - p i) = threshE p c (n + 1) := by
      rw [← thresh_prefix p c (n + 1)]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hxS i (by have := Finset.mem_range.mp hi; omega)]
    rw [hsum]
    exact abs_le.mpr ⟨(threshE_bounds p c hp0 hp1 hc (n + 1)).1,
      (threshE_bounds p c hp0 hp1 hc (n + 1)).2⟩
  · have hd (i : ℕ) (hi : i ≤ n) :
        (if i ∈ S then (1 : ℝ) else 0) - p i =
          threshE p c (i + 1) - threshE p c i := by
      rw [hxS i (hi.trans hn), thresh_discrepancy]
    have hconv : sumConv (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i)
        (fun i => (if i ∈ S then (1 : ℝ) else 0) - p i) n =
        sumConv (fun i => threshE p c (i + 1) - threshE p c i)
          (fun i => threshE p c (i + 1) - threshE p c i) n := by
      rw [sumConv, sumConv]
      refine Finset.sum_congr rfl ?_
      intro q hq
      have hq' : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have h1 : q.1 ≤ n := by omega
      have h2 : q.2 ≤ n := by omega
      rw [hd q.1 h1, hd q.2 h2]
    rw [hconv, sumConv_forward_diff_eq_second_diff (threshE p c) (threshE_zero p c) n]
    exact hb n hn

/-- The non-greedy threshold reduction assembled with the proved `H1`. -/
theorem H2t_implies_target (h1 : OMA.R_Erdos66_erdos_66_R1.H1) (h2 : H2t) :
    type_of% @Erdos66.erdos_66 :=
  OMA.R_Erdos66_erdos_66_R1.main h1 (H2t_implies_H2 h2)

/- ## Digit-concatenation carry cell counts -/

/-- With low digits in `range q`, the number of low pairs with sum `r < q`
is `r + 1` (no carry). -/
theorem low_digit_carry_zero (q r : ℕ) (hr : r < q) :
    (((range q).product (range q)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 = r)).card = r + 1 := by
  classical
  have hcard : (((range q).product (range q)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 = r)).card = (range (r + 1)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_range] at hp
      simp only [Finset.mem_range]
      omega
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_range] at hp1 hp2
      change p1.1 = p2.1 at h
      ext <;> omega
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      refine ⟨(j, r - j), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  simpa [Finset.card_range] using hcard

/-- With low digits in `range q`, the number of low pairs with sum `r + q`
(one carry and residue `r`) is `q - 1 - r`. -/
theorem low_digit_carry_one (q r : ℕ) (hr : r < q) :
    (((range q).product (range q)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 = r + q)).card = q - 1 - r := by
  classical
  have hcard : (((range q).product (range q)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 = r + q)).card =
      (range (q - 1 - r)).card := by
    refine Finset.card_bij (fun p _ => p.1 - (r + 1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_range] at hp
      simp only [Finset.mem_range]
      omega
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_range] at hp1 hp2
      change p1.1 - (r + 1) = p2.1 - (r + 1) at h
      ext <;> omega
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      refine ⟨(j + (r + 1), q - 1 - j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
          Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · omega
  simpa [Finset.card_range] using hcard

/-- The low-digit cell count for any target sum: zero, one or no carry. -/
theorem low_digit_count (q t : ℕ) :
    (((range q).product (range q)).filter
      (fun p : ℕ × ℕ => p.1 + p.2 = t)).card =
      if t < q then t + 1 else if t < 2 * q then 2 * q - 1 - t else 0 := by
  by_cases ht : t < q
  · rw [if_pos ht]
    exact low_digit_carry_zero q t ht
  · rw [if_neg ht]
    by_cases ht2 : t < 2 * q
    · rw [if_pos ht2]
      have hr : t - q < q := by omega
      have ht_eq : t = (t - q) + q := by omega
      rw [ht_eq]
      rw [show 2 * q - 1 - ((t - q) + q) = q - 1 - (t - q) by omega]
      exact low_digit_carry_one q (t - q) hr
    · rw [if_neg ht2]
      rw [Finset.card_eq_zero]
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      simp only [Finset.mem_product, Finset.product_eq_sprod, Finset.mem_range] at hp
      omega

/-- A finite-set representation count as a product-filter cardinality. -/
theorem sumRep_coe_finset_eq_filter (A : Finset ℕ) (n : ℕ) :
    sumRep (A : Set ℕ) n =
      #((A.product A).filter (fun p : ℕ × ℕ => p.1 + p.2 = n)) := by
  classical
  rw [sumRep_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.HasAntidiagonal.mem_antidiagonal]
  tauto

/- ## Digit concatenation: two-block carry assembly -/

/-- Digit pairs `(a, b)` with low digit `a < q`, representing `a + q * b`. -/
noncomputable def digitPairSet (q : ℕ) (B : Finset ℕ) (n : ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((range q).product B).product ((range q).product B)).filter
    (fun pp => (pp.1.1 + q * pp.1.2) + (pp.2.1 + q * pp.2.2) = n)

/-- The number of ordered digit-pair representations of `n` by `a + q * b`. -/
noncomputable def digitPairCount (q : ℕ) (B : Finset ℕ) (n : ℕ) : ℕ :=
  (digitPairSet q B n).card

/-- The fiber of fixed high-digit sum factors into independent low and high
digit cells. -/
theorem digitPair_fiber_card (q : ℕ) (B : Finset ℕ) (r s h : ℕ)
    (hh : h ≤ s + 1) :
    #((digitPairSet q B (r + q * (s + 1))).filter
        (fun pp => pp.1.2 + pp.2.2 = h)) =
      sumRep (range q : Set ℕ) (r + q * (s + 1 - h)) *
        sumRep (B : Set ℕ) h := by
  classical
  let Low : Finset (ℕ × ℕ) :=
    ((range q).product (range q)).filter
      (fun l : ℕ × ℕ => l.1 + l.2 = r + q * (s + 1 - h))
  let High : Finset (ℕ × ℕ) :=
    (B.product B).filter (fun b : ℕ × ℕ => b.1 + b.2 = h)
  have hLow : Low.card = sumRep (range q : Set ℕ) (r + q * (s + 1 - h)) := by
    rw [sumRep_coe_finset_eq_filter]
  have hHigh : High.card = sumRep (B : Set ℕ) h := by
    rw [sumRep_coe_finset_eq_filter]
  rw [← hLow, ← hHigh, ← Finset.card_product]
  refine Finset.card_bij
    (fun pp _ => ((pp.1.1, pp.2.1), (pp.1.2, pp.2.2))) ?_ ?_ ?_
  · intro pp hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpDP, hpH⟩ := hp
    rw [digitPairSet, Finset.mem_filter] at hpDP
    obtain ⟨hpProd, hpEq⟩ := hpDP
    rw [Finset.product_eq_sprod, Finset.mem_product] at hpProd
    obtain ⟨hp1, hp2⟩ := hpProd
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp1 hp2
    obtain ⟨ha1, hb1⟩ := hp1
    obtain ⟨ha2, hb2⟩ := hp2
    have hEq' : (pp.1.1 + pp.2.1) + q * h = r + q * (s + 1) := by
      rw [← hpH]
      calc
        (pp.1.1 + pp.2.1) + q * (pp.1.2 + pp.2.2) =
            (pp.1.1 + q * pp.1.2) + (pp.2.1 + q * pp.2.2) := by ring
        _ = r + q * (s + 1) := hpEq
    have hlow_eq : pp.1.1 + pp.2.1 = r + q * (s + 1 - h) := by
      have hmul : q * (s + 1 - h) = q * (s + 1) - q * h :=
        Nat.mul_sub_left_distrib q (s + 1) h
      have hqle : q * h ≤ q * (s + 1) := Nat.mul_le_mul_left q hh
      rw [hmul]
      omega
    have hLowMem : (pp.1.1, pp.2.1) ∈ Low := by
      change (pp.1.1, pp.2.1) ∈
        (((range q).product (range q)).filter
          (fun l : ℕ × ℕ => l.1 + l.2 = r + q * (s + 1 - h)))
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      simp only [Finset.mem_range]
      exact ⟨⟨ha1, ha2⟩, hlow_eq⟩
    have hHighMem : (pp.1.2, pp.2.2) ∈ High := by
      change (pp.1.2, pp.2.2) ∈
        ((B.product B).filter (fun b : ℕ × ℕ => b.1 + b.2 = h))
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      exact ⟨⟨hb1, hb2⟩, hpH⟩
    exact Finset.mem_product.mpr ⟨hLowMem, hHighMem⟩
  · intro p1 hp1 p2 hp2 hmap
    rcases p1 with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
    rcases p2 with ⟨⟨c1, d1⟩, ⟨c2, d2⟩⟩
    simp only [Prod.mk.injEq] at hmap
    obtain ⟨hac, hbd⟩ := hmap
    obtain ⟨hac1, hac2⟩ := hac
    obtain ⟨hbd1, hbd2⟩ := hbd
    ext <;> simp [hac1, hac2, hbd1, hbd2]
  · intro cell hcell
    rw [Finset.mem_product] at hcell
    obtain ⟨hlow, hhigh⟩ := hcell
    dsimp only [Low] at hlow
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_range] at hlow
    obtain ⟨⟨ha1, ha2⟩, hlow_sum⟩ := hlow
    dsimp only [High] at hhigh
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hhigh
    obtain ⟨⟨hb1, hb2⟩, hhigh_sum⟩ := hhigh
    refine ⟨((cell.1.1, cell.2.1), (cell.1.2, cell.2.2)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [digitPairSet, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.product_eq_sprod, Finset.mem_product]
          exact ⟨Finset.mem_product.mpr ⟨by simpa using ha1, hb1⟩,
            Finset.mem_product.mpr ⟨by simpa using ha2, hb2⟩⟩
        · change (cell.1.1 + q * cell.2.1) + (cell.1.2 + q * cell.2.2) =
            r + q * (s + 1)
          calc
            (cell.1.1 + q * cell.2.1) + (cell.1.2 + q * cell.2.2) =
                (cell.1.1 + cell.1.2) + q * (cell.2.1 + cell.2.2) := by ring
            _ = (r + q * (s + 1 - h)) + q * h := by rw [hlow_sum, hhigh_sum]
            _ = r + q * (s + 1) := by
              have hqh : q * (s + 1 - h) + q * h = q * (s + 1) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hh]
              omega
      · exact hhigh_sum
    · simp

/-- Two-block carry assembly: for target high part `s+1`, only the zero-carry
and one-carry low cells contribute. -/
theorem digitPairCount_carry_succ (q : ℕ) (B : Finset ℕ) (r s : ℕ) (hr : r < q) :
    digitPairCount q B (r + q * (s + 1)) =
      (r + 1) * sumRep (B : Set ℕ) (s + 1) +
        (q - 1 - r) * sumRep (B : Set ℕ) s := by
  classical
  let T := digitPairSet q B (r + q * (s + 1))
  change T.card = (r + 1) * sumRep (B : Set ℕ) (s + 1) +
    (q - 1 - r) * sumRep (B : Set ℕ) s
  have hmaps : (T : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo
      (fun pp => pp.1.2 + pp.2.2) (range (s + 2)) := by
    intro pp hp
    have hp' : pp ∈ T := by simpa using hp
    change pp ∈ digitPairSet q B (r + q * (s + 1)) at hp'
    rw [digitPairSet, Finset.mem_filter] at hp'
    obtain ⟨hpProd, hpEq⟩ := hp'
    rw [Finset.product_eq_sprod, Finset.mem_product] at hpProd
    obtain ⟨hp1, hp2⟩ := hpProd
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hp1 hp2
    obtain ⟨ha1, hb1⟩ := hp1
    obtain ⟨ha2, hb2⟩ := hp2
    simp only [Finset.mem_coe, Finset.mem_range]
    have hEq' : (pp.1.1 + pp.2.1) + q * (pp.1.2 + pp.2.2) =
        r + q * (s + 1) := by
      calc
        (pp.1.1 + pp.2.1) + q * (pp.1.2 + pp.2.2) =
            (pp.1.1 + q * pp.1.2) + (pp.2.1 + q * pp.2.2) := by ring
        _ = r + q * (s + 1) := hpEq
    by_contra hlt
    have hle : s + 2 ≤ pp.1.2 + pp.2.2 := by omega
    have hmul : q * (s + 2) ≤ q * (pp.1.2 + pp.2.2) :=
      Nat.mul_le_mul_left q hle
    have hq : q * (s + 2) = q * (s + 1) + q := by ring
    have hlow : 0 ≤ pp.1.1 + pp.2.1 := Nat.zero_le _
    omega
  let g : ℕ → ℕ := fun h =>
    sumRep (range q : Set ℕ) (r + q * (s + 1 - h)) * sumRep (B : Set ℕ) h
  have hsum : T.card = ∑ h ∈ range (s + 2), g h := by
    calc
      T.card = ∑ h ∈ range (s + 2),
          #(T.filter (fun pp => pp.1.2 + pp.2.2 = h)) :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ h ∈ range (s + 2), g h := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [Finset.mem_range] at hh
        dsimp only [g, T]
        rw [digitPair_fiber_card q B r s h (by omega)]
  have hzero : ∀ h, h < s → g h = 0 := by
    intro h hh
    dsimp only [g]
    have ht : 2 * q ≤ r + q * (s + 1 - h) := by
      have hge : 2 ≤ s + 1 - h := by omega
      have hmul : q * 2 ≤ q * (s + 1 - h) := Nat.mul_le_mul_left q hge
      have hq2 : q * 2 = 2 * q := by ring
      omega
    rw [sumRep_coe_finset_eq_filter, low_digit_count]
    have h1 : ¬ (r + q * (s + 1 - h) < q) := by omega
    have h2 : ¬ (r + q * (s + 1 - h) < 2 * q) := by omega
    rw [if_neg h1, if_neg h2, Nat.zero_mul]
  have hsplit : ∑ h ∈ range (s + 2), g h = g s + g (s + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : ∑ h ∈ range s, g h = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      rw [Finset.mem_range] at hh
      exact hzero h hh
    rw [hz, Nat.zero_add]
  have hs : g s = (q - 1 - r) * sumRep (B : Set ℕ) s := by
    dsimp only [g]
    have h1 : s + 1 - s = 1 := by omega
    rw [h1, Nat.mul_one]
    rw [sumRep_coe_finset_eq_filter, low_digit_count]
    have hlt1 : ¬ (r + q < q) := by omega
    have hlt2 : r + q < 2 * q := by omega
    rw [if_neg hlt1, if_pos hlt2]
    have hsub : 2 * q - 1 - (r + q) = q - 1 - r := by
      have h2q : 2 * q = q + q := by ring
      rw [h2q]
      omega
    rw [hsub]
  have hss : g (s + 1) = (r + 1) * sumRep (B : Set ℕ) (s + 1) := by
    dsimp only [g]
    have h1 : s + 1 - (s + 1) = 0 := by omega
    rw [h1, Nat.mul_zero, Nat.add_zero]
    rw [sumRep_coe_finset_eq_filter, low_digit_count, if_pos hr]
  rw [hsum, hsplit, hs, hss]
  ring

/-- The low/high digit split `a + q * b` with `a < q` is unique. -/
lemma concat_digit_unique (q : ℕ) (hq : 0 < q) {a1 a2 b1 b2 : ℕ}
    (ha1 : a1 < q) (ha2 : a2 < q)
    (h : a1 + q * b1 = a2 + q * b2) : a1 = a2 ∧ b1 = b2 := by
  have hmod : a1 = a2 := by
    have h' := congrArg (fun x => x % q) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at h'
    exact h'
  have hb : b1 = b2 := by
    rw [hmod] at h
    exact Nat.mul_left_cancel hq (Nat.add_left_cancel h)
  exact ⟨hmod, hb⟩

/-- The digit-pair count is the `sumRep` count of the actual concatenated set
`{a + q * b}`. -/
theorem sumRep_concat_eq_digitPairCount (q : ℕ) (B : Finset ℕ) (n : ℕ) (hq : 0 < q) :
    sumRep ((((range q).product B).image (fun p => p.1 + q * p.2)) : Set ℕ) n =
      digitPairCount q B n := by
  classical
  let A : Finset ℕ := ((range q).product B).image (fun p => p.1 + q * p.2)
  change sumRep (A : Set ℕ) n = (digitPairSet q B n).card
  rw [sumRep_coe_finset_eq_filter]
  refine (Finset.card_bij
    (fun pp _ => (pp.1.1 + q * pp.1.2, pp.2.1 + q * pp.2.2)) ?_ ?_ ?_).symm
  · intro pp hp
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    simp only [digitPairSet, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, hpEq⟩ := hp
    refine ⟨⟨?_, ?_⟩, hpEq⟩
    · exact Finset.mem_image.mpr ⟨(pp.1.1, pp.1.2),
        Finset.mem_product.mpr ⟨by simpa using ha1, hb1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(pp.2.1, pp.2.2),
        Finset.mem_product.mpr ⟨by simpa using ha2, hb2⟩, rfl⟩
  · intro p1 hp1 p2 hp2 hmap
    simp only [digitPairSet, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_range] at hp1 hp2
    obtain ⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, _⟩ := hp1
    obtain ⟨⟨⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩, _⟩ := hp2
    simp only [Prod.mk.injEq] at hmap
    obtain ⟨hfirst, hsecond⟩ := hmap
    obtain ⟨hac, hbd⟩ := concat_digit_unique q hq ha1 hc1 hfirst
    obtain ⟨hac2, hbd2⟩ := concat_digit_unique q hq ha2 hd1 hsecond
    ext <;> simp [hac, hbd, hac2, hbd2]
  · intro xy hxy
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hxy
    obtain ⟨⟨hxA, hyA⟩, hsum⟩ := hxy
    dsimp only [A] at hxA hyA
    rw [Finset.mem_image] at hxA hyA
    obtain ⟨⟨a1, b1⟩, hab1, hx_eq⟩ := hxA
    obtain ⟨⟨a2, b2⟩, hab2, hy_eq⟩ := hyA
    simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hab1 hab2
    obtain ⟨ha1, hb1⟩ := hab1
    obtain ⟨ha2, hb2⟩ := hab2
    refine ⟨((a1, b1), (a2, b2)), ?_, ?_⟩
    · rw [digitPairSet, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.product_eq_sprod, Finset.mem_product]
        exact ⟨Finset.mem_product.mpr ⟨by simpa using ha1, hb1⟩,
          Finset.mem_product.mpr ⟨by simpa using ha2, hb2⟩⟩
      · rw [hx_eq, hy_eq]
        exact hsum
    · ext
      · simpa using hx_eq
      · simpa using hy_eq

/-- Direct finite-window carry assembly for the concatenated set `{a + q*b}`:
the zero-carry and one-carry low cells multiply the high-set representation
counts. -/
theorem sumRep_concat_carry_succ (q : ℕ) (B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hr : r < q) :
    sumRep ((((range q).product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) =
      (r + 1) * sumRep (B : Set ℕ) (s + 1) +
        (q - 1 - r) * sumRep (B : Set ℕ) s := by
  rw [sumRep_concat_eq_digitPairCount q B _ hq,
    digitPairCount_carry_succ q B r s hr]

/-- The carry assembly in the natural form for any positive high part `s`. -/
theorem sumRep_concat_carry (q : ℕ) (B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hr : r < q) (hs : 0 < s) :
    sumRep ((((range q).product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * s) =
      (r + 1) * sumRep (B : Set ℕ) s +
        (q - 1 - r) * sumRep (B : Set ℕ) (s - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  rw [sumRep_concat_carry_succ q B r t hq hr]
  simp

/-- Sanity check: `q = 10`, high set `{0,1,2}`, target `23 = 3 + 10*2`
has `4*3 + 6*2 = 24` digit-pair representations. -/
example :
    sumRep ((((range 10).product ({0, 1, 2} : Finset ℕ)).image
      (fun p => p.1 + 10 * p.2)) : Set ℕ) 23 = 24 := by
  rw [sumRep_concat_carry_succ 10 {0, 1, 2} 3 1 (by norm_num) (by norm_num)]
  rw [sumRep_coe_finset_eq_filter, sumRep_coe_finset_eq_filter]
  decide

/-- Finite error transfer across one digit block: the representation error of
the concatenated set is bounded by the two weighted high-set errors. -/
theorem sumRep_concat_error (q : ℕ) (B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hr : r < q) (g : ℕ → ℝ) :
    |(((sumRep ((((range q).product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) : ℕ) : ℝ) -
      ((r + 1 : ℝ) * g (s + 1) + ((q - 1 - r : ℕ) : ℝ) * g s))| ≤
    (r + 1 : ℝ) * |((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)| +
      ((q - 1 - r : ℕ) : ℝ) * |((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s| := by
  rw [sumRep_concat_carry_succ q B r s hq hr]
  push_cast
  have h1 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) ≤ ((q - 1 - r : ℕ) : ℝ) := by positivity
  calc
    |((r : ℝ) + 1) * (sumRep (B : Set ℕ) (s + 1) : ℝ) +
        ((q - 1 - r : ℕ) : ℝ) * (sumRep (B : Set ℕ) s : ℝ) -
      (((r : ℝ) + 1) * g (s + 1) + ((q - 1 - r : ℕ) : ℝ) * g s)| =
        |((r : ℝ) + 1) * ((sumRep (B : Set ℕ) (s + 1) : ℝ) - g (s + 1)) +
          ((q - 1 - r : ℕ) : ℝ) * ((sumRep (B : Set ℕ) s : ℝ) - g s)| := by
      ring
    _ ≤ |((r : ℝ) + 1) * ((sumRep (B : Set ℕ) (s + 1) : ℝ) - g (s + 1))| +
        |((q - 1 - r : ℕ) : ℝ) * ((sumRep (B : Set ℕ) s : ℝ) - g s)| :=
      abs_add_le _ _
    _ = (r + 1 : ℝ) * |((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)| +
        ((q - 1 - r : ℕ) : ℝ) * |((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s| := by
      rw [abs_mul, abs_of_nonneg h1, abs_mul, abs_of_nonneg h2]

/- ## Sparse low-digit version: arbitrary `L ⊆ range q` -/

/-- Digit-pair set with an arbitrary low-digit set `L`. -/
noncomputable def digitPairSetLow (q : ℕ) (L B : Finset ℕ) (n : ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((L.product B).product (L.product B)).filter
    (fun pp => (pp.1.1 + q * pp.1.2) + (pp.2.1 + q * pp.2.2) = n)

/-- Number of ordered digit-pair representations with low digits in `L`. -/
noncomputable def digitPairCountLow (q : ℕ) (L B : Finset ℕ) (n : ℕ) : ℕ :=
  (digitPairSetLow q L B n).card

/-- If `L ⊆ range q`, no two low digits can sum to `2*q` or more. -/
lemma sumRep_eq_zero_of_two_q_le (q : ℕ) (L : Finset ℕ) (hL : L ⊆ range q)
    {t : ℕ} (ht : 2 * q ≤ t) :
    sumRep (L : Set ℕ) t = 0 := by
  classical
  rw [sumRep_coe_finset_eq_filter, Finset.card_eq_zero]
  rw [Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product, Finset.product_eq_sprod] at hp
  have h1 : p.1 < q := by
    have := hL hp.1
    simpa using this
  have h2 : p.2 < q := by
    have := hL hp.2
    simpa using this
  omega

/-- Fiber factorization for the sparse low-digit set `L`. -/
theorem digitPairLow_fiber_card (q : ℕ) (L B : Finset ℕ) (r s h : ℕ)
    (hh : h ≤ s + 1) :
    #((digitPairSetLow q L B (r + q * (s + 1))).filter
        (fun pp => pp.1.2 + pp.2.2 = h)) =
      sumRep (L : Set ℕ) (r + q * (s + 1 - h)) *
        sumRep (B : Set ℕ) h := by
  classical
  let Low : Finset (ℕ × ℕ) :=
    (L.product L).filter
      (fun l : ℕ × ℕ => l.1 + l.2 = r + q * (s + 1 - h))
  let High : Finset (ℕ × ℕ) :=
    (B.product B).filter (fun b : ℕ × ℕ => b.1 + b.2 = h)
  have hLow : Low.card = sumRep (L : Set ℕ) (r + q * (s + 1 - h)) := by
    rw [sumRep_coe_finset_eq_filter]
  have hHigh : High.card = sumRep (B : Set ℕ) h := by
    rw [sumRep_coe_finset_eq_filter]
  rw [← hLow, ← hHigh, ← Finset.card_product]
  refine Finset.card_bij
    (fun pp _ => ((pp.1.1, pp.2.1), (pp.1.2, pp.2.2))) ?_ ?_ ?_
  · intro pp hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpDP, hpH⟩ := hp
    change pp ∈ digitPairSetLow q L B (r + q * (s + 1)) at hpDP
    rw [digitPairSetLow, Finset.mem_filter] at hpDP
    obtain ⟨hpProd, hpEq⟩ := hpDP
    rw [Finset.product_eq_sprod, Finset.mem_product] at hpProd
    obtain ⟨hp1, hp2⟩ := hpProd
    rw [Finset.product_eq_sprod, Finset.mem_product] at hp1 hp2
    obtain ⟨ha1, hb1⟩ := hp1
    obtain ⟨ha2, hb2⟩ := hp2
    have hEq' : (pp.1.1 + pp.2.1) + q * h = r + q * (s + 1) := by
      rw [← hpH]
      calc
        (pp.1.1 + pp.2.1) + q * (pp.1.2 + pp.2.2) =
            (pp.1.1 + q * pp.1.2) + (pp.2.1 + q * pp.2.2) := by ring
        _ = r + q * (s + 1) := hpEq
    have hlow_eq : pp.1.1 + pp.2.1 = r + q * (s + 1 - h) := by
      have hmul : q * (s + 1 - h) = q * (s + 1) - q * h :=
        Nat.mul_sub_left_distrib q (s + 1) h
      have hqle : q * h ≤ q * (s + 1) := Nat.mul_le_mul_left q hh
      rw [hmul]
      omega
    have hLowMem : (pp.1.1, pp.2.1) ∈ Low := by
      change (pp.1.1, pp.2.1) ∈
        ((L.product L).filter
          (fun l : ℕ × ℕ => l.1 + l.2 = r + q * (s + 1 - h)))
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      exact ⟨⟨ha1, ha2⟩, hlow_eq⟩
    have hHighMem : (pp.1.2, pp.2.2) ∈ High := by
      change (pp.1.2, pp.2.2) ∈
        ((B.product B).filter (fun b : ℕ × ℕ => b.1 + b.2 = h))
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      exact ⟨⟨hb1, hb2⟩, hpH⟩
    exact Finset.mem_product.mpr ⟨hLowMem, hHighMem⟩
  · intro p1 hp1 p2 hp2 hmap
    rcases p1 with ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩
    rcases p2 with ⟨⟨c1, d1⟩, ⟨c2, d2⟩⟩
    simp only [Prod.mk.injEq] at hmap
    obtain ⟨hac, hbd⟩ := hmap
    obtain ⟨hac1, hac2⟩ := hac
    obtain ⟨hbd1, hbd2⟩ := hbd
    ext <;> simp [hac1, hac2, hbd1, hbd2]
  · intro cell hcell
    rw [Finset.mem_product] at hcell
    obtain ⟨hlow, hhigh⟩ := hcell
    dsimp only [Low] at hlow
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hlow
    obtain ⟨⟨ha1, ha2⟩, hlow_sum⟩ := hlow
    dsimp only [High] at hhigh
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hhigh
    obtain ⟨⟨hb1, hb2⟩, hhigh_sum⟩ := hhigh
    refine ⟨((cell.1.1, cell.2.1), (cell.1.2, cell.2.2)), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [digitPairSetLow, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.product_eq_sprod, Finset.mem_product]
          exact ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩,
            Finset.mem_product.mpr ⟨ha2, hb2⟩⟩
        · change (cell.1.1 + q * cell.2.1) + (cell.1.2 + q * cell.2.2) =
            r + q * (s + 1)
          calc
            (cell.1.1 + q * cell.2.1) + (cell.1.2 + q * cell.2.2) =
                (cell.1.1 + cell.1.2) + q * (cell.2.1 + cell.2.2) := by ring
            _ = (r + q * (s + 1 - h)) + q * h := by rw [hlow_sum, hhigh_sum]
            _ = r + q * (s + 1) := by
              have hqh : q * (s + 1 - h) + q * h = q * (s + 1) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hh]
              omega
      · exact hhigh_sum
    · simp

/-- Sparse-low assembly: only the zero-carry and one-carry low cells contribute,
with weights `sumRep L r` and `sumRep L (r+q)`. -/
theorem digitPairCountLow_carry_succ (q : ℕ) (L B : Finset ℕ) (r s : ℕ)
    (hL : L ⊆ range q) (hr : r < q) :
    digitPairCountLow q L B (r + q * (s + 1)) =
      sumRep (L : Set ℕ) r * sumRep (B : Set ℕ) (s + 1) +
        sumRep (L : Set ℕ) (r + q) * sumRep (B : Set ℕ) s := by
  classical
  let T := digitPairSetLow q L B (r + q * (s + 1))
  change T.card = sumRep (L : Set ℕ) r * sumRep (B : Set ℕ) (s + 1) +
    sumRep (L : Set ℕ) (r + q) * sumRep (B : Set ℕ) s
  have hmaps : (T : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo
      (fun pp => pp.1.2 + pp.2.2) (range (s + 2)) := by
    intro pp hp
    have hp' : pp ∈ T := by simpa using hp
    change pp ∈ digitPairSetLow q L B (r + q * (s + 1)) at hp'
    rw [digitPairSetLow, Finset.mem_filter] at hp'
    obtain ⟨hpProd, hpEq⟩ := hp'
    rw [Finset.product_eq_sprod, Finset.mem_product] at hpProd
    obtain ⟨hp1, hp2⟩ := hpProd
    rw [Finset.product_eq_sprod, Finset.mem_product] at hp1 hp2
    obtain ⟨ha1, hb1⟩ := hp1
    obtain ⟨ha2, hb2⟩ := hp2
    simp only [Finset.mem_coe, Finset.mem_range]
    have hEq' : (pp.1.1 + pp.2.1) + q * (pp.1.2 + pp.2.2) =
        r + q * (s + 1) := by
      calc
        (pp.1.1 + pp.2.1) + q * (pp.1.2 + pp.2.2) =
            (pp.1.1 + q * pp.1.2) + (pp.2.1 + q * pp.2.2) := by ring
        _ = r + q * (s + 1) := hpEq
    by_contra hlt
    have hle : s + 2 ≤ pp.1.2 + pp.2.2 := by omega
    have hmul : q * (s + 2) ≤ q * (pp.1.2 + pp.2.2) :=
      Nat.mul_le_mul_left q hle
    have hq : q * (s + 2) = q * (s + 1) + q := by ring
    have hlow : 0 ≤ pp.1.1 + pp.2.1 := Nat.zero_le _
    omega
  let g : ℕ → ℕ := fun h =>
    sumRep (L : Set ℕ) (r + q * (s + 1 - h)) * sumRep (B : Set ℕ) h
  have hsum : T.card = ∑ h ∈ range (s + 2), g h := by
    calc
      T.card = ∑ h ∈ range (s + 2),
          #(T.filter (fun pp => pp.1.2 + pp.2.2 = h)) :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ h ∈ range (s + 2), g h := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [Finset.mem_range] at hh
        dsimp only [g, T]
        rw [digitPairLow_fiber_card q L B r s h (by omega)]
  have hzero : ∀ h, h < s → g h = 0 := by
    intro h hh
    dsimp only [g]
    have ht : 2 * q ≤ r + q * (s + 1 - h) := by
      have hge : 2 ≤ s + 1 - h := by omega
      have hmul : q * 2 ≤ q * (s + 1 - h) := Nat.mul_le_mul_left q hge
      have hq2 : q * 2 = 2 * q := by ring
      omega
    rw [sumRep_eq_zero_of_two_q_le q L hL ht, Nat.zero_mul]
  have hsplit : ∑ h ∈ range (s + 2), g h = g s + g (s + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : ∑ h ∈ range s, g h = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      rw [Finset.mem_range] at hh
      exact hzero h hh
    rw [hz, Nat.zero_add]
  have hs : g s = sumRep (L : Set ℕ) (r + q) * sumRep (B : Set ℕ) s := by
    dsimp only [g]
    have h1 : s + 1 - s = 1 := by omega
    rw [h1, Nat.mul_one]
  have hss : g (s + 1) = sumRep (L : Set ℕ) r * sumRep (B : Set ℕ) (s + 1) := by
    dsimp only [g]
    have h1 : s + 1 - (s + 1) = 0 := by omega
    rw [h1, Nat.mul_zero, Nat.add_zero]
  rw [hsum, hsplit, hs, hss]
  ring

/-- Sparse-low conversion: digit-pair counts equal `sumRep` of the actual
concatenated set when `L ⊆ range q`. -/
theorem sumRep_concatLow_eq_digitPairCount (q : ℕ) (L B : Finset ℕ) (n : ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) :
    sumRep (((L.product B).image (fun p => p.1 + q * p.2)) : Set ℕ) n =
      digitPairCountLow q L B n := by
  classical
  let A : Finset ℕ := (L.product B).image (fun p => p.1 + q * p.2)
  change sumRep (A : Set ℕ) n = (digitPairSetLow q L B n).card
  rw [sumRep_coe_finset_eq_filter]
  refine (Finset.card_bij
    (fun pp _ => (pp.1.1 + q * pp.1.2, pp.2.1 + q * pp.2.2)) ?_ ?_ ?_).symm
  · intro pp hp
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    simp only [digitPairSetLow, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product] at hp
    obtain ⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, hpEq⟩ := hp
    refine ⟨⟨?_, ?_⟩, hpEq⟩
    · exact Finset.mem_image.mpr ⟨(pp.1.1, pp.1.2),
        Finset.mem_product.mpr ⟨ha1, hb1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(pp.2.1, pp.2.2),
        Finset.mem_product.mpr ⟨ha2, hb2⟩, rfl⟩
  · intro p1 hp1 p2 hp2 hmap
    simp only [digitPairSetLow, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product] at hp1 hp2
    obtain ⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, _⟩ := hp1
    obtain ⟨⟨⟨hc1, hd1⟩, ⟨hc2, hd2⟩⟩, _⟩ := hp2
    simp only [Prod.mk.injEq] at hmap
    obtain ⟨hfirst, hsecond⟩ := hmap
    have hq1 : p1.1.1 < q := by
      have := hL ha1
      simpa using this
    have hq2 : p2.1.1 < q := by
      have := hL hc1
      simpa using this
    have hq3 : p1.2.1 < q := by
      have := hL ha2
      simpa using this
    have hq4 : p2.2.1 < q := by
      have := hL hc2
      simpa using this
    obtain ⟨hac, hbd⟩ := concat_digit_unique q hq hq1 hq2 hfirst
    obtain ⟨hac2, hbd2⟩ := concat_digit_unique q hq hq3 hq4 hsecond
    ext <;> simp [hac, hbd, hac2, hbd2]
  · intro xy hxy
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hxy
    obtain ⟨⟨hxA, hyA⟩, hsum⟩ := hxy
    dsimp only [A] at hxA hyA
    rw [Finset.mem_image] at hxA hyA
    obtain ⟨⟨a1, b1⟩, hab1, hx_eq⟩ := hxA
    obtain ⟨⟨a2, b2⟩, hab2, hy_eq⟩ := hyA
    simp only [Finset.product_eq_sprod, Finset.mem_product] at hab1 hab2
    obtain ⟨ha1, hb1⟩ := hab1
    obtain ⟨ha2, hb2⟩ := hab2
    refine ⟨((a1, b1), (a2, b2)), ?_, ?_⟩
    · simp only [digitPairSetLow, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.product_eq_sprod, Finset.mem_product]
        exact ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩,
          Finset.mem_product.mpr ⟨ha2, hb2⟩⟩
      · rw [hx_eq, hy_eq]
        exact hsum
    · ext
      · simpa using hx_eq
      · simpa using hy_eq

/-- Direct sparse-low carry assembly for the concatenated set. -/
theorem sumRep_concatLow_carry_succ (q : ℕ) (L B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) (hr : r < q) :
    sumRep (((L.product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) =
      sumRep (L : Set ℕ) r * sumRep (B : Set ℕ) (s + 1) +
        sumRep (L : Set ℕ) (r + q) * sumRep (B : Set ℕ) s := by
  rw [sumRep_concatLow_eq_digitPairCount q L B _ hq hL,
    digitPairCountLow_carry_succ q L B r s hL hr]

/-- Weighted error recurrence for the sparse-low assembly. -/
theorem sumRep_concatLow_error (q : ℕ) (L B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) (hr : r < q) (g : ℕ → ℝ) :
    |(((sumRep (((L.product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) : ℕ) : ℝ) -
      ((sumRep (L : Set ℕ) r : ℝ) * g (s + 1) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * g s))| ≤
    (sumRep (L : Set ℕ) r : ℝ) *
        |((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)| +
      (sumRep (L : Set ℕ) (r + q) : ℝ) *
        |((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s| := by
  rw [sumRep_concatLow_carry_succ q L B r s hq hL hr]
  push_cast
  have h1 : (0 : ℝ) ≤ (sumRep (L : Set ℕ) r : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (sumRep (L : Set ℕ) (r + q) : ℝ) := by positivity
  calc
    |(sumRep (L : Set ℕ) r : ℝ) * (sumRep (B : Set ℕ) (s + 1) : ℝ) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * (sumRep (B : Set ℕ) s : ℝ) -
      ((sumRep (L : Set ℕ) r : ℝ) * g (s + 1) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * g s)| =
        |(sumRep (L : Set ℕ) r : ℝ) *
            ((sumRep (B : Set ℕ) (s + 1) : ℝ) - g (s + 1)) +
          (sumRep (L : Set ℕ) (r + q) : ℝ) *
            ((sumRep (B : Set ℕ) s : ℝ) - g s)| := by
      ring
    _ ≤ |(sumRep (L : Set ℕ) r : ℝ) *
          ((sumRep (B : Set ℕ) (s + 1) : ℝ) - g (s + 1))| +
        |(sumRep (L : Set ℕ) (r + q) : ℝ) *
          ((sumRep (B : Set ℕ) s : ℝ) - g s)| :=
      abs_add_le _ _
    _ = (sumRep (L : Set ℕ) r : ℝ) *
          |((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)| +
        (sumRep (L : Set ℕ) (r + q) : ℝ) *
          |((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s| := by
      rw [abs_mul, abs_of_nonneg h1, abs_mul, abs_of_nonneg h2]

/-- Exact signed error identity: the concatenated-set error is the two
weighted high-set errors, so sign cancellation is available. -/
theorem sumRep_concatLow_error_eq (q : ℕ) (L B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) (hr : r < q) (g : ℕ → ℝ) :
    (((sumRep (((L.product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) : ℕ) : ℝ) -
      ((sumRep (L : Set ℕ) r : ℝ) * g (s + 1) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * g s)) =
      (sumRep (L : Set ℕ) r : ℝ) *
          (((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) *
          (((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s) := by
  rw [sumRep_concatLow_carry_succ q L B r s hq hL hr]
  push_cast
  ring

/-- Contractivity: if the two low-cell weights sum to at most one, one digit
block does not increase an `ε` representation-error bound. -/
theorem sumRep_concatLow_error_bound (q : ℕ) (L B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) (hr : r < q) (g : ℕ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h1 : |((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)| ≤ ε)
    (h2 : |((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s| ≤ ε)
    (hW : (sumRep (L : Set ℕ) r : ℝ) +
      (sumRep (L : Set ℕ) (r + q) : ℝ) ≤ 1) :
    |(((sumRep (((L.product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) : ℕ) : ℝ) -
      ((sumRep (L : Set ℕ) r : ℝ) * g (s + 1) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * g s))| ≤ ε := by
  have herr := sumRep_concatLow_error q L B r s hq hL hr g
  have hw1 : (0 : ℝ) ≤ (sumRep (L : Set ℕ) r : ℝ) := by positivity
  have hw2 : (0 : ℝ) ≤ (sumRep (L : Set ℕ) (r + q) : ℝ) := by positivity
  calc
    _ ≤ (sumRep (L : Set ℕ) r : ℝ) *
          |((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)| +
        (sumRep (L : Set ℕ) (r + q) : ℝ) *
          |((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s| := herr
    _ ≤ (sumRep (L : Set ℕ) r : ℝ) * ε +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * ε := by
      gcongr
    _ = ((sumRep (L : Set ℕ) r : ℝ) +
        (sumRep (L : Set ℕ) (r + q) : ℝ)) * ε := by ring
    _ ≤ 1 * ε := by
      exact mul_le_mul_of_nonneg_right hW hε
    _ = ε := by ring

/-- Absolute contractivity fails for any low set with two distinct digits:
some residue has total cell weight at least two. -/
theorem no_absolute_contractivity_of_two_digits (q : ℕ) (L : Finset ℕ)
    (hL : L ⊆ range q) {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    ∃ r, r < q ∧ 2 ≤ sumRep (L : Set ℕ) r +
      sumRep (L : Set ℕ) (r + q) := by
  classical
  have haq : a < q := by
    have := hL ha
    simpa using this
  have hbq : b < q := by
    have := hL hb
    simpa using this
  have hpair : 2 ≤ sumRep (L : Set ℕ) (a + b) := by
    have hsub : ({(a, b), (b, a)} : Finset (ℕ × ℕ)) ⊆
        ((L.product L).filter (fun p : ℕ × ℕ => p.1 + p.2 = a + b)) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      rcases hp with rfl | rfl
      · exact ⟨⟨ha, hb⟩, rfl⟩
      · exact ⟨⟨hb, ha⟩, by omega⟩
    have hcard : ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card = 2 := by
      have hne : (a, b) ≠ (b, a) := by
        intro h
        exact hab (Prod.mk.inj h).1
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
    rw [sumRep_coe_finset_eq_filter]
    calc
      2 = _ := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  by_cases hlt : a + b < q
  · refine ⟨a + b, hlt, ?_⟩
    have hnonneg : 0 ≤ sumRep (L : Set ℕ) (a + b + q) := Nat.zero_le _
    omega
  · have hle : q ≤ a + b := by omega
    have hr : a + b - q < q := by omega
    refine ⟨a + b - q, hr, ?_⟩
    have hsum : a + b - q + q = a + b := by omega
    rw [hsum]
    have hnonneg : 0 ≤ sumRep (L : Set ℕ) (a + b - q) := Nat.zero_le _
    omega

/-- Alternating-error sufficient condition: equal weights and
`e (t+1) = -e t` cancel the signed two-term error exactly. -/
theorem alternating_error_cancellation (e : ℕ → ℝ)
    (he : ∀ t, e (t + 1) = -e t) (w : ℝ) (s : ℕ) :
    w * e (s + 1) + w * e s = 0 := by
  rw [he s]
  ring

/-- One-block exact cancellation at a single target: equal low weights and
opposite high errors make the signed error vanish. -/
theorem sumRep_concatLow_cancel_at (q : ℕ) (L B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) (hr : r < q) (g : ℕ → ℝ)
    (hw : sumRep (L : Set ℕ) r = sumRep (L : Set ℕ) (r + q))
    (he : ((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1) =
      -(((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s)) :
    ((sumRep (((L.product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) : ℕ) : ℝ) =
      (sumRep (L : Set ℕ) r : ℝ) * g (s + 1) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * g s := by
  have h := sumRep_concatLow_error_eq q L B r s hq hL hr g
  have hw' : (sumRep (L : Set ℕ) r : ℝ) =
      (sumRep (L : Set ℕ) (r + q) : ℝ) := by
    exact_mod_cast hw
  have he' : (((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)) +
      (((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s) = 0 := by
    linarith
  have hzero :
      (sumRep (L : Set ℕ) r : ℝ) *
          (((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) *
          (((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s) = 0 := by
    rw [hw']
    calc
      (sumRep (L : Set ℕ) (r + q) : ℝ) *
            (((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)) +
          (sumRep (L : Set ℕ) (r + q) : ℝ) *
            (((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s) =
          (sumRep (L : Set ℕ) (r + q) : ℝ) *
            ((((sumRep (B : Set ℕ) (s + 1) : ℕ) : ℝ) - g (s + 1)) +
              (((sumRep (B : Set ℕ) s : ℕ) : ℝ) - g s)) := by ring
      _ = 0 := by rw [he', mul_zero]
  rw [hzero] at h
  linarith

/-- Zero errors are preserved by any further digit block. -/
theorem sumRep_concatLow_zero_error (q : ℕ) (L B : Finset ℕ) (r s : ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) (hr : r < q) (g : ℕ → ℝ)
    (hzero : ∀ t, ((sumRep (B : Set ℕ) t : ℕ) : ℝ) = g t) :
    ((sumRep (((L.product B).image (fun p => p.1 + q * p.2)) : Set ℕ)
        (r + q * (s + 1)) : ℕ) : ℝ) =
      (sumRep (L : Set ℕ) r : ℝ) * g (s + 1) +
        (sumRep (L : Set ℕ) (r + q) : ℝ) * g s := by
  have h := sumRep_concatLow_error_eq q L B r s hq hL hr g
  have h1 := hzero (s + 1)
  have h2 := hzero s
  rw [h1, h2] at h
  simp only [sub_self, mul_zero, add_zero] at h
  exact sub_eq_zero.mp h

/-- Two-scale cancellation example: `L = {0,1}`, `q = 2`, `B = {0}`, target
`2`.  The signed error cancels to `0` while the absolute weighted error is `2`. -/
example :
    let A : Finset ℕ :=
      (({0, 1} : Finset ℕ).product ({0} : Finset ℕ)).image
        (fun p => p.1 + 2 * p.2)
    let g : ℕ → ℝ := fun t => if t = 0 then 0 else if t = 1 then 1 else 0
    ((sumRep (A : Set ℕ) 2 : ℕ) : ℝ) = 1 ∧
      (2 : ℝ) = (sumRep (({0, 1} : Finset ℕ) : Set ℕ) 0 : ℝ) *
          |((sumRep (({0} : Finset ℕ) : Set ℕ) 1 : ℕ) : ℝ) - g 1| +
        (sumRep (({0, 1} : Finset ℕ) : Set ℕ) 2 : ℝ) *
          |((sumRep (({0} : Finset ℕ) : Set ℕ) 0 : ℕ) : ℝ) - g 0| := by
  dsimp only
  have hL0 : sumRep (({0, 1} : Finset ℕ) : Set ℕ) 0 = 1 := by
    rw [sumRep_coe_finset_eq_filter]; decide
  have hL2 : sumRep (({0, 1} : Finset ℕ) : Set ℕ) 2 = 1 := by
    rw [sumRep_coe_finset_eq_filter]; decide
  have hB0 : sumRep (({0} : Finset ℕ) : Set ℕ) 0 = 1 := by
    rw [sumRep_coe_finset_eq_filter]; decide
  have hB1 : sumRep (({0} : Finset ℕ) : Set ℕ) 1 = 0 := by
    rw [sumRep_coe_finset_eq_filter]; decide
  constructor
  · have h := sumRep_concatLow_cancel_at (q := 2) (L := {0, 1}) (B := {0})
        (r := 0) (s := 0) (by norm_num) (by decide) (by norm_num)
        (fun t => if t = 0 then 0 else if t = 1 then 1 else 0)
        (by rw [hL0, hL2])
        (by rw [hB1, hB0]; norm_num)
    rw [hL0, hL2] at h
    norm_num at h ⊢
    exact h
  · rw [hL0, hL2, hB0, hB1]
    norm_num

/-- The concatenated set `{a + q*b : a ∈ L, b ∈ B}`. -/
noncomputable def concatLow (q : ℕ) (L B : Finset ℕ) : Finset ℕ :=
  (L.product B).image (fun p => p.1 + q * p.2)

/-- Uniform alternating condition: if the low weights are equal at every
residue and the high errors alternate everywhere, one block zeroes the error
at every target. -/
theorem one_block_zero_error_of_alternating (q : ℕ) (L B : Finset ℕ)
    (hq : 0 < q) (hL : L ⊆ range q) (g : ℕ → ℝ)
    (hw : ∀ r, r < q → sumRep (L : Set ℕ) r =
      sumRep (L : Set ℕ) (r + q))
    (halt : ∀ t, (((sumRep (B : Set ℕ) (t + 1) : ℕ) : ℝ) - g (t + 1)) =
      -(((sumRep (B : Set ℕ) t : ℕ) : ℝ) - g t)) :
    ∀ r s, r < q →
      ((sumRep (concatLow q L B) (r + q * (s + 1)) : ℕ) : ℝ) =
        (sumRep (L : Set ℕ) r : ℝ) * g (s + 1) +
          (sumRep (L : Set ℕ) (r + q) : ℝ) * g s := by
  intro r s hr
  exact sumRep_concatLow_cancel_at q L B r s hq hL hr g (hw r hr) (halt s)

/-- Once the error is identically zero, any further digit block preserves it.
This is the K-block induction step after one alternating-cancellation block. -/
theorem two_block_zero_error (q1 : ℕ) (L1 B : Finset ℕ)
    (q2 : ℕ) (L2 : Finset ℕ) (r s : ℕ)
    (hq2 : 0 < q2) (hL2 : L2 ⊆ range q2) (hr : r < q2)
    (g1 : ℕ → ℝ)
    (hzero1 : ∀ t, ((sumRep (concatLow q1 L1 B) t : ℕ) : ℝ) = g1 t) :
    ((sumRep (concatLow q2 L2 (concatLow q1 L1 B)) (r + q2 * (s + 1)) : ℕ) : ℝ) =
      (sumRep (L2 : Set ℕ) r : ℝ) * g1 (s + 1) +
        (sumRep (L2 : Set ℕ) (r + q2) : ℝ) * g1 s :=
  sumRep_concatLow_zero_error q2 L2 (concatLow q1 L1 B) r s hq2 hL2 hr g1 hzero1

/- ## Status of the gap (checked finite reductions, open analytic input)

`H1` is already proved in `proofs/Erdos66.erdos_66.R1.H1.lean` (merged).
`R1.main : H1 → H2 → target` is built.  We now have two checked sufficient
inputs for `H2`:

* `H2c → H2` for the greedy rounding (second difference of the fractional-part
  autocorrelation);
* `H2t → H2` for the time-varying threshold rounding
  `E (i+1) = E i - p i + 1_{E i - p i < c i}`, `-1 ≤ c i ≤ 0`.

`H2t` is genuinely non-greedy: a constant threshold is equivalent to greedy
(shifting `E` by one shifts the threshold), but a varying `c i` changes the
carry times while keeping `E` in `[-1,1]`.

The digit-concatenation core is checked.  `low_digit_carry_zero` and
`low_digit_carry_one` count the zero-carry and one-carry low-digit cells
`r + 1` and `q - 1 - r` for low digits in `range q`; `low_digit_count` gives
the full zero/one/none cell formula.  `digitPair_fiber_card` factors a fiber
of fixed high-digit sum into independent low and high cells, and the finite
two-block assembly is

  `digitPairCount_carry_succ`:
    `digitPairCount q B (r + q*(s+1)) =
       (r+1) * sumRep B (s+1) + (q-1-r) * sumRep B s`.

The remaining conversion is from digit-pair counts to `sumRep` of the actual
concatenated set; it needs the low/high split uniqueness.  That is also
checked: `concat_digit_unique`, `sumRep_concat_eq_digitPairCount`, and the
direct assembly

  `sumRep_concat_carry_succ`:
    `sumRep {a + q*b} (r + q*(s+1)) =
       (r+1) * sumRep B (s+1) + (q-1-r) * sumRep B s`,

  `sumRep_concat_carry` (for `0 < s`):
    `sumRep {a + q*b} (r + q*s) =
       (r+1) * sumRep B s + (q-1-r) * sumRep B (s-1)`.

`sumRep_concat_error` is the corresponding finite error recurrence: the
concatenated-set error is at most the two weighted high-set errors.  An
infinite multi-scale iteration would need to control this recurrence together
with the density calibration; that remains the gap.

The sparse-low version is the usable one for a log-density construction: for
`L ⊆ range q`,

  `sumRep_concatLow_carry_succ`:
    `sumRep {a + q*b : a ∈ L, b ∈ B} (r + q*(s+1)) =
       sumRep L r * sumRep B (s+1) +
       sumRep L (r+q) * sumRep B s`.

The low factors `sumRep L r` and `sumRep L (r+q)` are the tunable cell
weights.  `sumRep_concatLow_error_eq` is the exact signed error identity:
the error is the two weighted high-set errors, so cancellation is available.
`sumRep_concatLow_error` is the absolute-value bound, and
`sumRep_concatLow_error_bound` proves the finite error budget:

  if `sumRep L r + sumRep L (r+q) ≤ 1` for the relevant residues,
  then one block does not increase an `ε` error bound.

So the exact finite condition for an `o(log n)` accumulated error is: choose
low sets `L_k` whose cell-weight sums are uniformly `≤ 1 + o(1)` and whose
transfer bias is `o(log n)`; iterating the blocks then keeps the error
`o(log n)`.  The remaining work is the multi-scale construction of such `L_k`
and the bias estimate, not the carry identity.

The absolute-value condition is formally impossible for low sets with at
least two digits: `no_absolute_contractivity_of_two_digits` proves that some
residue always has total weight at least two.  The signed route has a checked
cancellation mechanism:

* `alternating_error_cancellation`: equal weights and `e (t+1) = -e t`
  cancel the two-term error exactly;
* `sumRep_concatLow_cancel_at`: the same cancellation at one concrete target;
* `one_block_zero_error_of_alternating`: if the equal-weight and alternating
  conditions hold uniformly, one block makes the error zero at every target;
* `two_block_zero_error`: once the error is zero, any further block preserves
  it, which is the finite K-block induction step.

A concrete two-scale example with `q = 2`, `L = {0,1}`, `B = {0}` and target
`2` has signed error `0` while the absolute weighted error is `2`; it is
checked by `decide`/`norm_num` in the file.

The remaining gap is the infinite multi-scale iteration of this finite step
with the density and carry control required by the brief, not the finite
carry identity itself.

Numerical evaluation of the proved identities, `N = 2 * 10^5`, `a = 1`, maximum
of `|sumConv d d n| / log n` over the ranges 10-100, 100-1000, 1000-10000,
10000-100000, 100000-200000:

  greedy (c = -1)                 1.51, 2.71, 3.13, 3.45, 3.98
  iid thresholds, amp 0.1-1.0     best 3.29, mean 3.5-3.8 (5 trials per amp)
  piecewise blocks, L >= 500      best 3.45, typical 3.6-4.2
  piecewise blocks, L = 20-100    12-15 (much worse)
  alternating -1 / -0.5           2.56, 5.22, 6.81, 8.30, 7.48
  sin period 100                  1.27, 2.45, 2.96, 5.99, 7.83
  rotation thresholds             2.3-2.8, 4-8, 9-15, 19-30, 24-35

So simple non-greedy threshold sequences do not make the normalized
convolution vanish either; random and long-block thresholds reduce the
constant only modestly, and the plateau remains around 3.5.  This is evidence,
not a proof.  The exact remaining analytic gap is `H2t` (or another
construction), and no claim about the target itself is made here.

A rigorous negative result (a lower bound on `limsup |second difference|/log n`
for the greedy rounding) was not obtained.  The usual energy/Parseval argument
does not apply: the coefficients here are those of a Cauchy square `D(z)^2`,
not an autocorrelation `D(z)D(1/z)`, so `sum_n (d*d n)^2` is not `(sum d_i^2)^2`.
The negative subgoal remains open and is recorded as such.
-/

end Erdos66Scratch
