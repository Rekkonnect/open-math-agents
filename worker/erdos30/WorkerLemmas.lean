import FormalConjectures.ErdosProblems.«30»
import FormalConjectures.ErdosProblems.«44»
import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1

/-!
# Erdos 30 O(1): checked worker lemmas

This file is exploration toward `Erdos30.erdos_30.variants.O_one`.
It records the backward decomposition of the `=O(1)` target into explicit
upper and lower integer bounds, the forward consequences of those bounds,
and two checked known partial upper bounds.
No proof of the target is claimed here.
-/

open Filter
open scoped Asymptotics

namespace OMA.Erdos30OOne

/-- The exact target predicate, as a named `Prop`. -/
def Target : Prop :=
  (fun N : ℕ => (Erdos30.h N : ℝ) - Real.sqrt (N : ℝ)) =O[atTop] fun _ => (1 : ℝ)

/-- Uniform upper `O(1)` bound for `h`. -/
def UpperO1 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, Erdos30.h N ≤ Nat.sqrt N + C

/-- Uniform lower `O(1)` bound for `h`. -/
def LowerO1 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, Nat.sqrt N ≤ Erdos30.h N + C

/-- Two-sided bound on the square subsequence. -/
def SquareBound : Prop :=
  ∃ k : ℕ, ∀ m : ℕ, Erdos30.h (m ^ 2) ≤ m + k ∧ m ≤ Erdos30.h (m ^ 2) + k

/-- Upper bound only on the square subsequence. -/
def SquareUpper : Prop :=
  ∃ k : ℕ, ∀ m : ℕ, Erdos30.h (m ^ 2) ≤ m + k

/-- Lower bound only on the square subsequence. -/
def SquareLower : Prop :=
  ∃ k : ℕ, ∀ m : ℕ, m ≤ Erdos30.h (m ^ 2) + k

theorem h_mono : Monotone Erdos30.h :=
  OMA.R_Erdos30_erdos_30_variants_O_one_R1.h_monotone

theorem h_le (N : ℕ) : Erdos30.h N ≤ N :=
  OMA.R_Erdos30_erdos_30_variants_O_one_R1.h_le_length N

theorem fits_iff_le_h (N m : ℕ) :
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = m) ↔
      m ≤ Erdos30.h N :=
  OMA.R_Erdos30_erdos_30_variants_O_one_R1.fits_iff_le_h N m

/-- A maximal Sidon subset of `[1,N]` exists and has cardinality `h N`. -/
theorem exists_max_sidon (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = Erdos30.h N :=
  (fits_iff_le_h N (Erdos30.h N)).2 le_rfl

/-- `h 0 = 0`. -/
theorem h_zero : Erdos30.h 0 = 0 := by
  have := h_le 0
  omega

/-- For `N ≥ 1`, `h N ≥ 1` (the singleton `{1}`). -/
theorem one_le_h (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Erdos30.h N := by
  refine (fits_iff_le_h N 1).1 ⟨{1}, ?_, ?_, by simp⟩
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  · decide

/-- The target is exactly an eventual absolute-value bound. -/
theorem target_iff_eventually_abs :
    Target ↔ ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |(Erdos30.h N : ℝ) - Real.sqrt (N : ℝ)| ≤ C := by
  rw [Target, Asymptotics.isBigO_iff]
  simp only [Real.norm_eq_abs, norm_one, mul_one]

/-- An absolute-value bound for every `N` gives the target. -/
theorem target_of_abs_bound
    (h : ∃ C : ℝ, ∀ N : ℕ, |(Erdos30.h N : ℝ) - Real.sqrt (N : ℝ)| ≤ C) : Target :=
  target_iff_eventually_abs.2 (by
    obtain ⟨C, hC⟩ := h
    exact ⟨C, Eventually.of_forall hC⟩)

/-- The target is equivalent to the square-subsequence bound (restatement of the
checked reduction lemma in `O_one.R1`). -/
theorem target_iff_squareBound : Target ↔ SquareBound :=
  OMA.R_Erdos30_erdos_30_variants_O_one_R1.bounded_error_at_squares_iff

/-- A two-sided square bound is exactly the conjunction of the upper and lower
square bounds, after taking the maximum of the two constants. -/
theorem squareBound_iff_upper_lower : SquareBound ↔ SquareUpper ∧ SquareLower := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨k, fun m => (hk m).1⟩, ⟨k, fun m => (hk m).2⟩⟩
  · rintro ⟨⟨ku, hu⟩, ⟨kl, hl⟩⟩
    refine ⟨max ku kl, fun m => ⟨?_, ?_⟩⟩
    · exact (hu m).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
    · exact (hl m).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)

/-- The all-`N` integer upper bound is equivalent to its square subsequence. -/
theorem upperO1_iff_squareUpper : UpperO1 ↔ SquareUpper := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun m => ?_⟩
    have hm : Nat.sqrt (m ^ 2) = m := by rw [pow_two, Nat.sqrt_eq]
    calc Erdos30.h (m ^ 2) ≤ Nat.sqrt (m ^ 2) + C := hC (m ^ 2)
      _ = m + C := by rw [hm]
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, fun N => ?_⟩
    have hN : N ≤ (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N |>.le
    calc Erdos30.h N ≤ Erdos30.h ((Nat.sqrt N + 1) ^ 2) := h_mono hN
      _ ≤ Nat.sqrt N + 1 + k := hk (Nat.sqrt N + 1)
      _ = Nat.sqrt N + (k + 1) := by omega

/-- The all-`N` integer lower bound is equivalent to its square subsequence. -/
theorem lowerO1_iff_squareLower : LowerO1 ↔ SquareLower := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun m => ?_⟩
    have hm : Nat.sqrt (m ^ 2) = m := by rw [pow_two, Nat.sqrt_eq]
    calc m = Nat.sqrt (m ^ 2) := hm.symm
      _ ≤ Erdos30.h (m ^ 2) + C := hC (m ^ 2)
  · rintro ⟨k, hk⟩
    refine ⟨k, fun N => ?_⟩
    have hsq : Nat.sqrt N ^ 2 ≤ N := Nat.sqrt_le' N
    have hmono : Erdos30.h (Nat.sqrt N ^ 2) ≤ Erdos30.h N := h_mono hsq
    have h : Nat.sqrt N ≤ Erdos30.h (Nat.sqrt N ^ 2) + k := hk (Nat.sqrt N)
    omega

/-- The target is exactly the conjunction of the one-sided `O(1)` bounds. -/
theorem target_iff_upper_lower : Target ↔ UpperO1 ∧ LowerO1 := by
  rw [target_iff_squareBound, squareBound_iff_upper_lower]
  exact ⟨fun ⟨hu, hl⟩ => ⟨upperO1_iff_squareUpper.2 hu, lowerO1_iff_squareLower.2 hl⟩,
    fun ⟨hu, hl⟩ => ⟨upperO1_iff_squareUpper.1 hu, lowerO1_iff_squareLower.1 hl⟩⟩

/-- The target follows from the two one-sided `O(1)` bounds. -/
theorem target_of_upper_lower (hu : UpperO1) (hl : LowerO1) : Target :=
  target_iff_upper_lower.2 ⟨hu, hl⟩

theorem target_implies_upperO1 (h : Target) : UpperO1 :=
  (target_iff_upper_lower.1 h).1

theorem target_implies_lowerO1 (h : Target) : LowerO1 :=
  (target_iff_upper_lower.1 h).2

/-- The integer upper bound, in real form. -/
theorem upperO1_implies_real_upper (hu : UpperO1) :
    ∃ C : ℝ, ∀ N : ℕ, (Erdos30.h N : ℝ) ≤ Real.sqrt (N : ℝ) + C := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨C, fun N => ?_⟩
  have h1 : (Erdos30.h N : ℝ) ≤ (Nat.sqrt N : ℝ) + C := by exact_mod_cast hC N
  have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  linarith

/-- The integer lower bound implies Singer's weak lower bound. -/
theorem lowerO1_implies_singer (hl : LowerO1) :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (1 - ε) * Real.sqrt (N : ℝ) ≤ (Erdos30.h N : ℝ) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hl
  filter_upwards [eventually_ge_atTop (Nat.ceil ((((C : ℝ) + 1) / ε) ^ 2))] with N hN
  have hNbig : (((C : ℝ) + 1) / ε) ^ 2 ≤ (N : ℝ) := by
    have hceil : (((C : ℝ) + 1) / ε) ^ 2 ≤
        (Nat.ceil ((((C : ℝ) + 1) / ε) ^ 2) : ℝ) := Nat.le_ceil _
    exact hceil.trans (by exact_mod_cast hN)
  have hsqrt_ge : ((C : ℝ) + 1) / ε ≤ Real.sqrt (N : ℝ) := by
    calc ((C : ℝ) + 1) / ε = Real.sqrt ((((C : ℝ) + 1) / ε) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNbig
  have hC1 : (C : ℝ) + 1 ≤ ε * Real.sqrt (N : ℝ) := by
    calc (C : ℝ) + 1 = ε * (((C : ℝ) + 1) / ε) := (mul_div_cancel₀ _ hε.ne').symm
      _ ≤ ε * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_left hsqrt_ge hε.le
  have hnat : (Nat.sqrt N : ℝ) ≤ (Erdos30.h N : ℝ) + C := by exact_mod_cast hC N
  have hs : Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 :=
    (Real.real_sqrt_lt_nat_sqrt_succ (a := N)).le
  have hlow : Real.sqrt (N : ℝ) ≤ (Erdos30.h N : ℝ) + (C : ℝ) + 1 := by linarith
  have : Real.sqrt (N : ℝ) ≤ (Erdos30.h N : ℝ) + ε * Real.sqrt (N : ℝ) := by linarith
  nlinarith

/-- The weak Lindström counting bound, from the proved textbook counting lemma. -/
theorem h_lindstrom_weak (N : ℕ) :
    Erdos30.h N ≤ Nat.sqrt (2 * N) + 1 := by
  obtain ⟨A, hA, hS, hcard⟩ := exists_max_sidon N
  have hrange : A ⊆ Finset.range (N + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have := Finset.mem_Icc.mp (hA hx)
    omega
  have h := Erdos30.erdos_30.variants.lindstrom_weak A N hS hrange
  simpa [hcard] using h

/-- The fully proved `2√N` upper bound from the repository's Erdos 44 file. -/
theorem h_upper_two_sqrt (N : ℕ) (hN : 1 ≤ N) :
    (Erdos30.h N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  simpa [Erdos30.h] using Erdos44.maxSidonSubsetCard_icc_bound N hN

/-- The target is exactly boundedness of the error on the square subsequence. -/
theorem target_iff_square_error_bounded :
    Target ↔ ∃ C : ℝ, ∀ m : ℕ, |(Erdos30.h (m ^ 2) : ℝ) - (m : ℝ)| ≤ C := by
  rw [target_iff_squareBound]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun m => ?_⟩
    have h1 : (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + k := by exact_mod_cast (hk m).1
    have h2 : (m : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) + k := by exact_mod_cast (hk m).2
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨C, hC⟩
    have hCnonneg : 0 ≤ C := by
      simpa [h_zero] using hC 0
    refine ⟨Nat.ceil C, fun m => ?_⟩
    have hle := abs_le.mp (hC m)
    constructor
    · have hreal : (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + C := by linarith [hle.2]
      have hc : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have : (Erdos30.h (m ^ 2) : ℝ) ≤ ((m + Nat.ceil C : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have hreal : (m : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) + C := by linarith [hle.1]
      have hc : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have : (m : ℝ) ≤ ((Erdos30.h (m ^ 2) + Nat.ceil C : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this

/-- For `m + 1` prime, Ruzsa's construction gives `m ≤ h (m^2 + m)`. -/
theorem h_of_prime_succ (m : ℕ) (hp : (m + 1).Prime) :
    m ≤ Erdos30.h (m ^ 2 + m) := by
  obtain ⟨A, hA, hS, hcard⟩ :=
    OMA.R_Erdos30_erdos_30_variants_O_one_R1.fits_before_prime m hp
  exact (fits_iff_le_h (m ^ 2 + m) m).1 ⟨A, hA, hS, hcard⟩
end OMA.Erdos30OOne

#print axioms OMA.Erdos30OOne.target_iff_upper_lower
#print axioms OMA.Erdos30OOne.target_of_upper_lower
#print axioms OMA.Erdos30OOne.target_implies_upperO1
#print axioms OMA.Erdos30OOne.target_implies_lowerO1
#print axioms OMA.Erdos30OOne.lowerO1_implies_singer
#print axioms OMA.Erdos30OOne.h_lindstrom_weak
#print axioms OMA.Erdos30OOne.h_upper_two_sqrt

example (hu : OMA.Erdos30OOne.UpperO1) (hl : OMA.Erdos30OOne.LowerO1) :
    type_of% @Erdos30.erdos_30.variants.O_one :=
  OMA.Erdos30OOne.target_of_upper_lower hu hl

#print axioms OMA.Erdos30OOne.target_iff_square_error_bounded
#print axioms OMA.Erdos30OOne.h_of_prime_succ
#check OMA.Erdos30OOne.target_iff_square_error_bounded
#check OMA.Erdos30OOne.h_of_prime_succ