import Theta33Copy
import Upper

/-! The exponent of `θ(3,3)` is exactly `4/3`, hence rational. -/

open SimpleGraph Filter Asymptotics
open scoped Classical Topology

namespace Theta33

noncomputable section

/-- The lower bound `n^4 ≤ 16^4 ex(n, θ(3,3))^3`, from the hexagon lower bound
and `C₆ ⊑ θ(3,3)`. -/
theorem theta33_lower_cubic (n : ℕ) (hn : 16 ≤ n) :
    n ^ 4 ≤ 16 ^ 4 * (extremalNumber n theta33) ^ 3 :=
  E713WengerInterpolation.graph_lower_bertrand theta33 theta33_C6 n hn

/-- If `n^b` is eventually bounded by a constant times `n^a`, then `b ≤ a`. -/
theorem exponent_le_of_bounded_ratio {a b C : ℝ}
    (bounded : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ C * (n : ℝ) ^ b) : a ≤ b := by
  by_contra h
  push Not at h
  have hsub : 0 < a - b := sub_pos.mpr h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop hsub).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hn1, hbound, hlarge⟩ :=
    (hpos.and (bounded.and (ht.eventually_gt_atTop (max C 0)))).exists
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1)
  have hden : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn0 b
  have hdiv : (n : ℝ) ^ (a - b) ≤ C := by
    have h1 := (div_le_iff₀ hden).mpr hbound
    rwa [← Real.rpow_sub hn0] at h1
  have hC : C ≤ max C 0 := le_max_left _ _
  linarith

/-- If `f =O n^a` then `f` is bounded by a multiple of `n^a` eventually. -/
theorem eventually_le_of_isBigO {f : ℕ → ℝ} {a : ℝ}
    (h : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ a)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ a := by
  rw [Asymptotics.isBigO_iff] at h
  rcases h with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
  exact (le_abs_self (f n)).trans hn

/-- `ex(n, θ(3,3))` is `O(n^(4/3))`. -/
theorem theta33_isBigO_rpow :
    (fun n : ℕ => (extremalNumber n theta33 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n theta33 : ℝ) ^ 3 ≤ (8000 : ℝ) * (n : ℝ) ^ 4 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := theta33_upper_cubic n hn
    exact_mod_cast h
  have hroot : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n theta33 : ℝ) ≤ (8000 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
    filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hex0 : (0 : ℝ) ≤ (extremalNumber n theta33 : ℝ) := by positivity
    have h1 : (((extremalNumber n theta33 : ℝ) ^ 3)) ^ (1 / 3 : ℝ) =
        (extremalNumber n theta33 : ℝ) := by
      rw [← Real.rpow_natCast (extremalNumber n theta33 : ℝ) 3, ← Real.rpow_mul hex0]
      norm_num
    have h2 : ((8000 : ℝ) * (n : ℝ) ^ 4) ^ (1 / 3 : ℝ) =
        (8000 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn0]
      norm_num
    have hrpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [h1, h2] at hrpow
  exact IsBigO.of_bound _ (by
    filter_upwards [hroot] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hn)

/-- `n^(4/3)` is `O(ex(n, θ(3,3)))`. -/
theorem theta33_rpow_isBigO :
    (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) =O[atTop]
      (fun n : ℕ => (extremalNumber n theta33 : ℝ)) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ 4 * (extremalNumber n theta33 : ℝ) ^ 3 := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have h := theta33_lower_cubic n hn
    exact_mod_cast h
  have hroot : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (4 / 3 : ℝ) ≤ (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n theta33 : ℝ) := by
    filter_upwards [hbound] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hex0 : (0 : ℝ) ≤ (extremalNumber n theta33 : ℝ) := by positivity
    have h1 : ((n : ℝ) ^ 4) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn0]
      norm_num
    have h2 : ((16 : ℝ) ^ 4 * (extremalNumber n theta33 : ℝ) ^ 3) ^ (1 / 3 : ℝ) =
        (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n theta33 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      · rw [← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      · rw [← Real.rpow_natCast (extremalNumber n theta33 : ℝ) 3, ← Real.rpow_mul hex0]
        norm_num
    have hrpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [h1, h2] at hrpow
  exact IsBigO.of_bound _ (by
    filter_upwards [hroot] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (by positivity)]
    exact hn)

/-- Family version: every graph `G` with `C₆ ⊆ G ⊆ θ(3,3)` has exponent `4/3`.
This covers `θ(3,3)` itself and all its connected subgraphs that retain a
hexagon (for example `θ(3,3)` with any one path edge deleted). -/
theorem subgraph_theta33_rational {q : ℕ} {G : SimpleGraph (Fin q)}
    (hC6 : cycleGraph 6 ⊑ G) (hsub : G ⊑ theta33)
    {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hG : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hO : (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ α) := hG.isBigO.trans (isBigO_const_mul_self c _ _)
  have hrev : (fun n : ℕ => (n : ℝ) ^ α) =O[atTop]
      (fun n : ℕ => (extremalNumber n G : ℝ)) :=
    (isBigO_self_const_mul hc.ne' _ _).trans hG.symm.isBigO
  have hUpper : (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans theta33_isBigO_rpow
    filter_upwards with n
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast hsub.extremalNumber_le (n := n)
  have hLower : (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) =O[atTop]
      (fun n : ℕ => (extremalNumber n G : ℝ)) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ 4 * (extremalNumber n G : ℝ) ^ 3 := by
      filter_upwards [eventually_ge_atTop 16] with n hn
      have h := E713WengerInterpolation.graph_lower_bertrand G hC6 n hn
      exact_mod_cast h
    have hroot : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (4 / 3 : ℝ) ≤ (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n G : ℝ) := by
      filter_upwards [hbound] with n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hex0 : (0 : ℝ) ≤ (extremalNumber n G : ℝ) := by positivity
      have h1 : ((n : ℝ) ^ 4) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn0]
        norm_num
      have h2 : ((16 : ℝ) ^ 4 * (extremalNumber n G : ℝ) ^ 3) ^ (1 / 3 : ℝ) =
          (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n G : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        · rw [← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        · rw [← Real.rpow_natCast (extremalNumber n G : ℝ) 3, ← Real.rpow_mul hex0]
          norm_num
      have hrpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [h1, h2] at hrpow
    exact IsBigO.of_bound _ (by
      filter_upwards [hroot] with n hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (by positivity)]
      exact hn)
  have hαle : α ≤ 4 / 3 := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (hrev.trans hUpper)
    exact exponent_le_of_bounded_ratio hC
  have hleα : 4 / 3 ≤ α := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (hLower.trans hO)
    exact exponent_le_of_bounded_ratio hC
  refine ⟨(4 / 3 : ℚ), ?_⟩
  rw [le_antisymm hαle hleα]
  norm_num

/-- The rationality theorem for `θ(3,3)`: any power-law exponent equivalent to
`ex(n, θ(3,3))` is `4/3`. -/
theorem theta33_rational {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hG : (fun n : ℕ => (extremalNumber n theta33 : ℝ)) ~[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hO : (fun n : ℕ => (extremalNumber n theta33 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ α) := hG.isBigO.trans (isBigO_const_mul_self c _ _)
  have hrev : (fun n : ℕ => (n : ℝ) ^ α) =O[atTop]
      (fun n : ℕ => (extremalNumber n theta33 : ℝ)) :=
    (isBigO_self_const_mul hc.ne' _ _).trans hG.symm.isBigO
  have hαle : α ≤ 4 / 3 := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (hrev.trans theta33_isBigO_rpow)
    exact exponent_le_of_bounded_ratio hC
  have hleα : 4 / 3 ≤ α := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (theta33_rpow_isBigO.trans hO)
    exact exponent_le_of_bounded_ratio hC
  have hα' : α = 4 / 3 := le_antisymm hαle hleα
  refine ⟨(4 / 3 : ℚ), ?_⟩
  rw [hα']
  norm_num

end

end Theta33
