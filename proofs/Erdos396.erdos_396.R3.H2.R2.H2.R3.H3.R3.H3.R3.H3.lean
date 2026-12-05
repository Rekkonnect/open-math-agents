import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3
import Mathlib

/-!
# Erdos396 step: a prime not dividing `m` has zero `p`-adic valuation

This is the `n ≠ 0` part of `padicValNat.eq_zero_iff`: since `p` is prime,
`p ≠ 1`, and `¬ p ∣ m` is the remaining alternative.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3.H3 := by
  intro p m _ h
  rw [padicValNat.eq_zero_iff]
  tauto
