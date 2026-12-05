import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3
import Mathlib

/-!
# Erdos396 step: subtracting the residue commutes with division

Write `n = p * (n / p) + n % p`. With `n % p = i` this gives
`n - i = (n / p) * p`, hence `(n - i) / p = n / p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro n p i h
  have hadd : n / p * p + n % p = n := Nat.div_add_mod' n p
  have hsub : n - i = n / p * p := by omega
  rw [hsub]
  cases p with
  | zero => simp
  | succ p => exact Nat.mul_div_cancel _ (Nat.succ_pos p)
