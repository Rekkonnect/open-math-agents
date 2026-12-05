import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Erdos396 step: the residue divides the gap from `n`

From `n = p * (n / p) + n % p` and `n % p = i`, the difference `n - i` is
`(n / p) * p`, so it is divisible by `p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i _ hin h
  have hadd : n / p * p + n % p = n := Nat.div_add_mod' n p
  have hsub : n - i = n / p * p := by omega
  refine ⟨n / p, ?_⟩
  rw [hsub]
  exact Nat.mul_comm _ _
