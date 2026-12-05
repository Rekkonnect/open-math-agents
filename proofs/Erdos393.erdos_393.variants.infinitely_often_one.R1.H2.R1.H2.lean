import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1
import Mathlib

/-!
# Erdos393 step: the gap of a coprime pair is coprime to the product

`b - a` is coprime to both `a` and `b`:
`Nat.coprime_sub_self_left` gives `(b - a).Coprime a ↔ b.Coprime a`, and
`Nat.coprime_self_sub_right` symmetrically. Then `Nat.coprime_mul_iff_right`
combines the two.
-/

theorem OMA.solution :
    OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1.H2 := by
  intro a b hab hcop
  have ha : (b - a).Coprime a := by
    rw [Nat.coprime_sub_self_left hab.le]
    exact hcop.symm
  have hb : (b - a).Coprime b := by
    exact ((Nat.coprime_self_sub_right hab.le).mpr hcop.symm).symm
  rw [Nat.coprime_mul_iff_right]
  exact ⟨ha, hb⟩
