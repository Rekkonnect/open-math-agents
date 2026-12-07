import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# The pair-switch simultaneous-avoidance step

This is the algebraic core of the switch reduction recorded in the Erdos 564
notes.  `value i g` is the linear test of candidate `i` under the switch `g`;
`constant i` is the prescribed value forced by a monochromatic candidate.
If the test map is surjective, some switch violates every bad candidate at once.

The lemma is conditional: the missing ingredient for the parent problem is a
proof that the relevant test map is surjective, or a rank/cover argument that
supplies the same conclusion without surjectivity.
-/

namespace Erdos564Switch

abbrev Bit := ZMod 2

variable {C E : Type*}

theorem avoid_by_surjective_tests
    (value : C → (E → Bit) → Bit) (constant : C → Bit)
    (bad : C → (E → Bit) → Prop)
    (valid : ∀ i g, bad i g → value i g = constant i)
    (onto : Function.Surjective (fun g i => value i g)) :
    ∃ g, ∀ i, ¬ bad i g := by
  obtain ⟨g, hg⟩ := onto (fun i => constant i + 1)
  refine ⟨g, fun i hi => ?_⟩
  have h := (valid i g hi).symm.trans (congrFun hg i)
  have one : (0 : Bit) = 1 := by
    apply add_left_cancel (a := constant i)
    calc
      constant i + 0 = constant i := add_zero _
      _ = constant i + 1 := h
  exact zero_ne_one one

end Erdos564Switch
