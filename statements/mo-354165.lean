import Mathlib

/-!
# In ZF, are there infinite planar graphs that are not 4-colorable?

Source: https://mathoverflow.net/questions/354165

The source asks for an infinite planar graph with no proper coloring by four
colors. Since Mathlib has no general infinite-planarity predicate, the
standard plane-drawing definition is included explicitly below.
-/
namespace OMA.S_mo_354165

open SimpleGraph

/-- A simple graph admits a plane drawing with nonintersecting edge interiors. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → ℝ × ℝ) (arc : G.edgeSet → C(unitInterval, ℝ × ℝ)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval, (s : ℝ) ∈ Set.Ioo 0 1 →
      (t : ℝ) ∈ Set.Ioo 0 1 → arc e s ≠ arc f t)

theorem main :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V),
      IsPlanar G ∧ ¬ Nonempty (G.Coloring (Fin 4)) := by sorry

end OMA.S_mo_354165