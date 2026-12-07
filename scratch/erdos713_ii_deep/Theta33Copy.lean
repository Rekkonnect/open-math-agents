import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The theta graph with three internally disjoint paths of length three. -/

open SimpleGraph Finset

namespace Theta33

/-- Vertices: `inl 0` and `inl 1` are the two endpoints; `inr (0, i)` and
`inr (1, i)` are the two internal vertices of the `i`-th 3-path. -/
abbrev ThetaV := Fin 2 ⊕ (Fin 2 × Fin 3)

/-- Directed edges: endpoint 0 to the first internal vertex of each path,
endpoint 1 to the second internal vertex, and the two internal vertices of
each path in order. -/
def rel (a b : ThetaV) : Prop :=
  (a = Sum.inl 0 ∧ ∃ i : Fin 3, b = Sum.inr (0, i)) ∨
  (a = Sum.inl 1 ∧ ∃ i : Fin 3, b = Sum.inr (1, i)) ∨
  (∃ i : Fin 3, a = Sum.inr (0, i) ∧ b = Sum.inr (1, i))

instance : DecidableRel rel := fun a b => by unfold rel; infer_instance

/-- The theta graph with three paths of length three; both bipartition sides
have size four. -/
def theta33 : SimpleGraph ThetaV := SimpleGraph.fromRel rel

instance : DecidableRel theta33.Adj := inferInstanceAs (DecidableRel (SimpleGraph.fromRel rel).Adj)

theorem theta33_adj_iff (a b : ThetaV) :
    theta33.Adj a b ↔ a ≠ b ∧ (rel a b ∨ rel b a) := Iff.rfl

/-- A bipartition with both sides of size four. -/
def color : ThetaV → Fin 2 := fun v => match v with
  | Sum.inl 0 => 0
  | Sum.inl 1 => 1
  | Sum.inr (0, _) => 1
  | Sum.inr (1, _) => 0

theorem theta33_bipartite : theta33.IsBipartite := by
  refine ⟨⟨color, ?_⟩⟩
  intro a b h
  rw [theta33_adj_iff] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨i, rfl, rfl⟩ <;> simp [color]
  · rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨i, rfl, rfl⟩ <;> simp [color]

theorem theta33_C6 : cycleGraph 6 ⊑ theta33 := by
  -- cycle order: endpoint0, a0, b0, endpoint1, b1, a1
  let f : Fin 6 → ThetaV := ![Sum.inl 0, Sum.inr (0, 0), Sum.inr (1, 0),
    Sum.inl 1, Sum.inr (1, 1), Sum.inr (0, 1)]
  have hinj : Function.Injective f := by decide
  have hadj : ∀ a b, (cycleGraph 6).Adj a b → theta33.Adj (f a) (f b) := by
    intro a b h
    revert h
    fin_cases a <;> fin_cases b <;> decide
  exact ⟨⟨⟨f, fun {a b} hab => hadj a b hab⟩, hinj⟩⟩

/-- Three internally disjoint 3-paths between `r` and `v` inside `X` give a copy
of the theta graph. -/
theorem theta33_contained_of_three_paths {V : Type*} (X : SimpleGraph V)
    (r v : V) (a b : Fin 3 → V)
    (h0 : ∀ i, X.Adj r (a i)) (h1 : ∀ i, X.Adj (a i) (b i))
    (h2 : ∀ i, X.Adj (b i) v)
    (hinjA : Function.Injective a) (hinjB : Function.Injective b)
    (hAB : ∀ i j, a i ≠ b j)
    (hrA : ∀ i, a i ≠ r) (hrB : ∀ i, b i ≠ r)
    (hvA : ∀ i, a i ≠ v) (hvB : ∀ i, b i ≠ v)
    (hrv : r ≠ v) : theta33 ⊑ X := by
  classical
  let g : ThetaV → V := fun w => match w with
    | Sum.inl 0 => r
    | Sum.inl 1 => v
    | Sum.inr (0, i) => a i
    | Sum.inr (1, i) => b i
  have hinj : Function.Injective g := by
    rintro (x | ⟨x, i⟩) (y | ⟨y, j⟩) h
    · fin_cases x <;> fin_cases y <;> simp [g] at h
      · rfl
      · exact (hrv h).elim
      · exact (hrv h.symm).elim
      · rfl
    · fin_cases x <;> fin_cases y <;> simp [g] at h
      · exact (hrA j h.symm).elim
      · exact (hrB j h.symm).elim
      · exact (hvA j h.symm).elim
      · exact (hvB j h.symm).elim
    · fin_cases x <;> fin_cases y <;> simp [g] at h
      · exact (hrA i h).elim
      · exact (hvA i h).elim
      · exact (hrB i h).elim
      · exact (hvB i h).elim
    · fin_cases x <;> fin_cases y <;> simp [g] at h
      · exact congrArg (fun k => Sum.inr (0, k)) (hinjA h)
      · exact (hAB i j h).elim
      · exact (hAB j i h.symm).elim
      · exact congrArg Sum.inr (Prod.ext rfl (hinjB h))
  have relhom : ∀ {x y : ThetaV}, rel x y → X.Adj (g x) (g y) := by
    rintro x y (⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨i, rfl, rfl⟩)
    · simpa [g] using h0 i
    · simpa [g] using (h2 i).symm
    · simpa [g] using h1 i
  refine ⟨⟨⟨g, ?_⟩, hinj⟩⟩
  intro x y h
  rw [theta33_adj_iff] at h
  obtain ⟨-, h | h⟩ := h
  · exact relhom h
  · exact (relhom h).symm

end Theta33
