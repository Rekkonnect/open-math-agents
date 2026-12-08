import Mathlib

/-!
# Erdos 713 (i): private doubled triples in the deletions `F - {u,v}`

Let `F` be the 22-vertex Wang--Zhao graph with vertices `Fin 22`:
points `0..9` and witnesses `10..21`, six triples with two private witnesses
each.  This file checks the finite structural fact behind the Join-ex analysis:

**Every deletion `F - {u,v}` contains an intact triple whose two witnesses have
degree exactly 3 in the deletion** (their only neighbours are the three points
of the triple).  Equivalently, the deletion contains a *private* `K_{2,3}`.

It also records the elementary bipartition count: deleting two vertices from
the 10/12 bipartition leaves at least 8 vertices on each side, and the maximum
degree in any deletion is at most 4.

Scratch/checker material; no target claim.  Axioms: propext,
Classical.choice, Quot.sound only (no `sorry`, no `native_decide`).
-/

set_option maxHeartbeats 2000000

namespace Erdos713Jex

/-- The six point triples of `F`. -/
def triples : Fin 6 → Finset (Fin 22)
  | 0 => {0, 1, 5}
  | 1 => {3, 5, 6}
  | 2 => {6, 2, 4}
  | 3 => {1, 2, 7}
  | 4 => {3, 7, 8}
  | 5 => {0, 8, 9}
  | _ => ∅

/-- The two private witnesses of each triple. -/
def wits : Fin 6 → Finset (Fin 22)
  | 0 => {10, 11}
  | 1 => {12, 13}
  | 2 => {14, 15}
  | 3 => {16, 17}
  | 4 => {18, 19}
  | 5 => {20, 21}
  | _ => ∅

/-- Directed point--witness incidences of `F` (one orientation per edge). -/
def FedgeList : List (Fin 22 × Fin 22) :=
  [(0, 10), (0, 11), (1, 10), (1, 11), (5, 10), (5, 11),
   (3, 12), (3, 13), (5, 12), (5, 13), (6, 12), (6, 13),
   (6, 14), (6, 15), (2, 14), (2, 15), (4, 14), (4, 15),
   (1, 16), (1, 17), (2, 16), (2, 17), (7, 16), (7, 17),
   (3, 18), (3, 19), (7, 18), (7, 19), (8, 18), (8, 19),
   (0, 20), (0, 21), (8, 20), (8, 21), (9, 20), (9, 21)]

/-- The symmetric edge relation of `F`. -/
def Fedge (a b : Fin 22) : Prop := (a, b) ∈ FedgeList ∨ (b, a) ∈ FedgeList

instance : DecidableRel Fedge := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ FedgeList ∨ (b, a) ∈ FedgeList))

/-- `x` survives the deletion of `u` and `v`. -/
abbrev alive (u v x : Fin 22) : Prop := x ≠ u ∧ x ≠ v

instance (u v : Fin 22) : DecidablePred (alive u v) := fun x =>
  inferInstanceAs (Decidable (x ≠ u ∧ x ≠ v))

/-- Degree of `x` in the deletion `F - {u,v}`. -/
abbrev degIn (u v x : Fin 22) : ℕ :=
  (Finset.univ.filter (fun y => Fedge x y ∧ alive u v y)).card

/-- Triple `i` survives the deletion of `u` and `v`. -/
abbrev intact (u v : Fin 22) (i : Fin 6) : Prop :=
  (∀ p ∈ triples i, alive u v p) ∧ (∀ w ∈ wits i, alive u v w)

/-- Triple `i` survives and both its witnesses are private (degree 3). -/
abbrev privateTriple (u v : Fin 22) (i : Fin 6) : Prop :=
  intact u v i ∧ ∀ w ∈ wits i, degIn u v w = 3

/-- **Finite core.**  Every deletion contains a private doubled triple: an
intact triple whose two witnesses have no neighbours outside the triple. -/
theorem private_triple_pair :
    ∀ u v : Fin 22, u ≠ v → ∃ i : Fin 6, privateTriple u v i := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- For the private witnesses, the only surviving `F`-neighbours are the three
points of the triple. -/
theorem private_witness_nbrs :
    ∀ u v : Fin 22, u ≠ v →
      ∃ i : Fin 6,
        intact u v i ∧
        (∀ w ∈ wits i, ∀ y : Fin 22, Fedge w y → alive u v y → y ∈ triples i) := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- The maximum degree in any deletion is at most 4. -/
theorem deletion_maxdeg_le_four :
    ∀ u v : Fin 22, u ≠ v → ∀ x : Fin 22, alive u v x → degIn u v x ≤ 4 := by
  decide

/-- The ten points of `F`. -/
def pointSet : Finset (Fin 22) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

/-- The twelve witnesses of `F`. -/
def witSet : Finset (Fin 22) :=
  {10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21}

/-- Deleting two vertices leaves at least 8 points. -/
theorem points_left_ge_eight :
    ∀ u v : Fin 22, u ≠ v → 8 ≤ (pointSet.filter (alive u v)).card := by
  decide

/-- Deleting two vertices leaves at least 8 witnesses. -/
theorem wits_left_ge_eight :
    ∀ u v : Fin 22, u ≠ v → 8 ≤ (witSet.filter (alive u v)).card := by
  decide

end Erdos713Jex

#print axioms Erdos713Jex.private_triple_pair
#print axioms Erdos713Jex.private_witness_nbrs
#print axioms Erdos713Jex.deletion_maxdeg_le_four
#print axioms Erdos713Jex.points_left_ge_eight
#print axioms Erdos713Jex.wits_left_ge_eight
