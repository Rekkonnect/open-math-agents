import Mathlib

/-!
# Erdos 713 (i): the K_2-join finite core

Let `F` be the 22-vertex Wang--Zhao graph: ten points, six triples, two private
witnesses on each triple.  Vertices are `Fin 22`:

* points  `a=0, b=1, c=2, e=3, f=4, p=5, q=6, r=7, s=8, t=9`;
* witnesses `w00=10, w01=11, w10=12, w11=13, w20=14, w21=15,
             w30=16, w31=17, w40=18, w41=19, w50=20, w51=21`.

The six triples are `abp, epq, qcf, bcr, ers, ast`, each with its two private
witnesses; every edge of `F` is point--witness.

**Finite core (checked by `decide` below).**  For any two distinct vertices
`u v` there is a triple `i` such that neither `u` nor `v` is one of its points
or witnesses.  Consequently, deleting any two vertices of `F` leaves a triple
with both witnesses intact: a "doubled triple", i.e. two witnesses with three
common neighbours.

**Consequence (formalized).**  If a host graph `H` has max codegree at most two
(`K_{2,3}`-free), then `H` contains no `F - {u,v}` for any pair `{u,v}`, hence
the join `K_2 v H` is `F`-free.

Scratch file: no W-ext or target claim.  Axioms: propext, Classical.choice,
Quot.sound only (no `sorry`, no `native_decide`).
-/

set_option maxHeartbeats 1000000

namespace Erdos713K2Join

open Finset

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

/-- Every point--witness pair of an intact triple is an edge of `F`. -/
lemma Fedge_of_mem (i : Fin 6) {p w : Fin 22}
    (hp : p ∈ triples i) (hw : w ∈ wits i) : Fedge p w := by
  fin_cases i <;> simp [triples, wits] at hp hw
  · rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      decide
  · rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      decide
  · rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      decide
  · rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      decide
  · rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      decide
  · rcases hp with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
      decide

/-- Each single vertex misses some triple of `F`. -/
lemma intact_triple_single :
    ∀ u : Fin 22, ∃ i : Fin 6, u ∉ triples i ∧ u ∉ wits i := by
  decide

/-- **Finite core.**  Any two distinct vertices of `F` miss some triple: a
triple whose three points and two witnesses avoid both vertices. -/
lemma intact_triple_pair :
    ∀ u v : Fin 22, u ≠ v → ∃ i : Fin 6,
      u ∉ triples i ∧ v ∉ triples i ∧ u ∉ wits i ∧ v ∉ wits i := by
  decide

/-- **K_{2,3}-free hosts admit no deletion `F - {u,v}`.**

If `adj` is a simple graph relation on `V` in which every pair of distinct
vertices has at most two common neighbours, then no injective edge-preserving
map of `F` with the two vertices `u`, `v` (and their incident edges) omitted
can exist. -/
theorem k23_free_no_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hmax : ∀ a b, a ≠ b →
      (Finset.univ.filter (fun z => adj z a ∧ adj z b)).card ≤ 2)
    (u v : Fin 22) (huv : u ≠ v)
    (ψ : Fin 22 → V) (hinj : Function.Injective ψ)
    (hedge : ∀ i j, Fedge i j → i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      adj (ψ i) (ψ j)) :
    False := by
  classical
  obtain ⟨i, huT, hvT, huW, hvW⟩ := intact_triple_pair u v huv
  have hTcard : (triples i).card = 3 := by
    fin_cases i <;> decide
  have hWcard : (wits i).card = 2 := by
    fin_cases i <;> decide
  -- the intact triple's points and witnesses are not the deleted vertices
  have hedgeT : ∀ p ∈ triples i, ∀ w ∈ wits i, adj (ψ p) (ψ w) := by
    intro p hp w hw
    have hF : Fedge p w := Fedge_of_mem i hp hw
    have hpne : p ≠ u ∧ p ≠ v :=
      ⟨fun h => huT (h ▸ hp), fun h => hvT (h ▸ hp)⟩
    have hwne : w ≠ u ∧ w ≠ v :=
      ⟨fun h => huW (h ▸ hw), fun h => hvW (h ▸ hw)⟩
    exact hedge p w hF hpne.1 hpne.2 hwne.1 hwne.2
  obtain ⟨w1, w2, hw12, hWeq⟩ := Finset.card_eq_two.mp hWcard
  obtain ⟨p1, p2, p3, hp12, hp13, hp23, hTeq⟩ :=
    Finset.card_eq_three.mp hTcard
  -- images are distinct
  have hψ12 : ψ w1 ≠ ψ w2 := fun h => hw12 (hinj h)
  have hpψ12 : ψ p1 ≠ ψ p2 := fun h => hp12 (hinj h)
  have hpψ13 : ψ p1 ≠ ψ p3 := fun h => hp13 (hinj h)
  have hpψ23 : ψ p2 ≠ ψ p3 := fun h => hp23 (hinj h)
  -- every point of the triple is a common neighbour of the two witnesses
  have hcommon : ∀ p ∈ ({p1, p2, p3} : Finset (Fin 22)),
      adj (ψ p) (ψ w1) ∧ adj (ψ p) (ψ w2) := by
    intro p hp
    have hp' : p ∈ triples i := by rw [hTeq]; exact hp
    exact ⟨hedgeT p hp' w1 (by rw [hWeq]; simp),
           hedgeT p hp' w2 (by rw [hWeq]; simp)⟩
  have hsubset : ({ψ p1, ψ p2, ψ p3} : Finset V) ⊆
      Finset.univ.filter (fun z => adj z (ψ w1) ∧ adj z (ψ w2)) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcommon p1 (by simp)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcommon p2 (by simp)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcommon p3 (by simp)⟩
  have hcard3 : ({ψ p1, ψ p2, ψ p3} : Finset V).card = 3 := by
    simp [hpψ12, hpψ13, hpψ23]
  have hle := Finset.card_le_card hsubset
  rw [hcard3] at hle
  have hmax2 := hmax (ψ w1) (ψ w2) hψ12
  omega

end Erdos713K2Join

