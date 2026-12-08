import Mathlib

/-!
# Erdos 713 (i): the K23-removal-D3 finite core

Let `F` be the 22-vertex Wang--Zhao graph (ten points, six triples, two private
witnesses per triple), with the encoding of `K2Join.lean`.

This file formalizes two finite/structural facts used in the K23-removal-D3
checker pass:

1. **A surviving degree-four vertex.**  For every pair `{u,v}` of deleted
   vertices, there is a vertex `x` of `F - {u,v}` with four neighbours in the
   deletion.  Equivalently, some degree-four point of `F` is neither deleted nor
   adjacent to a deleted witness.  (`surviving_degree_four`, by `decide`.)

2. **Max-degree-three hosts admit no deletion.**  If a host graph has maximum
   degree at most three, then no `F - {u,v}` embeds in it.  This is the
   contrapositive form of (1): four distinct neighbours of `ψ x` would give
   degree at least four.

Consequently every deletion-free host with maximum degree at most three has
`e <= 3n/2 = O(n)`, the trivial branch of K23-removal-D3.

Scratch file: no W-ext or target claim.  Axioms: propext, Classical.choice,
Quot.sound only (no `sorry`, no `native_decide`).
-/

set_option maxHeartbeats 2000000

namespace Erdos713K23Rem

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

/-- **Finite core of K23-removal-D3 (degree-four survival).**

For every deletion of two vertices `u ≠ v`, some surviving vertex `x` has four
neighbours that also survive.  This is a finite check over the 231 pairs and
the 22 candidates for `x`; it is the only place the explicit graph `F` is used.
-/
lemma surviving_degree_four :
    ∀ u v : Fin 22, u ≠ v →
      ∃ x : Fin 22, x ≠ u ∧ x ≠ v ∧
        (Finset.univ.filter (fun y => Fedge x y ∧ y ≠ u ∧ y ≠ v)).card = 4 := by
  decide

/-- **The triple-intersection graph of `F` is bipartite.**

Triples with the same parity of index are disjoint.  Hence the 12 witnesses of
`F` can be 2-colored (by the parity of their triple) so that witnesses of the
same color never share a point.  This is the finite core behind the
"two directions" `B_Q` host: a host whose blocks split into two matchings
cannot contain a deletion. -/
lemma same_parity_triples_disjoint :
    ∀ i j : Fin 6, i ≠ j → i.val % 2 = j.val % 2 →
      Disjoint (triples i) (triples j) := by
  decide

/-- **Max-degree-three hosts admit no deletion `F - {u,v}`.**

If `adj` is a symmetric simple-graph relation on `V`, every vertex has at most
three neighbours, and `ψ` is an injective edge-preserving map of `F` with the
two vertices `u`, `v` (and their incident edges) omitted, then contradiction.

The proof takes the degree-four surviving vertex `x` from
`surviving_degree_four`; its four surviving `F`-neighbours map to four distinct
neighbours of `ψ x`, so `ψ x` has degree at least four. -/
theorem maxdeg_three_no_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hmax : ∀ a, (Finset.univ.filter (fun b => adj a b)).card ≤ 3)
    (u v : Fin 22) (huv : u ≠ v)
    (ψ : Fin 22 → V) (hinj : Function.Injective ψ)
    (hedge : ∀ i j, Fedge i j → i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      adj (ψ i) (ψ j)) :
    False := by
  classical
  obtain ⟨x, hxu, hxv, hcard⟩ := surviving_degree_four u v huv
  let S : Finset (Fin 22) :=
    Finset.univ.filter (fun y => Fedge x y ∧ y ≠ u ∧ y ≠ v)
  have hScard : S.card = 4 := hcard
  -- every y in S maps to a neighbour of ψ x
  have himg : S.image ψ ⊆ Finset.univ.filter (fun z => adj (ψ x) z) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hxy, hyu, hyv⟩ := hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge x y hxy hxu hxv hyu hyv⟩
  have hcard_img : (S.image ψ).card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, hScard]
  have hle := Finset.card_le_card himg
  rw [hcard_img] at hle
  have hmaxx := hmax (ψ x)
  omega

end Erdos713K23Rem

#check @Erdos713K23Rem.surviving_degree_four
#print axioms Erdos713K23Rem.surviving_degree_four
#check @Erdos713K23Rem.same_parity_triples_disjoint
#print axioms Erdos713K23Rem.same_parity_triples_disjoint
#check @Erdos713K23Rem.maxdeg_three_no_deletion
#print axioms Erdos713K23Rem.maxdeg_three_no_deletion

