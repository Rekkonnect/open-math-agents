import Mathlib

/-!
# Erdos 713 stability: completion structure in the max-codegree-3 case

Finite structural lemmas used by the near-constant-codegree-3 analysis.

Let `G` have maximum codegree at most 3 (every pair has at most three common
neighbours).  A *completion* of a pair `{x,y}` is a third vertex adjacent to at
least two common neighbours of `x,y`.

The results here are the finite "weight" facts behind Wang--Zhao's Lemma 3.2
sampling step:

* `completion_full_unique`: if a completion of a codegree-3 pair sees all
  three common neighbours, it is the unique completion.  (In the paper's
  weights `k(x,y,z) = C(d(x,y,z),2)/3`, this is the case of weight 1, which
  exhausts the total weight.)
* `completion_card_two_of_two`: if a codegree-3 pair has at least two
  completions, then no completion sees all three common neighbours; every
  completion sees exactly two.  (All weights are then `1/3`, so an
  alternative output has probability at least `1/3`.)
* `completion_pair_injective`: two distinct completions cannot see the same
  pair of common neighbours.  (Completions inject into the three 2-subsets of
  the common neighbourhood.)

No W-ext or target claim is made.  Axioms: propext, Classical.choice,
Quot.sound only.
-/

set_option maxHeartbeats 1000000

namespace Erdos713Stab

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Common-neighbour finset of a pair. -/
noncomputable def common (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (G.commonNeighbors x y).toFinset

omit [DecidableEq V] in
@[simp]
lemma mem_common (G : SimpleGraph V) [DecidableRel G.Adj] {x y z : V} :
    z ∈ common G x y ↔ G.Adj x z ∧ G.Adj y z := by
  rw [common, Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]

/-- A completion of the pair `{x,y}`: a third vertex adjacent to at least two
common neighbours of `x` and `y`. -/
noncomputable def completions (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  Finset.univ.filter fun z =>
    z ≠ x ∧ z ≠ y ∧ 2 ≤ ((common G x y) ∩ G.neighborFinset z).card

lemma mem_completions (G : SimpleGraph V) [DecidableRel G.Adj] {x y z : V} :
    z ∈ completions G x y ↔
      z ≠ x ∧ z ≠ y ∧ 2 ≤ ((common G x y) ∩ G.neighborFinset z).card := by
  simp [completions]

/-- Membership in the intersection of the common neighbourhood with the
neighbourhood of `z`, in adjacency form. -/
lemma mem_common_inter_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y z w : V} :
    w ∈ (common G x y) ∩ G.neighborFinset z ↔
      G.Adj x w ∧ G.Adj y w ∧ G.Adj z w := by
  rw [Finset.mem_inter, mem_common, SimpleGraph.mem_neighborFinset]
  tauto

/-- **A full completion is unique.**  If every pair has at most three common
neighbours, `{x,y}` has exactly three common neighbours, and a completion `z`
is adjacent to all of them, then every completion of `{x,y}` equals `z`. -/
theorem completion_full_unique
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ a b : V, a ≠ b → (common G a b).card ≤ 3)
    {x y : V} (hxy : x ≠ y) (hc : (common G x y).card = 3)
    {z : V} (hz : z ∈ completions G x y)
    (hfull : common G x y ⊆ G.neighborFinset z) :
    ∀ z' ∈ completions G x y, z' = z := by
  classical
  intro z' hz'
  by_contra hne
  -- z' sees at least two common neighbours; pick two of them.
  have hz'2 : 2 ≤ ((common G x y) ∩ G.neighborFinset z').card :=
    ((mem_completions G).mp hz').2.2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < ((common G x y) ∩ G.neighborFinset z').card)
  have ha' := (mem_common_inter_neighbor G).mp ha
  have hb' := (mem_common_inter_neighbor G).mp hb
  obtain ⟨hxa, hya, hza'⟩ := ha'
  obtain ⟨hxb, hyb, hzb'⟩ := hb'
  -- z sees a and b as well.
  have hza : a ∈ G.neighborFinset z := hfull ((mem_common G).mpr ⟨hxa, hya⟩)
  have hzb : b ∈ G.neighborFinset z := hfull ((mem_common G).mpr ⟨hxb, hyb⟩)
  -- x, y, z, z' are four distinct common neighbours of a and b.
  have hzx : z ≠ x := ((mem_completions G).mp hz).1
  have hzy : z ≠ y := ((mem_completions G).mp hz).2.1
  have hz'x : z' ≠ x := ((mem_completions G).mp hz').1
  have hz'y : z' ≠ y := ((mem_completions G).mp hz').2.1
  have hxab : x ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a x).mpr hxa, (G.adj_comm b x).mpr hxb⟩
  have hyab : y ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a y).mpr hya, (G.adj_comm b y).mpr hyb⟩
  have hzab : z ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a z).mpr (by simpa using hza),
      (G.adj_comm b z).mpr (by simpa using hzb)⟩
  have hz'ab : z' ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a z').mpr (by simpa using hza'),
      (G.adj_comm b z').mpr (by simpa using hzb')⟩
  have h4 : ({x, y, z, z'} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hzx, Ne.symm hz'x]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hzy, Ne.symm hz'y]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hne]),
      Finset.card_singleton]
  have hsub : ({x, y, z, z'} : Finset V) ⊆ common G a b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hxab
    · exact hyab
    · exact hzab
    · exact hz'ab
  have hge4 : 4 ≤ (common G a b).card := by
    rw [← h4]
    exact Finset.card_le_card hsub
  have hle3 := h3 a b hab
  omega

/-- **If there are two completions, every completion sees exactly two common
neighbours.**  Under maximum codegree 3 for a codegree-3 pair, a completion
seeing all three would be the unique completion; a second one rules that out. -/
theorem completion_card_two_of_two
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ a b : V, a ≠ b → (common G a b).card ≤ 3)
    {x y : V} (hxy : x ≠ y) (hc : (common G x y).card = 3)
    {z1 z2 : V} (hz1 : z1 ∈ completions G x y) (hz2 : z2 ∈ completions G x y)
    (h12 : z1 ≠ z2) :
    ∀ z ∈ completions G x y,
      ((common G x y) ∩ G.neighborFinset z).card = 2 := by
  classical
  intro z hz
  have hge : 2 ≤ ((common G x y) ∩ G.neighborFinset z).card :=
    ((mem_completions G).mp hz).2.2
  have hle : ((common G x y) ∩ G.neighborFinset z).card ≤ 3 := by
    calc ((common G x y) ∩ G.neighborFinset z).card
        ≤ (common G x y).card := Finset.card_le_card Finset.inter_subset_left
      _ = 3 := hc
  have hne3 : ((common G x y) ∩ G.neighborFinset z).card ≠ 3 := by
    intro hz3
    have hfull : common G x y ⊆ G.neighborFinset z := by
      have heq : (common G x y) ∩ G.neighborFinset z = common G x y :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have hz1eq := completion_full_unique G h3 hxy hc hz hfull z1 hz1
    have hz2eq := completion_full_unique G h3 hxy hc hz hfull z2 hz2
    exact h12 (hz1eq.trans hz2eq.symm)
  omega

/-- **Completions attach to distinct pairs of common neighbours.**  If two
completions of a codegree-3 pair both see the same two common neighbours, they
coincide. -/
theorem completion_pair_injective
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ a b : V, a ≠ b → (common G a b).card ≤ 3)
    {x y : V} (hxy : x ≠ y) (hc : (common G x y).card = 3)
    {z1 z2 : V} (hz1 : z1 ∈ completions G x y) (hz2 : z2 ∈ completions G x y)
    {a b : V} (hab : a ≠ b)
    (ha : a ∈ common G x y) (hb : b ∈ common G x y)
    (haz1 : a ∈ G.neighborFinset z1) (hbz1 : b ∈ G.neighborFinset z1)
    (haz2 : a ∈ G.neighborFinset z2) (hbz2 : b ∈ G.neighborFinset z2) :
    z1 = z2 := by
  classical
  by_contra hne
  have ha' := (mem_common G).mp ha
  have hb' := (mem_common G).mp hb
  have hz1x : z1 ≠ x := ((mem_completions G).mp hz1).1
  have hz1y : z1 ≠ y := ((mem_completions G).mp hz1).2.1
  have hz2x : z2 ≠ x := ((mem_completions G).mp hz2).1
  have hz2y : z2 ≠ y := ((mem_completions G).mp hz2).2.1
  have hxab : x ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a x).mpr ha'.1, (G.adj_comm b x).mpr hb'.1⟩
  have hyab : y ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a y).mpr ha'.2, (G.adj_comm b y).mpr hb'.2⟩
  have hz1ab : z1 ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a z1).mpr (by simpa using haz1),
      (G.adj_comm b z1).mpr (by simpa using hbz1)⟩
  have hz2ab : z2 ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a z2).mpr (by simpa using haz2),
      (G.adj_comm b z2).mpr (by simpa using hbz2)⟩
  have h4 : ({x, y, z1, z2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hz1x, Ne.symm hz2x]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hz1y, Ne.symm hz2y]),
      Finset.card_insert_of_notMem (by simp [hne]),
      Finset.card_singleton]
  have hsub : ({x, y, z1, z2} : Finset V) ⊆ common G a b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hxab
    · exact hyab
    · exact hz1ab
    · exact hz2ab
  have hge4 : 4 ≤ (common G a b).card := by
    rw [← h4]
    exact Finset.card_le_card hsub
  have hle3 := h3 a b hab
  omega

end Erdos713Stab
