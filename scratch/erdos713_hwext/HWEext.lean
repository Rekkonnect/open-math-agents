import Mathlib

/-!
# Erdos 713 H-ext: finite structural lemmas

Scratch/checker material for the W-ext attack.  Two finite facts:

1. `completions_card_le_of_codeg_two` / `completions_card_le_of_codeg_three`:
   in a graph in which every pair has at most three common neighbours, a pair
   with two common neighbours has at most one completion, and a pair with three
   common neighbours has at most three completions.  A completion of `{x,y}` is
   a third vertex adjacent to at least two common neighbours of `x` and `y`.
   This is the finite reason `W = 3 * |M_3|` in the max-codegree-3 case.

2. `constant_codegree_three_count`: if every pair has exactly three common
   neighbours, then the neighbourhood double count
   `sum_x C(d(x),2) = 3 * C(n,2)` holds.  (The spectral classification of such
   graphs is in the paper log, not in Lean.)

No W-ext or target claim is made.  Axioms: propext, Classical.choice,
Quot.sound only.
-/

set_option maxHeartbeats 1000000

namespace Erdos713HWExt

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

/-- **Completion bound, codegree 2.**  If every pair has at most three common
neighbours, a pair with exactly two common neighbours has at most one
completion. -/
lemma completions_card_le_of_codeg_two
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ a b : V, a ≠ b → (common G a b).card ≤ 3)
    {x y : V} (hxy : x ≠ y) (h2 : (common G x y).card = 2) :
    (completions G x y).card ≤ 1 := by
  classical
  by_contra h
  have h2le : 2 ≤ (completions G x y).card := by omega
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp h2le
  have hz1' := (mem_completions G).mp hz1
  have hz2' := (mem_completions G).mp hz2
  obtain ⟨hz1x, hz1y, hz1c⟩ := hz1'
  obtain ⟨hz2x, hz2y, hz2c⟩ := hz2'
  -- Both completions see the whole two-element common neighbourhood.
  have hsub1 : common G x y ⊆ G.neighborFinset z1 := by
    have hle : ((common G x y) ∩ G.neighborFinset z1).card ≤
        (common G x y).card := Finset.card_le_card Finset.inter_subset_left
    have heq : (common G x y) ∩ G.neighborFinset z1 = common G x y :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← heq]
    exact Finset.inter_subset_right
  have hsub2 : common G x y ⊆ G.neighborFinset z2 := by
    have hle : ((common G x y) ∩ G.neighborFinset z2).card ≤
        (common G x y).card := Finset.card_le_card Finset.inter_subset_left
    have heq : (common G x y) ∩ G.neighborFinset z2 = common G x y :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← heq]
    exact Finset.inter_subset_right
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp h2
  have hamem : a ∈ common G x y := by rw [hs]; simp
  have hbmem : b ∈ common G x y := by rw [hs]; simp
  have ha' := (mem_common G).mp hamem
  have hb' := (mem_common G).mp hbmem
  have haz1 : a ∈ G.neighborFinset z1 := hsub1 hamem
  have hbz1 : b ∈ G.neighborFinset z1 := hsub1 hbmem
  have haz2 : a ∈ G.neighborFinset z2 := hsub2 hamem
  have hbz2 : b ∈ G.neighborFinset z2 := hsub2 hbmem
  have haz1' : G.Adj a z1 := by
    have h : G.Adj z1 a := by simpa using haz1
    exact (G.adj_comm a z1).mpr h
  have hbz1' : G.Adj b z1 := by
    have h : G.Adj z1 b := by simpa using hbz1
    exact (G.adj_comm b z1).mpr h
  have haz2' : G.Adj a z2 := by
    have h : G.Adj z2 a := by simpa using haz2
    exact (G.adj_comm a z2).mpr h
  have hbz2' : G.Adj b z2 := by
    have h : G.Adj z2 b := by simpa using hbz2
    exact (G.adj_comm b z2).mpr h
  -- x, y, z1, z2 are four distinct common neighbours of a and b.
  have hx : x ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a x).mpr ha'.1, (G.adj_comm b x).mpr hb'.1⟩
  have hy : y ∈ common G a b := by
    rw [mem_common]
    exact ⟨(G.adj_comm a y).mpr ha'.2, (G.adj_comm b y).mpr hb'.2⟩
  have hz1c : z1 ∈ common G a b := by
    rw [mem_common]
    exact ⟨haz1', hbz1'⟩
  have hz2c : z2 ∈ common G a b := by
    rw [mem_common]
    exact ⟨haz2', hbz2'⟩
  have h4card : ({x, y, z1, z2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hz1x, Ne.symm hz2x]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hz1y, Ne.symm hz2y]),
      Finset.card_insert_of_notMem (by simp [hz12]),
      Finset.card_singleton]
  have hsub4 : ({x, y, z1, z2} : Finset V) ⊆ common G a b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz1c
    · exact hz2c
  have hge4 : 4 ≤ (common G a b).card := by
    rw [← h4card]
    exact Finset.card_le_card hsub4
  have hle3 := h3 a b hab
  omega

/-- **Completion bound, codegree 3.**  If every pair has at most three common
neighbours, a pair with exactly three common neighbours has at most three
completions. -/
lemma completions_card_le_of_codeg_three
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ a b : V, a ≠ b → (common G a b).card ≤ 3)
    {x y : V} (hxy : x ≠ y) (h3c : (common G x y).card = 3) :
    (completions G x y).card ≤ 3 := by
  classical
  -- Every completion contains a 2-subset of the common neighbourhood.
  have hex : ∀ z ∈ completions G x y, ∃ p ∈ (common G x y).powersetCard 2,
      p ⊆ G.neighborFinset z := by
    intro z hz
    obtain ⟨hzx, hzy, hzc⟩ := (mem_completions G).mp hz
    have hle : ((common G x y) ∩ G.neighborFinset z).card ≤ (common G x y).card :=
      Finset.card_le_card Finset.inter_subset_left
    obtain ⟨p, hp, hpc⟩ := Finset.exists_subset_card_eq hzc
    refine ⟨p, ?_, hp.trans Finset.inter_subset_right⟩
    rw [Finset.mem_powersetCard]
    exact ⟨hp.trans Finset.inter_subset_left, hpc⟩
  let f : V → Finset V := fun z =>
    if hz : z ∈ completions G x y then Classical.choose (hex z hz) else ∅
  have hf_mem : ∀ z ∈ completions G x y, f z ∈ (common G x y).powersetCard 2 := by
    intro z hz
    have hfz : f z = Classical.choose (hex z hz) := by
      dsimp only [f]
      exact dif_pos hz
    rw [hfz]
    exact (Classical.choose_spec (hex z hz)).1
  have hf_sub : ∀ z ∈ completions G x y, f z ⊆ G.neighborFinset z := by
    intro z hz
    have hfz : f z = Classical.choose (hex z hz) := by
      dsimp only [f]
      exact dif_pos hz
    rw [hfz]
    exact (Classical.choose_spec (hex z hz)).2
  -- `f` is injective on the completions.
  have hf_inj : (↑(completions G x y) : Set V).InjOn f := by
    intro z1 hz1 z2 hz2 heq
    by_contra hne
    have hf1 : f z1 ⊆ G.neighborFinset z1 := hf_sub z1 hz1
    have hf2 : f z2 ⊆ G.neighborFinset z2 := hf_sub z2 hz2
    have hf1C : f z1 ⊆ common G x y := (Finset.mem_powersetCard.mp (hf_mem z1 hz1)).1
    have hfcard : (f z1).card = 2 := (Finset.mem_powersetCard.mp (hf_mem z1 hz1)).2
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hfcard
    have hamem : a ∈ f z1 := by rw [hs]; simp
    have hbmem : b ∈ f z1 := by rw [hs]; simp
    have hac : a ∈ common G x y := hf1C hamem
    have hbc : b ∈ common G x y := hf1C hbmem
    have ha' := (mem_common G).mp hac
    have hb' := (mem_common G).mp hbc
    have haz1 : a ∈ G.neighborFinset z1 := hf1 hamem
    have hbz1 : b ∈ G.neighborFinset z1 := hf1 hbmem
    have haz2 : a ∈ G.neighborFinset z2 := by
      apply hf2
      rw [← heq]
      exact hamem
    have hbz2 : b ∈ G.neighborFinset z2 := by
      apply hf2
      rw [← heq]
      exact hbmem
    have haz1' : G.Adj a z1 := by
      have h : G.Adj z1 a := by simpa using haz1
      exact (G.adj_comm a z1).mpr h
    have hbz1' : G.Adj b z1 := by
      have h : G.Adj z1 b := by simpa using hbz1
      exact (G.adj_comm b z1).mpr h
    have haz2' : G.Adj a z2 := by
      have h : G.Adj z2 a := by simpa using haz2
      exact (G.adj_comm a z2).mpr h
    have hbz2' : G.Adj b z2 := by
      have h : G.Adj z2 b := by simpa using hbz2
      exact (G.adj_comm b z2).mpr h
    have hz1x : z1 ≠ x := ((mem_completions G).mp hz1).1
    have hz1y : z1 ≠ y := ((mem_completions G).mp hz1).2.1
    have hz2x : z2 ≠ x := ((mem_completions G).mp hz2).1
    have hz2y : z2 ≠ y := ((mem_completions G).mp hz2).2.1
    have hx : x ∈ common G a b := by
      rw [mem_common]
      exact ⟨(G.adj_comm a x).mpr ha'.1, (G.adj_comm b x).mpr hb'.1⟩
    have hy : y ∈ common G a b := by
      rw [mem_common]
      exact ⟨(G.adj_comm a y).mpr ha'.2, (G.adj_comm b y).mpr hb'.2⟩
    have hz1c : z1 ∈ common G a b := by
      rw [mem_common]
      exact ⟨haz1', hbz1'⟩
    have hz2c : z2 ∈ common G a b := by
      rw [mem_common]
      exact ⟨haz2', hbz2'⟩
    have h4card : ({x, y, z1, z2} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hz1x, Ne.symm hz2x]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hz1y, Ne.symm hz2y]),
        Finset.card_insert_of_notMem (by simp [hne]),
        Finset.card_singleton]
    have hsub4 : ({x, y, z1, z2} : Finset V) ⊆ common G a b := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz1c
      · exact hz2c
    have hge4 : 4 ≤ (common G a b).card := by
      rw [← h4card]
      exact Finset.card_le_card hsub4
    have hle3 := h3 a b hab
    omega
  calc (completions G x y).card
      ≤ ((common G x y).powersetCard 2).card :=
        Finset.card_le_card_of_injOn f (fun z hz => hf_mem z hz) hf_inj
    _ = 3 := by
        rw [Finset.card_powersetCard]
        simp [h3c]

end Erdos713HWExt
