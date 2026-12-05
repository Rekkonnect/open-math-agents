import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1

/-!
# Leaf `OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1.H1` (disjoint-hexagon branch)

Development checkpoint.  Target: `H1_closed : H1`.

Facts established without `sorry`:

* the `6`-cycles (hexagons) partition `V` into pairwise disjoint `6`-element sets;
* each hexagon is an induced `6`-cycle (no chords);
* every vertex has exactly one neighbour outside its hexagon, so the external
  edges form a perfect matching.

The remaining goal — lifting a ring of hexagons to a cycle of length `2^k` — is
left as `sorry`; see the report.
-/

namespace Erdos64H1Leaf

open SimpleGraph Finset Function
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma fin6_cases : ∀ i j : Fin 6,
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
  decide

lemma fin6_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide
lemma fin6_add1_add1 : ∀ i : Fin 6, i + 1 + 1 = i + 2 := by decide
lemma fin6_add1_add2 : ∀ i : Fin 6, i + 1 + 2 = i + 3 := by decide
lemma fin6_add2_add1 : ∀ i : Fin 6, i + 2 + 1 = i + 3 := by decide
lemma fin6_add3_add1 : ∀ i : Fin 6, i + 3 + 1 = i + 4 := by decide
lemma fin6_add4_add1 : ∀ i : Fin 6, i + 4 + 1 = i + 5 := by decide
lemma fin6_add4_add2 : ∀ i : Fin 6, i + 4 + 2 = i := by decide
lemma fin6_add5_add1 : ∀ i : Fin 6, i + 5 + 1 = i := by decide
lemma fin6_ne_add1_add5 : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide
lemma fin6_ne_add1 : ∀ i : Fin 6, i ≠ i + 1 := by decide
lemma fin6_ne_add2 : ∀ i : Fin 6, i ≠ i + 2 := by decide

/-- The hexagon (the range of a `6`-cycle) containing `v`, as a finset. -/
noncomputable def hexBlk (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (v : V) : Finset V :=
  Finset.univ.image (hcov6 v).choose

variable (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)

lemma hexBlk_self (v : V) : v ∈ hexBlk hcov6 v :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, (hcov6 v).choose_spec⟩

lemma hexBlk_card (v : V) : (hexBlk hcov6 v).card = 6 := by
  have hinj : Function.Injective (fun i : Fin 6 => (hcov6 v).choose i) :=
    fun a b h => (hcov6 v).choose.injective h
  rw [hexBlk, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma hexBlk_eq_of_mem
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    {u v : V} (huv : u ∈ hexBlk hcov6 v) : hexBlk hcov6 u = hexBlk hcov6 v := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huv
  have hr := huniq (hcov6 u).choose (hcov6 v).choose
    ⟨0, j, (hcov6 u).choose_spec.trans hj.symm⟩
  ext x
  simp only [hexBlk, Finset.mem_image, Finset.mem_univ, true_and]
  exact Set.ext_iff.mp hr x

/-- The hexagons are pairwise disjoint. -/
lemma hexBlk_disjoint
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2)
    {u v : V} (hne : hexBlk hcov6 u ≠ hexBlk hcov6 v) : Disjoint (hexBlk hcov6 u) (hexBlk hcov6 v) := by
  refine Finset.disjoint_left.mpr (fun x hxu hxv => hne ?_)
  exact (hexBlk_eq_of_mem hcov6 huniq hxu).symm.trans (hexBlk_eq_of_mem hcov6 huniq hxv)

/-- The hexagons cover `V`. -/
lemma hexBlk_cover : (Finset.univ (α := V)).biUnion (hexBlk hcov6) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨_, trivial, hexBlk_self hcov6 v⟩

/-- The image of `V` under `hexBlk` is a finite partition of `V` into hexagons. -/
lemma hexBlk_partition
    (huniq : ∀ c1 c2 : (cycleGraph 6).Copy G, (∃ i j, c1 i = c2 j) → Set.range c1 = Set.range c2) :
    (Finset.univ (α := V)).card =
      6 * (Finset.univ (α := V).image (hexBlk hcov6)).card := by
  have hdisj : (Finset.univ (α := V).image (hexBlk hcov6) : Set (Finset V)).PairwiseDisjoint id := by
    intro s hs t ht hst
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact hexBlk_disjoint hcov6 huniq hst
  have hbiUnion : (Finset.univ (α := V).image (hexBlk hcov6)).biUnion id = Finset.univ := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
    exact ⟨hexBlk hcov6 s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩,
      hexBlk_self hcov6 s⟩
  calc (Finset.univ (α := V)).card
      = ((Finset.univ (α := V).image (hexBlk hcov6)).biUnion id).card := by rw [hbiUnion]
    _ = ∑ s ∈ Finset.univ (α := V).image (hexBlk hcov6), s.card := Finset.card_biUnion hdisj
    _ = ∑ _s ∈ Finset.univ (α := V).image (hexBlk hcov6), 6 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
        exact hexBlk_card hcov6 v
    _ = 6 * (Finset.univ (α := V).image (hexBlk hcov6)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma hexBlk_mem_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) (v u : V) :
    v ∈ hexBlk hcov6 u ↔ ∃ j : Fin 6, (hcov6 u).choose j = v := by
  simp [hexBlk, Finset.mem_image]

/-- A hexagon is an induced `6`-cycle: no chords. -/
lemma hex_induced (hc4 : ¬ cycleGraph 4 ⊑ G)
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (c : (cycleGraph 6).Copy G) {i j : Fin 6} (h : G.Adj (c i) (c j)) :
    j = i + 1 ∨ j = i + 5 := by
  have hstep : ∀ k : Fin 6, G.Adj (c k) (c (k + 1)) :=
    fun k => c.toHom.map_rel' (fin6_step k)
  have hprev : ∀ k : Fin 6, G.Adj (c k) (c (k + 5)) := fun k => by
    have h1 : (k + 5 : Fin 6) + 1 = k := fin6_add5_add1 k
    have := (hstep (k + 5)).symm
    simpa [h1] using this
  have hne2 : ∀ k : Fin 6, c k ≠ c (k + 2) := fun k hcon =>
    fin6_ne_add2 k (c.injective hcon)
  have htri : ∀ k : Fin 6, ¬ G.Adj (c k) (c (k + 2)) := fun k hk => by
    have h2 : (k : Fin 6) + 1 + 1 = k + 2 := fin6_add1_add1 k
    exact htf (c k) (c (k + 1)) (c (k + 2)) (hstep k) (by rw [← h2]; exact hstep (k + 1)) hk.symm
  have hno3 : ∀ k : Fin 6, ¬ G.Adj (c k) (c (k + 3)) := fun k hk => by
    have h2 : (k : Fin 6) + 1 + 1 = k + 2 := fin6_add1_add1 k
    have h3 : (k : Fin 6) + 2 + 1 = k + 3 := fin6_add2_add1 k
    have h4 : (k : Fin 6) + 1 + 2 = k + 3 := fin6_add1_add2 k
    exact hc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four (hstep k)
      (by rw [← h2]; exact hstep (k + 1)) (by rw [← h3]; exact hstep (k + 2)) hk.symm
      (hne2 k) (fun hcon => by
        have hcon' : c (k + 1) = c (k + 1 + 2) := by
          rw [← fin6_add1_add2] at hcon
          exact hcon
        exact hne2 (k + 1) hcon'))
  rcases fin6_cases i j with h0 | h1 | h2 | h3 | h4 | h5
  · rw [h0] at h; exact absurd h (G.loopless.irrefl (c i))
  · exact Or.inl h1
  · rw [h2] at h; exact (htri i h).elim
  · rw [h3] at h; exact (hno3 i h).elim
  · -- j = i + 4: the reverse chord; the chord at i + 4 to i is a distance-2 chord
    rw [h4] at h
    exact (htri (i + 4) (by rw [fin6_add4_add2]; exact h.symm)).elim
  · exact Or.inr h5

/-- Every vertex has exactly one neighbour outside its hexagon. -/
lemma exists_external_unique (hdeg : ∀ x : V, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {u v : V} (hv : v ∈ hexBlk hcov6 u) :
    ∃ w : V, G.Adj v w ∧ w ∉ hexBlk hcov6 u ∧
      ∀ x : V, G.Adj v x → x ∉ hexBlk hcov6 u → x = w := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
  let c : (cycleGraph 6).Copy G := (hcov6 u).choose
  have hvi : v = c i := hi.symm
  have hstep : ∀ k : Fin 6, G.Adj (c k) (c (k + 1)) :=
    fun k => c.toHom.map_rel' (fin6_step k)
  have hprev : ∀ k : Fin 6, G.Adj (c k) (c (k + 5)) := fun k => by
    have h1 : (k + 5 : Fin 6) + 1 = k := fin6_add5_add1 k
    have := (hstep (k + 5)).symm
    simpa [h1] using this
  have hne15 : c (i + 1) ≠ c (i + 5) := fun hcon =>
    fin6_ne_add1_add5 i (c.injective hcon)
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [card_neighborFinset_eq_degree, hdeg v]
  have hsub : ({c (i + 1), c (i + 5)} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact hvi ▸ (hstep i)
    · exact hvi ▸ (hprev i)
  have hlt : ({c (i + 1), c (i + 5)} : Finset V).card < (G.neighborFinset v).card := by
    rw [Finset.card_pair hne15, hcard]; decide
  obtain ⟨w, hwN, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  have hne1 : w ≠ c (i + 1) := hw_not.1
  have hne5 : w ≠ c (i + 5) := hw_not.2
  have hw_adj : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
  have hw_out : w ∉ hexBlk hcov6 u := by
    rw [hexBlk_mem_iff]
    rintro ⟨j, hj⟩
    have hvx : G.Adj (c i) (c j) := by
      have h1 : c i = v := hvi.symm
      rw [h1]
      have h2 : c j = w := hj
      rw [h2]
      exact hw_adj
    have hh := hex_induced hc4 htf c hvx
    rcases hh with h | h
    · exact hne1 (by rw [← hj, ← h])
    · exact hne5 (by rw [← hj, ← h])
  refine ⟨w, hw_adj, hw_out, ?_⟩
  intro x hx hxout
  by_contra hxw
  have hxN : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hx
  have hx_not2 : x ≠ c (i + 1) ∧ x ≠ c (i + 5) := by
    constructor
    · intro h1
      exact hxout (by rw [hexBlk_mem_iff]; exact ⟨i + 1, by rw [← h1]⟩)
    · intro h1
      exact hxout (by rw [hexBlk_mem_iff]; exact ⟨i + 5, by rw [← h1]⟩)
  have hsub' : ({c (i + 1), c (i + 5), w, x} : Finset V) ⊆ G.neighborFinset v := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hsub (Finset.mem_insert_self _ _)
    · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact hwN
    · exact hxN
  have hc4' : ({c (i + 1), c (i + 5), w, x} : Finset V).card = 4 := by
    have hw1 : w ≠ c (i + 1) := hne1
    have hw5 : w ≠ c (i + 5) := hne5
    have hx1 : x ≠ c (i + 1) := hx_not2.1
    have hx5 : x ≠ c (i + 5) := hx_not2.2
    have hxw' : x ≠ w := hxw
    have hpair15 : c (i + 1) ≠ c (i + 5) := hne15
    have h1 : ({c (i + 5), w, x} : Finset V).card = 3 := by
      have hn5 : c (i + 5) ∉ ({w, x} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hw5 h.symm
        · exact hx5 h.symm
      have hnw : w ∉ ({x} : Finset V) := by
        simp only [Finset.mem_singleton]; exact hxw'.symm
      rw [Finset.card_insert_of_notMem hn5, Finset.card_insert_of_notMem hnw,
        Finset.card_singleton]
    have hn1 : c (i + 1) ∉ ({c (i + 5), w, x} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact hpair15 h
      · exact hw1 h.symm
      · exact hx1 h.symm
    rw [Finset.card_insert_of_notMem hn1, h1]
  have hcard3 : (G.neighborFinset v).card = 3 := hcard
  have hle : (({c (i + 1), c (i + 5), w, x} : Finset V)).card ≤ (G.neighborFinset v).card :=
    Finset.card_le_card hsub'
  omega

end Erdos64H1Leaf

theorem H1_closed : H1 := by
  intro V G _ _ hconn _hnobr hdeg hvt _hnbip htf _hpair hc4 hc5 hc6 hc8 _hc16
    hcov6 huniq hcollar hnopar _h6dvd _hge42 _hpow _h2p _hinv
  classical
  -- Hexagons partition `V` and every vertex has exactly one external neighbour,
  -- so the external edges form a perfect matching and the hexagon quotient is
  -- `6`-regular.  The remaining goal is the ring-of-hexagons lift to a cycle of
  -- length `2^k`; that is not yet formalized.
  have hpart := Erdos64H1Leaf.hexBlk_partition (G := G) hcov6 huniq
  have hext : ∀ v : V, ∃! w : V, G.Adj v w ∧ w ∉ Erdos64H1Leaf.hexBlk hcov6 v := by
    intro v
    obtain ⟨w, hw, hwout, huniq'⟩ := Erdos64H1Leaf.exists_external_unique (G := G)
      (hcov6 := hcov6) hdeg hc4 htf (Erdos64H1Leaf.hexBlk_self hcov6 v)
    exact ⟨w, ⟨hw, hwout⟩, fun _ h => huniq' _ h.1 h.2⟩
  -- Remaining goal: `∃ k ≥ 2, cycleGraph (2^k) ⊑ G`.
  sorry
