import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1
import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Verified special case of Erdős 713(ii): the theta graph with three paths of length three has exponent 4/3. -/

namespace Theta33


/-! The theta graph with three internally disjoint paths of length three. -/

open SimpleGraph Finset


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




/-! Counting core for the theta(3,3) upper bound (Bukh–Tait, case ℓ = 3). -/

open SimpleGraph Finset


noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Common neighbours of `r` and `u`. -/
def common (X : SimpleGraph V) [DecidableRel X.Adj] (r u : V) : Finset V :=
  X.neighborFinset r ∩ X.neighborFinset u

/-- Vertices other than `r` with more than three common neighbours with `r`. -/
def bad (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) : Finset V :=
  univ.filter (fun u => u ≠ r ∧ 3 < (common X r u).card)

/-- The first layer: the neighbours of the root. -/
def L1 (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) : Finset V :=
  X.neighborFinset r

/-- The second layer: non-bad vertices at distance two from the root. -/
def L2 (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) : Finset V :=
  univ.filter (fun u => u ≠ r ∧ ¬ X.Adj r u ∧
    (∃ a ∈ L1 X r, X.Adj a u) ∧ (common X r u).card ≤ 3)

/-- The third layer: vertices outside the first layer adjacent to the second. -/
def L3 (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) : Finset V :=
  univ.filter (fun u => u ∉ L1 X r ∧ ∃ v ∈ L2 X r, X.Adj u v)

variable (X : SimpleGraph V) [DecidableRel X.Adj]

theorem mem_L2 {r u : V} :
    u ∈ L2 X r ↔ u ≠ r ∧ ¬ X.Adj r u ∧
      (∃ a ∈ L1 X r, X.Adj a u) ∧ (common X r u).card ≤ 3 := by
  simp [L2]

theorem mem_L3 {r u : V} :
    u ∈ L3 X r ↔ u ∉ L1 X r ∧ ∃ v ∈ L2 X r, X.Adj u v := by
  simp [L3]

theorem mem_bad {r u : V} :
    u ∈ bad X r ↔ u ≠ r ∧ 3 < (common X r u).card := by
  simp [bad]

/-- Lemma 4 of Bukh–Tait: a neighbour of `r` is adjacent to at most two
bad vertices, else three disjoint 3-paths between the neighbour and `r` give a
copy of the theta graph. -/
theorem bad_neighbor_bound (hX : theta33.Free X) (hbip : X.IsBipartite) (r : V) :
    ∀ v1 ∈ X.neighborFinset r, (X.neighborFinset v1 ∩ bad X r).card ≤ 2 := by
  classical
  obtain ⟨c, hc⟩ := hbip
  intro v1 hv1
  by_contra hle
  have h3 : 3 ≤ (X.neighborFinset v1 ∩ bad X r).card := by omega
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (s := X.neighborFinset v1 ∩ bad X r) h3
  let e : t ≃ Fin 3 := Finset.equivFinOfCardEq htcard
  let u : Fin 3 → V := fun i => (e.symm i).val
  have hu_mem (i : Fin 3) : u i ∈ X.neighborFinset v1 ∩ bad X r := htsub (e.symm i).property
  have hu_adj (i : Fin 3) : X.Adj v1 (u i) := by
    have := (Finset.mem_inter.mp (hu_mem i)).1
    simpa using this
  have hu_bad (i : Fin 3) : u i ∈ bad X r := (Finset.mem_inter.mp (hu_mem i)).2
  have hu_ne_r (i : Fin 3) : u i ≠ r := ((mem_bad (X := X)).mp (hu_bad i)).1
  have hu_common (i : Fin 3) : 3 < (common X r (u i)).card := ((mem_bad (X := X)).mp (hu_bad i)).2
  have hu_inj : Function.Injective u := by
    intro i j h
    exact e.symm.injective (Subtype.ext h)
  have hv1_adj_r : X.Adj r v1 := by simpa using hv1
  have hloop : v1 ≠ r := (X.ne_of_adj hv1_adj_r).symm
  have hcard (i : Fin 3) : 4 ≤ (common X r (u i)).card := by
    have := hu_common i; omega
  obtain ⟨z0, hz0mem, hz0not⟩ :
      ∃ z ∈ common X r (u 0), z ∉ ({v1} : Finset V) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [Finset.card_singleton]
    have := hcard 0; omega
  have hz0_ne_v1 : z0 ≠ v1 := by simpa using hz0not
  obtain ⟨z1, hz1mem, hz1not⟩ :
      ∃ z ∈ common X r (u 1), z ∉ ({v1, z0} : Finset V) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [Finset.card_insert_of_notMem (by simpa [eq_comm] using hz0_ne_v1), Finset.card_singleton]
    have := hcard 1; omega
  have hz1_ne_v1 : z1 ≠ v1 := by
    have := hz1not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.1
  have hz1_ne_z0 : z1 ≠ z0 := by
    have := hz1not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2
  obtain ⟨z2, hz2mem, hz2not⟩ :
      ∃ z ∈ common X r (u 2), z ∉ ({v1, z0, z1} : Finset V) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have hv1_not : v1 ∉ ({z0, z1} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by simpa [eq_comm] using hz0_ne_v1, by simpa [eq_comm] using hz1_ne_v1⟩
    have hz0_not : z0 ∉ ({z1} : Finset V) := by simpa [eq_comm] using hz1_ne_z0
    rw [Finset.card_insert_of_notMem hv1_not, Finset.card_insert_of_notMem hz0_not,
      Finset.card_singleton]
    have := hcard 2; omega
  have hz2_ne_v1 : z2 ≠ v1 := by
    have := hz2not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.1
  have hz2_ne_z0 : z2 ≠ z0 := by
    have := hz2not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2.1
  have hz2_ne_z1 : z2 ≠ z1 := by
    have := hz2not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2.2
  let z : Fin 3 → V := ![z0, z1, z2]
  have hzmem (i : Fin 3) : z i ∈ common X r (u i) := by
    fin_cases i <;> simp [z, hz0mem, hz1mem, hz2mem]
  have hz_adj_r (i : Fin 3) : X.Adj r (z i) := by
    have := (Finset.mem_inter.mp (hzmem i)).1
    simpa using this
  have hz_adj_u (i : Fin 3) : X.Adj (z i) (u i) := by
    have h := (Finset.mem_inter.mp (hzmem i)).2
    simpa [SimpleGraph.adj_comm] using h
  have hz_ne_v1 : ∀ i : Fin 3, z i ≠ v1 := by
    intro i; fin_cases i
    · simpa [z] using hz0_ne_v1
    · simpa [z] using hz1_ne_v1
    · simpa [z] using hz2_ne_v1
  have hz_inj : Function.Injective z := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [z] at h ⊢
    · exact (hz1_ne_z0 h.symm).elim
    · exact (hz2_ne_z0 h.symm).elim
    · exact (hz1_ne_z0 h).elim
    · exact (hz2_ne_z1 h.symm).elim
    · exact (hz2_ne_z0 h).elim
    · exact (hz2_ne_z1 h).elim
  have hzu : ∀ i j : Fin 3, z i ≠ u j := by
    intro i j h
    have h1c : c (z i) ≠ c r := hc (hz_adj_r i).symm
    have h4c : c (u j) = c r := by
      have h2c : c (u j) ≠ c v1 := hc (hu_adj j).symm
      have h3c : c r ≠ c v1 := hc hv1_adj_r
      apply Fin.eq_of_val_eq
      have h2v : (c (u j)).val ≠ (c v1).val := fun h => h2c (Fin.eq_of_val_eq h)
      have h3v : (c r).val ≠ (c v1).val := fun h => h3c (Fin.eq_of_val_eq h)
      have b1 : (c (u j)).val < 2 := (c (u j)).isLt
      have b2 : (c v1).val < 2 := (c v1).isLt
      have b3 : (c r).val < 2 := (c r).isLt
      omega
    rw [h] at h1c
    exact h1c h4c
  exact hX (theta33_contained_of_three_paths X r v1 z u hz_adj_r
    (fun i => hz_adj_u i) (fun i => (hu_adj i).symm) hz_inj hu_inj hzu
    (fun i => (X.ne_of_adj (hz_adj_r i)).symm) hu_ne_r hz_ne_v1
    (fun i => (X.ne_of_adj (hu_adj i)).symm) (X.ne_of_adj hv1_adj_r))

/-- Every neighbour `v1` of the root has at least `d - 3` children in the
second layer, where `d` is the minimum degree. -/
theorem L1_child_bound {d : ℕ} (hmin : ∀ v, d ≤ X.degree v) (hX : theta33.Free X)
    (hbip : X.IsBipartite) (r : V) :
    ∀ v1 ∈ L1 X r, d - 3 ≤ (X.neighborFinset v1 ∩ L2 X r).card := by
  classical
  have hbip' : X.IsBipartite := hbip
  obtain ⟨c, hc⟩ := hbip
  intro v1 hv1
  have hv1_adj_r : X.Adj r v1 := by simpa [L1] using hv1
  have hsub : X.neighborFinset v1 ⊆
      insert r ((X.neighborFinset v1 ∩ L2 X r) ∪ (X.neighborFinset v1 ∩ bad X r)) := by
    intro u hu
    have huv1 : X.Adj v1 u := by simpa using hu
    by_cases hur : u = r
    · simp [hur]
    have hnotadj : ¬ X.Adj r u := by
      intro hru
      have h1c : c r ≠ c u := hc hru
      have h2c : c u ≠ c v1 := hc huv1.symm
      have h3c : c v1 ≠ c r := hc hv1_adj_r.symm
      have b1 : (c r).val < 2 := (c r).isLt
      have b2 : (c u).val < 2 := (c u).isLt
      have b3 : (c v1).val < 2 := (c v1).isLt
      have h1v : (c r).val ≠ (c u).val := fun h => h1c (Fin.eq_of_val_eq h)
      have h2v : (c u).val ≠ (c v1).val := fun h => h2c (Fin.eq_of_val_eq h)
      have h3v : (c v1).val ≠ (c r).val := fun h => h3c (Fin.eq_of_val_eq h)
      omega
    by_cases hbad : u ∈ bad X r
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, hbad⟩))
    · have huL2 : u ∈ L2 X r := by
        rw [mem_L2]
        refine ⟨hur, hnotadj, ⟨v1, hv1, huv1⟩, ?_⟩
        by_contra hle
        exact hbad ((mem_bad (X := X)).mpr ⟨hur, by omega⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huL2⟩))
  have hcard := Finset.card_le_card hsub
  have hnotmem : r ∉ ((X.neighborFinset v1 ∩ L2 X r) ∪
      (X.neighborFinset v1 ∩ bad X r)) := by
    simp only [Finset.mem_union, Finset.mem_inter, not_or]
    constructor
    · rintro ⟨-, hr⟩
      exact ((mem_L2 (X := X)).mp hr).1 rfl
    · rintro ⟨-, hr⟩
      exact ((mem_bad (X := X)).mp hr).1 rfl
  have hcard2 : (insert r ((X.neighborFinset v1 ∩ L2 X r) ∪
      (X.neighborFinset v1 ∩ bad X r))).card =
      1 + ((X.neighborFinset v1 ∩ L2 X r) ∪ (X.neighborFinset v1 ∩ bad X r)).card := by
    rw [Finset.card_insert_of_notMem hnotmem]
    omega
  have hunion : ((X.neighborFinset v1 ∩ L2 X r) ∪ (X.neighborFinset v1 ∩ bad X r)).card ≤
      (X.neighborFinset v1 ∩ L2 X r).card + (X.neighborFinset v1 ∩ bad X r).card :=
    Finset.card_union_le _ _
  have hbadbound := bad_neighbor_bound (X := X) hX hbip' r v1 hv1
  have hdeg : d ≤ (X.neighborFinset v1).card := by
    have := hmin v1
    simpa using this
  omega

/-- The third-layer vertices that descend from `v1` and have more than three
common neighbours with `v1`; edges from them to the neighbours of `v1` are cut. -/
def Bad3 (X : SimpleGraph V) [DecidableRel X.Adj] (r v1 : V) : Finset V :=
  (L3 X r).filter (fun v3 =>
    (∃ v2 ∈ L2 X r, X.Adj v1 v2 ∧ X.Adj v2 v3) ∧ 3 < (common X v1 v3).card)

/-- The set of cut edges. -/
def deletedSet (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) : Set (Sym2 V) :=
  {e | ∃ v1 ∈ L1 X r, ∃ b ∈ Bad3 X r v1, ∃ a ∈ X.neighborFinset v1, e = s(a, b)}

/-- The graph `H`: `X` with all edges between a bad third-layer descendant and
the corresponding first-layer vertex removed. -/
def H (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) : SimpleGraph V :=
  X.deleteEdges (deletedSet X r)

theorem mem_Bad3 {r v1 v3 : V} :
    v3 ∈ Bad3 X r v1 ↔
      (v3 ∈ L3 X r ∧ (∃ v2 ∈ L2 X r, X.Adj v1 v2 ∧ X.Adj v2 v3) ∧
        3 < (common X v1 v3).card) := by
  simp [Bad3]

theorem Bad3_subset_bad {r v1 : V} (hv1 : v1 ∈ L1 X r) :
    Bad3 X r v1 ⊆ bad X v1 := by
  intro v3 hv3
  rw [mem_Bad3] at hv3
  have hnotL1 : v3 ∉ L1 X r := (mem_L3 (X := X)).mp hv3.1 |>.1
  have hv3ne : v3 ≠ v1 := fun h => hnotL1 (h ▸ hv1)
  exact (mem_bad (X := X)).mpr ⟨hv3ne, hv3.2.2⟩

theorem H_le : H X r ≤ X := X.deleteEdges_le _

private lemma fin2_eq_of_ne_ne {a b c : Fin 2} (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  apply Fin.eq_of_val_eq
  have h1 : a.val ≠ b.val := fun h => hab (Fin.eq_of_val_eq h)
  have h2 : c.val ≠ b.val := fun h => hcb (Fin.eq_of_val_eq h)
  have b1 := a.isLt
  have b2 := b.isLt
  have b3 := c.isLt
  omega

/-- The second and third layers are disjoint in a bipartite graph. -/
theorem L2_disjoint_L3 (hbip : X.IsBipartite) (r : V) : Disjoint (L2 X r) (L3 X r) := by
  classical
  obtain ⟨c, hc⟩ := hbip
  rw [Finset.disjoint_left]
  intro u hu2 hu3
  have hu2' := (mem_L2 (X := X)).mp hu2
  obtain ⟨a, haL1, hau⟩ := hu2'.2.2.1
  have ha_adj : X.Adj r a := by simpa [L1] using haL1
  have hcu : c u = c r := fin2_eq_of_ne_ne (hc hau).symm (hc ha_adj)
  obtain ⟨v, hvL2, huv⟩ := (mem_L3 (X := X)).mp hu3 |>.2
  have hv2' := (mem_L2 (X := X)).mp hvL2
  obtain ⟨a', ha'L1, ha'v⟩ := hv2'.2.2.1
  have ha'_adj : X.Adj r a' := by simpa [L1] using ha'L1
  have hcv : c v = c r := fin2_eq_of_ne_ne (hc ha'v).symm (hc ha'_adj)
  exact hc huv (hcu.trans hcv.symm)

/-- The neighbours of `v2` in `L3` that lose an edge in `H`: those that are bad
third-layer descendants of one of the parents of `v2`. -/
def victims (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) (v2 : V) : Finset V :=
  (X.neighborFinset v2 ∩ L3 X r).filter (fun v3 =>
    ∃ v1 ∈ X.neighborFinset v2 ∩ L1 X r, v3 ∈ Bad3 X r v1)

theorem H_neighbor_L3_eq (hbip : X.IsBipartite) {r v2 : V} (hv2 : v2 ∈ L2 X r) :
    (H X r).neighborFinset v2 ∩ L3 X r =
      (X.neighborFinset v2 ∩ L3 X r) \ victims X r v2 := by
  classical
  ext v3
  constructor
  · intro hv
    rw [Finset.mem_inter] at hv
    have hHadj : (H X r).Adj v2 v3 := by simpa using hv.1
    have hL3 : v3 ∈ L3 X r := hv.2
    have hX : X.Adj v2 v3 := by
      rw [H, SimpleGraph.deleteEdges_adj] at hHadj
      exact hHadj.1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨by simpa using hX, hL3⟩, ?_⟩
    intro hvict
    rw [victims, Finset.mem_filter] at hvict
    obtain ⟨-, v1, hv1, hv1bad⟩ := hvict
    have hv1' := Finset.mem_inter.mp hv1
    have hdel : s(v2, v3) ∈ deletedSet X r := by
      rw [deletedSet]
      exact ⟨v1, hv1'.2, v3, hv1bad, v2,
        by simpa [SimpleGraph.adj_comm] using hv1'.1, rfl⟩
    rw [H, SimpleGraph.deleteEdges_adj] at hHadj
    exact hHadj.2 hdel
  · intro hv
    rw [Finset.mem_sdiff] at hv
    obtain ⟨hmem, hnotvict⟩ := hv
    rw [Finset.mem_inter] at hmem
    have hX : X.Adj v2 v3 := by simpa using hmem.1
    have hL3 : v3 ∈ L3 X r := hmem.2
    refine Finset.mem_inter.mpr ⟨?_, hL3⟩
    rw [SimpleGraph.mem_neighborFinset]
    show (X.deleteEdges (deletedSet X r)).Adj v2 v3
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hX, ?_⟩
    intro hdel
    rw [deletedSet] at hdel
    obtain ⟨v1, hv1L1, b, hbBad, a, haN, heq⟩ := hdel
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- a = v2, b = v3
      have hv2N : v2 ∈ X.neighborFinset v1 := by simpa using haN
      have hv1parent : v1 ∈ X.neighborFinset v2 ∩ L1 X r :=
        Finset.mem_inter.mpr ⟨by simpa [SimpleGraph.adj_comm] using hv2N, hv1L1⟩
      exact hnotvict (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨by simpa using hX, hL3⟩,
        v1, hv1parent, hbBad⟩)
    · -- a = v3, b = v2: then v2 is in Bad3, hence in L3, contradicting L2
      have hv2L3 : v2 ∈ L3 X r := (Finset.mem_filter.mp hbBad).1
      exact (Finset.disjoint_left.mp (L2_disjoint_L3 (X := X) hbip (r := r)) hv2 hv2L3).elim

/-- Pairs `(v1, v2)` with `v1` in the first layer, `v2` in the second,
`v1 v2` an edge of `X` and `v2 v3` an edge of `H`. -/
def pairSet (X : SimpleGraph V) [DecidableRel X.Adj] (r : V) (v3 : V) : Finset (V × V) :=
  (L1 X r ×ˢ L2 X r).filter (fun p => X.Adj p.1 p.2 ∧ (H X r).Adj p.2 v3)

theorem L1_disjoint_L2 : Disjoint (L1 X r) (L2 X r) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact (mem_L2 (X := X)).mp hu2 |>.2.1 (by simpa [L1] using hu1)

theorem L1_disjoint_L3 : Disjoint (L1 X r) (L3 X r) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu3
  exact (mem_L3 (X := X)).mp hu3 |>.1 hu1

/-- A fixed first coordinate has at most three partners in `pairSet`. -/
theorem pair_left_fiber_le (hX : theta33.Free X) (hbip : X.IsBipartite) {r v3 : V}
    (hv3 : v3 ∈ L3 X r) {p : V × V} (hp : p ∈ pairSet X r v3) :
    ((pairSet X r v3).filter (fun q => q.1 = p.1)).card ≤ 3 := by
  classical
  rw [pairSet, Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨hpL1, hpL2⟩, hpAdj, hpH⟩ := hp
  have hpL1' : p.1 ∈ L1 X r := hpL1
  have hp_ne_bad : v3 ∉ Bad3 X r p.1 := by
    intro hb
    have hdel : s(p.2, v3) ∈ deletedSet X r := by
      rw [deletedSet]
      exact ⟨p.1, hpL1', v3, hb, p.2, by simpa using hpAdj, rfl⟩
    have hH := hpH
    rw [H, SimpleGraph.deleteEdges_adj] at hH
    exact hH.2 hdel
  have hcommon : (common X p.1 v3).card ≤ 3 := by
    by_contra hle
    apply hp_ne_bad
    rw [mem_Bad3]
    refine ⟨hv3, ⟨p.2, hpL2, hpAdj, ?_⟩, by omega⟩
    rw [H, SimpleGraph.deleteEdges_adj] at hpH
    exact hpH.1
  calc ((pairSet X r v3).filter (fun q => q.1 = p.1)).card
      ≤ (common X p.1 v3).card := by
        apply Finset.card_le_card_of_injOn (fun q : V × V => q.2)
        · intro q hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          obtain ⟨hqP, hq1⟩ := hq
          rw [pairSet, Finset.mem_filter, Finset.mem_product] at hqP
          obtain ⟨⟨hqL1, hqL2⟩, hqAdj, hqH⟩ := hqP
          change q.2 ∈ common X p.1 v3
          rw [common, Finset.mem_inter]
          exact ⟨by simpa [← hq1] using hqAdj, by simpa using hqH.1.symm⟩
        · intro q hq q' hq' heq
          rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
          have hq1 := hq.2
          have hq1' := hq'.2
          exact Prod.ext (by rw [hq1, hq1']) heq
    _ ≤ 3 := hcommon

/-- A fixed second coordinate has at most three partners in `pairSet`. -/
theorem pair_right_fiber_le (hX : theta33.Free X) (hbip : X.IsBipartite) {r v3 : V}
    (hv3 : v3 ∈ L3 X r) {p : V × V} (hp : p ∈ pairSet X r v3) :
    ((pairSet X r v3).filter (fun q => q.2 = p.2)).card ≤ 3 := by
  classical
  rw [pairSet, Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨hpL1, hpL2⟩, hpAdj, hpH⟩ := hp
  have hcommon : (common X r p.2).card ≤ 3 := (mem_L2 (X := X)).mp hpL2 |>.2.2.2
  calc ((pairSet X r v3).filter (fun q => q.2 = p.2)).card
      ≤ (common X r p.2).card := by
        apply Finset.card_le_card_of_injOn (fun q : V × V => q.1)
        · intro q hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          obtain ⟨hqP, hq2⟩ := hq
          rw [pairSet, Finset.mem_filter, Finset.mem_product] at hqP
          obtain ⟨⟨hqL1, hqL2⟩, hqAdj, hqH⟩ := hqP
          change q.1 ∈ common X r p.2
          rw [common, Finset.mem_inter]
          exact ⟨by simpa [L1] using hqL1, by simpa [← hq2, SimpleGraph.adj_comm] using hqAdj⟩
        · intro q hq q' hq' heq
          rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
          have hq2 := hq.2
          have hq2' := hq'.2
          exact Prod.ext heq (by rw [hq2, hq2'])
    _ ≤ 3 := hcommon

/-- A pair has at most six pairs sharing one of its coordinates. -/
theorem pair_forbidden_le (hX : theta33.Free X) (hbip : X.IsBipartite) {r v3 : V}
    (hv3 : v3 ∈ L3 X r) {p : V × V} (hp : p ∈ pairSet X r v3) :
    ((pairSet X r v3).filter (fun q => q.1 = p.1 ∨ q.2 = p.2)).card ≤ 6 := by
  classical
  have hsub : (pairSet X r v3).filter (fun q => q.1 = p.1 ∨ q.2 = p.2) ⊆
      (pairSet X r v3).filter (fun q => q.1 = p.1) ∪
        (pairSet X r v3).filter (fun q => q.2 = p.2) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact hq.2.elim (fun h => Or.inl ⟨hq.1, h⟩) (fun h => Or.inr ⟨hq.1, h⟩)
  calc ((pairSet X r v3).filter (fun q => q.1 = p.1 ∨ q.2 = p.2)).card
      ≤ ((pairSet X r v3).filter (fun q => q.1 = p.1) ∪
          (pairSet X r v3).filter (fun q => q.2 = p.2)).card := Finset.card_le_card hsub
    _ ≤ ((pairSet X r v3).filter (fun q => q.1 = p.1)).card +
          ((pairSet X r v3).filter (fun q => q.2 = p.2)).card := Finset.card_union_le _ _
    _ ≤ 3 + 3 := by
        gcongr
        · exact pair_left_fiber_le X hX hbip hv3 hp
        · exact pair_right_fiber_le X hX hbip hv3 hp
    _ = 6 := by norm_num

/-- At most twelve pairs end at a fixed vertex of the third layer. -/
theorem pair_fiber_bound (hX : theta33.Free X) (hbip : X.IsBipartite) {r v3 : V}
    (hv3 : v3 ∈ L3 X r) : (pairSet X r v3).card ≤ 12 := by
  classical
  by_contra hle
  have hP : 13 ≤ (pairSet X r v3).card := by omega
  have hpos : 0 < (pairSet X r v3).card := by omega
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp hpos
  have hF1 := pair_forbidden_le X hX hbip hv3 hp1
  obtain ⟨p2, hp2P, hp2not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := (pairSet X r v3).filter
      (fun q => q.1 = p1.1 ∨ q.2 = p1.2)) (t := pairSet X r v3) (by omega)
  have hp2not' : ¬(p2 ∈ pairSet X r v3 ∧ (p2.1 = p1.1 ∨ p2.2 = p1.2)) := by
    simpa only [Finset.mem_filter] using hp2not
  have hp2dist : p2.1 ≠ p1.1 ∧ p2.2 ≠ p1.2 := by
    have h : ¬(p2.1 = p1.1 ∨ p2.2 = p1.2) := fun h => hp2not' ⟨hp2P, h⟩
    rw [not_or] at h
    exact ⟨fun heq => h.1 heq, fun heq => h.2 heq⟩
  have hF2 := pair_forbidden_le X hX hbip hv3 hp2P
  have hFunion : ((pairSet X r v3).filter (fun q => q.1 = p1.1 ∨ q.2 = p1.2) ∪
      (pairSet X r v3).filter (fun q => q.1 = p2.1 ∨ q.2 = p2.2)).card ≤ 12 := by
    calc _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 6 + 6 := by gcongr
      _ = 12 := by norm_num
  obtain ⟨p3, hp3P, hp3not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := (pairSet X r v3).filter
      (fun q => q.1 = p1.1 ∨ q.2 = p1.2) ∪
        (pairSet X r v3).filter (fun q => q.1 = p2.1 ∨ q.2 = p2.2))
      (t := pairSet X r v3) (by omega)
  have hp3not' : ¬((p3 ∈ pairSet X r v3 ∧ (p3.1 = p1.1 ∨ p3.2 = p1.2)) ∨
      (p3 ∈ pairSet X r v3 ∧ (p3.1 = p2.1 ∨ p3.2 = p2.2))) := by
    simpa only [Finset.mem_union, Finset.mem_filter] using hp3not
  have hp3dist : p3.1 ≠ p1.1 ∧ p3.2 ≠ p1.2 ∧ p3.1 ≠ p2.1 ∧ p3.2 ≠ p2.2 := by
    have h1 : ¬(p3.1 = p1.1 ∨ p3.2 = p1.2) := fun h => hp3not' (Or.inl ⟨hp3P, h⟩)
    have h2 : ¬(p3.1 = p2.1 ∨ p3.2 = p2.2) := fun h => hp3not' (Or.inr ⟨hp3P, h⟩)
    rw [not_or] at h1 h2
    exact ⟨fun heq => h1.1 heq, fun heq => h1.2 heq,
      fun heq => h2.1 heq, fun heq => h2.2 heq⟩
  -- extract the path data
  have pdata (q : V × V) (hq : q ∈ pairSet X r v3) :
      q.1 ∈ L1 X r ∧ q.2 ∈ L2 X r ∧ X.Adj q.1 q.2 ∧ (H X r).Adj q.2 v3 := by
    rw [pairSet, Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩
  obtain ⟨hp1L1, hp1L2, hp1adj, hp1H⟩ := pdata p1 hp1
  obtain ⟨hp2L1, hp2L2, hp2adj, hp2H⟩ := pdata p2 hp2P
  obtain ⟨hp3L1, hp3L2, hp3adj, hp3H⟩ := pdata p3 hp3P
  let a : Fin 3 → V := ![p1.1, p2.1, p3.1]
  let b : Fin 3 → V := ![p1.2, p2.2, p3.2]
  have h0 (i : Fin 3) : X.Adj r (a i) := by
    fin_cases i
    · simpa [a] using (by simpa [L1] using hp1L1 : X.Adj r p1.1)
    · simpa [a] using (by simpa [L1] using hp2L1 : X.Adj r p2.1)
    · simpa [a] using (by simpa [L1] using hp3L1 : X.Adj r p3.1)
  have h1 (i : Fin 3) : X.Adj (a i) (b i) := by
    fin_cases i
    · simpa [a, b] using hp1adj
    · simpa [a, b] using hp2adj
    · simpa [a, b] using hp3adj
  have h2 (i : Fin 3) : X.Adj (b i) v3 := by
    fin_cases i
    · have h := hp1H; rw [H, SimpleGraph.deleteEdges_adj] at h; simpa [b] using h.1
    · have h := hp2H; rw [H, SimpleGraph.deleteEdges_adj] at h; simpa [b] using h.1
    · have h := hp3H; rw [H, SimpleGraph.deleteEdges_adj] at h; simpa [b] using h.1
  have ha_inj : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [a] at h ⊢
    · exact (hp2dist.1 h.symm).elim
    · exact (hp3dist.1 h.symm).elim
    · exact (hp2dist.1 h).elim
    · exact (hp3dist.2.2.1 h.symm).elim
    · exact (hp3dist.1 h).elim
    · exact (hp3dist.2.2.1 h).elim
  have hb_inj : Function.Injective b := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [b] at h ⊢
    · exact (hp2dist.2 h.symm).elim
    · exact (hp3dist.2.1 h.symm).elim
    · exact (hp2dist.2 h).elim
    · exact (hp3dist.2.2.2 h.symm).elim
    · exact (hp3dist.2.1 h).elim
    · exact (hp3dist.2.2.2 h).elim
  have hAB : ∀ i j, a i ≠ b j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [a, b] at h
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp1L1 (h ▸ hp1L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp1L1 (h ▸ hp2L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp1L1 (h ▸ hp3L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp2L1 (h ▸ hp1L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp2L1 (h ▸ hp2L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp2L1 (h ▸ hp3L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp3L1 (h ▸ hp1L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp3L1 (h ▸ hp2L2)).elim
    · exact (Finset.disjoint_left.mp (L1_disjoint_L2 (X := X) (r := r)) hp3L1 (h ▸ hp3L2)).elim
  have hrA : ∀ i, a i ≠ r := by
    intro i
    have := h0 i
    exact (X.ne_of_adj this).symm
  have hrB : ∀ i, b i ≠ r := by
    intro i; fin_cases i
    · exact (mem_L2 (X := X)).mp hp1L2 |>.1
    · exact (mem_L2 (X := X)).mp hp2L2 |>.1
    · exact (mem_L2 (X := X)).mp hp3L2 |>.1
  have hvA : ∀ i, a i ≠ v3 := by
    intro i; fin_cases i
    · exact fun h => (Finset.disjoint_left.mp (L1_disjoint_L3 (X := X) (r := r)) (h ▸ hp1L1)) hv3
    · exact fun h => (Finset.disjoint_left.mp (L1_disjoint_L3 (X := X) (r := r)) (h ▸ hp2L1)) hv3
    · exact fun h => (Finset.disjoint_left.mp (L1_disjoint_L3 (X := X) (r := r)) (h ▸ hp3L1)) hv3
  have hvB : ∀ i, b i ≠ v3 := by
    intro i; fin_cases i
    · exact fun h => (Finset.disjoint_left.mp (L2_disjoint_L3 (X := X) hbip (r := r)) (h ▸ hp1L2)) hv3
    · exact fun h => (Finset.disjoint_left.mp (L2_disjoint_L3 (X := X) hbip (r := r)) (h ▸ hp2L2)) hv3
    · exact fun h => (Finset.disjoint_left.mp (L2_disjoint_L3 (X := X) hbip (r := r)) (h ▸ hp3L2)) hv3
  have hrv : r ≠ v3 := by
    intro h
    obtain ⟨v2, hv2, hv3v2⟩ := (mem_L3 (X := X)).mp hv3 |>.2
    exact ((mem_L2 (X := X)).mp hv2).2.1 (by rw [h]; exact hv3v2)
  exact hX (theta33_contained_of_three_paths X r v3 a b h0 h1 h2 ha_inj hb_inj hAB
    hrA hrB hvA hvB hrv)

/-- Every vertex of the second layer has at least `d - 9` neighbours in the
third layer in the cut graph `H`, where `d` is the minimum degree. -/
theorem L2_child_bound {d : ℕ} (hmin : ∀ v, d ≤ X.degree v) (hX : theta33.Free X)
    (hbip : X.IsBipartite) (r : V) :
    ∀ v2 ∈ L2 X r, d - 9 ≤ ((H X r).neighborFinset v2 ∩ L3 X r).card := by
  classical
  intro v2 hv2
  let parents : Finset V := X.neighborFinset v2 ∩ L1 X r
  have hparents_le : parents.card ≤ 3 := by
    have hsub : parents ⊆ common X r v2 := by
      intro u hu
      simp only [parents, Finset.mem_inter] at hu
      rw [common, Finset.mem_inter]
      exact ⟨hu.2, hu.1⟩
    calc parents.card ≤ (common X r v2).card := Finset.card_le_card hsub
      _ ≤ 3 := (mem_L2 (X := X)).mp hv2 |>.2.2.2
  have hNsub : X.neighborFinset v2 ⊆ parents ∪ (X.neighborFinset v2 ∩ L3 X r) := by
    intro u hu
    by_cases huL1 : u ∈ L1 X r
    · exact Finset.mem_union_left _ (by
        simp only [parents, Finset.mem_inter]
        exact ⟨hu, huL1⟩)
    · have huL3 : u ∈ L3 X r := by
        rw [mem_L3]
        refine ⟨huL1, v2, hv2, ?_⟩
        simpa [SimpleGraph.adj_comm] using hu
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, huL3⟩)
  have hdisj : Disjoint parents (X.neighborFinset v2 ∩ L3 X r) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [parents, Finset.mem_inter] at hu1
    rw [Finset.mem_inter] at hu2
    exact (Finset.disjoint_left.mp (L1_disjoint_L3 (X := X) (r := r)) hu1.2) hu2.2
  have hL3card : d - parents.card ≤ (X.neighborFinset v2 ∩ L3 X r).card := by
    have hle := Finset.card_le_card hNsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hdeg : d ≤ (X.neighborFinset v2).card := by
      have := hmin v2
      simpa using this
    omega
  have hvictims_sub : victims X r v2 ⊆
      parents.biUnion (fun v1 => X.neighborFinset v2 ∩ Bad3 X r v1) := by
    intro v3 hv3
    rw [victims, Finset.mem_filter] at hv3
    obtain ⟨hv3N, v1, hv1, hv1bad⟩ := hv3
    rw [Finset.mem_biUnion]
    exact ⟨v1, hv1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv3N).1, hv1bad⟩⟩
  have hterm (v1 : V) (hv1 : v1 ∈ parents) :
      (X.neighborFinset v2 ∩ Bad3 X r v1).card ≤ 2 := by
    have hv1L1 : v1 ∈ L1 X r := (Finset.mem_inter.mp hv1).2
    have hv2N : v2 ∈ X.neighborFinset v1 := by
      have h := (Finset.mem_inter.mp hv1).1
      simpa [SimpleGraph.adj_comm] using h
    calc (X.neighborFinset v2 ∩ Bad3 X r v1).card
        ≤ (X.neighborFinset v2 ∩ bad X v1).card :=
          Finset.card_le_card (Finset.inter_subset_inter_left (Bad3_subset_bad X hv1L1))
      _ ≤ 2 := bad_neighbor_bound (X := X) hX hbip v1 v2 hv2N
  have hvictims_le : (victims X r v2).card ≤ 6 := by
    calc (victims X r v2).card
        ≤ (parents.biUnion (fun v1 => X.neighborFinset v2 ∩ Bad3 X r v1)).card :=
          Finset.card_le_card hvictims_sub
      _ ≤ ∑ v1 ∈ parents, (X.neighborFinset v2 ∩ Bad3 X r v1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v1 ∈ parents, 2 := Finset.sum_le_sum hterm
      _ = 2 * parents.card := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ 6 := by omega
  rw [H_neighbor_L3_eq (X := X) hbip hv2]
  have hsub : victims X r v2 ⊆ X.neighborFinset v2 ∩ L3 X r := by
    intro x hx
    exact Finset.mem_of_mem_filter x hx
  rw [Finset.card_sdiff_of_subset hsub]
  omega

/-- The indicator sum over a layer equals the size of the intersection with a
neighbourhood. -/
theorem sum_adj_indicator {v : V} {s : Finset V} :
    (∑ x ∈ s, if X.Adj v x then 1 else 0) = (X.neighborFinset v ∩ s).card := by
  rw [Finset.card_eq_sum_ones]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]

/-- Double count: summing the pair fibers over the third layer equals summing
the `H`-degrees into the third layer over the paths through the first two
layers. -/
theorem pair_sum_eq {r : V} :
    (∑ v3 ∈ L3 X r, (pairSet X r v3).card) =
      ∑ v1 ∈ L1 X r, ∑ v2 ∈ X.neighborFinset v1 ∩ L2 X r,
        ((H X r).neighborFinset v2 ∩ L3 X r).card := by
  classical
  calc (∑ v3 ∈ L3 X r, (pairSet X r v3).card)
      = ∑ v3 ∈ L3 X r, ∑ p ∈ L1 X r ×ˢ L2 X r,
          (if X.Adj p.1 p.2 ∧ (H X r).Adj p.2 v3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro v3 _
        rw [pairSet, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ p ∈ L1 X r ×ˢ L2 X r, ∑ v3 ∈ L3 X r,
          (if X.Adj p.1 p.2 ∧ (H X r).Adj p.2 v3 then 1 else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ p ∈ L1 X r ×ˢ L2 X r,
          (if X.Adj p.1 p.2 then ((H X r).neighborFinset p.2 ∩ L3 X r).card else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : X.Adj p.1 p.2
        · rw [if_pos h]
          simp only [h, true_and]
          exact sum_adj_indicator (X := H X r)
        · rw [if_neg h]
          apply Finset.sum_eq_zero
          intro v3 _
          rw [if_neg (by tauto)]
    _ = ∑ v1 ∈ L1 X r, ∑ v2 ∈ L2 X r,
          (if X.Adj v1 v2 then ((H X r).neighborFinset v2 ∩ L3 X r).card else 0) := by
        rw [Finset.sum_product]
    _ = ∑ v1 ∈ L1 X r, ∑ v2 ∈ X.neighborFinset v1 ∩ L2 X r,
          ((H X r).neighborFinset v2 ∩ L3 X r).card := by
        apply Finset.sum_congr rfl
        intro v1 _
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp [SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]

/-- The main counting inequality: `d (d - 3) (d - 9) ≤ 12 n`. -/
theorem main_count {d : ℕ} (hmin : ∀ v, d ≤ X.degree v) (hX : theta33.Free X)
    (hbip : X.IsBipartite) (r : V) :
    d * (d - 3) * (d - 9) ≤ 12 * Fintype.card V := by
  classical
  have hlower : d * (d - 3) * (d - 9) ≤ ∑ v3 ∈ L3 X r, (pairSet X r v3).card := by
    rw [pair_sum_eq (X := X) (r := r)]
    have hinner : ∀ v1 ∈ L1 X r,
        (d - 3) * (d - 9) ≤ ∑ v2 ∈ X.neighborFinset v1 ∩ L2 X r,
          ((H X r).neighborFinset v2 ∩ L3 X r).card := by
      intro v1 hv1
      have h1 := L1_child_bound (X := X) hmin hX hbip r v1 hv1
      calc (d - 3) * (d - 9)
          ≤ (X.neighborFinset v1 ∩ L2 X r).card * (d - 9) := Nat.mul_le_mul_right _ h1
        _ = ∑ v2 ∈ X.neighborFinset v1 ∩ L2 X r, (d - 9) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v2 ∈ X.neighborFinset v1 ∩ L2 X r,
              ((H X r).neighborFinset v2 ∩ L3 X r).card := by
            apply Finset.sum_le_sum
            intro v2 hv2
            exact L2_child_bound (X := X) hmin hX hbip r v2 (Finset.mem_inter.mp hv2).2
    have houter : (L1 X r).card * ((d - 3) * (d - 9)) ≤
        ∑ v1 ∈ L1 X r, ∑ v2 ∈ X.neighborFinset v1 ∩ L2 X r,
          ((H X r).neighborFinset v2 ∩ L3 X r).card := by
      calc (L1 X r).card * ((d - 3) * (d - 9))
          = ∑ v1 ∈ L1 X r, ((d - 3) * (d - 9)) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v1 ∈ L1 X r, ∑ v2 ∈ X.neighborFinset v1 ∩ L2 X r,
              ((H X r).neighborFinset v2 ∩ L3 X r).card := by
              apply Finset.sum_le_sum
              exact hinner
    have hdeg : d ≤ (L1 X r).card := by
      have := hmin r
      simpa [L1] using this
    have hmono : d * (d - 3) * (d - 9) ≤
        (L1 X r).card * ((d - 3) * (d - 9)) := by
      calc d * (d - 3) * (d - 9) = d * ((d - 3) * (d - 9)) := by ring
        _ ≤ (L1 X r).card * ((d - 3) * (d - 9)) := Nat.mul_le_mul_right _ hdeg
    exact hmono.trans houter
  have hupper : (∑ v3 ∈ L3 X r, (pairSet X r v3).card) ≤ 12 * Fintype.card V := by
    calc (∑ v3 ∈ L3 X r, (pairSet X r v3).card)
        ≤ ∑ v3 ∈ L3 X r, 12 := by
          apply Finset.sum_le_sum
          intro v3 hv3
          exact pair_fiber_bound (X := X) hX hbip hv3
      _ = 12 * (L3 X r).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 12 * Fintype.card V := by
          apply Nat.mul_le_mul_left
          exact Finset.card_le_univ _
  exact hlower.trans hupper

end




/-! Upper bound `ex(n, θ(3,3)) = O(n^{4/3})`. -/

open SimpleGraph Finset
open scoped Classical


noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The degree of a vertex in an induced subgraph on a finset. -/
theorem degree_induce_finset (G : SimpleGraph W) [DecidableRel G.Adj]
    (s : Finset W) (v : s) :
    (G.induce (s : Set W)).degree v = (G.neighborFinset v.val ∩ s).card := by
  have himg : ((G.induce (s : Set W)).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ (s : Set W))) = G.neighborFinset v.val ∩ s := by
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ (s : Set W))), himg]

/-- The upper bound: `ex(n, θ(3,3))^3 ≤ 8000 n^4`. -/
theorem theta33_upper_cubic (n : ℕ) (hn : 1 ≤ n) :
    (extremalNumber n theta33) ^ 3 ≤ 8000 * n ^ 4 := by
  classical
  have nb : theta33 ≠ ⊥ := by
    intro h
    have hadj : theta33.Adj (Sum.inl 0) (Sum.inr (0, 0)) := by decide
    rw [h] at hadj
    exact hadj
  obtain ⟨X, _, ext⟩ := exists_isExtremal_free (V := Fin n) nb
  obtain ⟨hfree, hcard⟩ := isExtremal_free_iff.mp ext
  rw [Fintype.card_fin] at hcard
  obtain ⟨S, H, hHX, hbip, hhalf⟩ := E713BondySimonovits.exists_bipartite_sub X
  have hHfree : theta33.Free H := fun ⟨e⟩ =>
    hfree ⟨⟨⟨e, fun {u v} h => hHX (e.toHom.map_rel' h)⟩, e.injective⟩⟩
  have hHalf : extremalNumber n theta33 ≤ 2 * H.edgeFinset.card := by
    rw [← hcard]
    convert hhalf using 1
    congr 1
    ext e
    simp
  by_cases hsmall : H.edgeFinset.card ≤ 10 * n
  · have he : extremalNumber n theta33 ≤ 20 * n := by omega
    calc (extremalNumber n theta33) ^ 3 ≤ (20 * n) ^ 3 := Nat.pow_le_pow_left he 3
      _ = 8000 * n ^ 3 := by ring
      _ ≤ 8000 * n ^ 4 := by
          apply Nat.mul_le_mul_left
          calc n ^ 3 = n ^ 3 * 1 := by ring
            _ ≤ n ^ 3 * n := Nat.mul_le_mul_left _ hn
            _ = n ^ 4 := by ring
  · push Not at hsmall
    let d := (H.edgeFinset.card - 1) / n
    have hd10 : 10 ≤ d := by
      dsimp [d]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hlt : d * Fintype.card (Fin n) < H.edgeFinset.card := by
      rw [Fintype.card_fin]
      have hdiv : d * n ≤ H.edgeFinset.card - 1 := Nat.div_mul_le_self _ _
      omega
    obtain ⟨U, hne, hmin⟩ := E713BondySimonovits.exists_min_deg_sub H d hlt
    have hUne : Nonempty U := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨⟨x, hx⟩⟩
    let Z : SimpleGraph U := H.induce (U : Set (Fin n))
    have hZmin : ∀ v : U, d + 1 ≤ Z.degree v := by
      intro v
      have hv := hmin v.val v.property
      change d + 1 ≤ (H.induce (U : Set (Fin n))).degree v
      rw [degree_induce_finset]
      have hcardU : (H.neighborFinset v.val ∩ U).card = (U.filter (H.Adj v.val)).card := by
        congr 1
        ext x
        simp [and_comm]
      rw [hcardU]
      exact hv
    have hZbip : Z.IsBipartite := by
      let c : U → Fin 2 := fun x => if x.val ∈ S then 0 else 1
      refine ⟨⟨c, ?_⟩⟩
      intro u v huv
      have hAdj : H.Adj u.val v.val := huv
      have hiff := hbip u.val v.val hAdj
      by_cases hu : u.val ∈ S <;> by_cases hv : v.val ∈ S
      · simp [c, hu, hv] at hiff
      · simp [c, hu, hv]
      · simp [c, hu, hv]
      · simp [c, hu, hv] at hiff
    have hZfree : theta33.Free Z := fun ⟨e⟩ =>
      hHfree ⟨(SimpleGraph.Copy.induce H (U : Set (Fin n))).comp e⟩
    obtain ⟨r⟩ := hUne
    have hcount := main_count (X := Z) (d := d + 1) hZmin hZfree hZbip r
    have hUle : Fintype.card U ≤ n := by
      have := Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ (U : Set (Fin n))))
      simpa using this
    have hcount' : (d + 1) * (d + 1 - 3) * (d + 1 - 9) ≤ 12 * n := by
      have : 12 * Fintype.card U ≤ 12 * n := Nat.mul_le_mul_left 12 hUle
      omega
    have hD10 : 10 ≤ d + 1 := by omega
    have hcube : (d + 1) ^ 3 ≤ 240 * n := by
      have hkey : (d + 1) ^ 3 ≤ 20 * ((d + 1) * (d + 1 - 3) * (d + 1 - 9)) := by
        have h3 : ((d + 1 - 3 : ℕ) : ℤ) = (d + 1 : ℤ) - 3 := by omega
        have h9 : ((d + 1 - 9 : ℕ) : ℤ) = (d + 1 : ℤ) - 9 := by omega
        have hQ : 0 ≤ 19 * ((d + 1 : ℤ) - 10) ^ 2 + 140 * ((d + 1 : ℤ) - 10) + 40 := by
          nlinarith [sq_nonneg ((d + 1 : ℤ) - 10)]
        have hz : ((d + 1 : ℤ)) ^ 3 ≤
            20 * ((d + 1 : ℤ) * ((d + 1 : ℤ) - 3) * ((d + 1 : ℤ) - 9)) := by
          nlinarith [hQ]
        have hz' : ((d + 1 : ℕ) : ℤ) ^ 3 ≤
            20 * (((d + 1 : ℕ) : ℤ) * (((d + 1 - 3 : ℕ) : ℤ)) *
              (((d + 1 - 9 : ℕ) : ℤ))) := by
          rw [h3, h9]
          exact hz
        exact_mod_cast hz'
      calc (d + 1) ^ 3 ≤ 20 * ((d + 1) * (d + 1 - 3) * (d + 1 - 9)) := hkey
        _ ≤ 20 * (12 * n) := Nat.mul_le_mul_left 20 hcount'
        _ = 240 * n := by ring
    have hHle : H.edgeFinset.card ≤ (d + 1) * n := by
      have h1 : H.edgeFinset.card - 1 < (d + 1) * n := by
        dsimp [d]
        have := Nat.lt_mul_div_succ (H.edgeFinset.card - 1) (by omega : 0 < n)
        linarith
      omega
    have he_le : extremalNumber n theta33 ≤ 2 * (d + 1) * n := by
      have : 2 * ((d + 1) * n) = 2 * (d + 1) * n := by ring
      omega
    calc (extremalNumber n theta33) ^ 3 ≤ (2 * (d + 1) * n) ^ 3 :=
          Nat.pow_le_pow_left he_le 3
      _ = 8 * (d + 1) ^ 3 * n ^ 3 := by ring
      _ ≤ 8 * (240 * n) * n ^ 3 := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          exact hcube
      _ = 1920 * n ^ 4 := by ring
      _ ≤ 8000 * n ^ 4 := by
          apply Nat.mul_le_mul_right
          norm_num

end




/-! The exponent of `θ(3,3)` is exactly `4/3`, hence rational. -/

open SimpleGraph Filter Asymptotics
open scoped Classical Topology


noncomputable section

/-- The lower bound `n^4 ≤ 16^4 ex(n, θ(3,3))^3`, from the hexagon lower bound
and `C₆ ⊑ θ(3,3)`. -/
theorem theta33_lower_cubic (n : ℕ) (hn : 16 ≤ n) :
    n ^ 4 ≤ 16 ^ 4 * (extremalNumber n theta33) ^ 3 :=
  E713WengerInterpolation.graph_lower_bertrand theta33 theta33_C6 n hn

/-- If `n^b` is eventually bounded by a constant times `n^a`, then `b ≤ a`. -/
theorem exponent_le_of_bounded_ratio {a b C : ℝ}
    (bounded : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ C * (n : ℝ) ^ b) : a ≤ b := by
  by_contra h
  push Not at h
  have hsub : 0 < a - b := sub_pos.mpr h
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop hsub).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hn1, hbound, hlarge⟩ :=
    (hpos.and (bounded.and (ht.eventually_gt_atTop (max C 0)))).exists
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1)
  have hden : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn0 b
  have hdiv : (n : ℝ) ^ (a - b) ≤ C := by
    have h1 := (div_le_iff₀ hden).mpr hbound
    rwa [← Real.rpow_sub hn0] at h1
  have hC : C ≤ max C 0 := le_max_left _ _
  linarith

/-- If `f =O n^a` then `f` is bounded by a multiple of `n^a` eventually. -/
theorem eventually_le_of_isBigO {f : ℕ → ℝ} {a : ℝ}
    (h : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ a)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ a := by
  rw [Asymptotics.isBigO_iff] at h
  rcases h with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
  exact (le_abs_self (f n)).trans hn

/-- `ex(n, θ(3,3))` is `O(n^(4/3))`. -/
theorem theta33_isBigO_rpow :
    (fun n : ℕ => (extremalNumber n theta33 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n theta33 : ℝ) ^ 3 ≤ (8000 : ℝ) * (n : ℝ) ^ 4 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := theta33_upper_cubic n hn
    exact_mod_cast h
  have hroot : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n theta33 : ℝ) ≤ (8000 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
    filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hex0 : (0 : ℝ) ≤ (extremalNumber n theta33 : ℝ) := by positivity
    have h1 : (((extremalNumber n theta33 : ℝ) ^ 3)) ^ (1 / 3 : ℝ) =
        (extremalNumber n theta33 : ℝ) := by
      rw [← Real.rpow_natCast (extremalNumber n theta33 : ℝ) 3, ← Real.rpow_mul hex0]
      norm_num
    have h2 : ((8000 : ℝ) * (n : ℝ) ^ 4) ^ (1 / 3 : ℝ) =
        (8000 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn0]
      norm_num
    have hrpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [h1, h2] at hrpow
  exact IsBigO.of_bound _ (by
    filter_upwards [hroot] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hn)

/-- `n^(4/3)` is `O(ex(n, θ(3,3)))`. -/
theorem theta33_rpow_isBigO :
    (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) =O[atTop]
      (fun n : ℕ => (extremalNumber n theta33 : ℝ)) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ 4 * (extremalNumber n theta33 : ℝ) ^ 3 := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have h := theta33_lower_cubic n hn
    exact_mod_cast h
  have hroot : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (4 / 3 : ℝ) ≤ (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n theta33 : ℝ) := by
    filter_upwards [hbound] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hex0 : (0 : ℝ) ≤ (extremalNumber n theta33 : ℝ) := by positivity
    have h1 : ((n : ℝ) ^ 4) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn0]
      norm_num
    have h2 : ((16 : ℝ) ^ 4 * (extremalNumber n theta33 : ℝ) ^ 3) ^ (1 / 3 : ℝ) =
        (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n theta33 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      · rw [← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      · rw [← Real.rpow_natCast (extremalNumber n theta33 : ℝ) 3, ← Real.rpow_mul hex0]
        norm_num
    have hrpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [h1, h2] at hrpow
  exact IsBigO.of_bound _ (by
    filter_upwards [hroot] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (by positivity)]
    exact hn)

/-- Family version: every graph `G` with `C₆ ⊆ G ⊆ θ(3,3)` has exponent `4/3`.
This covers `θ(3,3)` itself and all its connected subgraphs that retain a
hexagon (for example `θ(3,3)` with any one path edge deleted). -/
theorem subgraph_theta33_rational {q : ℕ} {G : SimpleGraph (Fin q)}
    (hC6 : cycleGraph 6 ⊑ G) (hsub : G ⊑ theta33)
    {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hG : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hO : (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ α) := hG.isBigO.trans (isBigO_const_mul_self c _ _)
  have hrev : (fun n : ℕ => (n : ℝ) ^ α) =O[atTop]
      (fun n : ℕ => (extremalNumber n G : ℝ)) :=
    (isBigO_self_const_mul hc.ne' _ _).trans hG.symm.isBigO
  have hUpper : (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans theta33_isBigO_rpow
    filter_upwards with n
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast hsub.extremalNumber_le (n := n)
  have hLower : (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) =O[atTop]
      (fun n : ℕ => (extremalNumber n G : ℝ)) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ 4 * (extremalNumber n G : ℝ) ^ 3 := by
      filter_upwards [eventually_ge_atTop 16] with n hn
      have h := E713WengerInterpolation.graph_lower_bertrand G hC6 n hn
      exact_mod_cast h
    have hroot : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (4 / 3 : ℝ) ≤ (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n G : ℝ) := by
      filter_upwards [hbound] with n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hex0 : (0 : ℝ) ≤ (extremalNumber n G : ℝ) := by positivity
      have h1 : ((n : ℝ) ^ 4) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn0]
        norm_num
      have h2 : ((16 : ℝ) ^ 4 * (extremalNumber n G : ℝ) ^ 3) ^ (1 / 3 : ℝ) =
          (16 : ℝ) ^ (4 / 3 : ℝ) * (extremalNumber n G : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        · rw [← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        · rw [← Real.rpow_natCast (extremalNumber n G : ℝ) 3, ← Real.rpow_mul hex0]
          norm_num
      have hrpow := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [h1, h2] at hrpow
    exact IsBigO.of_bound _ (by
      filter_upwards [hroot] with n hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (by positivity)]
      exact hn)
  have hαle : α ≤ 4 / 3 := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (hrev.trans hUpper)
    exact exponent_le_of_bounded_ratio hC
  have hleα : 4 / 3 ≤ α := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (hLower.trans hO)
    exact exponent_le_of_bounded_ratio hC
  refine ⟨(4 / 3 : ℚ), ?_⟩
  rw [le_antisymm hαle hleα]
  norm_num

/-- The rationality theorem for `θ(3,3)`: any power-law exponent equivalent to
`ex(n, θ(3,3))` is `4/3`. -/
theorem theta33_rational {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hG : (fun n : ℕ => (extremalNumber n theta33 : ℝ)) ~[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hO : (fun n : ℕ => (extremalNumber n theta33 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ α) := hG.isBigO.trans (isBigO_const_mul_self c _ _)
  have hrev : (fun n : ℕ => (n : ℝ) ^ α) =O[atTop]
      (fun n : ℕ => (extremalNumber n theta33 : ℝ)) :=
    (isBigO_self_const_mul hc.ne' _ _).trans hG.symm.isBigO
  have hαle : α ≤ 4 / 3 := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (hrev.trans theta33_isBigO_rpow)
    exact exponent_le_of_bounded_ratio hC
  have hleα : 4 / 3 ≤ α := by
    obtain ⟨C, hC⟩ := eventually_le_of_isBigO (theta33_rpow_isBigO.trans hO)
    exact exponent_le_of_bounded_ratio hC
  have hα' : α = 4 / 3 := le_antisymm hαle hleα
  refine ⟨(4 / 3 : ℚ), ?_⟩
  rw [hα']
  norm_num

end



end Theta33

#print axioms Theta33.theta33_rational
#print axioms Theta33.subgraph_theta33_rational
#print axioms Theta33.theta33_upper_cubic
#print axioms Theta33.theta33_lower_cubic
#print axioms Theta33.main_count
#print axioms Theta33.theta33_isBigO_rpow
#print axioms Theta33.theta33_rpow_isBigO

