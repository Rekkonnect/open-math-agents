import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic

/-!
# A two-colour LCA/tournament no-go lemma

Vertices are binary strings `Fin d → Bool`.  For two distinct vertices `x y`,
`level x y` is the highest coordinate at which they differ.

For a tournament `G` on the `d` coordinates (with `G u v = ! G v u` for `u ≠ v`)
and a colour `b`, the colouring
`chi x y z = G (level x y) (level y z)`  (for `x < y < z` in the lexicographic
order induced by the coordinates, highest coordinate first)
always has a monochromatic set of size `d + 1`.
-/

namespace Erdos564LCA

variable {d : ℕ}

abbrev V (d : ℕ) := Fin d → Bool

/-- Pointwise xor of binary strings. -/
def vxor (x y : V d) : V d := fun i => x i != y i

/-- The indicator vector of a finite set of coordinates. -/
def ind (S : Finset (Fin d)) : V d := fun i => decide (i ∈ S)

@[simp] lemma vxor_apply (x y : V d) (i : Fin d) : vxor x y i = (x i != y i) := rfl

@[simp] lemma vxor_self (x : V d) : vxor x x = fun _ => false := by
  funext i
  simp [vxor]

@[simp] lemma vxor_false (x : V d) : vxor x (fun _ => false) = x := by
  funext i
  simp [vxor]

lemma vxor_comm (x y : V d) : vxor x y = vxor y x := by
  funext i
  change (x i != y i) = (y i != x i)
  cases x i <;> cases y i <;> rfl

lemma vxor_assoc (x y z : V d) : vxor (vxor x y) z = vxor x (vxor y z) := by
  funext i
  simp [vxor]

@[simp] lemma ind_apply (S : Finset (Fin d)) (i : Fin d) :
    ind S i = decide (i ∈ S) := rfl

@[simp] lemma ind_empty : ind (∅ : Finset (Fin d)) = (fun _ => false) := by
  funext i
  simp [ind]

/-- The set of coordinates at which `x` and `y` differ. -/
def diffSet (x y : V d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => x i ≠ y i)

lemma diffSet_nonempty {x y : V d} (h : x ≠ y) : (diffSet x y).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  apply h
  funext i
  by_contra hi
  have : i ∈ diffSet x y := by
    simp [diffSet, hi]
  rw [hempty] at this
  simp at this

/-- The highest coordinate at which two distinct vertices differ. -/
noncomputable def level (x y : V d) (h : x ≠ y) : Fin d :=
  (diffSet x y).max' (diffSet_nonempty h)

lemma level_mem {x y : V d} (h : x ≠ y) : level x y h ∈ diffSet x y :=
  Finset.max'_mem _ _

lemma level_diff {x y : V d} (h : x ≠ y) : x (level x y h) ≠ y (level x y h) := by
  have := level_mem h
  simpa [diffSet] using this

lemma level_max {x y : V d} (h : x ≠ y) {i : Fin d} (hi : x i ≠ y i) :
    i ≤ level x y h := by
  apply Finset.le_max'
  simp [diffSet, hi]

lemma level_eq_of_above {x y : V d} (h : x ≠ y) {k : Fin d}
    (hk : x k ≠ y k) (habove : ∀ i : Fin d, k < i → x i = y i) :
    level x y h = k := by
  apply le_antisymm
  · apply Finset.max'_le
    intro i hi
    by_contra hik
    have hki : k < i := lt_of_not_ge hik
    have hEq : x i = y i := habove i hki
    have hne : x i ≠ y i := by simpa [diffSet] using hi
    exact hne hEq
  · exact level_max h hk

lemma level_above {x y : V d} (h : x ≠ y) {j : Fin d} (hj : level x y h < j) :
    x j = y j := by
  by_contra hne
  exact (not_lt_of_ge (level_max h hne)) hj

/-- Reverse lexicographic order: the highest differing coordinate has `false`
in the first vector and `true` in the second. -/
def lexLt (x y : V d) : Prop :=
  ∃ i : Fin d, x i = false ∧ y i = true ∧ ∀ j : Fin d, i < j → x j = y j

lemma lexLt.ne {x y : V d} (h : lexLt x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, hx, hy, -⟩ := h
  rw [hx] at hy
  exact Bool.noConfusion hy

lemma lexLt_iff_level {x y : V d} (h : x ≠ y) :
    lexLt x y ↔ x (level x y h) = false ∧ y (level x y h) = true := by
  constructor
  · rintro ⟨i, hx, hy, habove⟩
    have hle : i ≤ level x y h := level_max h (by rw [hx, hy]; exact Bool.noConfusion)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hEq : x (level x y h) = y (level x y h) := habove _ hlt
      exact False.elim (level_diff h hEq)
    · rw [← heq]
      exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨level x y h, hx, hy, fun j hj => level_above h hj⟩

lemma lexLt_or {x y : V d} (h : x ≠ y) : lexLt x y ∨ lexLt y x := by
  have hd := level_diff h
  have habove : ∀ j : Fin d, level x y h < j → x j = y j := fun j hj => level_above h hj
  cases hx : x (level x y h) <;> cases hy : y (level x y h)
  · exact False.elim (hd (by rw [hx, hy]))
  · left
    exact ⟨level x y h, hx, hy, habove⟩
  · right
    exact ⟨level x y h, hy, hx, fun j hj => (habove j hj).symm⟩
  · exact False.elim (hd (by rw [hx, hy]))

/-- The recursive construction.  `S` is the set of coordinates still free;
`base` is the fixed part of the vertex.  The invariant is that `base` is
`false` on `S`. -/
noncomputable def build (G : Fin d → Fin d → Bool) (b : Bool) :
    Finset (Fin d) → V d → Finset (V d)
  | S, base =>
    if h : S.Nonempty then
      let v := S.max' h
      let L := (S.erase v).filter (fun u => G u v = b)
      let R := (S.erase v).filter (fun u => G v u = b)
      let mid := vxor base (ind (insert v L))
      build G b L base ∪ build G b R mid
    else {base}
  termination_by S _ => S.card
  decreasing_by
  · have hsub : (S.erase (S.max' ‹S.Nonempty›)).filter (fun u => G u (S.max' ‹S.Nonempty›) = b)
        ⊆ S.erase (S.max' ‹S.Nonempty›) := Finset.filter_subset _ _
    have hcard : ((S.erase (S.max' ‹S.Nonempty›)).filter
        (fun u => G u (S.max' ‹S.Nonempty›) = b)).card ≤ (S.erase (S.max' ‹S.Nonempty›)).card :=
      Finset.card_le_card hsub
    have herase : (S.erase (S.max' ‹S.Nonempty›)).card = S.card - 1 :=
      Finset.card_erase_of_mem (Finset.max'_mem S ‹S.Nonempty›)
    have hpos : 0 < S.card := Finset.card_pos.mpr ‹S.Nonempty›
    omega
  · have hsub : (S.erase (S.max' ‹S.Nonempty›)).filter (fun u => G (S.max' ‹S.Nonempty›) u = b)
        ⊆ S.erase (S.max' ‹S.Nonempty›) := Finset.filter_subset _ _
    have hcard : ((S.erase (S.max' ‹S.Nonempty›)).filter
        (fun u => G (S.max' ‹S.Nonempty›) u = b)).card ≤ (S.erase (S.max' ‹S.Nonempty›)).card :=
      Finset.card_le_card hsub
    have herase : (S.erase (S.max' ‹S.Nonempty›)).card = S.card - 1 :=
      Finset.card_erase_of_mem (Finset.max'_mem S ‹S.Nonempty›)
    have hpos : 0 < S.card := Finset.card_pos.mpr ‹S.Nonempty›
    omega

lemma build_of_nonempty {G : Fin d → Fin d → Bool} {b : Bool} {S : Finset (Fin d)}
    {base : V d} (h : S.Nonempty) :
    build G b S base =
      let v := S.max' h
      let L := (S.erase v).filter (fun u => G u v = b)
      let R := (S.erase v).filter (fun u => G v u = b)
      let mid := vxor base (ind (insert v L))
      build G b L base ∪ build G b R mid := by
  rw [build]
  simp only [dif_pos h]

lemma build_of_empty {G : Fin d → Fin d → Bool} {b : Bool} {S : Finset (Fin d)}
    {base : V d} (h : S = ∅) : build G b S base = {base} := by
  rw [build]
  have hne : ¬ S.Nonempty := by simp [h]
  rw [dif_neg hne]

lemma build_spec (G : Fin d → Fin d → Bool)
    (hG : ∀ u v : Fin d, u ≠ v → G u v = !G v u) (b : Bool) :
    ∀ n : ℕ, ∀ S : Finset (Fin d), S.card = n → ∀ base : V d,
      (∀ i ∈ S, base i = false) →
      (build G b S base).card = S.card + 1 ∧
      (∀ i : Fin d, i ∉ S → ∀ x ∈ build G b S base, x i = base i) ∧
      (∀ x ∈ build G b S base, ∀ y ∈ build G b S base, ∀ z ∈ build G b S base,
        ∀ (hxy : lexLt x y) (hyz : lexLt y z),
        G (level x y hxy.ne) (level y z hyz.ne) = b) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hS base hbase
    by_cases hne : S.Nonempty
    · -- nonempty case
      let v := S.max' hne
      let L := (S.erase v).filter (fun u => G u v = b)
      let R := (S.erase v).filter (fun u => G v u = b)
      let mid := vxor base (ind (insert v L))
      have hvS : v ∈ S := Finset.max'_mem S hne
      have hLsub : L ⊆ S := fun u hu => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter u hu)
      have hRsub : R ⊆ S := fun u hu => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter u hu)
      have hLerase : L ⊆ S.erase v := fun u hu => Finset.mem_of_mem_filter u hu
      have hRerase : R ⊆ S.erase v := fun u hu => Finset.mem_of_mem_filter u hu
      have hvL : v ∉ L := by simp [L]
      have hvR : v ∉ R := by simp [R]
      have hLlt : L.card < n := by
        have hle : L.card ≤ (S.erase v).card := Finset.card_le_card hLerase
        rw [Finset.card_erase_of_mem hvS] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        omega
      have hRlt : R.card < n := by
        have hle : R.card ≤ (S.erase v).card := Finset.card_le_card hRerase
        rw [Finset.card_erase_of_mem hvS] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        omega
      have hbaseL : ∀ i ∈ L, base i = false := fun i hi => hbase i (hLsub hi)
      have hmidR : ∀ i ∈ R, mid i = false := by
        intro i hiR
        have hiS : i ∈ S := hRsub hiR
        have hiv : i ≠ v := (Finset.mem_erase.mp (hRerase hiR)).1
        have hiL : i ∉ L := by
          intro hiL
          have h1 : G i v = b := (Finset.mem_filter.mp hiL).2
          have h2 : G v i = b := (Finset.mem_filter.mp hiR).2
          have hanti := hG i v hiv
          rw [h1] at hanti
          rw [h2] at hanti
          cases b <;> simp at hanti
        have hib : base i = false := hbase i hiS
        have hiind : ind (insert v L) i = false := by
          have hmem : i ∉ insert v L := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hiv h
            · exact hiL h
          simp [ind, hmem]
        change vxor base (ind (insert v L)) i = false
        rw [vxor_apply, hib, hiind]
        rfl
      have hspecL := ih L.card hLlt L rfl base hbaseL
      have hspecR := ih R.card hRlt R rfl mid hmidR
      rw [build_of_nonempty hne]
      dsimp only
      have hdisjLR : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro u huL huR
        have h1 : G u v = b := (Finset.mem_filter.mp huL).2
        have h2 : G v u = b := (Finset.mem_filter.mp huR).2
        have huv : u ≠ v := (Finset.mem_erase.mp (hLerase huL)).1
        have hanti := hG u v huv
        rw [h1] at hanti
        rw [h2] at hanti
        cases b <;> simp at hanti
      have hunion : L ∪ R = S.erase v := by
        ext u
        constructor
        · intro hu
          rcases Finset.mem_union.mp hu with huL | huR
          · exact hLerase huL
          · exact hRerase huR
        · intro hu
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          have huS : u ∈ S := (Finset.mem_erase.mp hu).2
          by_cases h : G u v = b
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h⟩)
          · have hvu : G v u = b := by
              have hanti := hG u v huv
              rw [hanti] at h
              cases b <;> cases hg : G v u <;> simp [hg] at h ⊢
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hvu⟩)
      have hcardLR : L.card + R.card = S.card - 1 := by
        rw [← Finset.card_union_of_disjoint hdisjLR, hunion, Finset.card_erase_of_mem hvS]
      have hdisjBuild : Disjoint (build G b L base) (build G b R mid) := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        have hxLv : x v = base v := hspecL.2.1 v hvL x hxL
        have hxRv : x v = mid v := hspecR.2.1 v hvR x hxR
        have hbv : base v = false := hbase v hvS
        have hmv : mid v = true := by simp [mid, hbv]
        rw [hxLv] at hxRv
        rw [hbv] at hxRv
        rw [hmv] at hxRv
        exact Bool.noConfusion hxRv
      have hcard : (build G b L base ∪ build G b R mid).card = S.card + 1 := by
        rw [Finset.card_union_of_disjoint hdisjBuild, hspecL.1, hspecR.1]
        omega
      have houtside : ∀ i : Fin d, i ∉ S →
          ∀ x ∈ build G b L base ∪ build G b R mid, x i = base i := by
        intro i hiS x hx
        rcases Finset.mem_union.mp hx with hxL | hxR
        · exact hspecL.2.1 i (fun h => hiS (hLsub h)) x hxL
        · have hiR : i ∉ R := fun h => hiS (hRsub h)
          rw [hspecR.2.1 i hiR x hxR]
          have hiv : i ≠ v := fun h => hiS (h ▸ hvS)
          have hiL : i ∉ L := fun h => hiS (hLsub h)
          simp [mid, ind, hiv, hiL]
      have hLlevel : ∀ x ∈ build G b L base, ∀ y ∈ build G b L base,
          ∀ (hxy : x ≠ y), level x y hxy ∈ L := by
        intro x hx y hy hxy
        by_contra hnot
        have hxout := hspecL.2.1 (level x y hxy) hnot x hx
        have hyout := hspecL.2.1 (level x y hxy) hnot y hy
        exact (level_diff hxy) (hxout.trans hyout.symm)
      have hRlevel : ∀ x ∈ build G b R mid, ∀ y ∈ build G b R mid,
          ∀ (hxy : x ≠ y), level x y hxy ∈ R := by
        intro x hx y hy hxy
        by_contra hnot
        have hxout := hspecR.2.1 (level x y hxy) hnot x hx
        have hyout := hspecR.2.1 (level x y hxy) hnot y hy
        exact (level_diff hxy) (hxout.trans hyout.symm)
      have hcross : ∀ x ∈ build G b L base, ∀ y ∈ build G b R mid,
          ∀ (hxy : x ≠ y), level x y hxy = v := by
        intro x hx y hy hxy
        apply level_eq_of_above hxy
        · have hxv : x v = base v := hspecL.2.1 v hvL x hx
          have hyv : y v = mid v := hspecR.2.1 v hvR y hy
          have hbv : base v = false := hbase v hvS
          have hmv : mid v = true := by simp [mid, hbv]
          rw [hxv, hyv, hbv, hmv]
          exact Bool.noConfusion
        · intro i hi
          have hiS : i ∉ S := by
            intro hiS
            exact (not_lt_of_ge (Finset.le_max' S i hiS)) hi
          have hxout : x i = base i := hspecL.2.1 i (fun h => hiS (hLsub h)) x hx
          have hyout : y i = mid i := hspecR.2.1 i (fun h => hiS (hRsub h)) y hy
          have hmid : mid i = base i := by
            have hiv : i ≠ v := ne_of_gt hi
            have hiL : i ∉ L := fun h => hiS (hLsub h)
            simp [mid, ind, hiv, hiL]
          rw [hxout, hyout, hmid]
      have hcrossRL : ∀ y ∈ build G b R mid, ∀ x ∈ build G b L base,
          ∀ (hyx : y ≠ x), level y x hyx = v := by
        intro y hy x hx hyx
        apply level_eq_of_above hyx
        · have hyv : y v = mid v := hspecR.2.1 v hvR y hy
          have hxv : x v = base v := hspecL.2.1 v hvL x hx
          have hbv : base v = false := hbase v hvS
          have hmv : mid v = true := by simp [mid, hbv]
          rw [hyv, hxv, hmv, hbv]
          exact Bool.noConfusion
        · intro i hi
          have hiS : i ∉ S := by
            intro hiS
            exact (not_lt_of_ge (Finset.le_max' S i hiS)) hi
          have hxout : x i = base i := hspecL.2.1 i (fun h => hiS (hLsub h)) x hx
          have hyout : y i = mid i := hspecR.2.1 i (fun h => hiS (hRsub h)) y hy
          have hmid : mid i = base i := by
            have hiv : i ≠ v := ne_of_gt hi
            have hiL : i ∉ L := fun h => hiS (hLsub h)
            simp [mid, ind, hiv, hiL]
          rw [hxout, hyout, hmid]
      have hlexLR : ∀ x ∈ build G b L base, ∀ y ∈ build G b R mid, lexLt x y := by
        intro x hx y hy
        refine ⟨v, ?_, ?_, ?_⟩
        · have hxv : x v = base v := hspecL.2.1 v hvL x hx
          rw [hxv, hbase v hvS]
        · have hyv : y v = mid v := hspecR.2.1 v hvR y hy
          have hbv : base v = false := hbase v hvS
          have hmv : mid v = true := by simp [mid, hbv]
          rw [hyv, hmv]
        · intro i hi
          have hiS : i ∉ S := by
            intro hiS
            exact (not_lt_of_ge (Finset.le_max' S i hiS)) hi
          have hxout : x i = base i := hspecL.2.1 i (fun h => hiS (hLsub h)) x hx
          have hyout : y i = mid i := hspecR.2.1 i (fun h => hiS (hRsub h)) y hy
          have hmid : mid i = base i := by
            have hiv : i ≠ v := ne_of_gt hi
            have hiL : i ∉ L := fun h => hiS (hLsub h)
            simp [mid, ind, hiv, hiL]
          rw [hxout, hyout, hmid]
      have hnotRL : ∀ y ∈ build G b R mid, ∀ x ∈ build G b L base, ¬ lexLt y x := by
        intro y hy x hx hlex
        have hyx : y ≠ x := hlex.ne
        have hlevel := hcrossRL y hy x hx hyx
        have hfalse := (lexLt_iff_level hyx).mp hlex |>.1
        rw [hlevel] at hfalse
        have hyv : y v = mid v := hspecR.2.1 v hvR y hy
        have hbv : base v = false := hbase v hvS
        have hmv : mid v = true := by simp [mid, hbv]
        rw [hyv, hmv] at hfalse
        exact Bool.noConfusion hfalse
      refine ⟨hcard, houtside, ?_⟩
      intro x hx y hy z hz hxy hyz
      by_cases hyL : y ∈ build G b L base
      · have hxL : x ∈ build G b L base := by
          by_contra hxL
          have hxR : x ∈ build G b R mid := by
            rcases Finset.mem_union.mp hx with h | h
            · exact False.elim (hxL h)
            · exact h
          exact (hnotRL x hxR y hyL hxy)
        by_cases hzL : z ∈ build G b L base
        · exact hspecL.2.2 x hxL y hyL z hzL hxy hyz
        · have hzR : z ∈ build G b R mid := by
            rcases Finset.mem_union.mp hz with h | h
            · exact False.elim (hzL h)
            · exact h
          have hlevL : level x y hxy.ne ∈ L := hLlevel x hxL y hyL hxy.ne
          have hlevV : level y z hyz.ne = v := hcross y hyL z hzR hyz.ne
          have hG1 : G (level x y hxy.ne) v = b := (Finset.mem_filter.mp hlevL).2
          rw [hlevV]
          exact hG1
      · have hyR : y ∈ build G b R mid := by
          rcases Finset.mem_union.mp hy with h | h
          · exact False.elim (hyL h)
          · exact h
        have hzR : z ∈ build G b R mid := by
          by_contra hzR
          have hzL : z ∈ build G b L base := by
            rcases Finset.mem_union.mp hz with h | h
            · exact h
            · exact False.elim (hzR h)
          exact (hnotRL y hyR z hzL hyz)
        by_cases hxL : x ∈ build G b L base
        · have hlevV : level x y hxy.ne = v := hcross x hxL y hyR hxy.ne
          have hlevR : level y z hyz.ne ∈ R := hRlevel y hyR z hzR hyz.ne
          have hG2 : G v (level y z hyz.ne) = b := (Finset.mem_filter.mp hlevR).2
          rw [hlevV]
          exact hG2
        · have hxR : x ∈ build G b R mid := by
            rcases Finset.mem_union.mp hx with h | h
            · exact False.elim (hxL h)
            · exact h
          exact hspecR.2.2 x hxR y hyR z hzR hxy hyz
    · -- empty case
      have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hSempty
      rw [build_of_empty rfl]
      simp only [Finset.card_singleton, Finset.card_empty]
      refine ⟨by norm_num, ?_, ?_⟩
      · intro i hi x hx
        simp at hx
        rw [hx]
      · intro x hx y hy z hz hxy hyz
        simp at hx hy hz
        rw [hx, hy] at hxy
        exact False.elim ((lexLt.ne hxy) rfl)

/-- A set is monochromatic of colour `b` for the LCA colouring. -/
def Mono (G : Fin d → Fin d → Bool) (S : Finset (V d)) (b : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    ∀ (hxy : lexLt x y) (hyz : lexLt y z),
    G (level x y hxy.ne) (level y z hyz.ne) = b

/-- **Tournament LCA no-go.**  For every tournament `G` on `d` coordinates and
every colour `b`, the LCA colouring on the `2^d` binary vertices has a
`b`-monochromatic set of size `d + 1`. -/
theorem tournament_lca_mono (G : Fin d → Fin d → Bool)
    (hG : ∀ u v : Fin d, u ≠ v → G u v = !G v u) (b : Bool) :
    ∃ S : Finset (V d), S.card = d + 1 ∧ Mono G S b := by
  have h := build_spec G hG b d Finset.univ (by simp) (fun _ => false) (by simp)
  refine ⟨build G b Finset.univ (fun _ => false), ?_, ?_⟩
  · simpa using h.1
  · intro x hx y hy z hz hxy hyz
    exact h.2.2 x hx y hy z hz hxy hyz

/-- If the LCA colouring of a tournament has no monochromatic `n`-set, then
`d + 1 < n`.  Equivalently, such a colouring has at most `2^(n-2)` vertices. -/
theorem tournament_lca_no_mono_free (G : Fin d → Fin d → Bool)
    (hG : ∀ u v : Fin d, u ≠ v → G u v = !G v u) (b : Bool) (n : ℕ)
    (hno : ∀ S : Finset (V d), S.card = n → ¬ Mono G S b) :
    d + 1 < n := by
  by_contra h
  have hle : n ≤ d + 1 := by omega
  obtain ⟨S, hcard, hmono⟩ := tournament_lca_mono G hG b
  have hle' : n ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle'
  exact hno T hTcard (fun x hx y hy z hz hxy hyz =>
    hmono x (hTS hx) y (hTS hy) z (hTS hz) hxy hyz)

/-- Extend a Boolean function on a coordinate set `T` by `false` outside `T`. -/
def extend (T : Finset (Fin d)) (f : T → Bool) : V d :=
  fun i => if h : i ∈ T then f ⟨i, h⟩ else false

lemma extend_injective (T : Finset (Fin d)) : Function.Injective (extend T) := by
  intro f g h
  funext i
  have hi : (i : Fin d) ∈ T := i.property
  have := congrFun h (i : Fin d)
  simpa [extend, hi] using this

lemma extend_outside {T : Finset (Fin d)} (f : T → Bool) {i : Fin d} (hi : i ∉ T) :
    extend T f i = false := by
  simp [extend, hi]

lemma extend_level_mem {T : Finset (Fin d)} (f g : T → Bool)
    (h : extend T f ≠ extend T g) :
    level (extend T f) (extend T g) h ∈ T := by
  by_contra hnot
  have hf : extend T f (level (extend T f) (extend T g) h) = false :=
    extend_outside f hnot
  have hg : extend T g (level (extend T f) (extend T g) h) = false :=
    extend_outside g hnot
  exact (level_diff h) (hf.trans hg.symm)

/-- **Symmetric LCA no-go.**  If `T` is a monochromatic clique in a symmetric
pair colouring `G`, the whole subcube supported on `T` is monochromatic.
In particular `R_3(n)` is at least the largest power of two below the clique
number of `G`. -/
theorem symmetric_lca_subcube (G : Fin d → Fin d → Bool)
    (T : Finset (Fin d)) (b : Bool)
    (hT : ∀ u ∈ T, ∀ v ∈ T, G u v = b) :
    ∃ S : Finset (V d), S.card = 2 ^ T.card ∧ Mono G S b := by
  classical
  refine ⟨Finset.univ.image (extend T), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (extend_injective T)]
    simp
  · intro x hx y hy z hz hxy hyz
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hz
    have hxy' : extend T f ≠ extend T g := hxy.ne
    have hyz' : extend T g ≠ extend T h := hyz.ne
    have hlev1 : level (extend T f) (extend T g) hxy' ∈ T :=
      extend_level_mem f g hxy'
    have hlev2 : level (extend T g) (extend T h) hyz' ∈ T :=
      extend_level_mem g h hyz'
    exact hT _ hlev1 _ hlev2

end Erdos564LCA
