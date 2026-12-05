import FormalConjectures.ErdosProblems.«712»

/-!
# A finite weighted certificate for tetrahedron-free 3-graphs

This file formalizes the codegree-variance certificate behind the classical
`2/3` upper bound for the Turán density of `K_4^3`.  The statement is purely
finite: for a tetrahedron-free weighted 3-uniform hypergraph, the weighted edge
density `P` satisfies `P ≤ 2/3`.

The identity used is
`P * (2/3 - P) = Var(c_XY) + S/3`,
where `c_XY` is the weighted codegree and
`S = E[A_XYZ (2 - A_XYV - A_XZV - A_YZV)] ≥ 0`
is nonnegative because a tetrahedron-free 3-graph cannot contain all four
triples of a 4-set.
-/

open Finset
open scoped BigOperators

namespace OMA.Erdos712

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted edge density, counted on ordered triples. -/
noncomputable def P (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, w i * w j * w k * A i j k

/-- Weighted codegree of the pair `(i, j)`. -/
noncomputable def C (A : ι → ι → ι → ℝ) (w : ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, w k * A i j k

/-- Second moment of the weighted codegree. -/
noncomputable def Q (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * (C A w i j) ^ 2

/-- The tetrahedron defect sum. -/
noncomputable def S (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    w i * w j * w k * w l * (A i j k * (2 - A i j l - A i k l - A j k l))

/-- The first cross term in the expansion of `S`. -/
noncomputable def S0 (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, w i * w j * w k * w l * (A i j k * 2)

/-- The common-`(i,j)` cross term. -/
noncomputable def S1 (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, w i * w j * w k * w l * (A i j k * A i j l)

/-- The common-`(i,k)` cross term. -/
noncomputable def S2 (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, w i * w j * w k * w l * (A i j k * A i k l)

/-- The common-`(j,k)` cross term. -/
noncomputable def S3 (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, w i * w j * w k * w l * (A i j k * A j k l)

/-- A finite weighted tetrahedron-free 3-graph.  `A i j k` is the edge
indicator, symmetric in its three arguments and zero on repeated vertices. -/
structure TFree (A : ι → ι → ι → ℝ) (w : ι → ℝ) : Prop where
  hw0 : ∀ i, 0 ≤ w i
  hw1 : ∑ i, w i = 1
  hA0 : ∀ i j k, (i = j ∨ i = k ∨ j = k) → A i j k = 0
  hA01 : ∀ i j k, A i j k = 0 ∨ A i j k = 1
  hs12 : ∀ i j k, A i j k = A j i k
  hs13 : ∀ i j k, A i j k = A k j i
  hs23 : ∀ i j k, A i j k = A i k j
  htet : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    A i j k = 1 → A i j l + A i k l + A j k l ≤ 2

namespace TFree

variable {A : ι → ι → ι → ℝ} {w : ι → ℝ}

lemma A_nonneg (h : TFree A w) (i j k : ι) : 0 ≤ A i j k := by
  obtain h0 | h1 := h.hA01 i j k
  · simp [h0]
  · simp [h1]

lemma A_le_one (h : TFree A w) (i j k : ι) : A i j k ≤ 1 := by
  obtain h0 | h1 := h.hA01 i j k
  · simp [h0]
  · simp [h1]

lemma W_nonneg (h : TFree A w) (i j k l : ι) :
    0 ≤ w i * w j * w k * w l := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (h.hw0 i) (h.hw0 j)) (h.hw0 k)) (h.hw0 l)

/-- The weighted edge density is nonnegative. -/
lemma P_nonneg (h : TFree A w) : 0 ≤ P A w := by
  unfold P
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (h.hw0 i) (h.hw0 j)) (h.hw0 k))
    (h.A_nonneg i j k)

/-! ### Permutation identities -/

lemma sum_swap_args2 (G : ι → ι → ℝ) :
    (∑ x, ∑ y, G x y) = ∑ x, ∑ y, G y x := by
  rw [Finset.sum_comm]

lemma sum_swap_args12 (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, F j i k l := by
  rw [Finset.sum_comm]

lemma sum_swap_args23 (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, F i k j l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma sum_swap_args13 (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, F k j i l := by
  calc (∑ i, ∑ j, ∑ k, ∑ l, F i j k l)
      = ∑ j, ∑ i, ∑ k, ∑ l, F i j k l := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, ∑ l, F i j k l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, ∑ l, F k j i l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact sum_swap_args2 (fun k i => ∑ l, F i j k l)
    _ = ∑ j, ∑ i, ∑ k, ∑ l, F k j i l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, F k j i l := Finset.sum_comm

/-! ### Expansion of the defect sum -/

lemma S_expand (h : TFree A w) : S A w = S0 A w - S1 A w - S2 A w - S3 A w := by
  unfold S S0 S1 S2 S3
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma S0_eq (h : TFree A w) : S0 A w = 2 * P A w := by
  unfold S0 P
  calc (∑ i, ∑ j, ∑ k, ∑ l, w i * w j * w k * w l * (A i j k * 2))
      = ∑ i, ∑ j, ∑ k,
          (w i * w j * w k * (A i j k * 2)) * (∑ l, w l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
    _ = ∑ i, ∑ j, ∑ k, w i * w j * w k * (A i j k * 2) := by
          simp [h.hw1]
    _ = 2 * ∑ i, ∑ j, ∑ k, w i * w j * w k * A i j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring

lemma Q_eq_S1 (h : TFree A w) : Q A w = S1 A w := by
  unfold Q C S1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma S2_eq_S1 (h : TFree A w) : S2 A w = S1 A w := by
  have hsym : S2 A w = ∑ i, ∑ j, ∑ k, ∑ l,
      w i * w j * w k * w l * (A i k j * A i k l) := by
    unfold S2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h.hs23 i j k]
  calc S2 A w = ∑ i, ∑ j, ∑ k, ∑ l,
        w i * w j * w k * w l * (A i k j * A i k l) := hsym
    _ = ∑ i, ∑ j, ∑ k, ∑ l,
        w i * w k * w j * w l * (A i j k * A i j l) :=
        sum_swap_args23 (fun i j k l =>
          w i * w j * w k * w l * (A i k j * A i k l))
    _ = S1 A w := by
        unfold S1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring

lemma S3_eq_S1 (h : TFree A w) : S3 A w = S1 A w := by
  calc S3 A w = ∑ i, ∑ j, ∑ k, ∑ l,
        w i * w j * w k * w l * (A i j k * A j k l) := rfl
    _ = ∑ i, ∑ j, ∑ k, ∑ l,
        w k * w j * w i * w l * (A k j i * A j i l) :=
        sum_swap_args13 (fun i j k l =>
          w i * w j * w k * w l * (A i j k * A j k l))
    _ = S1 A w := by
        unfold S1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [h.hs13 k j i, h.hs12 j i l]
        ring

lemma S_eq (h : TFree A w) : S A w = 2 * P A w - 3 * Q A w := by
  rw [S_expand h, S0_eq h, S2_eq_S1 h, S3_eq_S1 h, ← Q_eq_S1 h]
  ring

/-- The defect sum is nonnegative: a tetrahedron-free 3-graph cannot contain
all four triples of a 4-set. -/
lemma S_nonneg (h : TFree A w) : 0 ≤ S A w := by
  unfold S
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
  refine mul_nonneg (h.W_nonneg i j k l) ?_
  obtain h0 | h1 := h.hA01 i j k
  · simp [h0]
  · have hij : i ≠ j := by
      rintro rfl
      rw [h.hA0 i i k (Or.inl rfl)] at h1
      exact zero_ne_one h1
    have hik : i ≠ k := by
      rintro rfl
      rw [h.hA0 i j i (Or.inr (Or.inl rfl))] at h1
      exact zero_ne_one h1
    have hjk : j ≠ k := by
      rintro rfl
      rw [h.hA0 i j j (Or.inr (Or.inr rfl))] at h1
      exact zero_ne_one h1
    by_cases hil : i = l
    · subst l
      rw [h.hA0 i j i (Or.inr (Or.inl rfl)),
        h.hA0 i k i (Or.inr (Or.inl rfl)),
        h.hs13 j k i, h.hs23 i k j, h1]
      norm_num
    · by_cases hjl : j = l
      · subst l
        rw [h.hA0 i j j (Or.inr (Or.inr rfl)),
          h.hA0 j k j (Or.inr (Or.inl rfl)), h.hs23 i k j, h1]
        norm_num
      · by_cases hkl : k = l
        · subst l
          rw [h.hA0 i k k (Or.inr (Or.inr rfl)),
            h.hA0 j k k (Or.inr (Or.inr rfl)), h1]
          norm_num
        · have hle := h.htet i j k l hij hik hil hjk hjl hkl h1
          rw [h1]
          linarith

/-- Sum of the pairwise products of the weights is one. -/
lemma sum_w (h : TFree A w) : (∑ i, ∑ j, w i * w j) = 1 := by
  calc (∑ i, ∑ j, w i * w j)
      = ∑ i, w i * (∑ j, w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
    _ = (∑ i, w i) * (∑ j, w j) := (Finset.sum_mul ..).symm
    _ = 1 := by rw [h.hw1, one_mul]

/-- The weighted sum of the codegrees is the edge density. -/
lemma sum_wC (h : TFree A w) :
    (∑ i, ∑ j, w i * w j * C A w i j) = P A w := by
  unfold C P
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma sum_const_mul (c : ℝ) (F : ι → ι → ℝ) :
    (∑ i, ∑ j, c * F i j) = c * (∑ i, ∑ j, F i j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- Variance of the weighted codegree. -/
noncomputable def V (A : ι → ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * (C A w i j - P A w) ^ 2

lemma V_nonneg (h : TFree A w) : 0 ≤ V A w := by
  unfold V
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (h.hw0 i) (h.hw0 j)) (sq_nonneg _)

lemma V_eq (h : TFree A w) : V A w = Q A w - (P A w) ^ 2 := by
  calc V A w
      = ∑ i, ∑ j, (w i * w j * (C A w i j) ^ 2
          - 2 * P A w * (w i * w j * C A w i j)
          + (P A w) ^ 2 * (w i * w j)) := by
          unfold V
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = (∑ i, ∑ j, w i * w j * (C A w i j) ^ 2)
          - 2 * P A w * (∑ i, ∑ j, w i * w j * C A w i j)
          + (P A w) ^ 2 * (∑ i, ∑ j, w i * w j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [sum_const_mul (2 * P A w) (fun i j => w i * w j * C A w i j),
              sum_const_mul ((P A w) ^ 2) (fun i j => w i * w j)]
    _ = Q A w - (P A w) ^ 2 := by
          unfold Q
          rw [sum_wC h, sum_w h]
          ring

/-- The exact finite variance identity. -/
theorem P_mul_two_thirds_sub (h : TFree A w) :
    P A w * (2 / 3 - P A w) = V A w + S A w / 3 := by
  rw [V_eq h, S_eq h]
  ring

/-- The finite `2/3` upper bound for tetrahedron-free weighted 3-graphs. -/
theorem P_le_two_thirds (h : TFree A w) : P A w ≤ 2 / 3 := by
  have hS := S_nonneg h
  have hSeq := S_eq h
  have hV := V_nonneg h
  have hVeq := V_eq h
  have hQle : Q A w ≤ 2 * P A w / 3 := by nlinarith
  have hQsq : (P A w) ^ 2 ≤ Q A w := by nlinarith
  have hP0 := P_nonneg h
  nlinarith

end TFree

end OMA.Erdos712


open Finset
open scoped Classical

namespace Test

variable {α : Type*} [DecidableEq α]

lemma card_three_of_ne {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).card = 3 := by
  simp [hxy, hxz, hyz]

lemma three_subset_of_four {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {t : Finset α} (htsub : t ⊆ ({a, b, c, d} : Finset α)) (htcard : t.card = 3) :
    t = {a, b, c} ∨ t = {a, b, d} ∨ t = {a, c, d} ∨ t = {b, c, d} := by
  have ht_sub : ∀ x ∈ t, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x hx
    have h := htsub hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hmiss : a ∉ t ∨ b ∉ t ∨ c ∉ t ∨ d ∉ t := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb, hc, hd⟩ := h
    have hsub : ({a, b, c, d} : Finset α) ⊆ t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({a, b, c, d} : Finset α).card = 4 := by
      simp [hab, hac, had, hbc, hbd, hcd]
    have hle := Finset.card_le_card hsub
    omega
  rcases hmiss with ha | hb | hc | hd
  · right; right; right
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · exact absurd hx ha
      · simp
      · simp
      · simp
    · rw [htcard]
      exact (card_three_of_ne hbc hbd hcd).le
  · right; right; left
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · simp
      · exact absurd hx hb
      · simp
      · simp
    · rw [htcard]
      exact (card_three_of_ne hac had hcd).le
  · right; left
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hx hc
      · simp
    · rw [htcard]
      exact (card_three_of_ne hab had hbd).le
  · left
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases ht_sub x hx with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd hx hd
    · rw [htcard]
      exact (card_three_of_ne hab hac hbc).le

end Test

namespace Test2

variable {n : ℕ}

noncomputable def edgeA (H : Finset (Finset (Fin n))) (i j k : Fin n) : ℝ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i, j, k} : Finset (Fin n)) ∈ H then 1 else 0

lemma edgeA_01 (H) (i j k : Fin n) : edgeA H i j k = 0 ∨ edgeA H i j k = 1 := by
  unfold edgeA
  split_ifs <;> simp

lemma edgeA_zero_of_eq (H) {i j k : Fin n} (h : i = j ∨ i = k ∨ j = k) : edgeA H i j k = 0 := by
  unfold edgeA
  rw [if_neg]
  rintro ⟨hij, hik, hjk, -⟩
  rcases h with rfl | rfl | rfl
  · exact hij rfl
  · exact hik rfl
  · exact hjk rfl

lemma edgeA_symm12 (H) (i j k : Fin n) : edgeA H i j k = edgeA H j i k := by
  have hset : ({i, j, k} : Finset (Fin n)) = {j, i, k} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold edgeA
  rw [hset]
  simp only [ne_eq, eq_comm, and_assoc, and_left_comm, and_comm]

lemma edgeA_symm13 (H) (i j k : Fin n) : edgeA H i j k = edgeA H k j i := by
  have hset : ({i, j, k} : Finset (Fin n)) = {k, j, i} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold edgeA
  rw [hset]
  simp only [ne_eq, eq_comm, and_assoc, and_left_comm, and_comm]

lemma edgeA_symm23 (H) (i j k : Fin n) : edgeA H i j k = edgeA H i k j := by
  have hset : ({i, j, k} : Finset (Fin n)) = {i, k, j} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold edgeA
  rw [hset]
  simp only [ne_eq, eq_comm, and_assoc, and_left_comm, and_comm]

lemma edgeA_eq_one_iff (H) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    edgeA H i j k = 1 ↔ ({i, j, k} : Finset (Fin n)) ∈ H := by
  unfold edgeA
  by_cases hmem : ({i, j, k} : Finset (Fin n)) ∈ H
  · rw [if_pos ⟨hij, hik, hjk, hmem⟩]
    exact ⟨fun _ => hmem, fun _ => rfl⟩
  · rw [if_neg (by rintro ⟨-, -, -, h⟩; exact hmem h)]
    exact ⟨fun h => by norm_num at h, fun h => absurd h hmem⟩

/-- The uniform weights sum to one. -/
lemma sum_unif_inv (hn : 0 < n) : (∑ _ : Fin n, (n : ℝ)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [Nat.cast_ne_zero.mpr hn.ne']

/-- The edge indicator of a K_4^3-free 3-graph satisfies the local tetrahedron
condition. -/
lemma edgeA_tet (H : Finset (Finset (Fin n)))
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (hijk : edgeA H i j k = 1) :
    edgeA H i j l + edgeA H i k l + edgeA H j k l ≤ 2 := by
  have h0 : ({i, j, k} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hij hik hjk).mp hijk
  by_contra hle
  push Not at hle
  rcases edgeA_01 H i j l with h1 | h1 <;>
    rcases edgeA_01 H i k l with h2 | h2 <;>
    rcases edgeA_01 H j k l with h3 | h3
  all_goals try { rw [h1, h2, h3] at hle; norm_num at hle }
  have hm1 : ({i, j, l} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hij hil hjl).mp h1
  have hm2 : ({i, k, l} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hik hil hkl).mp h2
  have hm3 : ({j, k, l} : Finset (Fin n)) ∈ H :=
    (edgeA_eq_one_iff H hjk hjl hkl).mp h3
  have hsub : ({i, j, k, l} : Finset (Fin n)).powersetCard 3 ⊆ H := by
    intro t ht
    obtain ⟨htsub, htcard⟩ := Finset.mem_powersetCard.mp ht
    rcases Test.three_subset_of_four hij hik hil hjk hjl hkl htsub htcard with
      rfl | rfl | rfl | rfl
    · exact h0
    · exact hm1
    · exact hm2
    · exact hm3
  exact hfree ⟨{i, j, k, l}, by simp [hij, hik, hil, hjk, hjl, hkl], hsub⟩

end Test2


namespace OMA.Erdos712

lemma tfree_edgeA {n : Nat} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (hfree : Not (H.ContainsCompleteHypergraph 3 4)) :
    TFree (Test2.edgeA H) (fun _ => (n : Real)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; positivity
  · exact Test2.sum_unif_inv hn
  · intro i j k h; exact Test2.edgeA_zero_of_eq H h
  · intro i j k; exact Test2.edgeA_01 H i j k
  · exact Test2.edgeA_symm12 H
  · exact Test2.edgeA_symm13 H
  · exact Test2.edgeA_symm23 H
  · intro i j k l hij hik hil hjk hjl hkl hijk
    exact Test2.edgeA_tet H hfree hij hik hil hjk hjl hkl hijk

end OMA.Erdos712