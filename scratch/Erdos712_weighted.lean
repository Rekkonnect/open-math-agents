import Mathlib

/-!
# A finite weighted certificate for tetrahedron-free 3-graphs

This file formalizes the codegree-variance certificate behind the classical
`2/3` upper bound for the TurÃ¡n density of `K_4^3`.  The statement is purely
finite: for a tetrahedron-free weighted 3-uniform hypergraph, the weighted edge
density `P` satisfies `P â‰¤ 2/3`.

The identity used is
`P * (2/3 - P) = Var(c_XY) + S/3`,
where `c_XY` is the weighted codegree and
`S = E[A_XYZ (2 - A_XYV - A_XZV - A_YZV)] â‰¥ 0`
is nonnegative because a tetrahedron-free 3-graph cannot contain all four
triples of a 4-set.
-/

open Finset
open scoped BigOperators

namespace OMA.Erdos712

variable {Î¹ : Type*} [Fintype Î¹] [DecidableEq Î¹]

/-- Weighted edge density, counted on ordered triples. -/
noncomputable def P (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, âˆ‘ k, w i * w j * w k * A i j k

/-- Weighted codegree of the pair `(i, j)`. -/
noncomputable def C (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) (i j : Î¹) : â„ :=
  âˆ‘ k, w k * A i j k

/-- Second moment of the weighted codegree. -/
noncomputable def Q (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, w i * w j * (C A w i j) ^ 2

/-- The tetrahedron defect sum. -/
noncomputable def S (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l,
    w i * w j * w k * w l * (A i j k * (2 - A i j l - A i k l - A j k l))

/-- The first cross term in the expansion of `S`. -/
noncomputable def S0 (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, w i * w j * w k * w l * (A i j k * 2)

/-- The common-`(i,j)` cross term. -/
noncomputable def S1 (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, w i * w j * w k * w l * (A i j k * A i j l)

/-- The common-`(i,k)` cross term. -/
noncomputable def S2 (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, w i * w j * w k * w l * (A i j k * A i k l)

/-- The common-`(j,k)` cross term. -/
noncomputable def S3 (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, w i * w j * w k * w l * (A i j k * A j k l)

/-- A finite weighted tetrahedron-free 3-graph.  `A i j k` is the edge
indicator, symmetric in its three arguments and zero on repeated vertices. -/
structure TFree (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : Prop where
  hw0 : âˆ€ i, 0 â‰¤ w i
  hw1 : âˆ‘ i, w i = 1
  hA0 : âˆ€ i j k, (i = j âˆ¨ i = k âˆ¨ j = k) â†’ A i j k = 0
  hA01 : âˆ€ i j k, A i j k = 0 âˆ¨ A i j k = 1
  hs12 : âˆ€ i j k, A i j k = A j i k
  hs13 : âˆ€ i j k, A i j k = A k j i
  hs23 : âˆ€ i j k, A i j k = A i k j
  htet : âˆ€ i j k l, i â‰  j â†’ i â‰  k â†’ i â‰  l â†’ j â‰  k â†’ j â‰  l â†’ k â‰  l â†’
    A i j k = 1 â†’ A i j l + A i k l + A j k l â‰¤ 2

namespace TFree

variable {A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„} {w : Î¹ â†’ â„}

lemma A_nonneg (h : TFree A w) (i j k : Î¹) : 0 â‰¤ A i j k := by
  obtain h0 | h1 := h.hA01 i j k
  Â· simp [h0]
  Â· simp [h1]

lemma A_le_one (h : TFree A w) (i j k : Î¹) : A i j k â‰¤ 1 := by
  obtain h0 | h1 := h.hA01 i j k
  Â· simp [h0]
  Â· simp [h1]

lemma W_nonneg (h : TFree A w) (i j k l : Î¹) :
    0 â‰¤ w i * w j * w k * w l := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (h.hw0 i) (h.hw0 j)) (h.hw0 k)) (h.hw0 l)

/-- The weighted edge density is nonnegative. -/
lemma P_nonneg (h : TFree A w) : 0 â‰¤ P A w := by
  unfold P
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (h.hw0 i) (h.hw0 j)) (h.hw0 k))
    (h.A_nonneg i j k)

/-! ### Permutation identities -/

lemma sum_swap_args2 (G : Î¹ â†’ Î¹ â†’ â„) :
    (âˆ‘ x, âˆ‘ y, G x y) = âˆ‘ x, âˆ‘ y, G y x := by
  rw [Finset.sum_comm]

lemma sum_swap_args12 (F : Î¹ â†’ Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) :
    (âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F i j k l) = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F j i k l := by
  rw [Finset.sum_comm]

lemma sum_swap_args23 (F : Î¹ â†’ Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) :
    (âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F i j k l) = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F i k j l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma sum_swap_args13 (F : Î¹ â†’ Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) :
    (âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F i j k l) = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F k j i l := by
  calc (âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F i j k l)
      = âˆ‘ j, âˆ‘ i, âˆ‘ k, âˆ‘ l, F i j k l := Finset.sum_comm
    _ = âˆ‘ j, âˆ‘ k, âˆ‘ i, âˆ‘ l, F i j k l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_comm
    _ = âˆ‘ j, âˆ‘ k, âˆ‘ i, âˆ‘ l, F k j i l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact sum_swap_args2 (fun k i => âˆ‘ l, F i j k l)
    _ = âˆ‘ j, âˆ‘ i, âˆ‘ k, âˆ‘ l, F k j i l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_comm
    _ = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, F k j i l := Finset.sum_comm

/-! ### Expansion of the defect sum -/

lemma S_expand (h : TFree A w) : S A w = S0 A w - S1 A w - S2 A w - S3 A w := by
  unfold S S0 S1 S2 S3
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma S0_eq (h : TFree A w) : S0 A w = 2 * P A w := by
  unfold S0 P
  calc (âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l, w i * w j * w k * w l * (A i j k * 2))
      = âˆ‘ i, âˆ‘ j, âˆ‘ k,
          (w i * w j * w k * (A i j k * 2)) * (âˆ‘ l, w l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
    _ = âˆ‘ i, âˆ‘ j, âˆ‘ k, w i * w j * w k * (A i j k * 2) := by
          simp [h.hw1]
    _ = 2 * âˆ‘ i, âˆ‘ j, âˆ‘ k, w i * w j * w k * A i j k := by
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
  have hsym : S2 A w = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l,
      w i * w j * w k * w l * (A i k j * A i k l) := by
    unfold S2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h.hs23 i j k]
  calc S2 A w = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l,
        w i * w j * w k * w l * (A i k j * A i k l) := hsym
    _ = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l,
        w i * w k * w j * w l * (A i j k * A i j l) :=
        sum_swap_args23 (fun i j k l =>
          w i * w j * w k * w l * (A i k j * A i k l))
    _ = S1 A w := by
        unfold S1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring

lemma S3_eq_S1 (h : TFree A w) : S3 A w = S1 A w := by
  calc S3 A w = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l,
        w i * w j * w k * w l * (A i j k * A j k l) := rfl
    _ = âˆ‘ i, âˆ‘ j, âˆ‘ k, âˆ‘ l,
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
  rw [S_expand h, S0_eq h, S2_eq_S1 h, S3_eq_S1 h, â† Q_eq_S1 h]
  ring

/-- The defect sum is nonnegative: a tetrahedron-free 3-graph cannot contain
all four triples of a 4-set. -/
lemma S_nonneg (h : TFree A w) : 0 â‰¤ S A w := by
  unfold S
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
  refine mul_nonneg (h.W_nonneg i j k l) ?_
  obtain h0 | h1 := h.hA01 i j k
  Â· simp [h0]
  Â· have hij : i â‰  j := by
      rintro rfl
      rw [h.hA0 i i k (Or.inl rfl)] at h1
      exact zero_ne_one h1
    have hik : i â‰  k := by
      rintro rfl
      rw [h.hA0 i j i (Or.inr (Or.inl rfl))] at h1
      exact zero_ne_one h1
    have hjk : j â‰  k := by
      rintro rfl
      rw [h.hA0 i j j (Or.inr (Or.inr rfl))] at h1
      exact zero_ne_one h1
    by_cases hil : i = l
    Â· subst l
      rw [h.hA0 i j i (Or.inr (Or.inl rfl)),
        h.hA0 i k i (Or.inr (Or.inl rfl)),
        h.hs13 j k i, h.hs23 i k j, h1]
      norm_num
    Â· by_cases hjl : j = l
      Â· subst l
        rw [h.hA0 i j j (Or.inr (Or.inr rfl)),
          h.hA0 j k j (Or.inr (Or.inl rfl)), h.hs23 i k j, h1]
        norm_num
      Â· by_cases hkl : k = l
        Â· subst l
          rw [h.hA0 i k k (Or.inr (Or.inr rfl)),
            h.hA0 j k k (Or.inr (Or.inr rfl)), h1]
          norm_num
        Â· have hle := h.htet i j k l hij hik hil hjk hjl hkl h1
          rw [h1]
          linarith

/-- Sum of the pairwise products of the weights is one. -/
lemma sum_w (h : TFree A w) : (âˆ‘ i, âˆ‘ j, w i * w j) = 1 := by
  calc (âˆ‘ i, âˆ‘ j, w i * w j)
      = âˆ‘ i, w i * (âˆ‘ j, w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
    _ = (âˆ‘ i, w i) * (âˆ‘ j, w j) := (Finset.sum_mul ..).symm
    _ = 1 := by rw [h.hw1, one_mul]

/-- The weighted sum of the codegrees is the edge density. -/
lemma sum_wC (h : TFree A w) :
    (âˆ‘ i, âˆ‘ j, w i * w j * C A w i j) = P A w := by
  unfold C P
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma sum_const_mul (c : â„) (F : Î¹ â†’ Î¹ â†’ â„) :
    (âˆ‘ i, âˆ‘ j, c * F i j) = c * (âˆ‘ i, âˆ‘ j, F i j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- Variance of the weighted codegree. -/
noncomputable def V (A : Î¹ â†’ Î¹ â†’ Î¹ â†’ â„) (w : Î¹ â†’ â„) : â„ :=
  âˆ‘ i, âˆ‘ j, w i * w j * (C A w i j - P A w) ^ 2

lemma V_nonneg (h : TFree A w) : 0 â‰¤ V A w := by
  unfold V
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (h.hw0 i) (h.hw0 j)) (sq_nonneg _)

lemma V_eq (h : TFree A w) : V A w = Q A w - (P A w) ^ 2 := by
  calc V A w
      = âˆ‘ i, âˆ‘ j, (w i * w j * (C A w i j) ^ 2
          - 2 * P A w * (w i * w j * C A w i j)
          + (P A w) ^ 2 * (w i * w j)) := by
          unfold V
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = (âˆ‘ i, âˆ‘ j, w i * w j * (C A w i j) ^ 2)
          - 2 * P A w * (âˆ‘ i, âˆ‘ j, w i * w j * C A w i j)
          + (P A w) ^ 2 * (âˆ‘ i, âˆ‘ j, w i * w j) := by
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
theorem P_le_two_thirds (h : TFree A w) : P A w â‰¤ 2 / 3 := by
  have hS := S_nonneg h
  have hSeq := S_eq h
  have hV := V_nonneg h
  have hVeq := V_eq h
  have hQle : Q A w â‰¤ 2 * P A w / 3 := by nlinarith
  have hQsq : (P A w) ^ 2 â‰¤ Q A w := by nlinarith
  have hP0 := P_nonneg h
  nlinarith

end TFree

end OMA.Erdos712

