import Mathlib

set_option maxHeartbeats 2000000

/-!
# Erdos 713 FDENSITY: finite lifting of a rainbow K_{3,3} to the F-hexagon

This file formalizes the finite combinatorial step of the dense-coefficient
long-line lemma.  A rainbow `K_{3,3}` in the line-intersection graph gives six
distinct long lines with nine distinct pairwise intersections.  Choosing the
missing edge of the `K_{3,3}` as the pair of lines `L2,L5`, the six triples

  T0 = {p,b,a}, T1 = {p,q,e}, T2 = {q,c,f},
  T3 = {b,c,r}, T4 = {e,r,s}, T5 = {a,s,t}

lie on `L0,...,L5` and have the F intersection pattern.  The two private
points `f,t` exist because `|L2|,|L5| >= 10` and at most nine points are
forbidden.

Scratch/checker material.  No target or W-ext claim is made here.
-/

namespace Erdos713FDense

open Finset

/-- The six triples of the F-hexagon, on the ten F-points `0..9`. -/
def Ftriple : Fin 6 → Finset (Fin 10) :=
  ![{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {1, 5, 7}, {8, 3, 7}, {0, 8, 9}]

/-- Each F-triple has three points. -/
lemma Ftriple_card (i : Fin 6) : (Ftriple i).card = 3 := by
  fin_cases i <;> decide

/-- Any two distinct F-triples meet in at most one point. -/
lemma Ftriple_inter_le_one (i j : Fin 6) (hij : i ≠ j) :
    (Ftriple i ∩ Ftriple j).card ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- The F-triples are pairwise distinct. -/
lemma Ftriple_injective : Function.Injective Ftriple := by
  decide

/-- **Private-point counting.**  A finset of cardinality at least 10 has an
element outside any forbidden finset of cardinality at most 9. -/
lemma exists_free_point {α : Type*} [DecidableEq α]
    (A F : Finset α) (hA : 10 ≤ A.card) (hF : F.card ≤ 9) :
    ∃ x ∈ A, x ∉ F := by
  by_contra h
  have hsub : A ⊆ F := by
    intro x hx
    by_contra hxF
    exact h ⟨x, hx, hxF⟩
  have : A.card ≤ F.card := Finset.card_le_card hsub
  omega

/-- **Two private points.**  If two lines have at least 10 points each and
their intersection is contained in a forbidden set of size at most 9, then
there are distinct private points, one on each line, outside the forbidden
set. -/
lemma exists_two_free_points {α : Type*} [DecidableEq α]
    (A B F : Finset α)
    (hA : 10 ≤ A.card) (hB : 10 ≤ B.card) (hF : F.card ≤ 9)
    (hInter : A ∩ B ⊆ F) :
    ∃ f ∈ A, ∃ t ∈ B, f ∉ F ∧ t ∉ F ∧ f ≠ t := by
  obtain ⟨f, hfA, hfF⟩ := exists_free_point A F hA hF
  obtain ⟨t, htB, htF⟩ := exists_free_point B F hB hF
  refine ⟨f, hfA, t, htB, hfF, htF, ?_⟩
  intro hft
  apply hfF
  apply hInter
  rw [Finset.mem_inter]
  exact ⟨hfA, hft ▸ htB⟩

/-- **Abstract F lifting.**  If the ten abstract F-points are realized by an
injective map `P` and each abstract F-triple is contained in its line, then
the six realized triples are 3-element subsets of the lines with the F
intersection pattern. -/
lemma F_pattern_lift {α : Type*} [DecidableEq α]
    (P : Fin 10 → α) (hP : Function.Injective P)
    (L : Fin 6 → Finset α)
    (hsub : ∀ i, (Ftriple i).image P ⊆ L i) :
    (∀ i, (Ftriple i).image P ⊆ L i) ∧
    (∀ i, ((Ftriple i).image P).card = 3) ∧
    (∀ i j, i ≠ j → (((Ftriple i).image P) ∩ ((Ftriple j).image P)).card ≤ 1) := by
  refine ⟨hsub, ?_, ?_⟩
  · intro i
    rw [Finset.card_image_of_injective _ hP, Ftriple_card]
  · intro i j hij
    rw [← Finset.image_inter (Ftriple i) (Ftriple j) hP]
    rw [Finset.card_image_of_injective _ hP]
    exact Ftriple_inter_le_one i j hij

/-- **Finite K_{3,3} lifting.**  Given six lines, eight designated intersection
points with the `K_{3,3}` incidence pattern, two lines of size at least 10, and
a forbidden set of size at most 9 containing the eight designated points and
the intersection of the two private-point lines, there is an injective
realization of the ten F-points whose six triples lie on the six lines. -/
lemma k33_lift_exists {α : Type*} [DecidableEq α]
    (L : Fin 6 → Finset α) (F : Finset α)
    (p q c r s a b e : α)
    (hp0 : p ∈ L 0) (hp1 : p ∈ L 1)
    (hq1 : q ∈ L 1) (hq2 : q ∈ L 2)
    (hc2 : c ∈ L 2) (hc3 : c ∈ L 3)
    (hr3 : r ∈ L 3) (hr4 : r ∈ L 4)
    (hs4 : s ∈ L 4) (hs5 : s ∈ L 5)
    (ha5 : a ∈ L 5) (ha0 : a ∈ L 0)
    (hb0 : b ∈ L 0) (hb3 : b ∈ L 3)
    (he1 : e ∈ L 1) (he4 : e ∈ L 4)
    (hFcard : F.card ≤ 9)
    (hF : ({a, b, c, e, p, q, r, s} : Finset α) ⊆ F)
    (hInter : L 2 ∩ L 5 ⊆ F)
    (hL2 : 10 ≤ (L 2).card) (hL5 : 10 ≤ (L 5).card)
    (hdist : [a, b, c, e, p, q, r, s].Nodup) :
    ∃ P : Fin 10 → α, Function.Injective P ∧
      (∀ i, (Ftriple i).image P ⊆ L i) ∧ P 6 ∉ F ∧ P 9 ∉ F := by
  obtain ⟨f, hf2, t, ht5, hfF, htF, hft⟩ :=
    exists_two_free_points (L 2) (L 5) F hL2 hL5 hFcard hInter
  -- the abstract F points, in the order of `Ftriple`
  let P : Fin 10 → α := ![a, b, p, e, q, c, f, r, s, t]
  have h8 : ({a, b, c, e, p, q, r, s} : Finset α).card = 8 := by
    have := List.toFinset_card_of_nodup hdist
    simpa using this
  have hset : (Finset.univ.image P) =
      insert f (insert t ({a, b, c, e, p, q, r, s} : Finset α)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [P]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, by simp [P]⟩
      · exact ⟨9, by simp [P]⟩
      · exact ⟨0, by simp [P]⟩
      · exact ⟨1, by simp [P]⟩
      · exact ⟨5, by simp [P]⟩
      · exact ⟨3, by simp [P]⟩
      · exact ⟨2, by simp [P]⟩
      · exact ⟨4, by simp [P]⟩
      · exact ⟨7, by simp [P]⟩
      · exact ⟨8, by simp [P]⟩
  have hft8 : t ∉ ({a, b, c, e, p, q, r, s} : Finset α) := by
    intro ht
    exact htF (hF ht)
  have hff8 : f ∉ ({a, b, c, e, p, q, r, s} : Finset α) := by
    intro hf
    exact hfF (hF hf)
  have hf_not : f ∉ insert t ({a, b, c, e, p, q, r, s} : Finset α) := by
    intro hf
    rcases Finset.mem_insert.mp hf with h | h
    · exact hft h
    · exact hff8 h
  have hcard : (Finset.univ.image P).card = 10 := by
    rw [hset]
    rw [Finset.card_insert_of_notMem hf_not,
      Finset.card_insert_of_notMem hft8, h8]
  have hP : Function.Injective P := by
    have hcard' : (Finset.univ.image P).card =
        (Finset.univ : Finset (Fin 10)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hcard
    have hinjOn : Set.InjOn P ↑(Finset.univ : Finset (Fin 10)) :=
      Finset.injOn_of_card_image_eq hcard'
    exact fun i j h => hinjOn (Finset.mem_univ i) (Finset.mem_univ j) h
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      (intro x hx
       rw [Finset.mem_image] at hx
       obtain ⟨j, hj, rfl⟩ := hx
       fin_cases j <;> simp [Ftriple, P] at hj ⊢ <;> assumption)
  · simpa [P] using hfF
  · simpa [P] using htF

end Erdos713FDense
