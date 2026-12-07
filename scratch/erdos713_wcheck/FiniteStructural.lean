import Mathlib

/-!
# Erdos 713 checker: finite structural lemmas for the long-line hexagon lemma

The F-hexagon has six point-triples.  Any two of them meet in at most one
point.  In a linear space whose lines have size at most 4, two distinct
triples cannot lie on the same line: their union would have at least 5 points.
Hence an F-embedding in such a space needs six distinct lines of size at
least 3.  In particular, a linear space with at most five lines of size >= 3
and no line of size >= 5 is F-free.

This file is scratch/checker material; it does not prove the target and does
not claim W-ext.
-/

namespace Erdos713WCheck

/-- The six triples of the F-hexagon, on the ten F-points `0..9`. -/
def Ftriple : Fin 6 -> Finset (Fin 10) :=
  ![{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {1, 5, 7}, {8, 3, 7}, {0, 8, 9}]

/-- Any two distinct F-triples meet in at most one point. -/
lemma Ftriple_inter_le_one (i j : Fin 6) (hij : i ≠ j) :
    (Ftriple i ∩ Ftriple j).card ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Each F-triple has three points. -/
lemma Ftriple_card (i : Fin 6) : (Ftriple i).card = 3 := by
  fin_cases i <;> decide

/-- **Six-lines lemma.**  If six 3-point triples with pairwise intersections
at most one are contained in lines of size at most 4, then the lines are
pairwise distinct.  Equivalently, an F-embedding in a linear space whose
lines have size at most 4 uses six distinct lines. -/
lemma six_lines_distinct {α : Type} [DecidableEq α]
    (T : Fin 6 -> Finset α) (L : Fin 6 -> Finset α)
    (hT : ∀ i, (T i).card = 3)
    (hInter : ∀ i j, i ≠ j -> (T i ∩ T j).card ≤ 1)
    (hsub : ∀ i, T i ⊆ L i)
    (hcard : ∀ i, (L i).card ≤ 4) :
    Function.Injective L := by
  intro i j hij
  by_contra hne
  have hsubj' : T j ⊆ L i := by
    rw [hij]
    exact hsub j
  have hsubij : T i ∪ T j ⊆ L i :=
    Finset.union_subset (hsub i) hsubj'
  have hcard_union : (T i ∪ T j).card + (T i ∩ T j).card = (T i).card + (T j).card :=
    Finset.card_union_add_card_inter (T i) (T j)
  have h5 : 5 ≤ (T i ∪ T j).card := by
    have hi := hT i
    have hj := hT j
    have hinter := hInter i j hne
    omega
  have hle : (T i ∪ T j).card ≤ (L i).card := Finset.card_le_card hsubij
  have h4 : (L i).card ≤ 4 := hcard i
  omega

/-- The sharpened `K_9 ∨ I_M` capacity obstruction: a point has F-degree at
most 4 and a witness F-degree 3, so the independent-set demands obey
`4 p ≤ 3 (12 - w)` and `3 w ≤ 4 (10 - p)`; with `13 ≤ p + w` this is
infeasible. -/
lemma k9join_infeasible_sharp (p w : Nat)
    (hp : p ≤ 10) (hw : w ≤ 12)
    (h1 : 4 * p ≤ 3 * (12 - w))
    (h2 : 3 * w ≤ 4 * (10 - p))
    (h3 : 13 ≤ p + w) : False := by
  omega

/-- The union of two adjacent F-triples has five points; this is the tight
example showing that the size-4 bound in `six_lines_distinct` cannot be
relaxed to size 5 (the two triples may share a 5-point line). -/
example : (Ftriple 0 ∪ Ftriple 1).card = 5 := by
  decide


/-- If two F-triples share a point, their containing lines cannot be disjoint.
This is the finite reason the disjoint-4-lines linear space is F-free: its
long lines are pairwise disjoint. -/
lemma no_shared_point_on_disjoint_lines {α : Type} [DecidableEq α]
    (T L : Fin 6 -> Finset α)
    (hsub : ∀ i, T i ⊆ L i)
    (hdisj : ∀ i j, i ≠ j -> Disjoint (L i) (L j))
    (hshared : (T 0 ∩ T 1).Nonempty) : False := by
  obtain ⟨x, hx⟩ := hshared
  have hx0 : x ∈ L 0 := hsub 0 (Finset.mem_of_mem_inter_left hx)
  have hx1 : x ∈ L 1 := hsub 1 (Finset.mem_of_mem_inter_right hx)
  have hd : Disjoint (L 0) (L 1) := hdisj 0 1 (by decide)
  exact (Finset.disjoint_left.mp hd) hx0 hx1

end Erdos713WCheck

