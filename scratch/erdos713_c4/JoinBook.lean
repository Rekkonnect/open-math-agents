import Mathlib

/-!
# Erdos 713: the join-book counting lemma

Let `F` be the 22-vertex Wang--Zhao graph with point set `P` (10 vertices) and
witness set `W` (12 vertices).  `F` has a matching `m : P -> W` saturating all
points (explicit below).

The join `K_t v H` of a `t`-clique with a bipartite graph `H` (sides `A`, `B`)
contains `F` only if `|A| + t >= 10`.  The proof is a counting argument on the
matching: for every point `p` whose matched witness is not sent to the clique,
the edge `p -- m p` must cross the bipartition of `H`, so exactly one of the two
images lies in `A`; distinct matching pairs give distinct `A`-vertices.

This is the finite core of the sharp join-book threshold

    K_t v K_{a,M} contains F  <=>  a + t >= 10   (M >= 12).

The reverse direction is the explicit `K_{10,12}` embedding (paper-level; the
target `K_{10,12}` is complete bipartite and `F` has sides 10 and 12).

No W-ext or target claim is made.  Axioms: propext, Classical.choice,
Quot.sound only.
-/

set_option maxHeartbeats 1000000

namespace Erdos713Join

open Finset

/-- **Join-book counting lemma.**

`P` is the point set of `F`, `W` the witness set, `m` a matching saturating
`P`.  The maps `pt`, `wt` send `P`, `W` injectively into a host vertex type `X`
with disjoint images.  `T` is the set of host vertices occupied by the clique,
`A` one side of the bipartite host.  If every matched edge with both endpoints
outside `T` crosses `A`/`Aᶜ`, then `|P| <= |A| + |T|`. -/
theorem join_count
    {P W X : Type*} [Fintype P] [Fintype W] [Fintype X] [DecidableEq X]
    (m : P → W) (hm : Function.Injective m)
    (pt : P → X) (wt : W → X)
    (hpt : Function.Injective pt) (hwt : Function.Injective wt)
    (hdisj : ∀ p w, pt p ≠ wt w)
    (T A : Finset X)
    (hcross : ∀ p, pt p ∉ T → wt (m p) ∉ T →
      ((pt p ∈ A ∧ wt (m p) ∉ A) ∨ (pt p ∉ A ∧ wt (m p) ∈ A))) :
    Fintype.card P ≤ A.card + T.card := by
  classical
  let Good : Finset P := Finset.univ.filter (fun p => pt p ∉ T ∧ wt (m p) ∉ T)
  have hbad_mem : ∀ p, p ∈ (Finset.univ \ Good) → pt p ∈ T ∨ wt (m p) ∈ T := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hnot : p ∉ Good := hp.2
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [not_and_or] at hnot
    simpa only [not_not] using hnot
  have hgood_mem : ∀ p, p ∈ Good → pt p ∉ T ∧ wt (m p) ∉ T := by
    intro p hp
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp
  -- Bad points inject into T.
  have hbad : (Finset.univ \ Good).card ≤ T.card := by
    let f : P → X := fun p => if pt p ∈ T then pt p else wt (m p)
    have hmaps : Set.MapsTo f (↑(Finset.univ \ Good) : Set P) (↑T : Set X) := by
      intro p hp
      have hb := hbad_mem p hp
      dsimp [f]
      by_cases h : pt p ∈ T
      · rw [if_pos h]; exact h
      · rcases hb with hpt | hwt
        · exact (h hpt).elim
        · rw [if_neg h]; exact hwt
    have hinj : (↑(Finset.univ \ Good) : Set P).InjOn f := by
      intro p hp q hq hpq
      dsimp [f] at hpq
      by_cases hpT : pt p ∈ T <;> by_cases hqT : pt q ∈ T
      · rw [if_pos hpT, if_pos hqT] at hpq
        exact hpt hpq
      · rw [if_pos hpT, if_neg hqT] at hpq
        exact (hdisj p (m q) hpq).elim
      · rw [if_neg hpT, if_pos hqT] at hpq
        exact (hdisj q (m p) hpq.symm).elim
      · rw [if_neg hpT, if_neg hqT] at hpq
        exact hm (hwt hpq)
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have hgood_lower : Fintype.card P - T.card ≤ Good.card := by
    have h := Finset.card_sdiff (s := Good) (t := (Finset.univ : Finset P))
    simp only [Finset.card_univ, Finset.inter_univ] at h
    omega
  -- Good points inject into A.
  have hgood_upper : Good.card ≤ A.card := by
    let g : P → X := fun p => if pt p ∈ A then pt p else wt (m p)
    have hmaps : Set.MapsTo g (↑Good : Set P) (↑A : Set X) := by
      intro p hp
      have hp' := hgood_mem p hp
      dsimp [g]
      by_cases hpa : pt p ∈ A
      · rw [if_pos hpa]; exact hpa
      · have hw : wt (m p) ∈ A := by
          rcases hcross p hp'.1 hp'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hpa h1).elim
          · exact h2
        rw [if_neg hpa]; exact hw
    have hinj : (↑Good : Set P).InjOn g := by
      intro p hp q hq hpq
      dsimp [g] at hpq
      by_cases hpa : pt p ∈ A <;> by_cases hqa : pt q ∈ A
      · rw [if_pos hpa, if_pos hqa] at hpq
        exact hpt hpq
      · rw [if_pos hpa, if_neg hqa] at hpq
        exact (hdisj p (m q) hpq).elim
      · rw [if_neg hpa, if_pos hqa] at hpq
        exact (hdisj q (m p) hpq.symm).elim
      · rw [if_neg hpa, if_neg hqa] at hpq
        exact hm (hwt hpq)
    exact Finset.card_le_card_of_injOn g hmaps hinj
  omega

/-! ## The explicit F matching -/

/-- The ten points of F, in the order a,b,c,e,p,q,r,s,f,t. -/
abbrev P10 := Fin 10

/-- The twelve witnesses of F, in the order w00,w01,...,w50,w51. -/
abbrev W12 := Fin 12

/-- The matching `a->w00, b->w01, c->w30, e->w11, p->w10, q->w20,
r->w31, s->w40, f->w21, t->w50`. -/
def matchP : P10 → W12 := ![0, 1, 6, 3, 2, 4, 7, 8, 5, 10]

lemma matchP_injective : Function.Injective matchP := by
  decide

/-- The six triples of F, as (point indices, witness indices). -/
def fTriples : List (List P10 × List W12) :=
  [([0, 1, 4], [0, 1]),   -- abp
   ([3, 4, 5], [2, 3]),   -- epq
   ([5, 2, 8], [4, 5]),   -- qcf
   ([1, 2, 6], [6, 7]),   -- bcr
   ([3, 6, 7], [8, 9]),   -- ers
   ([0, 7, 9], [10, 11])] -- ast

/-- Witness list of each point (the two witnesses of each triple through it). -/
def fWitnesses : P10 → List W12 :=
  ![[0, 1, 10, 11],  -- a
    [0, 1, 6, 7],    -- b
    [4, 5, 6, 7],    -- c
    [2, 3, 8, 9],    -- e
    [0, 1, 2, 3],    -- p
    [2, 3, 4, 5],    -- q
    [6, 7, 8, 9],    -- r
    [8, 9, 10, 11],  -- s
    [4, 5],          -- f
    [10, 11]]        -- t

/-- The F incidence relation: point `p` is adjacent to witness `w`. -/
def FEdge (p : P10) (w : W12) : Prop :=
  w ∈ fWitnesses p

lemma matchP_edge : ∀ p : P10, FEdge p (matchP p) := by
  intro p
  fin_cases p <;> simp [FEdge, fWitnesses, matchP]

/-- **F-specific join count.**  An injective, edge-preserving map of the 22
F-vertices into the join of a `t`-clique with a bipartite graph of sides `A`
and `B` forces `10 <= |A| + t`.  Equivalently, if `|A| + t <= 9` the join is
F-free. -/
theorem join_book_card
    {X : Type*} [Fintype X] [DecidableEq X]
    (pt : P10 → X) (wt : W12 → X)
    (hpt : Function.Injective pt) (hwt : Function.Injective wt)
    (hdisj : ∀ p w, pt p ≠ wt w)
    (T A : Finset X)
    (hcross : ∀ p, pt p ∉ T → wt (matchP p) ∉ T →
      ((pt p ∈ A ∧ wt (matchP p) ∉ A) ∨ (pt p ∉ A ∧ wt (matchP p) ∈ A))) :
    10 ≤ A.card + T.card := by
  have h := join_count (P := P10) (W := W12) matchP matchP_injective pt wt
    hpt hwt hdisj T A hcross
  simpa using h

end Erdos713Join

#print axioms Erdos713Join.join_count
#print axioms Erdos713Join.matchP_injective
#print axioms Erdos713Join.matchP_edge
#print axioms Erdos713Join.join_book_card
