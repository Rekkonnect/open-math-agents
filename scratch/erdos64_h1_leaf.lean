import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H2_R1

/-!
# Leaf `...R4.H2.R1.H2.R1.H2.R1.H1` (disjoint-hexagon branch) — checkpoint

Target: `theorem H1_closed : H1`.  This file is a development checkpoint, not a
completed proof.  See the report for the exact remaining goal.
-/

namespace Erdos64H1Leaf

open SimpleGraph Finset Function
open scoped Classical

/-- Port conventions, copied from the merged bipartite template
`proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H1.lean` (its structural lemmas are
`private`, so they cannot be imported). -/
def portOut : Fin 3 → Fin 6 := ![0, 2, 4]
def portIn : Fin 3 → Fin 6 := ![1, 3, 5]

def dist6 (i j : Fin 6) : ℕ := min (j - i).val (i - j).val

lemma portOut_inj : Function.Injective portOut := by decide
lemma portIn_inj : Function.Injective portIn := by decide
lemma portOut_even : ∀ p : Fin 3, (portOut p).val % 2 = 0 := by decide
lemma portIn_odd : ∀ q : Fin 3, (portIn q).val % 2 = 1 := by decide
lemma portOut_dist : ∀ p1 p2 : Fin 3, p1 ≠ p2 → dist6 (portOut p1) (portOut p2) = 2 := by decide
lemma portIn_dist : ∀ q1 q2 : Fin 3, q1 ≠ q2 → dist6 (portIn q1) (portIn q2) = 2 := by decide
lemma portIn_out_ne : ∀ q p : Fin 3, portIn q ≠ portOut p := by decide
lemma portIn_out_dist : ∀ q p : Fin 3, dist6 (portIn q) (portOut p) = 1 ∨ dist6 (portIn q) (portOut p) = 3 := by decide
lemma portIn_d1_a : ∀ q : Fin 3, dist6 (portIn q) (portOut q) = 1 := by decide
lemma portIn_d1_b : ∀ q : Fin 3, dist6 (portIn q) (portOut (q + 1)) = 1 := by decide
lemma fin3_ne_succ : ∀ q : Fin 3, q ≠ q + 1 := by decide
lemma dist6_symm : ∀ i j : Fin 6, dist6 i j = dist6 j i := by decide
lemma dist6_cases : ∀ i j : Fin 6, i ≠ j → dist6 i j = 1 ∨ dist6 i j = 2 ∨ dist6 i j = 3 := by decide
lemma fin6_even_exists : ∀ i : Fin 6, i.val % 2 = 0 → ∃ p : Fin 3, portOut p = i := by decide
lemma fin6_odd_exists : ∀ i : Fin 6, i.val % 2 = 1 → ∃ q : Fin 3, portIn q = i := by decide

end Erdos64H1Leaf

theorem H1_closed : H1 := by
  intro V G _ _ hconn _hnobr hdeg hvt _hnbip _htf _hpair _hc4 _hc5 _hc6 _hc8 _hc16
    _hcov6 _huniq _hcollar _hnopar _h6dvd _hge42 _hpow _h2p _hinv
  -- Remaining goal: produce k >= 2 with cycleGraph (2^k) ⊑ G.
  -- The reduction file's own `main` proves the sibling branch H2 from the
  -- heavy matching; this branch H1 (disjoint hexagons) has no descendant
  -- reduction.  The intended route is the ring-of-hexagons lift adapted from
  -- the merged bipartite template; that is not yet formalized here.
  sorry
