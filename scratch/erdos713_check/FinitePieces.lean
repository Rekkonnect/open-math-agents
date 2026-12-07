import Mathlib

/-!
# Erdos 713 (i): finite pieces of the classification attack

This file records the small arithmetic lemmas that survive the
classification failure.  It is a scratch file: it does not prove the target,
and it does not claim W = o(n^2).
-/

namespace Erdos713Classify

/-- The `K_9 ∨ I_M` counting obstruction.  If a would-be `F`-copy in the
join of a 9-clique and an independent set used `p` independent-set points
and `w` independent-set witnesses, the degree demands of `F` (points have
degree 2 or 4, witnesses degree 3) give

  `2 p ≤ 3 (12 - w)`  and  `3 w ≤ 4 (10 - p)`,

while the 9-clique capacity gives `13 ≤ p + w`.  This system has no
integer solution, so `K_9 ∨ I_M` is `F`-free for every `M`. -/
lemma k9join_infeasible (p w : ℕ)
    (hp : p ≤ 10) (hw : w ≤ 12)
    (h1 : 2 * p ≤ 3 * (12 - w))
    (h2 : 3 * w ≤ 4 * (10 - p))
    (h3 : 13 ≤ p + w) : False := by
  omega

/-- The edge/degree count of the 22-vertex Wang–Zhao graph `F`:
10 points (8 of degree 4, 2 of degree 2) and 12 witnesses of degree 3,
giving 36 edges. -/
lemma F_edge_count : 8 * 4 + 2 * 2 = (36 : ℕ) ∧ 12 * 3 = (36 : ℕ) := by
  decide

/-- The `2`-cut of `F`: removing the two points `a,s` leaves components of
sizes 17 and 3.  This is the numerical shadow of the verified structural
fact (the 17-vertex part and the 3-vertex star `{t,w50,w51}`). -/
lemma F_cut_sizes : 17 + 3 + 2 = (22 : ℕ) := by
  decide

end Erdos713Classify
