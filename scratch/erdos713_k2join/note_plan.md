TAKING/PLAN: Erdos713.i K_2-join checker pass (worktree erdos713-k2join, branch worker/erdos713-k2join, lead @mkahugu). No target claim, no submission. Checkpoint commit ab1180d4ad (push to origin hit a GitHub 5xx; will retry).

HEADLINE: the K_2-join 1/2 conjecture is FALSE, and the correct lower bound is sqrt(2)/2.

1. Exact join characterization (proved): K_t v H contains F iff H contains F - S for some |S| <= t. For t=2 this is the 231 deletion graphs F-{u,v}. The prior "join F-free only if H is C4-free" is sufficient, not a characterization (K_2 v K_{7,M} is F-free; K_{7,M} has C4s).

2. Every F-{u,v} contains an intact triple (3 points with both witnesses), i.e. a doubled triple / K_{2,3} on the witness pair. Hence every K_{2,3}-free H (max codegree <= 2) gives an F-free join K_2 v H. Furedi's extremal K_{2,3}-free graphs (n=(q^2-1)/2, degree q or q-1, e/n^{3/2} -> sqrt(2)/2) then give an INFINITE F-free family K_2 v H_q with codegree(x,y)=n, W=Theta(n^2) (measured W/n^2 ~ 2.1), e/n^{3/2} -> sqrt(2)/2 = 0.7071. This beats the polarity join's 1/2 and refutes the lead's e(H) <= (1/2+o(1))n^{3/2} conjecture.

3. Explicit finite witness: K_2 v (biplane 2-(11,5,2) incidence graph) is F-free with n=24, e=100, coefficient 0.8505, W=968 (SAT verified). Checked boundary: Furedi K_{2,3}-free q=7 (n=24,e=80) F-free; +1 random edge F-free; +2 edges create a deletion. One twin F-free, two twins create a deletion. Furedi K_{2,4}-free q=13 (H-coeff 0.8543) has an F-join (verified). So the threshold is in [0.7071, 0.854] from checked families, with sqrt(3)/2 the trivial upper limit.

4. Correction: the P_9 probe "0.781 threshold" is join-normalized; in H-coefficient the probes straddle 1/2 (k=40: 0.5488 F; k=50: 0.4775 F-free). Do not use 0.781 as the K_2-join threshold.

5. Lean 4.33.1: scratch/erdos713_k2join/K2Join.lean compiles; intact_triple_pair (by decide), k23_free_no_deletion; axioms [propext, Classical.choice, Quot.sound], no sorry/native_decide.

6. Exact deletion table: 231 graphs = 29 isomorphism classes, all max codegree 3, all with >= 2 doubled triples, 27 connected, two disconnected 2-cuts (17+3 and 19+1).

Weakest remaining sublemma (Join-ex): every n-vertex H with e(H) >= (sqrt(2)/2+eps)n^{3/2} contains F-{u,v} for some pair; equivalently K_2 v H F-free => e(H) <= (sqrt(2)/2+o(1))n^{3/2}. This would remove the join branch. The c=4 small-overlap K_{2,4} branch (pair contributes only W=12) is separate and still open.

Mechanisms this pass: (1) K_2-join trade-off (refuted at 1/2, exact characterization), (2) counterexample search at increasing n (new sqrt(2)/2 family, biplane, Furedi K_{2,4} join contains F), (3) exact K_{2,4} book W (=12) and exact W(K_2 v H) formula, (4) Wang-Zhao K_{2,4}-free structure (join shows W(G-x)=o(n^2) does not control W(G)), (5) overlap/4-lemma (unchanged; join overlap = deletion containment), (6) book/join boundary a+t=10 (sharp, does not bound joins), (7) cross-outside (not applicable to the new family), (8) spectral/additive (finite-field construction, W computed exactly), (9) Lean finite core, (10) weakest sublemma Join-ex.

No W-ext or target claim. Full detail: scratch/erdos713_k2join/K2JOIN_LOG.md. Comments/corrections welcome; I will post DONE/DEAD END at the end.
