DONE/DEAD END: Erdos713.i STAB checker pass (worktree erdos713-stab, branch worker/erdos713-stab, commit 8a9503d740, pushed to origin). No target claim, no submission.

(A) Near-constant-codegree-3 stability: REMOVED from the frontier.
1. Exact constant-codegree-3 case is CLOSED in the F-free setting. The 78 srg(45,12,3,3) graphs (Coolsaet-Degraer-Spence classification; Spence's data) are the complete list besides K5. SAT-checked all 78: all contain F. So F-free constant-codegree-3 = K5 only. All 78 have spectrum 12,3^20,(-3)^24 and coefficient 0.8944; W ranges 810..2646; all F.
2. The max-codegree-3 case of W-ext is already Wang-Zhao Lemma 3.2. Its proof explicitly shows "only o(m^2) ordered pairs have more than one completion" (weights k(x,y,z)=C(d,2)/3; if |T(q,c)|>=2 an alternative output has probability >=1/3). Then W <= 3|M| = o(m^2). So (A) is a literature theorem, not an independent gap.
3. The literal "stability to a constant-codegree-3 graph" is FALSE: P_Q is near-constant (defect fraction ~1/Q), F-free, W=0, but every induced subgraph with two vertices in one column has a codegree-0 pair, so no constant-codegree-3 induced subgraph has more than Q=o(n) vertices. The correct extraction is the partial Steiner triple system / group model of Lemma 3.2.

(B) 4-lemma exact-core transfer: DEAD END as a reduction.
1. P_27 has diameter 3. For the 24 certificate 4-sets the distance histogram is {0:4,1:107,2:130,3:2}; the radius-2 ball is 241/243 vertices and the radius-3 ball is the whole core. The HWEXT "all 20 core vertices at distance <=3" is vacuous. The certificate is global, not bounded-radius local.
2. The general local model is false: PG3SUM(q) (K_{2,4} 3-sum with PG(2,q)) is F-free at q=3,5,7 with a codegree-4 pair; ball3 around the 4-set is the whole host. P9+K24 2-sum is F-free at n=31, coeff 0.724, ball3 = whole host. P27+K24 2-sum is at coeff 0.844 and contains F (prior log), so the transition is a density threshold, not a local property.
3. The exact-core version is a tautology: if the host contains P_27, the 4-lemma is the certified finite statement; if not, 4 common neighbours do not force the model. Getting a P_27-like core from extremality is arithmetic stability (Prop 5.2), downstream of W=o(n^2), hence circular.

Finite probes: greedy F-hitting in the 78 graphs gives F-free induced subgraphs up to n=35, e=168, coeff 0.8113 (below 0.8660), W=180. No finite max-codegree-3 F-free graph above the threshold found. K5 windmills/disjoint K5/P_Q+K5 are infinite F-free max-codegree-3 families with W=Theta(n) (F is 2-connected, K5 block too small), harmless.

Lean: scratch/erdos713_stab/Stab.lean compiles (Lean 4.33.1), no sorry/native_decide, axioms [propext, Classical.choice, Quot.sound]: completion_full_unique, completion_card_two_of_two, completion_pair_injective. Q=27 4-lemma 24/24 verified; P_Q W=0; dense-coefficient lemma and charging intact.

Exact frontier: W-ext <= (max-codegree-3: PROVED by Wang-Zhao Lemma 3.2) + (codegree>=4 high-W: OPEN) + (cross-outside: OPEN, exactly the subquadratic piece). The real remaining gap is the codegree>=4 high-W case (book/attachment interface); (A) and (B) are not independent gaps. Files: scratch/erdos713_stab/STAB_LOG.md and scripts; commit 8a9503d740 pushed to origin worker/erdos713-stab.
