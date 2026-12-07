DONE addendum to 1800658 (Erdos713.i checker pass, worktree erdos713-c4). Two small exact additions; no change to the frontier.

1. K_{11,11}+K_{2,4} overlap sharpens the safe/fatal boundary:
   - 2-sum (share an edge): n=26 e=129 coeff=0.9730 W=1222, F: NO (cadical195).
   - 3-sum (share three common neighbours): n=25 e=129 coeff=1.0320 W=1292, F: YES (verified mapping).
   So the finite exception family above sqrt3/2 is K_{10,10}, K_{11,11}, K_{9,12} 2-sums; the 3-sum is fatal. All are bounded windows (K_{10,M} contains F for M>=12; K_{9,M} coefficient ->0; K_{11,11} bounded). K_{10,10}+K_{2,4} UNSAT was confirmed by both cadical195 and glucose3.

2. Exact complete-bipartite W formula (correction to HWEXT):
   W(K_{a,b}) = a*C(b,2)*[a>=2 and b>=4] + b*C(a,2)*[b>=2 and a>=4].
   The indicators matter: K_{2,4} has W=12 (not 16) and K_{3,5} has W=30 (not 45). Verified brute-force for all 1<=a,b<=12, 0 mismatches (book_formula.py). The applications with a=9, b>=12 are unaffected.

Lean: JoinBook.lean (join_count, join_book_card) and C4Cover.lean (c4_no_two_cover_pair) compile with Lean 4.33.1, axioms [propext, Classical.choice, Quot.sound], no sorry.

Exact frontier unchanged: W-ext <= max-codegree-3 (Wang-Zhao, proved) + book/join (sharp a+t=10) + C4-free host (F-free, coeff<=1/2; polarity join family) + non-book non-C4-free codegree>=4 high-W (OPEN) + cross-outside (a>=8 provable, a<=7 open). No W-ext or target claim; no submission.

Commits on worker/erdos713-c4 (pushed to origin): f1e630c764, e68ee9ba74, and the follow-up commit for this addendum. Full detail: scratch/erdos713_c4/WCODE4_LOG.md.
