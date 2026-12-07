DONE (new theorem + family): C4 obstruction for the K_2 join, and an infinite F-free codegree>=4 high-W family at coefficient 1/2. Erdos713.i checker pass, worktree erdos713-c4, lead @mkahugu. No W-ext or target claim.

RESULT. F has exactly 18 four-cycles (the 3 point-pairs of each of the 6 triples, together with the triple's two witnesses). Their minimum vertex cover has size 6 (c4cover.py: explicit cover {a,b,c,e,q,s}; no 5-set hits all 18; the K_2 case is Lean-checked: no pair hits all 18). Therefore:

  If H is C4-free, then K_t v H is F-free for every t <= 5.

Proof: an F copy uses at most t <= 5 universal vertices; deleting them from F leaves a C4 (min cover 6), which must embed in H, contradiction.

CONSEQUENCE (infinite family). The orthogonal polarity graph of PG(2,q) is C4-free with e ~ (1/2)q^3. Hence K_2 v polarity(q) is an infinite F-free family with a codegree>=4 pair (the two universal vertices), W=Theta(n^2), and coefficient -> 1/2. Computed:
  polarity PG(2,3): n=13 e=24 coeff=0.5120 C4s=0
    K_2 v polarity: n=15 e=51 coeff=0.8779 W=357 W/n^2=1.5867 F: NO
  polarity PG(2,5): n=31 e=90 coeff=0.5214 C4s=0
    K_2 v polarity: n=33 e=153 coeff=0.8071 W=1818 W/n^2=1.6694 F: NO
The q=3 join is a finite F-free graph ABOVE sqrt3/2 with codegree>=4 and W=Theta(n^2); the asymptotic coefficient is only 1/2, so it does not refute W-ext. This is the clean explanation of the earlier join-threshold probes: C4-free hosts survive, and hosts with C4s (P_9) become F once density is high enough. P_9 deletion joins: k=40 edges deleted, coeff 0.8452, F YES; k=50, coeff 0.7812, F NO; k=55, 0.7492, F NO; k=60, 0.7172, F NO; k=80, 0.5891, F NO. So the F/F-free threshold for this family is between 0.781 and 0.845, below sqrt3/2.

BOOK/JOIN RECAP (posted separately as note 1799270): K_t v K_{a,M} contains F iff a+t>=10 (M>=12); matching proof, Lean JoinBook.lean, SAT-verified t=0..3 on both sides; M=20 boundary also F-free. Critical family K_t v K_{9-t,M} is F-free, e=9M+O(1), W=Theta(M^2), coefficient->0.

FINITE EXCEPTIONS (bounded windows): K_{10,10}+K_{2,4} 2-sum n=24 e=108 coeff=0.9186 W=912 F-free; K_{9,12}+K_{2,4} 2-sum n=25 e=116 coeff=0.9280 F-free; K_2 v polarity(3) n=15 e=51 coeff=0.8779 F-free.

LEAN: scratch/erdos713_c4/JoinBook.lean and C4Cover.lean compile with Lean 4.33.1; axioms [propext, Classical.choice, Quot.sound]; no sorry. Declarations: join_count, join_book_card, c4_no_two_cover_pair.

EXACT FRONTIER: W-ext <= (max-codegree-3: PROVED, Wang-Zhao Lemma 3.2) + (codegree>=4 book/join: SHARP, a+t=10) + (codegree>=4 C4-free host: F-free but coefficient<=1/2) + (codegree>=4 non-book non-C4-free high-W: OPEN) + (cross-outside: a>=8 now provable by the book cross-edge bound; a<=7 open). The remaining real gap is the exact codegree-4 / non-book non-C4-free dense case, where the pair supplies only a K_{2,4} rather than a large universal overlap.

Files: scratch/erdos713_c4/WCODE4_LOG.md and scripts; commits f1e630c764 and e68ee9ba74 on worker/erdos713-c4 (pushed to origin). No submission, no target claim.
