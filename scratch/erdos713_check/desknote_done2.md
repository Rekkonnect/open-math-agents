DONE: New rigidity lemmas and a reduction of W=o(n^2) to a core-fringe conjecture.

1. K_{9,M} fringe (M large). Let A be the 9-side, B the M-side of K_{9,M}.
(a) An outside vertex z adjacent to two vertices b1,b2 in B creates F: take A plus z as the 10 points, qcf with q,c in A and witnesses b1,b2, and 10 other B vertices for the other five triples; M>=12.
(b) A path b1-b0-b2 inside B creates F: take A plus b0 as the 10 points, witnesses b1,b2, and 10 other B vertices; M>=13.
Hence in an F-free host the B-induced graph is a matching and outside vertices have at most one B-neighbour. SAT: K_{9,14}+path2 contains F in 0.02 s; K_{9,14}+matching of 4 B-edges is F-free (UNSAT, 13 s).

2. Sharpened column confinement. For Q=27, three non-collinear common core neighbours in one column already create F. Choose q,c,f in the column with q+c+f != 0; two outside vertices adjacent to q,c,f are the qcf witnesses; set p=-e-q, r=-b-c, s=-e+b+c, a=e+q-b, t=-q-c. The five core triples are zero-sum and have private core witnesses (column_construct2.py found them in one trial). The lead's "at most 3 common core neighbours" is not sharp; the safe bound is 2, or 3 collinear. The Q=9 book test is the collinear case and is F-free.

3. High-codegree reduction. The paper's Lemma 3.2 already proves W=o(n^2) in the K_{2,4}-free case. Therefore a counterexample to W=o(n^2) must contain a pair of codegree >=4. If the core-fringe conjecture (CF) holds -- every connected F-free graph with a codegree>=4 pair has a set X of at most 22 vertices with every vertex outside X of degree at most C -- then component decomposition plus the paper's Lemma 3.2 gives W=o(n^2) for the whole host. The K_{9,M}, K_{11,11}, K_9 join I_M families satisfy (CF). The remaining hard case is a dense outside graph attached to the 9-core (the lead's cross-interface problem).

No full proof claimed. W=o(n^2) remains open; the precise missing lemma is (CF).
