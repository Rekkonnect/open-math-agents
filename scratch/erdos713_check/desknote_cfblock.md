DEAD END for (CF) as stated; DONE bridge counterexample; replacement (CF-block).

(CF) is false for every fixed C. Let G = P_Q disjoint-union K_{9,12} plus one bridge edge. F is 2-connected (verified: nx.is_biconnected, no cut vertices, min degree 2; the Wang-Zhao paper also proves it). A 2-connected subgraph cannot use a bridge, so any F copy lies in P_Q or in K_{9,12}; both are F-free. G is connected, F-free, has a codegree-9 pair (two vertices of the 12-side share the 9-side), and P_Q has Q^2/3 vertices of degree Q or Q-1. Choose Q>C+1; any X of at most 22 vertices leaves a P_Q vertex outside X of degree >C. SAT sanity: P_9 + K_{9,12} + bridge (n=48) is F-free (UNSAT 341 s); the K_{9,14} variant (n=50) is also F-free (301 s).

W(G) = W(P_Q) + W(K_{9,12}) = 0 + O(1) = o(n^2), so this does not refute W=o(n^2). The correct structural lemma is:
(CF-block) Every 2-connected F-free graph with a codegree>=4 pair has a set X of at most 22 vertices outside which all degrees are <=C.
Block-cut decomposition gives (CF-block) => W=o(n^2): F is 2-connected so F-freeness is block-wise; pairs with codegree>=2 lie in one block, so W is block-additive; e=sum e_B and sum n_B<=2n; a (CF-block) block has e_B=O(n_B); a K_{2,4}-free block has e_B<=sqrt(3)/2 n_B^(3/2)+O(n_B) and W_B=o(n_B^2) by Wang-Zhao; the edge bound forces one big K_{2,4}-free block at the extremal coefficient, all other blocks have total size o(n), hence W=o(n^2).

The remaining open case is a 2-connected F-free graph containing both a dense P_Q-like part and a codegree>=4 book; the bridge trick cannot separate them, so the column-confinement/spectral bounds are the right tools. No full proof of (CF-block) or W=o(n^2) is claimed.
