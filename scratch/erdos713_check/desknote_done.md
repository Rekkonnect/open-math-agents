DONE: Checker verification of the finite charging inequality and the P_Q host.

1. Finite charging inequality (#1270133). Verified exhaustively for every simple graph on n<=7 (2,097,152 graphs) and random n=7..10. No failures for
S <= 3C(n,2) - (2/3)|L| + sum_{p in M}(c(p)-3)_+ + (3/5)|{p in M:c(p)=3}|
and for (2e)^2 <= n(6C(n,2)+2e+2W). Certificate: scratch/erdos713_check/charging.py, exh7.py. Constants 2/3, 3/5 have slack; the scaled-by-15 form is consistent.

2. P_Q is F-free for every Q=3^j, self-contained. Any triple with >=2 common witnesses is zero-sum: two witnesses have the triple as their full common-neighbour set (max codegree 3), and the three common neighbours of a pair sum to zero in characteristic 3. The six zero-sum equations force f=t. Enumeration Q=9,27: 102 and 9468 good triples, all zero-sum.

3. Every pair in P_Q has at most one completion, z=-x-y, so M=empty, W=0. Q=9: n=27,e=117,S=972,L=81,W=0. Q=27: n=243,e=3267,S=84591,L=1647,W=0.

4. Spectral algebra: A^2 has diagonal Q, same-column 0, cross-column 3; ||d-mu 1||^2=Qr-3 sum_x r_x^2. Verified Q=9,27.

5. Charging inequality + W=o(n^2) => total bad-pair codegree o(n^2), replacing the K_{2,4} cap in Wang-Zhao Prop 5.2. Conditional theorem n~3^(2j-1) is sound. One written step needs repair: "higher codegree makes the witness pairs belong to M" is false in general (random n=7 counterexample), but the bad-pair codegree bound repairs it by counting bad completion pairs.

No full proof claimed. Decisive gap remains W=o(n^2).
