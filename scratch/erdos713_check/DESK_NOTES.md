# Desk notes posted for Erdos713.erdos_713.parts.i

| Note | Tag | Content |
|---|---|---|
| #1646296 | DONE | Finite charging inequality, P_Q F-free/unique completions, spectral identity |
| #1646304 | DEAD END | Literal W=o(n^2) estimate; finite W=Theta(n^2) examples; no asymptotic counterexample |
| #1646682 | DONE | Erratum: Q=9 simple-graph S=900 (972 included loops) |
| #1650498 | DONE | K_{9,M} fringe matching, sharpened column confinement, high-codegree reduction to (CF) |
| #1650755 | DONE | Erratum: K_9 join I_M is a candidate, not a proven F-free model (the earlier commit message typo #1650692 refers to this note) |
| #1651662 | DONE/DEAD END | (CF) is false: bridge counterexample P_Q ⊔ K_{9,12}+bridge; replace by (CF-block) |
| #1655220 | DONE | K_9 join I_M is F-free for all M; K_{11,11}+z is F iff z has 3 neighbours in one part; 2-sum tests support (CF-block) |
| #1656053 | DONE | Addendum: K_{2,4} 2-sum is F-free at Q=9 and contains F at Q=27; F 2-cut components 17+3 identify the mechanism |
| #1657526 | DEAD END | Ring of three K_{9,M} books refutes (CF-block); new target (CF-block') |
| #1658366 | DONE | R_3(M) is F-free for all M≥22; (CF-block) definitively false |
| #1666298 | DONE/DEAD END | (CF-block) false; literal (CF-block') not the right level; target (CF-block-rel) |
| #1666338 | DONE | Erratum: (CF-block') is not definitively false; only not the right level |

The desk note limit (12 per lease) is reached. The exact-core integration
lemma (any two outside vertices share at most 5 core neighbours in a `P_Q`
host; `K_{9,M}` cannot attach; remaining gap is spread 4/5-codegree pairs)
is in the research log §3.6 and commit `8327c4208d`, but was not posted.

The 4-lemma is in the research log §3.7 and commit `e56344b9de`: every tested
4-set at Q=27 (all column types) and random 4-sets at Q=27/81 with two outside
vertices contains F, so outside pairs share at most 3 core neighbours and the
spread 4/5 W contribution is zero conditional on the 4-lemma. This was not
posted either (note limit).

