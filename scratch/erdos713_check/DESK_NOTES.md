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

## Final classification push (2026-12-07, note limit still reached)

The book/ring/join **Classification is false**.  The t-fold split Cayley
hexagon `H(q)` for `4 <= t <= 9` is `F`-free, has codegree `t >= 4`, and its
high-codegree core is the whole graph, with `e(B)/|B| = t(q+1)/(1+t) -> infinity`.
It refutes `Decomposition` (`e(B)=O(|B|)`).  It is harmless for the target:
coefficient `~ q^{-3/2} -> 0` and `W/n^2 ~ q^{-3} -> 0`.  The proposed B2 is
**false**: a `P_Q` core bridge-joined to `K_{9,M}` with `M=alpha N` is
F-free, connected, high-W and nonlinear, and a parity 2-sum with the 4-fold
hexagon is a 2-connected counterexample.  The correct remaining target is
the extremal-W bound **W-ext**: if `e >= (sqrt(3)/2-o(1))m^{3/2}` then
`W=o(m^2)`; equivalently, the separated/overlapping interface dichotomy
(separated high-W dilutes the coefficient; overlapping high-W triggers the
4-lemma).  The quantitative form `W <= C (gap)^2 m^2 + o(m^2)` is the
plausible route.  Details and counterexample tables are in the research log
Sec. 10 and `B2_COUNTEREXAMPLES.md`; the first classification counterexample
is in Sec. 9 and `CLASSIFICATION_COUNTEREXAMPLE.md`.  No `W=o(n^2)` or
target claim is made.

## W-ext round (2026-12-07, note limit still reached)

B2-quant with `C=10` fails at finite size: the Q9 B-B 2-sum is 2-connected,
F-free, with `coeff=0.7212`, `W/n^2=0.2807`, ratio `13.38`; `K_{9,M}` crosses
the `sqrt(3)/2` coefficient at `M~77.75` with gap 0 and `W/m^2~3.57`.  The
asymptotic ratio is ~6 for `K_{9,M}` and 8/3 for the bridge, so an asymptotic
B2-quant with `C~10` remains plausible, but a uniform all-`m` constant is
false.  The Q27 B-B and A-A 2-sums contain F, so the high-W 2-connected
families terminate.  Truncated PG(2,q), q=3,5,7, contains the hexagon, as do
PG/AG/Witt/nets; the S-free linear spaces are the near-pencil/two-long-lines
type with `e=O(n)`.  Exact remaining sublemma: the quantitative linear-space
hexagon lemma + the 4-lemma overlap + line-book dilution.  No W-ext or target
claim is made.  Details: research log Sec. 10.5 and `B2_COUNTEREXAMPLES.md`.

