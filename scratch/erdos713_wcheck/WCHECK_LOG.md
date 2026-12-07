# Erdos 713 (i) — W-ext checker pass (`worker/erdos713-wcheck`)

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-wcheck`
Branch: `worker/erdos713-wcheck`
Date: 2026-12-07
Role: checker (lead @mkahugu). No release, no submission, no change to the
lead's files. This log is the independent checker record.

## Target and scope

Lean target (`FormalConjectures.ErdosProblems.«713»`):

```lean
theorem erdos_713.parts.i :
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)
```

`F` is the 22-vertex Wang–Zhao graph: ten points
`a,b,c,e,p,q,r,s,f,t`, six triples `abp, epq, qcf, bcr, ers, ast`, and two
private witnesses on each triple; 36 edges.  The assembled conditional chain
is: classification/decomposition (false via the split Cayley hexagon,
harmless) ⇒ **W-ext** (the corrected final lemma) ⇒ subquadratic piece ⇒
`W = o(n²)` ⇒ the paper's arithmetic stability ⇒ `n ~ 3^(2j-1)` ⇒ the single
22-vertex `F` is a counterexample to Erdos 713 (i).

This pass checks that chain, attacks the quantitative linear-space hexagon
lemma, verifies the 4-lemma/P_Q certificates, and formalizes the surviving
finite pieces.  **No W-ext or target claim is made.**

## 1. Exact statements and constants

### 1.1 W-ext and B2-quant

```text
(W-ext)  If G is F-free on m vertices and e(G) ≥ (√3/2 − o(1)) m^(3/2),
         then W(G) = o(m²).

(B2-quant)  W(G) ≤ C · max(0, √3/2 − e(G)/m^(3/2))² · m² + o(m²).
```

`W` is `Σ_{p∈M} c(p)`, where `c(p)` is the codegree of the pair `p` and `M`
is the set of pairs with at least two completions (a completion is a third
vertex with at least two common neighbours with the pair).

* The `max(0, ·)` (or the restriction `e ≤ (√3/2)m^(3/2)`) is necessary:
  `K_{9,M}` has `e/m^(3/2) > √3/2` for `M ≤ 77` and `W = Θ(m²)`; with a
  negative gap the literal `gap²` bound has a negative RHS.  This is a real
  finite-window exception, not a typo.
* `C ≈ 10` is **not proved** and is false as a uniform all-`m` constant:
  the Q=9 B–B 2-sum has ratio `W/(gap²m²) = 13.38` at `m = 46`, and
  `K_{9,M}` crosses the threshold at `M ≈ 77.75` with ratio diverging.
  Asymptotically the known ratios are:
  `K_{9,M}`/`K_9 ∨ I_M`: 6; ring `R_3(M)`: 2; bridge: 8/3; line book: ~1;
  PG/AG incidence graphs: <1.  An asymptotic `C ≈ 10` is plausible but not
  established; `C = 6+ε` would cover the known asymptotic families.
* W-ext is equivalent in practice to the `gap = o(1)` case of B2-quant; the
  bridge family shows the quadratic trade-off is sharp in the sense
  `W/m² ~ (8/3) gap²` for `1/√N << α << 1`.

### 1.2 Charging inequality (A), Cauchy, and the bad-pair bound

For a finite simple graph on `n` vertices:

```text
S := Σ_p c(p) ≤ 3 C(n,2) − (2/3)|L| + Σ_{p∈M}(c(p)−3)_+ + (3/5)|{p∈M:c(p)=3}|   (A)
```

with `L = {p : c(p) ≤ 2}`.  The Cauchy bound is
`S = (1/2)Σ_v d(v)² − e ≥ 2e²/n − e`.  From `e ≥ (√3/2−o(1))n^(3/2)` and
(A):

```text
(2/3)|L| + Σ_{p:c(p)>3, p∉M}(c(p)−3)
    ≤ Σ_{p∈M}(c(p)−3)_+ + (3/5)|M_3| + o(n²)
    ≤ (6/5)W + o(n²).
```

Hence `|L| = o(n²)` and `Σ_{p:c(p)>3}(c(p)−3) = o(n²)`, so the total
codegree of the bad set `B = {p : c(p) ≠ 3} ∪ M` is `o(n²)`.  This is the
replacement for the `K_{2,4}` cap in Wang–Zhao Proposition 5.2.

**Repair of the written note.**  The note says the high-not-`M` excess is
"paid by the `−2/3|L|` term"; that sentence is not literally a derivation.
The correct inequality is the display above: the high-not-`M` excess is
bounded by the right-hand side minus the `(2/3)|L|` term, using the Cauchy
lower bound.  The conclusion is unchanged; the constant is `6/5`, not 1.

### 1.3 Block-cut convexity

For the block-cut tree of a connected graph with blocks `B_i`, put
`x_i = n_{B_i} − 1 ≥ 1`.  The blocks contribute their non-cut vertices plus
one cut vertex, so `Σ_i x_i = n − 1`.  Convexity of `x ↦ (x+1)^(3/2)` on
`[1,∞)` gives

```text
Σ_i n_{B_i}^(3/2) ≤ n^(3/2) + O(n).
```

The earlier log's parenthetical ("the blocks cover the vertices and meet
pairwise in at most one cut vertex") is not a proof; the `x_i` argument is
the correct one.  The rest of the block reduction is sound:

* `F` is 2-connected, so every block is `F`-free.
* A pair with codegree ≥ 2 lies in one block; all its common neighbours and
  completions are in that block, so `W = Σ_i W_{B_i}`.
* The edge lower bound forces one block with `n_B = (1−o(1))n` at the
  extremal coefficient; the other blocks have total size `o(n)`, hence
  `W = o(n²)` from W-ext on the big block and `Σ n_{B_i}² ≤ (max n_B)Σ n_B`
  on the small ones.

### 1.4 Arithmetic stability and the single-`F` endpoint

The algebra of the paper's Proposition 5.2 is unchanged:

* `P_Q` has `N = Q²/3 = 3^(2j−1)` vertices, `e = Q(Q²−3)/6`, and
  `e/N^(3/2) = (√3/2)(1 − 3/Q²)`.
* A typical neighbourhood is a coset of a subgroup `J` with
  `|J| = 3^j`; `|J|²/N = 3`, so `2j − k = 1` eventually, i.e.
  `N = 3^(2j−1)`.
* At the even powers `3^(2j)` the coefficient is bounded away from
  `√3/2`; at the odd powers it approaches `√3/2`.  If the upper bound
  `ex(n;F) ≤ (√3/2+o(1))n^(3/2)` and the order restriction hold, then for
  `α < 2` the ratio `ex(n;F)/n^α = (ex(n;F)/n^(3/2)) n^(3/2−α)` diverges
  along the odd powers, and for `α = 2` it tends to 0; no `c > 0` and
  `α ∈ [1,2)` give an asymptotic.  The single 22-vertex `F` is the endpoint.

This is a **refutation route**, conditional on W-ext and the arithmetic
stability; it is not a proof of the target.  The paper's Proposition 5.2 is
not independently re-derived here (the exact constants of the sampling
argument are in the paper); the reduction `W = o(n²) ⇒` bad-pair bound `⇒`
Proposition 5.2 is conditionally sound.

## 2. Verified certificates

### 2.1 The graph `F`

* `n = 22`, `e = 36`, bipartite, 2-connected, no cut vertices, min degree 2.
* Point-side degrees: eight points have degree 4, two (`f,t`) have degree 2;
  the 12 witnesses have degree 3.  (The earlier note's "2 or 4" is correct;
  the edge count is `8·4 + 2·2 = 36 = 12·3`.)
* Exactly four 2-cuts:
  `{a,s}` and `{c,q}` with components `17 + 3` (both points);
  `{w20,w21}` and `{w50,w51}` with components `1 + 19` (both witnesses).
* The four 2-cuts explain the 2-sum/ring thresholds; the `17+3` split is the
  one used by the `P_Q`+book 2-sums.

### 2.2 Charging inequality (A)

* Exhaustive for all simple graphs on `n ≤ 7`: 2,097,152 graphs, 0 failures
  (`exh7.py`; `charging.py` for `n ≤ 6`).
* Random `n = 7..10`: 0 failures; hill-climb `n = 8..14` (32 starts, 4000
  flips each): no violation; the tight cases are graphs where every pair is
  in `M`, and (A) is an equality.  `S ≤ 3C + W + (3/5)|M_3|` is the form used
  in the proof; no counterexample was found.
* The inequality is not claimed tight; the constants `2/3`, `3/5` have slack.

### 2.3 The coset host `P_Q`

* `Q=9` simple graph: `n=27`, `e=117`, `S=900`, `L=81`, `M=∅`, `W=0`;
  codegrees `{0:27, 1:18, 2:36, 3:270}`.  The full adjacency including the
  9 loops has `S=972`; the simple-graph sum is 900.
* `Q=27`: `n=243`, `e=3267`, `S=84591`, `L=1647`, `M=∅`, `W=0`;
  codegrees `{0:972, 1:27, 2:648, 3:27756}`.
* Every good triple (≥2 common witnesses) is zero-sum: a pair has at most 3
  common neighbours; the three common neighbours of a pair sum to zero in
  characteristic 3; hence a triple with two common witnesses is zero-sum.
  The six zero-sum equations force `f=t`, so `P_Q` is `F`-free for every
  `Q = 3^j`.  Enumeration `Q=9,27`: 102 and 9468 good triples, all zero-sum.
* Every pair has at most one completion `z = −x−y`, so `M=∅` and `W=0`.
* Spectral identity: `A²` has diagonal `Q`, same-column off-diagonal 0,
  cross-column 3; `||d−μ1||² = Qr − 3Σ_x r_x²`; verified `Q=9,27`.
* The Q=9/Q=27 host is `F`-free and `K_{2,4}`-free (max codegree 3); it is
  the lower-bound side of the target.

### 2.4 The 4-lemma at `Q=27`

Statement: in an `F`-free host containing a full `P_27` core, two outside
vertices cannot share 4 or 5 core neighbours.

* Full translation-orbit enumeration: 2,332,880 orbits (`C(242,3)`), orbit
  hash `98b7149bbc3f8f33377e9d11f7a476f8a1ca74d353143cd0c48c646e3ea1993f`
  reproduced.
* 2,332,816 orbits solved by the one-parameter construction; 64 failures;
  the two-parameter role search solves 40; the remaining 24 are
  4-in-one-column sets, handled by explicit SAT-generated mappings.
  `verify_q27_4lemma_sat.py`: 24/24 mappings injective and edge-preserving.
* Independent checker sample: 2,000 random non-failure orbits all pass the
  one-parameter construction; the 64 failures split exactly 40 role-search
  solutions + 24 SAT mappings (no unresolved); the certificate JSON is
  internally consistent.
* The one-parameter construction is an explicit `F` copy (it checks the ten
  points distinct, the five zero-sum triples, and ten distinct core
  witnesses avoiding the points); the greedy witness choice is a valid
  explicit certificate.  The Q=27 certificate therefore does not rely on
  SAT UNSAT.
* Hand construction for `Q ≥ 81`: the same five zero-sum formulas with a free
  parameter `e`; each collision/loop/witness condition is a linear equation
  in `e`, and the number of bad values is bounded by a constant.  The
  written proof is a sketch (the exact union bound is not formalized), but it
  is the natural proof of the `Q ≥ 81` case; random `Q=81` 4-sets were tested
  and all contain `F`.
* The sharpened 3-non-collinear column construction (`column_construct2.py`)
  found an explicit `F` at `Q=27` in the first trial; the three-collinear
  (line) case is the safe one.  The Q=9 `column_conf.py` results are
  consistent but use a column of size 3, so they do not test a 4-set.

### 2.5 W formula for t-fold incidence graphs (minor correction)

For a t-fold incidence graph of a partial linear space, a pair of **points**
on a line `L` has codegree `t` and `k_L−2` completions; a pair of **line
copies** of the same line `L` has codegree `k_L` and `k_L−2` completions.
Hence

```text
W = t · Σ_{L:k_L≥4} C(k_L,2)  +  C(t,2) · Σ_{L:k_L≥4} k_L.
```

The prior log's `W ~ t Σ C(k_L,2)` omits the second (line-copy) term.  It is
lower order in the dense plane-like cases, where the first term is Θ(v²) and
the second is O(v^{3/2}), and in the near-pencil, where the first is Θ(v²) and
the second is O(v).  It does not change any dilution conclusion, but the
formula should carry both terms when `W/n²` is compared across families.

## 3. The quantitative linear-space hexagon lemma

### 3.1 The literal statement is false

The log's statement is:

```text
(QLH)  There is an absolute C such that every linear space with v ≥ C points,
       a line of size ≥ 4, and e ≥ C v contains the F-hexagon S, unless it is
       a near-pencil / few-long-lines space with e = O(v).
```

The notation is ambiguous (`e` = incidences of the linear space, or edges of
the t-fold incidence graph?), and the statement is false under either
reading.  There is also a missing fold parameter: the 1-fold incidence graph
never contains `F` (each of the six triples needs two distinct copies of its
line), so the lemma must mean the **t-fold** graph for some `t` (the tests
and the high-`W` application use `t=4`; the F-free constructions are safe for
`t ≤ 9`).  The §10.5 statement omits this parameter.  Two explicit infinite
counterexamples:

**(i) Disjoint 4-lines.**  Let `v` be arbitrary, `k = ⌊v/4⌋`, take `k`
pairwise disjoint 4-sets as lines, and declare every remaining pair a
2-point line.  This is a linear space with

```text
b = C(v,2) − 5k,       I = v(v−1) − 8k,       I/v = v − 1 − 8k/v → ∞,
line size 4,           t-fold graph: n = v + t b,  E = t I,  E/n → 2,
```

and it contains **no** `F`-hexagon for any `t`.  Proof: any two F-triples
meet in at most one point (Lean `Ftriple_inter_le_one`); in a linear space
with all lines of size ≤ 4, two triples on the same line would have union of
size ≥ 5, so the six triples need six distinct lines (Lean
`six_lines_distinct`).  The long lines here are pairwise disjoint; but the
triples `T0 = abp` and `T1 = epq` share the point `p`, so their lines would
have to meet in `p`, contradiction (Lean
`no_shared_point_on_disjoint_lines`).  The family is not near-pencil and
`I = Θ(v²)`, so it is outside the stated exception.  It is harmless for
W-ext: `E/n = O(1)`, coefficient `→ 0`, `W = O(k) = O(v) = o(n²)`.

**(ii) Linear-space closure of the split Cayley hexagon.**  Let `H(q)` be the
split Cayley hexagon of order `q ≥ 3`: `v = q^5+q^4+q^3+q^2+q+1`, `v` lines of
size `q+1`, incidence graph girth 12.  Add a 2-point line for every pair of
points not on an `H(q)` line.  The result is a linear space with

```text
b = v + C(v,2) − v·C(q+1,2),      I = v(q+1) + 2(C(v,2) − v·C(q+1,2)) = Θ(v²),
line size q+1 ≥ 4,                I/v = Θ(q^5) → ∞.
```

It contains no `F` for `t ≤ 9`: any F copy uses six triples, each on a line of
size ≥ 3; the 2-point lines cannot carry a triple, so the six triples lie on
`H(q)` lines.  The 203 partitions of the six triples were enumerated; the
only partition whose quotient incidence graph has girth ≥ 12 is the
all-one-line star, which needs 12 distinct copies of one line.  For `t ≤ 9`
that is impossible.  This is the exact girth-12 family of §9.3 of the prior
log, now completed to a **linear space** by the 2-point lines.  It is not
near-pencil, has `I = Θ(v²)`, and is `F`-free.  It is harmless for W-ext:
`E/n = O(1)`, coefficient `→ 0`, `W/n² = O(q^7/q^20) → 0`.

**(ii′) The partial linear space `H(q)` itself.**  If the lemma is read for
partial linear spaces of long lines (the object that actually hosts an F
embedding; the prior log's §9.3 explicitly notes that H(q) is not a linear
space), then H(q) itself is a direct counterexample: `v = b = q^5+...+1`,
`v` lines of size `q+1`, `e_long = v(q+1) = ω(v)`, `b = v = o(v²)`, girth 12,
and no F for `t ≤ 9`.  It is not near-pencil and has `e = ω(v)`.  The
closure (ii) shows the same phenomenon survives completion to a full linear
space, at the cost of `b = Θ(v²)`.  Thus the literal lemma fails under either
reading; the `b = o(v²)` hypothesis of the earlier §9.6 test would exclude
the closure but not the partial-linear-space H(q).

**Steiner-design strengthening (conditional).**  If a Steiner
`2-(v,4,1)` design with incidence-graph girth ≥ 10 exists for unbounded `v`
(the design-theory large-girth constructions suggest it; no explicit one is
constructed here), then it is a full linear space with all lines of size 4,
`b = Θ(v²)`, `e = Θ(v²)`, not near-pencil, and no F (the F quotient has
girth 8).  This would show the girth exception is essential even without
2-point lines.  The unconditional counterexamples above do not depend on
this existence.


**(iii) Few long lines.**  The two-long-lines, triangle, concurrent-lines,
and one-4-line spaces plus all 2-point lines are also `F`-free (no six
triples on the long lines in the required pattern) with `I = Θ(v²)`, and
they are outside a literal `e = O(v)` exception.  Even **five fixed disjoint
4-lines** plus all 2-point lines has `I/v → ∞`, `I = Θ(v²)`, and no `F`; a
"few-long-lines" exception must therefore say that the t-fold graph has
`e = O(n)` (or `I = O(v)`), not `e = O(v)`.  The near-pencil is `F`-free at
`t=4` (the all-one-line star needs 12 copies) and has `I = 3v−3`, the genuine
`e = O(v)` exception.

**Conclusion.**  `(QLH)` is false, both for full linear spaces and for the
partial linear spaces that host F embeddings.  The reason is structural, not
a boundary case: adding 2-point lines completes any `F`-free partial linear
space to a linear space with `e = Θ(v²)`, and 2-point lines cannot witness a
3-point triple.  The hypothesis `e ≥ Cv` is far below the density at which
the long-line structure becomes constrained; the `e = O(v)` exception is
misphrased (the counterexamples have `e = Θ(v²)` but `E/n = O(1)`).

**The missing hypothesis.**  The earlier §9.6 text correctly restricts to
linear spaces with `b = o(v²)`; the §10.5 statement omits that hypothesis.
With `b = o(v²)` and a **full** linear space, the disjoint-4-lines and
H(q)-closure counterexamples are excluded (both have `b = Θ(v²)`); the
remaining F-free candidates are the near-pencil (`e = O(v)`) and the
plane-like spaces.  The H(q) partial linear space has `b = v = o(v²)` but is
not a full linear space; it shows that a **partial**-linear-space version
needs the girth exception.  Thus the exact missing design-theory sublemma is:

```text
(Full-linear-space density lemma)  Every full linear space with b = o(v²),
a line of size ≥ 4, and e = ω(v) contains F, unless it is a near-pencil
(with e = O(v)).
```

This is the `b = o(v²)`/girth-6 density dichotomy; it is not proved.  The
known full plane-like spaces (PG, AG, nets with all slopes, truncated PG)
contain F; the F-free long-line structures (H(q), GQ, generalized octagons)
are partial linear spaces and become `b = Θ(v²)` after 2-point completion.
The exact remaining proof is a stability theorem for the dense C4-free
incidence graphs, as in §3.3.

### 3.2 The known families, with line size and density

`I` is the number of long-line incidences; `E/n` and the coefficient are for
the 4-fold incidence graph; `W/n²` is the point-pair part plus the line-copy
part.

| family | v | line size | I/v | `t=4` F? | coefficient | `W/n²` |
|---|---|---|---|---|---|---|
| near-pencil | v | v−1 | → 3 | no (needs t≥12) | → 0 | → 0.08 |
| disjoint 4-lines | v | 4 | → ∞ | no | → 0 | → 0 |
| two-long/triangle/concurrent | v | 4.. | → ∞ | no | → 0 | → 0 |
| PG(2,q) | q²+q+1 | q+1 | q+1 | yes (q=3,5,7) | → 0.358 | → 0.08 |
| AG(2,q) | q² | q | q+1 | yes (q=4,5,7) | → 0.358 | → 0.08 |
| nets, k slopes | q² | q | k | yes (k≥2, q=5,7,11) | → 0 (fixed k) | → 0 |
| truncated PG(2,q) | q²+q | q,q+1 | ≈ q | yes (q=3,5,7) | → 0.358 | → 0.08 |
| split Cayley H(q), t-fold | ≈q^5 | q+1 | q+1 | no (t≤9) | → 0 | → 0 |
| H(q) closure (+2-point lines) | ≈q^5 | q+1 | Θ(q^5) | no (t≤9) | → 0 | → 0 |
| GQ(2,2)/GQ(2,4) incidence | 15/27 | 3 | 3/5 | no, but line size <4 | → 0 | 0 |
| W(3) incidence | 40 | 4 | 4 | yes | → 0.226 | small |

The F-free infinite families with line size ≥4 all have coefficient `→ 0`
and `W = o(n²)`.  The dense families that contain `F` (PG, AG, nets with
growing slope count, truncated PG) are the ones with `I = Ω(v^(3/2))` and
girth 6.  This is the quantitative dichotomy that a corrected lemma must
state.

### 3.3 Corrected statement and exact missing sublemma

The data support the following corrected form, which is a **proposal**, not
a proved theorem:

```text
(Corrected long-line lemma)  There is an absolute C such that every partial
linear space of long lines (lines of size ≥ 3) with v ≥ C points, a line of
size ≥ 4, and e_long ≥ C v^(3/2) contains the F-hexagon S, unless its
long-line incidence graph has girth ≥ 8, in which case the Moore bound gives
e_long = O(v^(4/3)) (girth 8) or O(v^(5/4)) (girth ≥ 10), or it is a
near-pencil / few-long-lines space with e_long = O(v) and W = o(v²).
```

Why this is the right threshold:

* The F quotient (the 10 F-points and the six triples) has girth 8: the four
  lines `T1,T2,T5,T6` form a 4-cycle in the line-intersection graph, i.e. an
  8-cycle in the incidence graph.  A host of girth ≥ 10 cannot contain it;
  the split Cayley hexagon (girth 12) is the canonical F-free example.
* The Moore bound for girth ≥ 10 gives `e_long = O(v^(5/4)) = o(v^(3/2))`;
  girth 8 (generalized quadrangles) gives `O(v^(4/3)) = o(v^(3/2))`.  These
  are the harmless sparse families.
* The dangerous case is girth 6 (a triangle of lines) with
  `e_long = Ω(v^(3/2))`: projective planes, affine planes, nets with many
  slopes, truncated projective planes.  All tested members contain F at
  `t=4`.
* The literal `e ≥ C v` is too weak: the disjoint-4-lines and H(q)-closure
  families have `e = Θ(v²)` but no F because the long-line geometry has no
  required cycle.  The threshold must involve the long-line density and the
  girth/cycle structure, not just the total incidence count.

**Partial proof of the full-linear-space density lemma.**  For a full linear
space, `Σ_L C(k_L,2) = C(v,2)` (every pair on a unique line), and
`Σ_L k_L² = 2C(v,2) + e = v(v−1) + e`.  Cauchy gives
`e² ≤ b(v²+e)`, hence `b ≥ e²/(v²+e)`.  With `b = o(v²)` and `e = ω(v)`,
this forces `e = o(v²)`: if `e = Θ(v²)`, then `b ≥ e/2 = Θ(v²)`, a
contradiction.  If all line sizes were bounded by a constant `K`, then
`C(v,2) = Σ C(k_L,2) ≤ (K−1)e/2`, so `e = Ω(v²)`, again a contradiction;
therefore the maximum line size tends to infinity.  Also `b_2 ≤ b = o(v²)`,
so almost all point pairs lie on long lines.  The remaining step is:

```text
(Line-pattern sublemma)  A full linear space with b = o(v²), e = ω(v),
unbounded line sizes, and almost all pairs on long lines contains the
F 6-line pattern.
```

Equivalently, the line-intersection graph (edges = intersecting long lines,
labelled by the intersection point) contains the F pattern.  This is a
finite-configuration supersaturation/stability statement for dense
C4-free incidence graphs; it is the exact missing sublemma.  The Cauchy and
de Bruijn–Erdős steps above are proved; they reduce the design-theory input
to the line-pattern statement.

**Exact missing sublemma.**  A proof of the corrected lemma needs:

```text
(Girth-6 density lemma)  Every partial linear space of long lines with
girth 6 (a triangle of lines), e_long = Ω(v^(3/2)), and v → ∞ contains the
F-hexagon S.
```

Equivalently, a stability theorem for C4-free bipartite graphs with an
8-cycle/triangle: a near-extremal C4-free bipartite graph with a line of size
≥4 contains the F configuration.  This is not a consequence of
de Bruijn–Erdős, Fisher/Hanani–Tarski, or the near-pencil classification
alone:

* de Bruijn–Erdős gives `b ≥ v` and classifies equality (projective plane or
  near-pencil); it handles the `b = O(v)` / `e = O(v)` end, not the
  `b = ω(v)`, `e = Ω(v^(3/2))` end.
* Fisher/Hanani–Tarski gives the linear-space inequalities; it does not
  force a finite configuration.
* The KST bound gives `e ≤ (√3/2)v^(3/2)+O(v)` for C4-free incidence graphs;
  the extremal examples are projective planes, but the stability/transfer to
  the F configuration is the missing step.
* A counting/supersaturation argument for 8-cycles in dense C4-free
  bipartite graphs is the natural proof route, but it is not yet a lemma.

### 3.4 What this does and does not break

**The high-W reading (important).**  The lead's §10.5 step 1 uses
`W = Θ(m²)`, which forces `Σ_L C(k_L,2) = Θ(v²)` (a positive fraction of
point pairs on long lines), not merely `e ≥ Cv`.  The disjoint-4-lines
family has `Σ C(k_L,2)=6k=O(v)`, and the H(q) partial/closure has
`Σ C(k_L,2)=v·C(q+1,2)=Θ(q^7)=o(v²)`; both are **low-W** and outside the
high-`W` regime.  They refute the literal `e ≥ Cv` statement, but they do
**not** refute a high-`W` version of the lemma.  The high-`W` version —
a high-`W` linear space of long lines with a line of size ≥ 4 contains `F`
or is a near-pencil/book — is still open; its exact missing sublemma is the
line-pattern/density lemma of §3.3.  The correction to the lead's statement
is to replace `e ≥ Cv` by the high-`W`/long-line-pair condition, to specify
`t=4`, and to distinguish full linear spaces from partial linear spaces.

**The high-W case is the full-linear-space density lemma.**  For a full
linear space, `Σ_all C(k_L,2)=C(v,2)`, so the long-line sum is
`C(v,2)−b_2`.  If `b=o(v²)`, then `b_2≤b=o(v²)`, hence the long-line sum is
`(1−o(1))C(v,2)=Θ(v²)`: **`b=o(v²)` implies the high-`W` condition** for a
full linear space.  Conversely, a high-`W` partial space with `o(v²)`
uncovered pairs completes to a full linear space with `b=o(v²)` (adding
`o(v²)` 2-point lines) and remains F-free.  Thus, up to the near-pencil
exception, the high-`W` hexagon lemma is exactly the full-linear-space
density lemma with `b=o(v²)`.  The Cauchy/de Bruijn–Erdős reduction of §3.3
applies to it; the line-pattern sublemma is the exact remaining step.

The counterexamples do **not** break W-ext:

* disjoint 4-lines: `E/n = O(1)`, coefficient `→ 0`, `W = O(v)`;
* H(q) closure: `E/n = O(1)`, coefficient `→ 0`, `W = o(v²)`;
* few-long-lines: same;
* near-pencil: `e = O(n)`, coefficient `→ 0`, `W = O(v²)` but diluted.

They do break the claimed **reduction** of W-ext to `(QLH)`.  The reduction's
step "a high-W core is a linear space with `e ≥ Cv`, so `(QLH)` applies" is
not valid: the core can be a partial linear space of long lines (H(q)), or a
linear space whose 2-point lines make `e = Θ(v²)`; in both cases the F-free
core is real but has low coefficient/W and is harmless.  The correct
quantitative statement must be about the **long-line, high-W, high-coefficient**
core and its trade-off with the edge coefficient, not about an arbitrary
linear space with `e ≥ Cv`.

## 4. The 4-lemma overlap and line-book dilution

### 4.1 4-lemma

* Q=27: fully certified (2,332,880 orbits; 24/24 SAT mappings verified;
  40 role-search; 2000-orbit sample).
* Q≥81: hand construction is a sketch; the union-bound constant is not
  formalized.  Random Q=81 4-sets were tested and all contain F.
* The 4-lemma is specific to the exact `P_27` coset host.  The reduction to an
  arbitrary extremal F-free host needs an **exact-core transfer**: the host
  must be shown to contain a `P_Q`-like core (or the 4-lemma must be proved
  for the general dense core).  The paper's arithmetic stability would give
  the transfer, but it is downstream of W=o(n²), so using it to prove W-ext
  is circular.  This is a genuine gap in the chain as written.
* The 4-lemma gives "outside pairs share at most 3 core neighbours"; it does
  not by itself control core-outside or core-core pairs with outside
  completions.  The cross-core and cross-outside estimates are separate
  (and the cross-outside one is conditional on the subquadratic piece).

### 4.2 Line-book dilution

For a collinear triple `L` of 3 core points plus `t` outside vertices all
adjacent to `L`:

```text
n = N + t,   e = e_PQ + 3t,   W = 3 C(t,2),   N = Q²/3.
```

If `t = αQ²`, the coefficient is
`(1/6 + 3α/Q)/(1/3 + α)^(3/2) < √3/2` for `α > 0`; at the extremal
coefficient `α = o(1)`, so `t = o(Q²) = o(n)` and `W = o(n²)`.  The algebra is
correct.  The missing input is the **F-freeness of the collinear line book
for the relevant `t`**: the Q=9 test is F-free for `M ≤ 3`; the Q=27,
`t=2` SAT run did not finish in the checker window (inconclusive).  If the
book is not F-free, the family is not a valid F-free construction, but the
dilution bound is then only an upper bound for a host that does not exist;
either way it does not prove W-ext for arbitrary hosts.

## 5. W-ext: exact frontier and gaps

The chain `W-ext ⇒ W=o(n²) ⇒ arithmetic stability ⇒ single-F refutation` is
conditionally sound (block-cut convexity, charging/Cauchy, arithmetic
algebra verified).  W-ext itself is **not** proved and is **not** reduced to
the three listed statements in the log.  The exact gaps are:

**Dilution trade-off for linear cores (proved).**  Suppose a high-`W` core
`H` has `m_H = βm`, `e_H ≤ c m_H`, and `W_H = Θ(m_H²)`.  The rest of the
host has at most `(√3/2)m^{3/2}` edges, so the host's edge coefficient is at
most

```text
(√3/2)(1−β)^{3/2} + cβ/√m + o(1),
```

and the gap is at least `(3√3/4)β − o(1)` for small `β`.  Hence
`β = O(gap)` and `W_H/m² = Θ(β²) = O(gap²)`.  This proves the B2-quant form
for every linear high-`W` core, with a constant depending on `c`; the
`K_{9,M}`/`K_9 ∨ I_M` books (`c=9`) give ratio 6, the ring (`c=9` per book,
`m_H=3M`) ratio 2, and the bridge (`c=9`) ratio 8/3.  The line-book and
near-pencil cases are the same calculation with `c=3`.

The only remaining case is a high-`W` core with `e_H = ω(m_H)` and
`e_H = Ω(m_H^{3/2})` at the extremal coefficient.  That is exactly the
dense-core case where the corrected long-line/girth hexagon lemma is needed;
if the core is girth ≥ 10 (or a GQ, girth 8), the Moore bound makes
`e_H = o(m_H^{3/2})`, so it is dilute.  This isolates the frontier cleanly:
**linear cores are handled by dilution; dense girth-6 cores are the missing
case.**

**Dilute high-W cores (including Steiner designs / girth ≥ 10).**  The same
dilution calculation covers any high-`W` core with coefficient 0: if
`e_H = o(m_H^{3/2})` and `W_H = Θ(m_H²)`, the core contributes no edge
coefficient, so the host gap is at least `(3√3/4)β − o(1)` and
`W/m² = Θ(β²) = O(gap²)`.  A large-girth Steiner `2-(v,4,1)` design (if it
exists) is exactly such a core: `b = Θ(v²)`, `e = Θ(v²)`, coefficient `→ 0`,
high-`W` but harmless.  The dangerous high-`W` core must therefore have
`e_H = Ω(m_H^{3/2})` **and** `b_H = o(m_H²)` (otherwise the average line size
is too small to support the coefficient); that is exactly the
full-linear-space density lemma with `b = o(v²)`.  The frontier is now
precise:

```text
dangerous high-W core  ⇔  e_H = Ω(m_H^{3/2}) and b_H = o(m_H²)
                      ⇒  full-linear-space density lemma (line-pattern
                         sublemma)
```

**Why the bipartite linear-space lemma is not the whole story.**  A t-fold
incidence graph of a linear space has coefficient at most
`max_t t/(1+t)^{3/2} = 2/3^{3/2} ≈ 0.385`, far below `√3/2 ≈ 0.866`; even the
1-fold projective plane has coefficient `1/(2√2) ≈ 0.354`.  The extremal
0.866 host is the **non-bipartite** coset graph `P_Q`, not a linear-space
incidence graph.  A high-`W` linear-space core attached to a `P_Q`-like host
must therefore be either **separated** (diluted; the trade-off above) or
**overlapping** (shares ≥4 common neighbours with the host; the 4-lemma gives
`F`).  The quantitative hexagon lemma alone cannot prove W-ext; the
attachment/transfer analysis is essential.  The certified 4-lemma covers the
exact `P_27` host; the transfer to an arbitrary extremal host is the
remaining exact-core gap.

1. **High-W core extraction.**  A graph with `W = Θ(m²)` need not contain a
   linear-space incidence core in the required sense; the ring of books,
   `K_9 ∨ I_M`, the bridge, and the H(q) closure show the high-W structure
   can be separated, diluted, or a partial linear space.  A quantitative
   extraction/trade-off lemma is missing.
2. **Literal `(QLH)` is false** (this note), so the design-theory input as
   stated cannot be used.
3. **Exact-core transfer / 4-lemma generality.**  The 4-lemma is for exact
   `P_27`; the arbitrary extremal host is not shown to be `P_Q`-like without
   the arithmetic stability that W-ext is supposed to prove.
4. **Cross-outside/interface.**  The estimate
   `Σ_y r_y d_H(y) = o(n²)` is reduced to the subquadratic piece for the
   outside graph `H`; using the target upper bound for `H` is circular unless
   the induction is on a smaller extremal problem and the constants are
   controlled.
5. **Line-book F-freeness for large `t`** is not proved; the dilution
   calculation is conditional.
6. **B2-quant constant.**  `C ≈ 10` is not proved; the finite exceptions
   (Q9 B–B ratio 13.38, K_{9,M} crossing ratio) require the asymptotic or
   `o(m²)` form, and the exact asymptotic constant is only known to be
   `≥ 6` (K_{9,M}) from the families.

The exact remaining structural frontier is therefore:

```text
(1') a corrected long-line/girth hexagon lemma, with the girth-6 density
     sublemma as the missing finite-configuration stability theorem; and
(2') a quantitative high-W/edge-coefficient trade-off (B2-quant) for arbitrary
     F-free graphs, not only the exact P_Q core.
```

Neither is proved.  No W-ext or target claim is made.

## 6. Lean

`scratch/erdos713_wcheck/FiniteStructural.lean` compiles with Lean 4.33.1
(`.oma/lean.cmd`, pinned `formal-conjectures` environment), no `sorry`, no
`native_decide`:

* `Ftriple`: the six F triples on `Fin 10`.
* `Ftriple_inter_le_one`: any two distinct F triples meet in at most one
  point.
* `Ftriple_card`: each triple has three points.
* `six_lines_distinct`: six 3-point triples with pairwise intersections ≤1,
  contained in lines of size ≤4, have pairwise distinct lines.  This is the
  finite reason an F-embedding in a max-line-size-4 linear space needs six
  distinct lines.
* `no_shared_point_on_disjoint_lines`: two F triples sharing a point cannot
  lie on disjoint lines.  This is the finite reason the disjoint-4-lines
  family is F-free.
* `k9join_infeasible_sharp`: the sharpened `K_9 ∨ I_M` capacity system
  `4p ≤ 3(12−w)`, `3w ≤ 4(10−p)`, `13 ≤ p+w` is infeasible.

Axiom check: `[propext, Classical.choice, Quot.sound]` for the compiled
lemmas; no other axioms.  The target file
`proofs/Erdos713.erdos_713.parts.i.lean` is left as the untouched `sorry`
stub; no target proof is claimed.

## 7. Verdict

| item | status |
|---|---|
| Target formalization | correct; no mistranslation |
| `F` structure, 2-cuts, degree counts | verified |
| Charging inequality (A) | exhaustive `n ≤ 7`, random/hill `n ≤ 14`, no failure; proof sketch, not formalized |
| `P_Q` F-free / zero-sum / W=0 | verified for `Q=9,27`; general proof sound |
| 4-lemma Q=27 | 2,332,880 orbits; 24/24 SAT mappings; 40 role search; 2000-orbit sample |
| 4-lemma Q≥81 | hand sketch; not formalized |
| Literal quantitative hexagon lemma | **FALSE** (disjoint-4-lines; H(q) closure; partial H(q)) |
| Corrected long-line/girth lemma | proposed, not proved; girth-6 density sublemma is the exact missing input |
| W-ext | **open**, not reduced as claimed |
| B2-quant `C≈10` | not proved; finite exceptions; asymptotic `C≥6` known |
| Block-cut convexity | proved (`x_i = n_B−1` argument) |
| Arithmetic stability / single-F endpoint | conditionally sound; paper's Prop 5.2 not re-derived |
| Lean finite pieces | compiled, axiom-clean |
| Target | **not claimed**; conditional on W-ext/corrected interface |

No full proof or refutation of the target is claimed.  The verified frontier
is: the conditional chain is sound up to W-ext; the literal hexagon lemma is
false; the corrected design-theory input is a girth-6 density/stability
lemma for long-line partial linear spaces, together with a quantitative
high-W/edge-coefficient trade-off for arbitrary F-free graphs.

## 8. Reproduction

```powershell
python scratch\erdos713_check\charging.py
python scratch\erdos713_check\exh7.py
python scratch\erdos713_check\pq.py 2
python scratch\erdos713_check\pq27.py
python scratch\erdos713_check\good_triples.py
python scratch\erdos713_check\spectral.py
python scratch\erdos713_check\verify_q27_4lemma_sat.py
python scratch\erdos713_wcheck\hexagon_counterexamples.py
python scratch\erdos713_wcheck\ag24.py
python scratch\erdos713_wcheck\b2quant_ratios.py
python scratch\erdos713_wcheck\charging_hill.py
.\.oma\lean.cmd scratch\erdos713_wcheck\FiniteStructural.lean
```
