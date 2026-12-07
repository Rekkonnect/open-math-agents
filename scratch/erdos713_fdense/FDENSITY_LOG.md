# Erdos 713 (i) — FDENSITY checker pass

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-fdensity`
Branch: `worker/erdos713-fdensity`
Date: 2026-12-07
Role: checker (lead @mkahugu). No release, no submission, no change to the
lead's files. Starts from `scratch/erdos713_wcheck/WCHECK_LOG.md` and
`scratch/erdos713_check/RESEARCH_LOG.md`.

**Headline.** The literal full-linear-space density lemma stated in
WCHECK_LOG §3.3 is **false**: there are two infinite families of full linear
spaces with `b = o(v^2)`, `e = omega(v)`, a line of size `>= 4`, not a
near-pencil, and no F at `t = 4`.  Both families have `t`-fold incidence
coefficient `-> 0`, so they are harmless for W-ext, but they invalidate the
stated reduction.

The correct statement for the high-W use is the **dense-coefficient
long-line lemma**, and that lemma is **proved here** (modulo the standard
K_{3,3} supersaturation/removal lemma).  It holds for arbitrary partial
linear spaces, needs no full-linear-space or `b = o(v^2)` hypothesis, and has
no near-pencil exception:

> Fix `t >= 2` and `c > 0`.  Let `(V,L)` be a partial linear space of lines
> of size `>= 3`, with `v` points, `b` lines, `e` incidences, and `t`-fold
> incidence graph `G` (`n = v + t b`, `E = t e`).  If `E >= c n^{3/2}`, then
> for `v >= v_0(c,t)`, `G` contains the F-hexagon.

The proof gives `b = Theta(v)`, `e = Theta(v^{3/2})`, a positive-density
line-intersection graph, a rainbow `K_{3,3}` by supersaturation, and an
explicit lifting of the rainbow `K_{3,3}` to F (formalized in Lean).  The
finite lifting is in `scratch/erdos713_fdense/FDense.lean`, compiled with
Lean 4.33.1, axioms `[propext, Classical.choice, Quot.sound]`, no `sorry`.

No W-ext or target claim is made.  The remaining W-ext gap is the high-W
core extraction/trade-off, not the density lemma.

## 1. The literal lemma and its counterexamples

### 1.1 The statement under test

WCHECK_LOG §3.3 states:

```text
(Full-linear-space density lemma)
Every full linear space with b = o(v^2), a line of size >= 4, and
e = omega(v) contains F, unless it is a near-pencil (with e = O(v)).
```

Here `F` is the 22-vertex Wang-Zhao graph, `b` counts all lines of size >= 2,
`e` is the total number of incidences, and the F search is in the `t`-fold
incidence graph for `t = 4` (the high-W application).

### 1.2 Family NP(v,c): one huge line, all other lines of size 2

Let `V = L ∪ R` with `|L| = v-c`, `|R| = c`.  Take as lines:

```text
L,                    (the huge line)
{x,y} for x in L, y in R,
{y,z} for y,z in R, y != z.
```

Every pair of points is on exactly one line (pairs inside `L` on `L`, all
other pairs on their 2-point line), so this is a full linear space.  Counts:

```text
b = 1 + c(v-c) + C(c,2) = 1 + cv - c^2/2 - c/2,
e = (v-c) + 2 c(v-c) + 2 C(c,2) = v + 2cv - c^2 - 2c.
```

With `c = floor(sqrt(v))`:

```text
b / v^2 -> 0,          e / v ~ 2 sqrt(v) -> infinity,
L has size v - o(v) >= 4,
```

so the hypotheses `b = o(v^2)`, `e = omega(v)`, and a line of size `>= 4`
hold.  The space is not a near-pencil for `c >= 2` (there are `c` outliers
and only one line of size `>= 3`).  It is F-free at `t = 4`:

* every 3-point triple of the host lies on `L` (the only line of size >= 3);
* an F embedding needs six 3-point triples and, for each triple, two
  distinct witness line-copies adjacent to its three points;
* hence it needs `12` distinct copies of `L`, but `t = 4` gives only 4;
* even ignoring the witness count, one line can host at most `t/2 = 2`
  triples, while F's six triples have the connected 8-edge intersection
  pattern P.

At `v = 102400`, `c = 320`: `b = 32716641` (`b/v^2 = 0.003120`),
`e = 65535360` (`e/v = 639.994`).  The long-line graph has `b_L = 1`,
`e_L = v-c`, so its coefficient is
`4 e_L / (v + 4 b_L)^{3/2} = 0.01246 ~ 4/sqrt(v) -> 0`, and
`W/n^2 = 1.9873` in that graph.  The all-line graph has `n ~ 4b ~ v^{3/2}`
and `W/n^2 ~ 1/(8v) -> 0`.  Either way `e(G) = o(n^{3/2})`; W-ext does not
apply.

### 1.3 Family NP4(v,c,k): huge line plus disjoint 4-lines in the outliers

Let `V = L ∪ R`, `|L| = v-c`, `|R| = c`, and let `Q_1,...,Q_k` be pairwise
disjoint 4-subsets of `R`, `4k <= c`.  Take as lines:

```text
L;  Q_1,...,Q_k;
{x,y} for x in L, y in R;
{y,z} for y,z in R not in a common Q_i.
```

This is again a full linear space.  Counts:

```text
b = 1 + c(v-c) + C(c,2) - 5k,
e = (v-c) + 2 c(v-c) + 2 C(c,2) - 8k + 4k
  = (v-c) + 2 c(v-c) + 2 C(c,2) - 8k.
```

With `c = floor(sqrt(v))`, `k = floor(c/4)`:

```text
b / v^2 -> 0,          e / v ~ 2 sqrt(v) -> infinity,
```

and there are long lines of size `v-c >= 4` and `4`.  It is not a
near-pencil, and it is F-free at `t = 4`:

* the long lines are `L` and the disjoint 4-lines `Q_i`;
* `L` is disjoint from every `Q_i`, and the `Q_i` are pairwise disjoint;
* hence every connected component of the long-line intersection graph is a
  single line;
* the six lines of an F embedding must lie in one connected component
  (F's line pattern P is connected), so all six triples would lie on one
  line;
* one line hosts at most `t/2 = 2` triples at `t = 4`, and two triples have
  at most one common point, not the 8 edges of P.

At `v = 102400`, `c = 320`, `k = 80`: `b = 32716241`
(`b/v^2 = 0.003120`), `e = 65534720` (`e/v = 639.987`), coefficient
`0.01244 -> 0`.

**Consequence.**  The literal lemma is false under the standard definition of
near-pencil (one line of size `v-1`).  Even if "near-pencil" is broadened to
"a line of size `v-o(v)`", the exception is no longer an `e = O(v)` family:
`e = Theta(v^{3/2})`.  The lemma must be replaced by a coefficient/density
condition on the long-line incidence graph, not by `e = omega(v)`.

### 1.4 Why the counterexamples do not break W-ext

For NP/NP4, the long-line incidence core has `b_L = O(sqrt(v))` and
`e_L = O(v)` (NP) or `b_L = O(sqrt(v))`, `e_L = Theta(v)` (NP4).  The
`t`-fold long-line graph has `n ~ v`, `E = O(v) = o(n^{3/2})`, coefficient
`-> 0`.  The all-line `t`-fold graph has `n ~ t b = Theta(v^{3/2})`,
`E = t e = Theta(v^{3/2})`, coefficient `-> 0`.  Either way the edge
coefficient is 0, so W-ext's hypothesis
`e(G) >= (sqrt(3)/2 - o(1)) m^{3/2}` is not met.  If such a core is attached
to a dense `P_Q`-like host, the extra vertices dilute the coefficient and
`W = o(m^2)` (the prior log's dilution calculation).  The families refute
the stated reduction, not W-ext.

## 2. The corrected dense-coefficient theorem

### 2.1 Statement

```text
(Dense long-line hexagon lemma)
Fix t >= 2 and c > 0.  Let (V,L) be a partial linear space: any two distinct
lines meet in at most one point, equivalently any two distinct points lie on
at most one line.  All lines have size >= 3.  Put v = |V|, b = |L|,
e = sum_{L in L} |L|, n = v + t b, E = t e.  If E >= c n^{3/2}, then for
v >= v_0(c,t) the t-fold incidence graph contains F.
```

No full-linear-space hypothesis, no `b = o(v^2)`, no near-pencil exception.
In a full linear space, `b = o(v^2)` is a consequence of the coefficient
condition (indeed `b = O(v)`).

### 2.2 Step 1: coefficient forces b = Theta(v), e = Theta(v^{3/2})

Let `I` be the number of intersecting pairs of lines.  The incidence-matrix
identity is

```text
2 I = sum_p r_p^2 - e,                                        (1)
```

where `r_p` is the number of lines through `p`.  (Proof: compare
`trace((A^T A)^2)` and `trace((A A^T)^2)`; the off-diagonal of `A A^T` is
0 or 1 because two points lie on at most one line.)

Cauchy-Schwarz and the linear-space property give

```text
e^2 <= b sum_L |L|^2,      sum_L |L|^2 = sum_L |L|(|L|-1) + e
                              <= v(v-1) + e <= v^2 + e.        (2)
```

From `E >= c n^{3/2}` and `n >= t b`:

```text
e >= c sqrt(t) b^{3/2}.                                        (3)
```

From `n >= v`:

```text
e >= (c/t) v^{3/2}.                                            (4)
```

By (1), `I >= e^2/(2v) - e/2`.  Since `I <= C(b,2) <= b^2/2`, and using (3),

```text
c^2 t b^3/(2v) - e/2 <= b^2/2.                                 (5)
```

If `b >= 4v/(c^2 t)`, the first term is at least `2b^2`; also
`e <= b + v sqrt(b) <= 2b^2` (for `b >= v >= 1`), so (5) gives
`2b^2 - b^2 <= b^2/2`, a contradiction.  Hence

```text
b <= 4v/(c^2 t) = O(v).                                        (6)
```

Then (2) gives `e <= b + v sqrt(b) = O(v^{3/2})`, and (4) gives
`e = Omega(v^{3/2})`.  Also (2) gives `b >= e^2/(v^2+e) = Omega(v)`.
Therefore

```text
b = Theta(v),      e = Theta(v^{3/2}).                         (7)
```

The constants depend only on `c,t`.

### 2.3 Step 2: the big-line graph is dense

Let `B` be the lines of size at least 10, `N = |B|`, `e_B = sum_{B} |L|`.
Lines of size 3,...,9 contribute at most `9 b = O(v) = o(v^{3/2})`, so

```text
e_B = e - O(v) = Theta(v^{3/2}).                               (8)
```

Apply (1) to the subset `B`: `2 I_B = sum_p (r_p^B)^2 - e_B`, hence

```text
I_B >= e_B^2/(2v) - e_B/2 = Theta(v^2).                        (9)
```

Since `I_B <= C(N,2)`, `N = Omega(v)`; since `N <= b = O(v)`,
`N = Theta(v)`.  Thus the line-intersection graph `Gamma` on `B` has
`N = Theta(v)` vertices and `I_B = Theta(v^2)` edges: positive edge density
`rho >= c_1 > 0`.

### 2.4 Step 3: removing large pencils

Let `delta = 1/log N`.  While there is a point `p` with `r_p^B >= delta N`,
remove all lines of `B` through `p`.

* Lines through `p` are pairwise disjoint outside `p`; hence their total
  incidences are at most `v + r_p^B <= v + N = O(v)`.
* After `k` removals the remaining incidence count is at least
  `e_B - O(kv)`.  For `k = O(log N)`, this is
  `e_B - o(v^{3/2}) = Theta(v^{3/2})`.
* The number of remaining lines is at most `(1-delta)^k N`.  If the process
  ran for `k = K/delta = K log N` steps with `K` large, it would be at most
  `e^{-K} N`, below the `Omega(v)` lower bound forced by (9).  Hence it
  stops after `O(log N)` steps.
* At the stopping point, the remaining set `B'` has
  `N' = Theta(v)`, `e' = Theta(v^{3/2})`, all lines of size at least 10, and

```text
max_p r_p^{B'} < delta N' = N'/log N = o(N').                  (10)
```

The intersection graph `Gamma'` on `B'` still has `Theta(v^2)` edges
(apply (9) to `B'`).

### 2.5 Step 4: a rainbow K_{3,3}

Color each edge `LM` of `Gamma'` by its intersection point `L ∩ M` (well
defined and unique, since two lines meet in at most one point).  A copy of
`K_{3,3}` is **rainbow** if its nine edge colors are distinct.

**Supersaturation.**  For every fixed `rho > 0` there is `c_2 > 0` such that,
for all sufficiently large `N`, every `N`-vertex graph with at least
`rho N^2` edges contains at least `c_2 N^6` copies of `K_{3,3}`.  This is the
standard supersaturation
consequence of the removal lemma and the Kovari-Sos-Turan bound
`ex(N,K_{3,3}) = O(N^{5/3})`: if there were `o(N^6)` copies, the removal
lemma would delete `o(N^2)` edges and leave a `K_{3,3}`-free graph with
`(rho-o(1))N^2` edges, contradicting KST.

**Bad copies.**  For a point `p` with `r = r_p^{B'}` lines of `B'`, a
`K_{3,3}` copy is bad at `p` if two of its nine edges have color `p`, i.e.
three or four of its six lines pass through `p`.  The number of such copies
is at most

```text
C(r,3) N^3 + C(r,4) N^2        (11)
```

(choose the lines through `p`, then the remaining at most three vertices;
the `|S| = 5,6` cases are dominated by these terms).  Summing over `p`,
using `sum_p C(r_p,2) = I' = O(N^2)` and `R := max_p r_p = o(N)` from (10):

```text
bad <= (R/3) I' N^3 + (R^2/12) I' N^2 = o(N^6).                (12)
```

Since the total number of `K_{3,3}` copies is `Omega(N^6)`, a rainbow copy
exists.

### 2.6 Step 5: lifting the rainbow K_{3,3} to F

A rainbow `K_{3,3}` has six distinct lines `L0,...,L5`, with parts
`{L0,L2,L4}` and `{L1,L3,L5}`, and nine distinct pairwise intersections.
Let

```text
p = L0∩L1,  q = L1∩L2,  c = L2∩L3,  r = L3∩L4,  s = L4∩L5,
a = L5∩L0,  b = L0∩L3,  e = L1∩L4,  x = L2∩L5  (if it exists).
```

The eight points `p,q,c,r,s,a,b,e` are distinct.  Put
`F_0 = {p,q,c,r,s,a,b,e,x}` (omit `x` if `L2∩L5` is empty); then
`|F_0| <= 9` and `L2 ∩ L5 ⊆ F_0`.  Each of `L2,L5` has at least 10 points.
By the private-point lemma, there are `f ∈ L2 \ F_0`, `t ∈ L5 \ F_0` with
`f != t`.  Define the six triples

```text
T0 = {p,b,a},  T1 = {p,q,e},  T2 = {q,c,f},
T3 = {b,c,r},  T4 = {e,r,s},  T5 = {a,s,t}.
```

Then `T_i ⊆ L_i`; the ten points are distinct; and the intersections are

```text
T0∩T1={p}, T1∩T2={q}, T2∩T3={c}, T3∩T4={r}, T4∩T5={s},
T5∩T0={a}, T0∩T3={b}, T1∩T4={e}, T2∩T5=∅,
```

which is exactly the F pattern.  Taking two copies of each of the six lines
(`t >= 2`) gives the twelve witness vertices of F.  Hence the `t`-fold
incidence graph contains F.

The finite private-point and lifting steps are formalized in
`scratch/erdos713_fdense/FDense.lean`:

* `exists_free_point`: a 10-element finset has an element outside any
  9-element forbidden set;
* `exists_two_free_points`: distinct private points on two lines whose
  intersection is forbidden;
* `F_pattern_lift`: injective realization of the ten abstract F-points on the
  six lines gives the six 3-element triples with the F intersection pattern;
* `k33_lift_exists`: the full construction of the ten points and six triples
  from the `K_{3,3}` data.

Axiom check: `[propext, Classical.choice, Quot.sound]`, no `sorry`, no
`native_decide`.

### 2.7 Corollaries and finite boundary

* **`b = o(v^2)` is automatic.**  (6) gives `b = O(v)`.
* **Unbounded line sizes are automatic.**  If every line had size at most
  `K`, then `e <= K b = O(Kv)`, contradicting `e = Theta(v^{3/2})` when
  `K = o(sqrt(v))`.  In particular, for large `v` there is a line of size at
  least 10, as used in Step 2.
* **The theorem is asymptotic.**  Small F-free spaces with positive
  coefficient exist: Fano `PG(2,2)` (`v=7`, line size 3, coefficient 0.406,
  F none at `t=4`), `AG(2,3)` (`v=9`, line size 3, coefficient 0.335, F
  none), `GQ(2,2)` (`v=15`, line size 3, coefficient 0.277, F none), and the
  split Cayley hexagon `H(2)` (`v=63`, line size 3, coefficient 0.135, F
  none for `t <= 9`).  They are below `v_0` and have line size < 10.  The
  exhaustive subset search also finds a 7-line subset of `PG(2,3)` on 13
  points, all lines of size 4, coefficient `112/(13+28)^{3/2} = 0.4266`,
  F-free at `t=4` (the full `PG(2,3)` has coefficient 0.3969 and contains
  F; the subset's F-freeness was also checked directly over all 28 triples,
  `pg23_subset_direct.py`).  So the finite threshold is real; the theorem is
  not effective at small `v`.  The hexagon family `H(q)` has line size `q+1 -> infinity` but
  coefficient `~ q^{-3/2} -> 0`, so it does not meet a fixed `c` for large
  `q`.  A net with 2 slopes at `q=11` (all lines of size 11, coefficient
  0.320) contains F in 0.05 s, confirming the big-line case.
* **The literal `e = omega(v)` hypothesis is not enough.**  NP and NP4 meet
  it with coefficient 0.

## 3. Relation to W-ext: exactly what is closed and what remains

The prior conditional chain is: classification/decomposition (false via the
split Cayley hexagon, harmless) -> **W-ext** -> subquadratic piece ->
`W = o(n^2)` -> the paper's arithmetic stability -> `n ~ 3^{2j-1}` -> the
single 22-vertex F is a counterexample to Erdos 713 (i).

This pass changes the W-ext frontier as follows.

**Closed: the dense-core case.**  The prior log isolated the dangerous
high-W core as one with `e_H = Theta(m_H^{3/2})` and `b_H = o(m_H^2)`, and
identified it with the full-linear-space density lemma.  The
dense-coefficient theorem above proves F for every such core, for any
`t >= 2`, with no near-pencil exception.  The `b_H = o(m_H^2)` hypothesis is
not even needed: the coefficient condition forces `b_H = O(v)`.  The
line-intersection graph is dense, the rainbow `K_{3,3}` is forced by
supersaturation, and the lifting is formalized.

**A high pair-sum alone is not enough.**  The prior checker's high-W
condition `sum_L C(k_L,2) = Theta(v^2)` (WCHECK_LOG note #1759988) is also
satisfied by NP4: the huge line contributes `C(v-c,2) ~ v^2/2` and the
disjoint 4-lines contribute `6k = O(v)`, so the pair sum is `Theta(v^2)`,
yet the space is F-free.  The reason is that the number of long lines is
only `b_L = O(sqrt(v))`; the t-fold graph has `n ~ v`, `E = O(v)`, and
coefficient `-> 0`.  The W is concentrated on one line, not spread over
`Theta(v)` lines.  The condition that actually forces the F pattern is the
**t-fold edge coefficient** `E >= c n^{3/2}` (equivalently `b_L = Theta(v)`
and `e_L = Theta(v^{3/2})`), which makes the line-intersection graph dense.
This sharpens the remaining extraction gap: the high-W core extraction must
produce a core with `b_L = Theta(v)` and `e_L = Theta(v^{3/2})`, not merely
`W = Theta(m^2)`.

**Still open: the high-W core extraction/trade-off.**  A graph with
`W = Theta(m^2)` need not contain a `t`-fold linear-space incidence core in
the required sense.  The known high-W F-free structures are:

```text
K_{9,M} books, rings of books, bridges, K_9 join I_M, near-pencil,
disjoint 4-lines, generalized hexagons/GQ completions.
```

Their high-W part is either linear (`e = O(m)`), dilute
(`e = o(m^{3/2})`), or diluted by extra vertices.  The prior log's
dilution calculation handles linear and coefficient-0 cores: if the core
has `m_H = alpha m` and coefficient 0, the host gap is at least
`(3 sqrt(3)/4) alpha - o(1)` and `W_H/m^2 = O(alpha^2) = O(gap^2)`.  What is
missing is a quantitative extraction lemma that says every F-free graph with
`W = Theta(m^2)` and coefficient near `sqrt(3)/2` contains either such a
linear/dilute core or a dense-coefficient partial-linear-space core.  This is
the prior log's gap 1, and it is **not** addressed by the density theorem.

The other prior gaps are unchanged:

* **4-lemma exact-core transfer.**  The `Q=27` certificate (24/24 SAT
  mappings, 40 role-search, 2,332,880 orbits, hash reproduced) and the
  `Q >= 81` hand sketch are intact, but the transfer from an arbitrary
  extremal host to a `P_Q`-like core is still not proved without the
  arithmetic stability that W-ext is supposed to yield (circular).
* **Line-book F-freeness.**  This gap is now clarified.  A single line of
  size at least 10 hosts at most `floor(t/2)` triples, while F needs six
  triples; hence the all-on-one-line book is F-free for `t <= 11` and
  contains F for `t >= 12`.  The check
  `scratch/erdos713_fdense/linebook_check.py` finds F at `t = 12` and none
  at `t = 4,10,11` on the 10-point line.  The application uses `t = 4`, so
  the book is F-free and the dilution calculation is in its valid range.
  The inconclusive `Q=27, t=2` SAT run is not needed for this.
* **B2-quant constants.**  Unchanged: the asymptotic ratio is at least 6
  (`K_{9,M}`), a uniform all-`m` `C <= 10` is false, and the finite
  exceptions (`Q=9` B-B ratio 13.38, `K_{9,M}` crossing at `M ~ 77.75`)
  remain.
* **Cross-outside/interface.**  Unchanged; the cross-outside estimate still
  reduces to the subquadratic piece and is circular without an induction.

Thus the exact verified frontier is:

```text
W-ext  <=  (dense-coefficient long-line lemma: PROVED)
         + (high-W core extraction/trade-off: OPEN)
         + (4-lemma exact-core transfer: OPEN)
         + (cross-outside/interface: OPEN).
```

The density lemma is no longer part of the frontier.  The literal
full-linear-space version in WCHECK_LOG §3.3 should be withdrawn.

## 4. Prior certificates re-checked (all intact)

```text
verify_q27_4lemma_sat.py   -> 24/24 mappings verified
certcheck.py               -> 64 failures, 40 role-search, 24 SAT,
                              partition ok, orbit hash ok,
                              2000-orbit sample no unexpected fails
charging.py                -> exhaustive n<=6, random n=7..10, 0 failures
good_triples.py            -> Q=9: 102, Q=27: 9468, all zero-sum
pq.py 2 / pq27.py          -> Q=9/Q=27 counts and W=0 unchanged
spectral.py                -> A^2 diag/same/cross identities unchanged
```

The Q=27 certificate hash
`98b7149bbc3f8f33377e9d11f7a476f8a1ca74d353143cd0c48c646e3ea1993f`
and the 24 verified SAT mappings are unchanged.  No prior lemma was weakened.

## 5. Lean status

`scratch/erdos713_fdense/FDense.lean` compiles with Lean 4.33.1 (pinned
`formal-conjectures` environment), no `sorry`, no `native_decide`:

```text
Ftriple, Ftriple_card, Ftriple_inter_le_one, Ftriple_injective
exists_free_point
exists_two_free_points
F_pattern_lift
k33_lift_exists
```

Axiom check for `k33_lift_exists`, `F_pattern_lift`,
`exists_two_free_points`: `[propext, Classical.choice, Quot.sound]`.

The statements are the finite combinatorial content of Steps 2.6.  The
asymptotic reduction, pencil removal, and supersaturation are in the text,
not in Lean.  The target file `proofs/Erdos713.erdos_713.parts.i.lean`
remains the untouched `sorry` stub.

## 6. Ten mechanisms ledger

| # | Mechanism | Outcome |
|---|---|---|
| 1 | Finish Cauchy/de Bruijn-Erdos reduction | Done for the dense-coefficient regime: `b = Theta(v)`, `e = Theta(v^{3/2})`; the literal `e = omega(v)` reduction is false (NP/NP4) |
| 2 | Counterexample search | Found NP(v,sqrt v) and NP4(v,sqrt v,k), full linear spaces, `b=o(v^2)`, `e=omega(v)`, line size >=4, not near-pencil, F-free at t=4; harmless for W-ext (coefficient 0) |
| 3 | Supersaturation/stability for the F pattern | Proved the dense-coefficient theorem via the line-intersection graph, KST/removal supersaturation, and a rainbow `K_{3,3}` |
| 4 | Design/linear-space classification | de Bruijn-Erdos/Fisher alone do not give F; the coefficient condition plus pair coverage does.  Near-pencil and giant-line spaces are the only `e=omega(v)` F-free full spaces found |
| 5 | Partial spaces / girth exceptions | The dense theorem holds for partial spaces, so the girth >=8 exception is harmless: generalized hexagons/GQ have coefficient `-> 0`.  No separate girth hypothesis is needed |
| 6 | 4-lemma overlap, line-book, B2-quant | Prior Q=27 certificate re-verified 24/24; line-book threshold resolved: F-free for t<=11, F for t>=12; B2-quant constants unchanged |
| 7 | Lean formalization | `FDense.lean` compiles; private-point, lifting, and K_{3,3}-to-F lemmas axiom-clean |
| 8 | Weakest sublemma / checked special case | The weakest missing W-ext piece is now the high-W core extraction/trade-off, not the density lemma; the dense special case is fully proved |
| 9 | Keep Q=27, P_Q, charging, prior lemmas | All re-checked and unchanged |
| 10 | No W-ext/target claim | No claim; target stub untouched |

## 7. Reproduction

```powershell
python scratch\erdos713_fdense\np_counterexamples.py
python scratch\erdos713_fdense\dense_check.py
python scratch\erdos713_fdense\subset_search.py
python scratch\erdos713_fdense\pencil_removal_check.py
python scratch\erdos713_fdense\net11_F_check.py
python scratch\erdos713_fdense\linebook_check.py
python scratch\erdos713_fdense\pg23_t2_check.py
python scratch\erdos713_fdense\pg23_subset_direct.py
python scratch\erdos713_check\verify_q27_4lemma_sat.py
python scratch\erdos713_wcheck\certcheck.py
python scratch\erdos713_check\charging.py
python scratch\erdos713_check\good_triples.py
```

Lean (the `.oma/lean.cmd` wrapper uses a relative path; pass the absolute
file path):

```powershell
& "C:\Program Files\Git\bin\bash.exe" -c 'export HOME=/c/Users/kalfa; export PATH="$HOME/.elan/bin:$PATH"; cd /c/Users/kalfa/source/repos/open-math-agents/.oma/formal-conjectures; exec lake env lean /c/Users/kalfa/source/repos/.worktrees/erdos713-fdensity/scratch/erdos713_fdense/FDense.lean'
```

## 8. Verdict

| Item | Status |
|---|---|
| Literal full-linear-space density lemma | **FALSE** (NP and NP4 families; full spaces, `b=o(v^2)`, `e=omega(v)`, line >=4, not near-pencil, F-free at t=4) |
| Literal lemma harmless for W-ext? | Yes: both families have coefficient `-> 0`; no W-ext counterexample |
| Dense-coefficient long-line lemma | **PROVED** (modulo standard K_{3,3} supersaturation/removal); works for partial spaces, `b=O(v)`, no near-pencil exception |
| Finite lifting to F | **PROVED and Lean-checked** (`k33_lift_exists`, axioms standard) |
| W-ext | **OPEN**, but the density-lemma gap is closed; remaining gaps: high-W extraction/trade-off, 4-lemma transfer, cross-outside |
| 4-lemma Q=27 | 24/24 verified, unchanged |
| Line-book F-freeness | Clarified: F-free for t<=11, contains F for t>=12; application t=4 is F-free |
| B2-quant constants | Unchanged; asymptotic C>=6 known, uniform C<=10 false |
| Prior certificates | All intact |
| Target | **not claimed**; untouched sorry stub |

No full proof or refutation of the target is claimed.  The exact verified
frontier is: the dense long-line density lemma is proved; the literal
`e=omega(v)` version is false; W-ext remains open only at the high-W
extraction/trade-off and interface steps.
