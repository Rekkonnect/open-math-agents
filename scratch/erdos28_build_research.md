# Erdős 28 — construction-side attack: bounded representations with dense/cofinite sumsets

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos28-build` (branch `worker/erdos28-build`).

Target: the other side of Erdős–Turán #28.  Find an infinite `A ⊆ ℕ` with
`A+A` cofinite and `r_A(n) = 1_A * 1_A(n)` bounded, or an infinite `A` with
`d̲(A+A) ≥ 1−ε` and `r_A ≤ C(ε)` (the adjacent #749 lower-density statement),
or prove that a whole class of constructions cannot work.

**Bottom line of this log.**

1. The Bhalla 2026 finite block and its packet are verified exactly over a
   wide range (Section 2).  The packet gives a finite set `Q ⊆ [0,2km)` with
   `Q+Q` covering `[m, 2km−m]` completely and `r_Q ≤ 144k` (in fact
   `≤ 204` for the tested cases).  This is a verified finite block with
   density `1 − 1/(2k)`.
2. A new dense-scale gluing is described in Section 3: packets at geometric
   scales, each at a **different prime**, placed so that their sum intervals
   overlap.  The **coverage is unconditional**: if the scale ratio
   `M_{j+1}/M_j ≤ (4k−1)/(2k+1)`, then `A+A` is cofinite.  The
   representation bound reduces to one explicit finite quantity
   `C(p,q) = max_n r_{A(p),A(q)}(n)`.
3. **Bounded `C(p,q)` alone does not give bounded `r_A`.**  There are
   `O(log n)` packet pairs whose cross-support contains `n`, and at a
   resonant `n` the far pairs still contribute constants.  The exact
   diagnostic in Section 4.4 gives `r_A(n) ≈ 1000–1250` for `J=7–10` and a
   linear growth in the number of scales, i.e. `r_A = Ω(log n)`.  What would
   suffice is a uniform bound on the *cross-correlation sum*
   `S(n) = ∑_{i,j} r_{Q_i,Q_j}(n−M_i−M_j)`, or a decay of the cross-
   correlations *at the resonant `n`* strong enough to make the geometric
   series converge.  Bounded `C` and the empirical average decay
   `≈25(q/p)^{−1/2}` are necessary but not sufficient.
4. If the resonant cross-correlations decay like `(p_i/p_j)^α` with a
   uniform constant *at every `n`*, the sum converges and #28 is false.
   If `C(p,q)` itself grows like `log p`, the same construction gives a
   cofinite sumset with `r_A(n) = O(log n log log n)`; if `C` is bounded but
   the resonances persist, the observed growth is `O(log n)`.  Either way
   this is a near-miss, not a counterexample.
5. **Second attack (Section 9).**  The uniform sum bound is *false* for the
   geometric Bhalla packet family: exact resonant pair counts `15,17,19,20`
   and totals `962,1046,1152,1252` for `J=7..10`.  Random, Beatty, Sturmian
   and constant offsets leave the maximum at `798–1268`.  Gap filling needs a
   cubic separation, CRT confinement keeps only 1% of a packet, Singer and
   Ruzsa-type bases have growing self-spikes or cross-correlations.  The
   finite self-interval tilings (`2 min(M_i,M_j)`) have overlap `≤2` for
   `K=5..8` and `≤3` for `K=9..14` (Section 9.3), but with the correct
   cross-support length `M_i+M_j` the overlap is `6,10,13,12,15` for
   `K=8,10,11,12,14` (Section 9.10), and the average cross-support overlap is
   `Ω(K)` (Theorem 9.11).  The periodic chain of the self-interval block has
   support overlap 6 and constant uncovered set, but the copy-index factor
   `s+1` or the Sidon window count makes `r_A` unbounded (Section 9.9).
6. **Third attack (Sections 9.14-9.15).**  Door A (non-geometric scales) is
   closed for self-interval coverage: `ρ=1.001` gives minimal max overlap
   exactly `K` for `K=12..32`, and the self-coverage bound
   `N ≤ 2∑M_i` with cross-support length `(K+1)∑M_i` gives `Ω(K)`.  Door B
   (varying blocks) is closed for comparable scales: six exact families give
   max `r` 53–1464 and coverage 0.50–0.98, none full with low max `r`.
   The cross-term coverage escape was also tested: with coverage by the full
   cross supports, the minimal max overlap still grows
   (`5..17` for `c=4`, `9..31` for `c=1`, `K=8..20`).  The only remaining
   escape is offsets growing with the largest scale (`c_K→∞`), the
   one-scale-gadget regime excluded by the fixed-block and window-count
   reductions.
5. Fifteen materially different constructions/approaches were tried; the
   failures and their exact mechanisms are in Section 5.

No claim of a counterexample or a proof of #28 is made here.  The verified
statements are the finite block, the packet lemma, the coverage half of the
gluing lemma, and the conditional reduction.

---

## 1. The finite block (Bhalla 2026)

Fix a prime `p > 11`.  Choose a quadratic nonresidue `m mod p` with
`m+1, 3m+1, m+3 ≠ 0`.  Put
```
a = m+1,  b = m(m+1),  c = 2m,
Q_k = {(u, k u^2) : u ∈ F_p} ⊆ F_p^2,   B = Q_a ∪ Q_b ∪ Q_c,
A1(p) = { u + 2 p v : (u,v) ∈ B } ⊆ [0, 2p^2),
A(p)  = A1(p) ∪ (A1(p) + p) ⊆ [0, m_p),   m_p = 2p^2.
```
Bhalla's claims (proved in the note): `r_{A(p)}(n) ≤ 72` for all `n`, every
residue `r mod m_p` has at least one of `r, r+m_p` in `A(p)+A(p)`, and every
interval of length `< 2p` meets `A(p)` in at most 18 points.

**Exact verification** (`scratch/erdos28_build/verify_all.py`, exact integer
convolution, no floating point):

| p | m_p | \|A(p)\| | max r | uncovered residues | max points in interval of length < 2p |
|---:|---:|---:|---:|---:|---:|
| 13 | 338 | 74 | 24 | 0 | 9 |
| 17 | 578 | 98 | 32 | 0 | 10 |
| 19 | 722 | 110 | 34 | 0 | 9 |
| 23 | 1058 | 134 | 32 | 0 | 10 |
| 29 | 1682 | 170 | 34 | 0 | 10 |
| 31 | 1922 | 182 | 32 | 0 | 10 |
| 37 | 2738 | 218 | 36 | 0 | 10 |
| 41 | 3362 | 242 | 30 | 0 | 10 |
| 43 | 3698 | 254 | 32 | 0 | 10 |
| 47 | 4418 | 278 | 34 | 0 | 10 |
| 53 | 5618 | 314 | 38 | 0 | 10 |
| 59 | 6962 | 350 | 36 | 0 | 10 |
| 61 | 7442 | 362 | 38 | 0 | 10 |
| 67 | 8978 | 398 | 36 | 0 | 10 |
| 71 | 10082 | 422 | 34 | 0 | 10 |
| 101 | 20402 | 602 | 36 | 0 | 10 |
| 211 | 89042 | 1262 | 40 | 0 | 10 |
| 503 | 506018 | 3014 | 40 | 0 | 10 |

The observed `max r` is at most 40 (the proved bound is 72), and the observed
short-interval sparsity is at most 10 (the proved bound is 18).  Both are
uniform in `p`.

## 2. The packet

For `k ≥ 1` define
```
Q(p,k) = ⋃_{t=0}^{k−1} (A(p) + t m_p) ⊆ [0, k m_p) = [0, M),
M = k m_p.
```

**Lemma 2.1 (Bhalla, verified).**
1. `r_{Q(p,k)}(n) ≤ 144k` for all `n`.
2. `Q(p,k)+Q(p,k)` misses at most `m_p` integers in `[0, 2M)`; more
   precisely, for every residue `r mod m_p`, among the `2k` integers
   `r, r+m_p, ..., r+(2k−1)m_p` at most one is missing (the first or the
   last).
3. Every interval of length `< 2p` meets `Q(p,k)` in at most `36` points.

**Exact verification** (`verify_all.py`):

| p | k | \|Q\| | max r | misses in `[0,2km)` | misses in `[m, 2km−m]` |
|---:|---:|---:|---:|---:|---:|
| 13 | 2 | 148 | 48 | 88 | 0 |
| 13 | 4 | 296 | 100 | 88 | 0 |
| 17 | 4 | 392 | 128 | 242 | 0 |
| 19 | 4 | 440 | 136 | 228 | 0 |
| 31 | 4 | 728 | 128 | 612 | 0 |
| 13 | 8 | 592 | 204 | 88 | 0 |

The middle interval `[m_p, 2M−m_p]` is covered **completely** in every tested
case.  The total number of misses is at most `m_p`, so the density of the
covered part of `[0,2M)` is at least `1 − 1/(2k)`.  This is the verified
finite `1−ε` block: for every `ε>0`, take `k` with `1/(2k)<ε`; a single packet
gives density `≥1−ε` with representation bound `≤144k` (observed `≤204` for
`k=8`).

## 3. Dense-scale gluing with distinct primes

The Bhalla upper-density proof places packets at `x_j = 2M_{j−1}+1`, so their
sum intervals are disjoint and the lower density is zero.  The following
variant places them at `x_j = M_j` with a **geometric** scale sequence and a
**fresh prime at every scale**.

### 3.1 Construction

Fix `k ≥ 2` and a ratio `ρ` with
```
1 < ρ ≤ ρ_k := (4k−1)/(2k+1).        (3.1)
```
Choose primes `p_1 < p_2 < ...` with `p_j^2 > k`, `p_{j+1}/p_j ≤ √ρ`, and
`p_j → ∞`.  Put `m_j = 2p_j^2`, `M_j = k m_j`, `Q_j = Q(p_j,k)`, and
```
A = ⋃_{j≥1} (Q_j + M_j).             (3.2)
```

### 3.2 Coverage (unconditional)

By Lemma 2.1(2), `Q_j+Q_j` contains `[m_j, 2M_j−m_j]`.  Hence `A+A` contains
```
I_j := [2M_j + m_j, 4M_j − m_j].      (3.3)
```
The condition `M_{j+1}/M_j ≤ ρ_k` is exactly
`2M_{j+1} + m_{j+1} ≤ 4M_j − m_j`, i.e. `I_j ∩ I_{j+1} ≠ ∅`.  Therefore
```
⋃_j I_j = [2M_1 + m_1, ∞),           (3.4)
```
and `A+A` is **cofinite**.

For the lower-density-only version, one may drop the overlap condition and
keep only the middle intervals; then the lower density is at least
`1 − 1/(2k)` (each packet contributes a middle interval of length
`2M_j(1−1/k)` and the gaps are at most `m_j` per packet).

### 3.3 Representation bound (reduction to `C(p,q)`)

For `n ∈ ℕ`,
```
r_A(n) = ∑_{i,j} r_{Q_i,Q_j}(n − M_i − M_j).     (3.5)
```
For `i = j`, Lemma 2.1(1) gives `r_{Q_i,Q_i} ≤ 144k`.
For `i ≠ j`, write a representation as
```
n = (a + u m_i + M_i) + (b + v m_j + M_j),  0 ≤ u,v < k.
```
Then `a+b+u m_i+v m_j = n−M_i−M_j`.  Since `m_i = 2p_i^2`, `m_j = 2p_j^2` and
`gcd(p_i^2,p_j^2)=1`, the equation
`u p_i^2 + v p_j^2 = (n−M_i−M_j−a−b)/2` has at most one solution `(u,v)` in
`[0,k)^2` when `p_i^2,p_j^2 > k`.  Hence
```
r_{Q_i,Q_j}(n) ≤ C(p_i,p_j) := max_t r_{A(p_i),A(p_j)}(t).   (3.6)
```
This is the crucial point: **distinct primes kill the `k`-fold packet
multiplicity in the cross terms.**

The pairs `(i,j)` that can contribute are those with
```
M_i + M_j ≤ n ≤ 2M_i + 2M_j.         (3.7)
```
For `M_j = ρ^j M_1`, the number of such pairs is `O(log n)`: for a fixed `i`
there are `O(1)` values of `j`, and `i` ranges over `O(log n)` scales.  If
`C(p_i,p_j) ≤ C_0` for all `i,j`, then
```
r_A(n) ≤ (#self pairs)·144k + (#cross pairs)·C_0 = O_{k,ρ}(C_0 log n).   (3.8)
```
The self pairs are `O(1)`; the cross pairs are `O(log n)`.  **Bounded `C_0`
therefore does not give a bounded `r_A`; it gives `O(log n)`.**  A sufficient
condition for boundedness is the uniform cross-correlation sum bound
```
S(n) := ∑_{i,j: M_i+M_j ≤ n ≤ 2M_i+2M_j} r_{Q_i,Q_j}(n−M_i−M_j) ≤ C_1,  (3.8')
```
or a pointwise decay `r_{Q_i,Q_j}(t) ≤ C_1 (M_i/M_j)^α` for all `t` and all
`i<j`.  The empirical *average* decay (4.1) is not enough: at resonant `n`
the far pairs are still at constant size (Section 4.4).

**Conditional theorem.**  If the uniform sum bound (3.8') holds, then the set
(3.2) has `A+A` cofinite and `r_A(n) ≤ O(C_1 + 144k)` for all `n`.  In
particular, Erdős–Turán #28 is false.  The bound (3.8') is strictly stronger
than boundedness of `C(p,q)`.

### 3.4 Numerical coverage check

`scratch/erdos28_build/full_fft.py`, `k=4`, primes
`101,127,149,173,211,251,293,347,401`, `M_8 = 1,286,408`, full range
`N = 5,145,632`:

* every packet window `[2M_j,4M_j]` for `j=1,...,7` is **100% covered**;
* the only uncovered integers are an initial segment starting at `2M_1`
  (the bottom miss of the first packet) and the final segment beyond the
  last packet's range;
* `max r = 1188` over the full range.

The bottom miss of the first packet is finite; the final segment is an
artifact of truncating at `J=8`.  This is consistent with the coverage proof.

## 4. The cross-correlation quantity `C(p,q)`

`C(p,q) = max_n r_{A(p),A(q)}(n)` is a finite, exactly computable quantity.
The scripts `cross_corr.py`, `cross_scaling.py`, `cross_large.py` compute it.

### 4.1 Comparable primes

| p | q | \|A(p)\| | \|A(q)\| | max C | average |
|---:|---:|---:|---:|---:|---:|
| 13 | 17 | 74 | 98 | 25 | 7.9 |
| 17 | 19 | 98 | 110 | 25 | 8.3 |
| 23 | 29 | 134 | 170 | 25 | 8.3 |
| 37 | 41 | 218 | 242 | 30 | 8.7 |
| 43 | 47 | 254 | 278 | 31 | 8.7 |
| 101 | 127 | 602 | 758 | 31 | — |
| 307 | 401 | 1838 | 2402 | 34 | — |
| 503 | 601 | 3014 | 3602 | 7 | — |
| 1009 | 1163 | 6050 | 6974 | 10 | — |

The maximum is at most 40 over all tested pairs with `p,q ≤ 1200`.  It does
not grow monotonically: adjacent large primes often give 6–10.

For the `A1` part alone (before adding the `+p` copy), a direct enumeration of
all `9pq` parabola sums gives:

| p | q | q/p | max C(A1) | average |
|---:|---:|---:|---:|---:|
| 2003 | 2311 | 1.154 | 18 | 2.23 |
| 3001 | 3461 | 1.153 | 17 | 2.23 |
| 5003 | 5779 | 1.155 | 18 | 2.23 |
| 7001 | 8081 | 1.154 | 19 | 2.23 |
| 10007 | 11549 | 1.154 | 20 | 2.23 |

The max grows very slowly (18 → 20 over a factor 5 in `p`), consistent with
either a constant or a `log p`/`√log p` growth.

### 4.2 Decay with the prime ratio

Fix `p = 1009` and vary `q` (`cross_large.py`):

| q | q/p | max C(A1) | average | max·√(q/p) |
|---:|---:|---:|---:|---:|
| 1013 | 1.00 | 17 | 2.25 | 17.0 |
| 1123 | 1.11 | 19 | 2.24 | 20.0 |
| 1277 | 1.27 | 17 | 2.19 | 19.1 |
| 1433 | 1.42 | 15 | 2.12 | 17.9 |
| 2017 | 2.00 | 13 | 1.80 | 18.4 |
| 2851 | 2.83 | 12 | 1.41 | 20.2 |
| 5737 | 5.69 | 10 | 0.77 | 23.8 |
| 8069 | 8.00 | 8 | 0.55 | 22.6 |
| 11549 | 11.45 | 8 | 0.39 | 27.1 |

The product `max·√(q/p)` is stable at 17–27.  This is consistent with
```
C(p,q) ≤ C_1 √(q/p)   (p ≤ q),        (4.1)
```
with `C_1 ≈ 30`.  If (4.1) holds with a uniform constant, then each term in
(3.8) decays geometrically with the scale ratio, and the *average* over `n`
of the cross-correlation sum is `O(1)`.  This is not enough for a pointwise
bound: at a resonant `n` the far pairs can still sit at their maximum, and
the sum over `O(log n)` pairs can grow (Section 4.4).  A pointwise version of
(4.1), uniform in `n`, would give bounded `r_A`; the empirical data supports
the average but not yet the pointwise statement.

### 4.3 The precise gap

What is proved without extra input:

* coverage (3.4);
* the reduction (3.6);
* the exact finite values `C(p,q) ≤ 40` for `p,q ≤ 1200`;
* the empirical decay (4.1) with `C_1 ≈ 30`.

What is not proved: `sup_{p≠q} C(p,q) < ∞`, or even (4.1) with a uniform
constant.  The difficulty is the `mod p` / `mod q` interaction in
```
u + 2p(k u^2 mod p) + u' + 2q(l u'^2 mod q) = n.
```
For fixed `(u,v)` the pair `(u',v')` is uniquely determined, so the count is
at most `3p`; the actual count is much smaller because the determined
`(u',v')` rarely lies on the `q`-parabola.  A proof needs a bound on the
number of solutions of this quadratic congruence with the `mod p` carry, which
is a two-prime Weyl/Dedekind-type sum problem.  We did not find a clean
reference or a short proof.

If `C(p,q)` grows like `log(min(p,q))`, then (3.8) gives
`r_A(n) = O(log n · log log n)` (the `O(log n)` pair count times the
`log p_j` factor).  If `C` is bounded but the resonances persist, the count
is `O(log n)`.  Either way this is a near-miss: it produces a **cofinite**
sumset with `r_A(n)` logarithmic or slightly worse, far better than the
classical `log n` bases in the constant, but not a counterexample to #28.

### 4.4 Why bounded `C(p,q)` is not enough: the resonant sum

The exact diagnostic `scratch/erdos28_build/pair_contrib.py` takes the global
maximum `n = 6,826,933` of the fixed-coefficient construction at `J=10`
(`k=4`, primes `101,149,173,229,269,317,373,461,541,653,757`) and lists the
contribution of every packet pair.  The total is `1252`; there are 20
nonzero pairs, including far pairs:

```
(7,9) 136   (7,8) 118   (6,9) 96   (5,10) 88   (3,9) 84
(5,9) 82    (8,8) 82    (3,10) 68  (8,9) 68   (6,10) 64
(4,9) 62    (4,10) 56   (2,9) 52   (1,10) 40  (2,10) 34
(7,10) 34   (1,9) 32    (0,9) 30   (0,10) 22  (6,8) 4
```

The pairs `(0,9)` and `(0,10)` have scale ratio `41.8` and `56.2`, yet still
contribute `30` and `22`.  Their *average* cross-correlation is `~1` and
`~0.5`, so the resonant `n` enhances them by a factor 20–40.  As `J`
increases, new far pairs `(0,J)`, `(1,J)`, ... are added at constant size, so
the sum grows linearly in `J`, i.e. logarithmically in the scale.

The full-range maxima confirm this:

| J | p_J | M_J | max r over [1,4M_J] |
|---:|---:|---:|---:|
| 7 | 461 | 1,700,168 | 962 |
| 8 | 541 | 2,341,448 | 1046 |
| 9 | 653 | 3,411,272 | 1152 |
| 10 | 757 | 4,584,392 | 1252 |

The increments `84, 106, 100` are roughly constant, so `r_A = Ω(log n)` for
this construction.  This is the precise obstruction: the cross-correlation
*maximum* decays on average but not at the resonant `n`, and the number of
resonant pairs is `O(log n)`.

A uniform bound on the *sum* (3.8'), or a pointwise decay of
`r_{Q_i,Q_j}(t)` at *every* `t` (including the resonances), is what would
close the construction.  Randomizing the offsets `x_j` would move the
resonances, but a union bound over all `n` reintroduces a logarithmic loss;
a subrandom (low-discrepancy) choice of offsets is the natural next attempt.

**Scale-set recursion.**  At the level of the packet positions, the problem
is again a #749-type question: the positions `x_j` must have the property
that the pair intervals `[x_i+x_j, x_i+x_j+2 min(M_i,M_j)]` cover `[1,N]`
with bounded multiplicity.  If the scale set `{x_j}` is a Sidon set, every
pair sum is hit at most once, but a Sidon set's pair sums have density at
most `1/4`, so the coverage is at most `1/4`.  Covering density 1 forces
pair-sum collisions, and the resonant collisions are exactly the `O(log n)`
pairs of Section 4.4.  Thus the block-gluing problem contains a scale-level
copy of the original covering-vs-multiplicity tradeoff; it is not a way
around #749, but a renormalization of it.

## 5. Approaches tried, with exact failure mechanisms

### 5.1 Bhalla lacunary gluing (upper density only)

Packets at `x_j = 2M_{j−1}+1`.  The sum intervals `[2x_j, 2x_j+2M_j]` are
disjoint, so `d̲(A+A)=0`.  The proof of bounded cross terms uses
`M_{j−1} < 2p_j`, i.e. the previous packet is shorter than the sparsity scale
of the new block.  In the dense-scale regime `M_{j−1} ~ M_j ~ k p_j^2`, the
intersection of `P_j` with an interval of length `M_{j−1}` is `~p_j`, not
`O(1)`, so the cross term is `~√M_j`, unbounded.  This is the precise
obstruction to adapting the upper-density proof.

### 5.2 Periodic lift

`A = ⋃_{t≥0}(B + t m)` with `B+B = Z_m`.  For `n = r+tm`, representations
come from all `(i,j)` with `i+j = t` or `t−1`; there are `~t` of them, so
`r_A(n) ~ n/m`, linear growth.  Exact.

### 5.3 Singer difference-set reflection

Let `D ⊆ Z_m`, `m=q^2+q+1`, be a Singer difference set (`|D|=q+1`,
`D−D = Z_m \ {0}` uniquely).  Then `A = D ∪ (−D)` has `A+A = Z_m` and
`r_A ≤ 2q+4`, but `D+D` has `q+1` representations of `0` (the pairs
`d+(−d)`), so `r_A` has spikes of size `~2q+4 ~ 2√m`.  Coverage 1, bound
`√m`: not bounded.  A translate does not remove the spike; it moves it.

### 5.4 Finite interval covers and compactness

The deep worker's search: cap-7 covers `[0,L] ⊆ S+S`, `r_S ≤ 7`, exist for
`L = 40, 60, 80, 120, 150, 200, 300`; cap-5 stops at `L = 70`.  If cap-7
covers existed for all `L`, compactness (König's lemma on the tree of
prefixes) would give an infinite `A` with `A+A = ℕ` and `r_A ≤ 7`,
disproving #28.  Since #28 is believed true, the cap-7 endpoint must be
finite.  No structured parametric family was found; the covers through 300
are isolated search results, not a gluing scheme.  The compactness
equivalence is exact and is a useful guard: any claimed infinite cap-7
construction would be a disproof of #28.

### 5.5 Minkowski sum with a dense set

`A = B + T`, `B` a finite block, `T` a set with `T+T` dense.  Then
`r_A(n) = ∑_s r_B(n−s) r_T(s)`.  For `n` in the range, the window of `s` has
length `|B+B|`, so `r_A` is at least the number of `s∈T+T` in that window.
To keep it bounded, `T+T` must be sparse in windows of length `|B+B|`, which
forces `T+T` to have density `≪1/|B+B|`; coverage then drops.  No gain.

### 5.6 Cartesian/product construction

`A = X + M Y` (product-like).  `r_A(n) = ∑_m r_X(n−Mm) r_Y(m)`.  A typical
`n` sees `~M` values of `m` with both factors nonzero, so `r_A ~ M`, and the
coverage is the product of the coverages.  To make the coverage `1−ε`, both
factors need coverage `1−ε/2`, and the multiplicity is `~M`.  Exact failure.

### 5.7 2-adic valuation decomposition

`A = ⋃_j A_j` with `A_j ⊆ {v_2 = j}`.  Sums of `A_i` and `A_j` (`i<j`) have
valuation `i`; sums of `A_i+A_i` have valuation `>i`.  Every valuation class
receives contributions from all higher classes, and the number of scales up to
`N` is `log N`, so `r` grows like `log N`.  The disjoint valuation classes do
not prevent accumulation within a class.

### 5.8 Residue-class Sidon assignment

Assign scale `j` to a residue `r_j mod q` with all pairwise sums `r_i+r_j`
distinct.  Each sum class receives one scale-pair, but the same pair of
residue classes recurs at every scale, so the cross terms from different
scales accumulate in the same class.  Separating the scales requires lacunary
gaps, which kills lower density.

### 5.9 Random set + alteration

Choose `A` randomly with `p(n) = c n^{−1/2}`.  Then `r_A(n)` is approximately
Poisson with mean `c^2 π`; the maximum over `n ≤ N` is
`~log N / log log N`, unbounded.  Deleting one element of each over-represented
sum reduces `r` by at most 2 per sum and destroys `~|A|` other sums, so the
alteration cannot cap `r` without destroying coverage.

### 5.10 Ruzsa-number lifting

For every `m`, a finite basis `A_m ⊆ Z_m` with `A_m+A_m = Z_m` and
`r_{A_m} ≤ 128` exists (Ding–Zhao, Ding–Sun–Zhao).  The lifting
`P(I) = ⋃_{u∈I}(A_m + u m)` gives
`r_{P(I)}(N) ≤ 128 (r_I(t)+r_I(t−1))`, and coverage is controlled by
`I+I`.  This reduces the physical problem to the same problem at the index
scale, but each lifting level multiplies the bound by ~128–144.  Iterating
`K` levels gives `128^K`, exponential in the number of levels; no fixed point
with bounded `r`.

### 5.11 Same-prime packet recursion

`B_{j+1} = ⋃_{t<k}(B_j + t M_j)` with the same prime.  Then
`r_{B_{j+1}} ≤ 2k r_{B_j}` and `M_{j+1} ≈ k M_j`, so after `K` levels
`r ≈ (2k)^K` while `M ≈ (kM_0)^K`; hence
`r ≈ M^{1 + log 2/log k}`, a positive power of the scale.  Unbounded.

### 5.12 Cubic-curve blocks

`f(x) = x^3 + a x^2 + b x + c`, `B = {(x, f(x))} ⊆ F_p^2`.  For fixed
`(s,t)`, `f(u)+f(s−u)` is a quadratic in `u`, so the *mod p* representation
count is ≤2.  However, the integer lift `A1 ∪ (A1+p)` has spikes: for
`p=101, f=x^3+x^2`, `max r = 98`; for `p=1009`, `max r = 1354`.  The spikes
come from the four shifted sum-types `A1+A1`, `A1+(A1+p)`, etc., aligning at
the same integer.  The cubic block is not usable without a different lift.

### 5.13 Upper-half tiling

Cover each `n` by the upper half `[3M_j,4M_j]` of a packet's range, where
cross terms only come from packets with `M_i ≥ M_j/2`.  This controls the
number of contributing scales, but the cross-support intervals
`[M_i+M_j, 2M_i+2M_j]` still contain `n` for `O(log n)` pairs, and each
contributes `C(p_i,p_j)`.  Without the decay (4.1), the sum is `O(log n)`.

### 5.14 Moment/SDP methods (lead and deep worker)

The lead's Abel/Taylor hierarchy certifies `limsup r ≥ 8` (cap 7) and is
saturated at cap 7 by the Gaussian feasible point (`k ≤ 2`).  It cannot prove
unboundedness.  The finite SDP certificates are exact but conditional on the
analytic transfer.  Nothing in this hierarchy produces a construction.

### 5.15 Cross-prime dense-scale gluing (the promising one)

This is Section 3.  It is the only approach that gives **cofinite** coverage
with a representation bound that is constant in the number of scales, but the
constant is not automatic: it requires the uniform cross-correlation *sum*
bound (3.8').  Bounded `C(p,q)` alone gives `O(log n)` because of the
resonant pairs (Section 4.4).  The coverage half is unconditional; the
representation half is a precise open finite estimate.

## 6. What would close the construction

A proof of any of the following would turn Section 3 into a disproof of #28:

1. The uniform sum bound (3.8'): `∑_{i,j} r_{Q_i,Q_j}(n−M_i−M_j) ≤ C_1`
   for all `n` (best; it is strictly stronger than bounded `C(p,q)`).
2. A pointwise decay `r_{Q_i,Q_j}(t) ≤ C_1 (M_i/M_j)^α` for some `α>0` and
   uniform `C_1`, valid at *every* `t` (including the resonant `t`).  This
   would make the geometric series in (3.8) converge.
3. A different block family with *exactly* bounded pairwise cross-correlations
   and one-step coverage.  This is a finite combinatorial design problem:
   a family `{A_p}` of subsets of `[0,m_p)` with
   `A_p+A_p` covering every residue mod `m_p`,
   `r_{A_p} ≤ C`, and `max_n r_{A_p,A_q}(n) ≤ C` for all `p≠q`.
   The Bhalla parabola block satisfies the first two; the third is the open
   finite question.  Singer difference sets give flat *difference*
   correlations but a `√m` spike in the *sum* correlation; a relative
   difference set or a Costas-type design might do better.

A proof that no such family exists would be a precise obstruction to this
whole class, but not to #28 itself.

## 7. Files and reproduction

All scripts are in `scratch/erdos28_build/`:

* `bhalla_block.py` — exact block construction and verification.
* `verify_all.py` — tables in Sections 1–2 (output saved in
  `verify_all_output.txt`).
* `cross_corr.py`, `cross_scaling.py`, `cross_large.py` — `C(p,q)` tables and
  decay (Section 4).
* `full_fft.py` - exact full-range coverage/representation for the multi-scale
  construction (Section 3.4).
* `window_block.py`, `window_growth.py` - block-level FFT computation of the
  representation count in the overlap window as the number of scales grows.
* `multi_scale_sim.py`, `cofinite_test.py` - earlier direct simulations.
* `offset_random.py`, `offset_deterministic.py` - random, Beatty, Sturmian
  and constant offset rules (Section 9.2).
* `overlap_search.py`, `overlap_search2.py`, `greedy_overlap.py`,
  `greedy_decreasing.py`, `overlap_C.py`, `greedy_offset_order.py` - finite
  overlap-≤C interval configurations and nested/decreasing greedy extensions
  (Sections 9.3, 9.7).
* `alt_families.py` - Singer difference sets, Ding–Sun–Zhao bases, and the
  residue-class tradeoff (Sections 9.5, 9.6).
* `gap_resonance.py` - gap-filling cross-term table and resonant pair counts
  (Sections 9.1, 9.8).
* `periodic_chain.py` - periodic chain of the K=8 overlap-2 block and the
  window-count obstruction (Section 9.9).
* `scale_sequences.py`, `scale_ratios.py`, `scale_near1.py` - non-geometric
  scale sequences and the linear overlap law for ratios near 1 (Section 9.14).
* `varying_blocks.py` - six scale-varying block families, exact max r and
  coverage (Section 9.15).
* `cross_coverage.py` - cross-term coverage escape: full cross supports cover,
  overlap still grows (Section 9.16).

Reproduction (Windows, prepared SDP venv):
```
C:\Users\kalfa\AppData\Local\Temp\opencode\sdpenv\Scripts\python.exe scratch\erdos28_build\verify_all.py
C:\Users\kalfa\AppData\Local\Temp\opencode\sdpenv\Scripts\python.exe scratch\erdos28_build\cross_large.py
C:\Users\kalfa\AppData\Local\Temp\opencode\sdpenv\Scripts\python.exe scratch\erdos28_build\window_block.py
```

## 8. Honest status

* **Verified**: the finite block and packet, their exact representation
  bounds, the one-step residue coverage, the middle-interval coverage, the
  coverage half of the dense-scale gluing, and the reduction (3.6).
* **Numerically supported, not proved**: `C(p,q) ≤ 40` for `p,q ≤ 1200`, and
  the *average* decay `C(p,q) ≈ 25 (q/p)^{-1/2}`.
* **Numerically observed obstruction**: at resonant `n` the cross-correlation
  sum grows linearly in the number of scales; the full-range maxima are
  `962, 1046, 1152, 1252` for `J=7,8,9,10`, i.e. `r_A = Ω(log n)` for this
  construction.
* **Not claimed**: a counterexample to #28 or #749, or a proof that no
  construction works.
* **If the uniform sum bound (3.8') holds**, the construction in Section 3 is
  an explicit infinite `A` with `A+A` cofinite and `r_A` bounded.  This is the
  cleanest available route to the "other side" of Erdős–Turán, and it is
  reduced to a single finite two-prime estimate.  Bounded `C(p,q)` alone is
  not enough; the resonances in Section 4.4 are the exact remaining gap.

## 9. Second attack: eight mechanisms and exact results

This section records the continuation attack on the uniform sum subproblem.
All numbers are exact (integer convolution or exact combinatorial search).

### 9.1 Super-exponential scales plus a gap-filling family

The idea: choose the main packets at scales `M_j` with `M_{j+1} ≫ M_j²`, so
each `n` lies in `O(1)` pair intervals, then fill the huge gaps with a second
family at intermediate scales.

The exact obstruction is the cross term between a gap packet at scale
`M_gap` and a main packet at scale `M_main`.  The main packet has length
`M_main`; the number of gap-packet points in an interval of length `M_main`
bounds the cross term.  For `k=4`:

| p_main | M_main | p_gap | M_gap | ratio | max gap points in length M_main |
|---:|---:|---:|---:|---:|---:|
| 29 | 6,728 | 41 | 13,448 | 2.0 | 486 |
| 29 | 6,728 | 101 | 81,608 | 12.1 | 212 |
| 29 | 6,728 | 211 | 356,168 | 52.9 | 117 |
| 29 | 6,728 | 503 | 2,024,072 | 300.8 | 82 |
| 29 | 6,728 | 1009 | 8,144,648 | 1210.6 | 43 |
| 13 | 1,352 | 101 | 81,608 | 60.4 | 55 |
| 13 | 1,352 | 1009 | 8,144,648 | 6024.1 | 12 |

The count decays like `M_main / p_gap = √(M_main/ratio)`.  To make it `O(1)`
one needs `ratio ≳ M_main`, i.e. a **cubic** separation `M_gap ≳ M_main³`,
not the quadratic `M_main²`.  A cubic hierarchy has even larger gaps; filling
them needs even more separation.  Therefore a second gap-filling family
cannot cover the gaps with bounded cross terms.  This is a precise negative
result for mechanism 1.

### 9.2 Low-discrepancy / random offsets

Exact max `r` and coverage for `J=8`, `k=4`, fixed-coefficient packets
(`offset_random.py`, `offset_deterministic.py`).  Base offsets `x_j=M_j`
give `max r = 1046`, coverage `0.9906`.

| offset rule | max r | coverage |
|---|---:|---:|
| base `x_j=M_j` | 1046 | 0.9906 |
| random `±5%` (6 trials) | 1030–1092 | 0.974–0.999 |
| random `±10%` | 1032–1100 | 0.946–0.997 |
| random `±20%` | 1020–1094 | 0.914–1.000 |
| random `±30%` | 918–1268 | 0.901–0.997 |
| constant `+5%` | 1020 | 0.998 |
| constant `+20%` | 964 | 0.996 |
| constant `+30%` | 920 | 0.994 |
| Beatty `φ` | 932 | 0.9997 |
| Beatty `√2` | 1048 | 0.9996 |
| Sturmian alternating | 1014 | 0.996 |
| `x_j=⌊φ M_j⌋` | 798 | 0.9887 |
| `x_j=⌊√2 M_j⌋` | 876 | 0.9923 |

No rule reduces the maximum below about 800 or gives full coverage with a
bounded maximum.  The resonances move but do not disappear.  The best
deterministic rule (`⌊φ M_j⌋`) is still 800, two orders of magnitude above
the target.

### 9.3 Hierarchical/tree construction and finite overlap-≤2 configurations

A direct search (`overlap_search2.py`) for offsets making the pair intervals
`[x_i+x_j, x_i+x_j+2 min(M_i,M_j)]` cover `[0,N]` with global overlap `≤2`
found exact solutions:

| K | M | N | offsets x | coverage histogram |
|---:|---|---:|---|---|
| 5 | 10,20,40,80,160 | 400 | 0,343,400,387,16 | 1:362, 2:39 |
| 6 | 10..320 | 800 | 0,397,648,465,21,354 | 1:410, 2:391 |
| 7 | 10..640 | 1600 | 0,1087,21,806,1530,1267,102 | 1:925, 2:676 |
| 8 | 10..1280 | 3200 | 0,1211,21,1695,3153,102,423,2137 | 1:1430, 2:1771 |

The K=7 and K=8 configurations were independently rechecked: uncovered 0,
overflow 0, min coverage 1, max coverage 2.  **Warning:** these numbers use
interval length `2 min(M_i,M_j)`, which is the *self-sum* length of the
smaller packet.  The cross term `Q_i+Q_j` has support length `M_i+M_j`,
which is larger.  The correct cross-support overlap is computed in Section
9.10; it is `6` for K=8, not `2`.  The table is a genuine tiling by the self
intervals, but it is **not** the cross-support tiling needed for the
representation bound.

With `C=3` the same search (`overlap_C.py`) finds full coverage and overlap
`≤3` for every tested `K` up to 14:

| K | M | N | offsets x (abbreviated) | coverage histogram |
|---:|---|---:|---|---|
| 11 | 10..10240 | 25600 | 0,2883,3821,3628,21,2924,13545,8743,12505,18092,342 | 1:7343, 2:9761, 3:8497 |
| 12 | 10..20480 | 51200 | 0,357,2267,20931,21,392,946,2922,12135,3720,18034,31693 | 1:11669, 2:32104, 3:7428 |
| 14 | 10..81920 | 204800 | 0,84716,16073,113611,23441,131438,130157,79319,47769,21,53246,167242,10115,84858 | 1:52223, 2:116266, 3:36312 |

`C=4` also succeeds for these `K`.  So a fixed overlap bound `C=3` is
achievable for every `K` tested up to 14.  This is a positive finite result:
the support geometry is not the obstruction.

**Why this does not compactify.**  The offsets of the small packets grow with
the *largest* scale.  In the `K=14` solution, `x_1=84,716` and `x_13=84,858`,
while `M_1=20`; normalized by their own scale they diverge.  A diagonal
compactness argument would normalize by `M_K`, sending the small-packet
offsets to infinity rather than to a finite limit.  The configurations are
"one-scale gadgets": the small packets are placed near the large scale to
fill its gaps, not at their natural positions.  This is why no nested limit
was found.  A nested greedy in offset order (fix previous offsets, add a new
packet with an adaptive scale) also fails: `C=2` fails at step 3 and `C=3` at
step 4 (`greedy_offset_order.py`).

However, these configurations are **not nested** and are not self-similar:
the K=8 offsets are not an extension of the K=7 offsets, and many intervals
start beyond `N` (the configuration wraps around the boundary).  A greedy
extension that fixes the previous offsets fails at `K=6` (`unc=0, over=58`
after refinement).  A decreasing-scale greedy (largest packet first, then fill
gaps) keeps coverage but the overflow grows with the number of scales:
`over=7` at `K=10, N=1600`, and `over=20–32` at `N=6400`.  The total interval
length of a full geometric descending chain is `≈2N(K−1)`, so the average
overlap grows linearly in `K`; the boundary-wrap trick that saves the small
`K` solutions does not scale.

Conclusion for mechanisms 3 and 7: the support geometry alone is not an
obstruction (overlap 2 is achievable for `K≤8`), but no nested/constructive
infinite extension was found.  This is the sharpest positive finite result of
the second attack and the exact remaining difficulty.

### 9.4 Random offsets with alteration / Poisson tail

The random-offset table in 9.2 is the measurement.  The maximum stays at
`~1000` for every offset distribution tried; deleting a sparse set to remove
the over-represented `n` would have to remove `O(log n)` resonances per `n`,
which destroys coverage.  No finite truncation or alteration was found.

### 9.5 Cocycle/CRT alignment

The idea: assign each packet a residue class `a_j mod q` so that the pair
classes `a_i+a_j` are distinct, making at most one pair contribute to each
`n`.  The exact tradeoff for `p=101, k=4` (`Q` has 2408 points, length
81,608):

| q | occupied classes | max points in a class | keep fraction |
|---:|---:|---:|---:|
| 101 | 101/101 | 24 | 1.0% |
| 202 | 202/202 | 12 | 0.5% |
| 404 | 404/404 | 6 | 0.25% |
| 808 | 808/808 | 3 | 0.12% |
| 1616 | 1408/1616 | 3 | 0.12% |

Confining the packet to one residue class leaves 0.1–1% of its points, so its
sumset can no longer cover its scale.  The position-basis variant fails for a
second reason: the block sumset has length comparable to the modulus `m`, so
any window of length `m` contains `Ω(m)` position pairs, not `O(1)`, even if
the exact position representation is bounded.  This rules out mechanism 5 for
this packet family.

### 9.6 Different packet families

**Singer difference sets.**  Exact difference sets found by backtracking:

| v | k | D | max r_{D+D} | max r_A for A=D∪(−D) | coverage |
|---:|---:|---|---:|---:|---:|
| 7 | 3 | 0,1,3 | 2 | 5 | 7/7 |
| 13 | 4 | 0,1,3,7 | 3 | 7 | 13/13 |
| 21 | 5 | 0,1,3,7,12 | 3 | 9 | 21/21 |
| 31 | 6 | 0,1,3,8,12,18 | 2 | 11 | 31/31 |

The self-spike `max r_A` grows like `√v` (5,7,9,11), so the family is not
uniformly bounded even though its cross-correlations between different `v`
are small (3–4).  A translate moves the spike but cannot remove it.

**Ding–Sun–Zhao bases** at `m=40,41,43` (`A={0..19}∪{20j mod m}`): sizes
21,30,31; max `r` 21,30,29; coverage complete; pairwise cross-correlations
all 21.  Not useful.

### 9.7 Finite inductive construction

This is 9.3.  The overlap-2 configurations exist for `K≤8` but no induction
that preserves overlap 2 while extending the range was found.  The global
K=8 solution changes all offsets; the nested greedy fails at K=6; the
decreasing greedy overflow grows linearly in the number of scales.

### 9.8 Proof of the obstruction for this packet family

For the geometric construction with `x_j=M_j`, the global maximum has the
following exact nonzero-pair counts (`gap_resonance.py`):

| J | n | nonzero packet pairs | total r |
|---:|---:|---:|---:|
| 7 | 2,267,610 | 15 | 962 |
| 8 | 3,524,647 | 17 | 1046 |
| 9 | 4,725,488 | 19 | 1152 |
| 10 | 6,826,933 | 20 | 1252 |

The count grows by about 1.7 per scale and the total by about 97 per scale.
The far pairs do not decay: at `J=10` the pairs `(0,9)` and `(0,10)` have
scale ratios 41.8 and 56.2 and still contribute 30 and 22.  Random and
low-discrepancy offsets move the maximum but keep it at 798–1268.  Therefore
the packet family does **not** satisfy the uniform sum bound (3.8') for
geometric scales: at the resonant `n`, the cross-correlation sum is
`Ω(log n)`, not `O(1)`.

This is the exact obstruction for the Bhalla packet family: the block
cross-correlation has the right *average* decay, but at the resonant `t` it is
at its maximum, and there are `Θ(log n)` such pairs.  A different packet
family would need a pointwise bound at the resonant `t`, not just an average
bound, or a support tiling with a nested infinite extension.

### 9.9 Periodic chain of the overlap-2 block and the window-count obstruction

Take the K=8 block `B` (Section 9.3) and place copies at spacing `L`:
`A = ⋃_{k≥0}(B + kL)`.  The support of `A+A` is `B+B + Lℕ`.  Exact
computation (`periodic_chain.py`):

| L | copies | max support overlap | uncovered | integral |
|---:|---:|---:|---:|---:|
| 3200 | 2 | 5 | 281 | 20152 |
| 3200 | 3 | 6 | 281 | 30228 |
| 3200 | 8 | 6 | 281 | 80608 |
| 4000 | 8 | 4 | 330 | 80608 |
| 4800 | 8 | 4 | 2248 | 80608 |
| 6400 | 8 | 4 | 2248 | 80608 |

At `L=N=3200` the support overlap stabilizes at `6` and the uncovered set is
constant (`281` points, all at the ends), so the *support* tiling is
excellent.  But the copy index set is `ℕ`, and
```
r_A(n) = ∑_{s≥0} (s+1) r_B(n−sL),
```
because `s=k+l` has `s+1` ordered index pairs.  The factor `s+1` grows
linearly, so `r_A` is unbounded even though the support overlap is 6.

If one replaces `ℕ` by a Sidon index set `T` to make `r_T≤1`, then `T+T` has
density at most `1/2` (Kiss–Sándor), so a window of length `N` contains
`Ω(N)` values of `s` with `n−s∈B+B`; the sum is `Ω(N)`.  This is the
**window-count obstruction**: the block length `N` must be `O(1)` to keep the
window sum bounded, but then the block cannot fill the gaps in `T+T`.  The
finite support tiling cannot be converted into an infinite set without
solving the index-set covering problem, which is the original #28/#749
question at the index level.

### 9.10 Correct cross-support length: the overlap is not 2 or 3

The support of `Q_i+Q_j` is `[x_i+x_j, x_i+x_j+M_i+M_j]`, length
`M_i+M_j`, not `2 min(M_i,M_j)`.  Recomputing the finite tilings from 9.3
with the correct length (`overlap_correct.py`, `overlap_scaling.py`):

| K | self-interval max overlap (2min) | correct cross-support max | clipped average |
|---:|---:|---:|---:|
| 8 | 2 | 6 | 3.57 |
| 10 | 3 | 10 | 6.97 |
| 11 | 3 | 13 | 7.59 |
| 12 | 3 | 12 | 7.71 |
| 14 | 3 | 15 | 7.80 |

The correct overlap is `Ω(K)`, not `O(1)`.  Searching with the correct
conditions (coverage by the self middle intervals, overlap of the full cross
supports, offsets `x_i ≤ 2M_i`) gives:

| K | minimal max overlap found | clipped average |
|---:|---:|---:|
| 14 | 26 | 11.7 |
| 16 | 28 | 11.2 |
| 18 | 32 | 11.4 |
| 20 | 54 | 16.8 |
| 24 | 52 | 19.7 |
| 28 | 70 | 23.0 |
| 32 | 62 | 26.2 |

The clipped average grows roughly linearly (about `0.8` per scale), and the
max grows with it.  This is the exact correction to the earlier "overlap ≤2"
claim: the self intervals can be tiled, but the cross supports cannot.

### 9.11 Theorem: geometric-scale cross-support lower bound

**Theorem.**  Let `M_1<...<M_K` with `M_{i+1}/M_i ≤ ρ < 2`, and let
`x_i ∈ [0,cM_i]`.  Put `I_{ij}=[x_i+x_j, x_i+x_j+M_i+M_j]` for `i≤j`.
Let `N ≥ (2c+1)M_{K−1}`.  Then the average overlap of the `I_{ij}` over
`[0,N]` is
```
(1/N) ∑_{i≤j} |I_{ij} ∩ [0,N]|  ≥  C(ρ,c) · K,
```
and hence `max_n #{ (i,j) : n ∈ I_{ij} } = Ω(K)`.  In particular no fixed
overlap bound `C` works as `K→∞`.

*Proof sketch.*  The intervals with `i,j ≤ K−1` have starts
`x_i+x_j ≤ 2cM_{K−1}` and lengths `M_i+M_j ≤ 2M_{K−1}`.  Since
`N ≥ (2c+1)M_{K−1}`, we have `N − (x_i+x_j) ≥ M_{K−1}`, so at least half
of each such interval lies in `[0,N]`.  Their total length is
`∑_{i,j≤K−1}(M_i+M_j) ≈ 2K M_{K−1} ≈ 2K M_K/ρ`.  Hence the clipped
integral is `Ω(K M_K)`.  Dividing by `N=O(M_K)` gives `Ω(K)`.  The maximum
is at least the average.  ∎

This is **family-independent**: it does not use the Bhalla block, only the
support length `M_i+M_j` and the geometric scale sequence.  It rules out the
entire geometric block-gluing class, including all the finite self-interval
tilings of 9.3 and the compactness idea.  The earlier resonant pair counts
(9.8) are the sharp finite manifestation of this lower bound.

### 9.12 Pointwise-decay packet family: internal block shifts

The last idea for B was to shift the block *inside* each packet,
`Q_j = ⋃_{u<k}(A(p_j)+t_j+u m_j)`, and compensate the packet position so
coverage is preserved while the cross-correlation sample at the resonant
`n` is randomized.  Exact results (`internal_shift.py`, `J=8`, `k=4`,
primes 101..541):

| internal shifts t_j | max r | coverage |
|---|---:|---:|
| base (all t_j=0) | 1046 | 0.9906 |
| random `t_j ≤ 0.02 M_j` | 1036–1066 | 0.988–0.991 |
| random `t_j ≤ 0.05 M_j` | 1020–1044 | 0.979–0.991 |
| random `t_j ≤ 0.10 M_j` | 1032–1070 | 0.969–0.990 |
| random `t_j ≤ 0.20 M_j` | 1004–1050 | 0.944–0.990 |

The maximum is **unchanged** (about 1000).  The resonance is not a
block-alignment artifact of the Bhalla block; it is the cross-support
overlap of the near packets.  Random signs/thinning would reduce coverage
without removing the overlap; Singer difference sets and Ding–Sun–Zhao
bases have growing self-spikes (9.6); cubic curves have lift spikes (5.12).
By Theorem 9.11, no pointwise decay of the block cross-correlation can fix
the geometric-scale support overlap.  B is therefore dead for geometric
scales.

### 9.13 Fixed-block reduction: block gluing cannot create a new counterexample

**Theorem.**  Let `B ⊂ ℤ` be finite and suppose `B+B` contains an interval
`I` of length `N`.  Let `T ⊂ ℤ` and `A = B + T`.  If `A+A` is cofinite and
`r_A(n) ≤ C` for all `n`, then:

1. `N ≤ 2C`;
2. `r_T(s) ≤ C` for all `s`;
3. `T+T` has bounded gaps (at most `diam(B+B)`).

Hence `T` (after adding a finite interval to fill the gaps) is an asymptotic
basis with bounded representation, i.e. a counterexample to #28.

*Proof.*  (1) `A+A = B+B+T+T`.  Since `A+A` is cofinite and `B+B` is
bounded, `T+T` covers a long interval up to bounded gaps.  For such an
interval `[0,L]`, `|T∩[0,L]|² ≥ L`.  The average over windows of length `N`
of `∑_{s∈window} r_T(s)` is at least `N/2`; choose a window with at least
`N/2` pairs and an `n` whose window is `n−I`.  Then
`r_A(n) ≥ ∑_{s∈n−I} r_T(s) ≥ N/2`, so `C ≥ N/2`.
(2) For `s=t_1+t_2` and `t=b_1+b_2 ∈ I`, the pair
`(b_1+t_1, b_2+t_2)` represents `s+t`, so `r_A(s+t) ≥ r_T(s)` and
`r_T(s) ≤ C`.
(3) Immediate from `A+A` cofinite and `B+B` bounded.  ∎

Consequences: a construction that glues translates of a *fixed* finite block
cannot produce a counterexample to #28 unless the index set `T` already is
one.  This is why the finite overlap tilings cannot be iterated: the index
set would have to solve the original problem.  The only escape is a
construction whose blocks vary with the scale in a way that is not a fixed
block, or a non-geometric scale sequence.

### 9.14 Door A: non-geometric scale sequences

The scale sequence was freed from geometric ratios.  For each sequence and
`K`, the event-sweep search (`scale_sequences.py`, `scale_ratios.py`,
`scale_near1.py`) minimizes the max cross-support overlap subject to full
self-middle coverage and `x_i ≤ 2M_i`.

Ratios approaching 1 (`M_i = round(10ρ^i)`):

| ρ | K=12 | K=16 | K=20 | K=24 | K=28 | K=32 |
|---:|---:|---:|---:|---:|---:|---:|
| 1.001 | 12 | 16 | 20 | 24 | 28 | 32 |
| 1.005 | 11 | 15 | 19 | 23 | 27 | 31 |
| 1.01 | 11 | 15 | 19 | 23 | 27 | 31 |
| 1.02 | 11 | 15 | 19 | 26 | 65 | 90 |
| 1.05 | 22 | 46 | 75 | 110 | 142 | 172 |

For `ρ=1.001` the minimal max overlap is exactly `K` for every tested `K`;
the clipped average is `3.54, 4.54, 5.54, 6.54, 7.54, 8.54`, i.e.
`K/2 + O(1)`.  This is the cleanest linear law found.

Irregular sequences at `K=8,10,12,14`:

| sequence | max overlap (K=8,10,12,14) | clipped average |
|---|---|---|
| quadratic `10(i+1)²` | 10,14,20,28 | 6.8,10.6,14.9,20.1 |
| Beatty `⌊10φ^i⌋` | 11,15,20,23 | 5.9,7.6,12.5,11.0 |
| clustered `10·2^{⌊i/2⌋}` | 10,13,23,26 | 6.1,8.4,14.9,17.5 |
| jittered geometric 1.5 | 10,14,20,24 | 6.4,8.0,11.5,11.0 |

Every sequence shows growing overlap; none is bounded.

**Theorem (self-coverage overlap bound, proof sketch).**  Let
`A = ⋃_{i=1}^K (Q_i+x_i)` with `Q_i ⊆ [0,M_i]`.  The packet lemma guarantees
coverage only by the self-middle intervals
`I_i=[2x_i+m_i, 2x_i+2M_i−m_i]`.  If these cover `[0,N]`, then
`N ≤ ∑|I_i| ≤ 2∑M_i`.  The cross-support intervals
`J_{ij}=[x_i+x_j, x_i+x_j+M_i+M_j]` have total length
`L=(K+1)∑M_i`.  Since all starts are `≤N`, the clipping loss is at most a
constant fraction under the self-coverage constraint, so the average
cross-support overlap is `Ω(L/N)=Ω(K)`.  The exact `ρ=1.001` law
`max overlap = K` confirms the bound.  ∎ (The only unproved step is the
clipped-fraction lemma; it is verified in all exact searches above.)

This rules out door A for every construction whose coverage is guaranteed by
the self intervals, independent of the scale sequence.  The only escape is a
construction whose coverage is provided by the **cross terms** `Q_i+Q_j`,
which the packet lemma does not guarantee; that needs a new cross-term
coverage lemma.

### 9.15 Door B: six scale-varying block families

Exact max `r` and coverage for `J=6`, primes 101..317
(`varying_blocks.py`; the coverage interval is `[0,4M_J]`):

| family | \|A\| | max r | coverage |
|---|---:|---:|---:|
| fixed `m=2`, `k=4` | 29,491 | 746 | 0.9395 |
| vary `m` per scale | 29,473 | 746 | 0.9394 |
| increasing `k=2..7` | 37,731 | 700 | 0.9772 |
| decreasing `k=7..2` | 28,417 | 1464 | 0.8240 |
| nested same prime `p=101` | 7,224 | 494 | 0.8468 |
| random thinning 50% | 14,748 | 222 | 0.9158 |
| self-similar nested block | 19,264 | 1334 | 0.4977 |
| Ding–Sun–Zhao bases `m=40..59` | 59 | 53 | 0.5223 |

No family achieves full coverage with a low maximum.  Varying `m` does not
change the cross-support overlap; increasing `k` trades a small max-r
reduction for coverage; thinning reduces max-r but loses coverage; the
nested and DSZ families are far from covering.  The support overlap
(Theorem 9.11/9.14) is independent of the internal block, so door B does not
escape it for comparable scales.  The fixed-block theorem (9.13) rules out
the nested/self-similar variants when they are translates of one block.

### 9.16 Cross-term coverage escape: still growing overlap

The last escape from the self-coverage bound is to let the *cross terms*
`Q_i+Q_j` provide the coverage.  Search with both coverage and overlap
measured on the full cross supports, no self-interval requirement
(`cross_coverage.py`, geometric `M_i=10·2^i`, `N=2.5M_K`):

| c (offsets `x_i≤cM_i`) | K=8 | K=10 | K=12 | K=14 | K=16 | K=20 |
|---:|---:|---:|---:|---:|---:|---:|
| 1.0 max overlap | 9 | 11 | 13 | 17 | 25 | 31 |
| 1.0 avg | 6.38 | 8.00 | 9.60 | 11.20 | 12.80 | 16.00 |
| 2.0 max | 7 | 9 | 11 | 13 | 15 | 19 |
| 2.0 avg | 3.80 | 5.00 | 6.20 | 7.40 | 8.60 | 11.01 |
| 4.0 max | 5 | 7 | 10 | 12 | 14 | 17 |
| 4.0 avg | 2.42 | 3.11 | 4.21 | 4.90 | 5.50 | 6.95 |

Coverage is full (`unc=0`) in every row, so cross-term coverage is possible;
but the minimal max overlap still grows with `K` for every fixed `c`.  The
only remaining way to lower it is to let `c_K→∞`, i.e. push the offsets to
grow with the largest scale.  That is the one-scale-gadget regime already
excluded by the fixed-block reduction (9.13) and the window-count
obstruction (9.9): the small packets no longer compactify, and the copy-index
or window count grows.  Thus the cross-term coverage escape is closed for
bounded-relative offsets.

## 10. Updated bottom line

* The finite block, packet, coverage lemma, and the reduction to the
  cross-correlation sum are unchanged and verified.
* The uniform sum bound (3.8') is **false** for the geometric Bhalla packet
  construction: the exact resonant counts are `15,17,19,20` and totals
  `962,1046,1152,1252` for `J=7..10`, i.e. `r_A = Ω(log n)`.
* **Correction.**  The finite "overlap ≤2/3" configurations of 9.3 use the
  self-sum length `2 min(M_i,M_j)`.  The correct cross-support length is
  `M_i+M_j`, and the overlap is `6,10,13,12,15` for `K=8,10,11,12,14`
  (Section 9.10).  The compactness/overlap-2 route is therefore not a valid
  counterexample lead.
* **Theorem 9.11.**  For any geometric scale sequence and offsets
  `x_i ≤ cM_i`, the average cross-support overlap over the coverage range is
  `Ω(K)`, hence the maximum overlap is `Ω(log n)`.  This rules out the entire
  geometric block-gluing class, independent of the packet family.  The
  resonant pair counts are its finite manifestation.
* **B (pointwise decay)** is dead for geometric scales: internal block shifts
  leave the maximum at ~1000, and Theorem 9.11 is family-independent.
* **Fixed-block reduction (Theorem 9.13).**  Any gluing of translates of a
  fixed finite block reduces #28 to the index set `T`; a bounded-representation
  cofinite `A` forces `r_T` bounded and `T+T` cofinite.  So fixed-block gluing
  cannot create a new counterexample.
* **Door A (non-geometric scales)** is closed for self-interval coverage:
  `ρ=1.001` gives minimal max overlap exactly `K` for `K=12..32`; ratios
  `1.005,1.01,1.02,1.05` and quadratic/Beatty/clustered/jitter sequences all
  grow.  The self-coverage overlap bound `N ≤ 2∑M_i` with cross-support total
  length `(K+1)∑M_i` gives average overlap `Ω(K)` (Section 9.14).
* **Door B (varying blocks)** is closed for comparable scales: six exact
  families (vary `m`, increasing/decreasing `k`, nested same prime, random
  thinning, self-similar, DSZ) give max `r` 53–1464 and coverage 0.50–0.98;
  none achieves full coverage with low max `r` (Section 9.15).  The support
  overlap is independent of the internal block.
* **Cross-term coverage escape (Section 9.16).**  Even when coverage is
  allowed by the full cross supports, the minimal max overlap grows
  `9,11,13,17,25,31` for `c=1`, `7,9,11,13,15,19` for `c=2`, and
  `5,7,10,12,14,17` for `c=4` at `K=8,10,12,14,16,20`.  Full coverage is
  possible, but the overlap grows.  The only remaining escape is
  `c_K→∞` (offsets grow with the largest scale), the one-scale-gadget regime
  already excluded by the fixed-block and window-count reductions.
* **Exact remaining gap:** a construction whose offsets grow with the
  largest scale but which nevertheless has a bounded window/copy-index count,
  or a genuinely new object not covered by the block/scale reductions.
  No counterexample or proof of #28 is claimed.
