# Erdős 28 — attacks on `limsup r = ∞` after the cap-7 theorem

State entering this round:
- Paper-level `limsup r ≥ 8` for asymptotic bases (corrected Abel/Taylor
  transfer, `erdos28_abel_transfer.md`);
- exact certificate `k > 1.07403 > 8−4√3`;
- fourth-order hierarchy saturated at `k ≤ 2` by the Gaussian relaxation point;
- geometric block-gluing and fixed-block constructions closed (Rekkonnect's
  notes #1626270, #1626428).

The target is `limsup r = ∞`.  Below are eight materially different attacks,
with exact computations where possible.  **No complete proof of `limsup = ∞`
is claimed.**  The final section states the precise obstruction that survived
all eight.

---

## A1. Cap support `r ≤ a` in the SDP: the support-only optimum

The cap enters the centered fourth-moment argument only through the support
bound.  For any probability law on `[b,a]` with mean `μ`,
`Var ≤ (a−μ)(μ−b)`, with equality for the two-point law `{b,a}`.  Hence any
constraint system that uses only (i) the support `[b,a]` and (ii) moment
inequalities valid for every law on `[b,a]` has optimum at most

`(√a − √b)²`,  attained at `μ = √(ab)`.

Numerically (`erdos28_attacks2.py`): with `b=2`,
`(√4−√2)²=0.343`, `(√5−√2)²=0.675`, `(√6−√2)²=1.0718`,
`(√7−√2)²=1.517`, `(√8−√2)²=2`, `(√10−√2)²=3.056`, ….
The certified lower bound is `1.07403`.  So the support-only SDP excludes
`a ≤ 6` (cap 7) and **nothing larger**; for `a ≥ 8` the two-point value is
above the barrier.

The Gaussian relaxation point has `k=2` (raw fourth-order ratio) and satisfies
all the PSD/lag constraints, so the fourth-order relaxation itself is capped
at `2`.  Cap 9 needs `k>2`, so the fourth-order SDP cannot reach it.  This is
the exact sense in which the method is capped at cap 7.

## A2. Sixth and eighth moments: the normalization diverges

For the *deleted* `f`, the `2p`-th moment is

`E|f(0)|^{2p} = (2t)^{p/2} Σ_M |F^p_M|² e^{−2tM}`,

where `F^p = 1_A^{*(p−2)} * r` for `p ≥ 2`.  For `p=2`, `F²=r` and the moment
is `O(1)` (the fourth profile).  For `p=3`, `F³ = 1_A * r`, and
`(1_A*r)(M) = Σ_{a∈A} r(M−a) ≍ |A| · μ` at scale `M ~ 1/t`; the Abel `L²`
mass is `≍ |A|²/t ≍ 1/t²`, so

`E|f(0)|^6 ≍ (2t)^{3/2} · t^{−2} = t^{−1/2} → ∞`.

The ratio to the fourth moment's natural scale diverges:
`E|f(0)|^6 / (E|f(0)|^4)^{3/2} ≍ t^{−1/2}`.

Numerical check (`erdos28_attacks.py`, `A={⌊k²/2⌋}`):
```
t=3e-3:  E2=1.449  E4=7.624   E6=154.99   E6/E4^1.5=7.36
t=1e-3:  E2=1.366  E4=7.982   E6=274.35   E6/E4^1.5=12.16
t=3e-4:  E2=1.340  E4=12.572  E6=1124.19  E6/E4^1.5=25.22
```
The ratio grows as `t` decreases, consistent with `t^{−1/2}` (the model's `r`
is unbounded, but the scaling is the point).

**Precise obstruction.**  There is no single normalization that makes both
the fourth and sixth moments finite: the second/fourth profiles require the
prefactor `(2t)^{1/4}`, while `F³` has the larger coefficients `1_A*r`.
Dividing further makes the second/fourth moments vanish.  The higher-moment
hierarchy is therefore *unbalanced*; the sixth/eighth moments see `1_A*r`,
not `r`, and cannot be added to the same SDP.

## A3. `r(n)` versus `r(2n)`

Parity gives the exact identity: the odd levels are the diagonal set `2A`, so
the odd-level generating function is `g(z²)`.  The dilation correlation
`C = Σ_{n≤L} r(n)r(2n)` was computed for the interval witnesses:

```
L=120 (|S|=25, k²=625):  C=1356,  C/k²=2.170
L=345 (|S|=42, k²=1764): C=3739,  C/k²=2.120
```
The trivial bounds are `k²/2 ≤ C ≤ a k²`; the observed value is near `2k²`,
the coverage/diagonal baseline, far below the cap `7k²`.  The parity identity
and the dilation correlation give no inequality that grows with `a`; the
diagonal contribution is sparse (`O(√N)` points), and the off-diagonal
correlation is flat.

## A4. Periodic lifts and the corrected profiles

The corrected profiles require `A(N) ≍ √N` (zero density).  A periodic lift
`A = S + mℕ` has positive density `|S|/m`, and

`F(e^{−2t}) ~ |S|/(tm)`,  `E|f(0)|² = (2t)^{1/2}F(e^{−2t}) ~ t^{−1/2} → ∞`.

Numerical (`erdos28_attacks.py`, `S={0,1,2,4} mod 7`):
```
t=1e-3: E2=12.82;  t=3e-4: E2=23.35;  t=1e-4: E2=40.42
```
(growth like `t^{−1/2}`).  So the Ruzsa finite-group bases (`R_m=6`) cannot
test the zero-density profile class; they are a genuinely different regime.
The corrected profiles do not yield a contradiction from `R_m`.

## A5. Erdős–Fuchs: the error threshold is not met

For a cofinite basis with `A(x) ~ c_A√x`, the cumulative sum
`S(N) = Σ_{n≤N} r(n) = #{a+b≤N} = Σ_{a≤N} A(N−a)` has the linear main term
`c_A²πN/4`.  The error is governed by the counting discrepancy; for
`A={⌊k²/2⌋}` (`c_A=√2`, main term `πN/2`) the exact computation gives

```
N=10^2:  S/N=1.7500, residual=17.9,   residual/√N=1.79
N=10^3:  S/N=1.6180, residual=47.2,   residual/√N=1.49
N=10^4:  S/N=1.5857, residual=149.0,  residual/√N=1.49
N=10^5:  S/N=1.5753, residual=449.4,  residual/√N=1.42
N=10^6:  S/N=1.5722, residual=1428.7, residual/√N=1.43
```

The residual is `Θ(√N)`, far above the Erdős–Fuchs threshold
`N^{1/4}log^{−1/2}N`.  A bounded-`r` basis can therefore meet the EF error
bound only with an extremely regular counting function; no contradiction
follows.  If `r=a` on a density-1 set, EF only forces the exceptional set to
have at least `Ω(N^{1/4}log^{−1/2}N)` elements, which is compatible with a
sparse set of lower levels.

## A6. The cap-dependent centered fourth moment and the two-point law

The extremal law for the support bound is two-valued, `r ∈ {2,g}`.  Is that
law realizable by a genuine 0/1 convolution?  The `erdos28_twovalued.py`
search imposes exactly this and checks it at complete covers:

```
g=4: SAT at L=30 (size 11), L=60,61,65,68,69; NONE at L=70,80,90
     => the two-point {2,4} interval threshold is exactly 69
g=6: SAT at L=30 (size 11), L=35,L=40,L=45 (size 14); timeout at L=50
     => threshold >= 46
g=8: NONE at L=30; timeout at L=60
```

The g=4 threshold 69/70 coincides with the published cap-five endpoint 70
(Grekos–Haddad–Helou–Pihko; BCC E(5)), but this is a **parity triviality**, not
evidence of extremality: for cap 5, `r≤5` and `r` is even off the diagonal, so
the off-diagonal values are automatically `{2,4}`.  Every cap-5 cover is
two-valued off the diagonal; the g=4 search is just the cap-5 interval search.

For g=6 the contrast is sharp: the two-point covers stop at `L≥46`, while the
general cap-7 interval covers reach `L≥365` (`erdos28_research.md`).  So the
two-point extremal law is **not** the extremal finite object for larger caps;
the cap-5 coincidence is special.  Ruling out two-point covers would be far
from the full conjecture.

The g=6, L=45 witness is
`S={0,1,3,5,7,8,14,15,22,23,28,31,37,41}`, with
`r=2` on 26 off-diagonal sums and `r=6` on 11; the diagonal values are
`1,3,5`.  It covers `[0,45]` and is two-valued off the diagonal.

So the 0/1 convolution **does not exclude the two-point extremal pointwise**:
it is finitely realizable for g=4 and g=6.  The obstruction is the global
extension (the finite thresholds), not a local inequality.  This is the key
negative result for any cap-dependent improvement that tries to rule out the
two-point law from level-set/moment information at one scale.

## A7. A new barrier?  Dichotomy, singularity, and the extreme means

The cap bound and the barrier `k≥1.074` force the local mean `μ` outside the
interval
`F_a = {μ : (a−μ)(μ−2)/μ < 1.074}`.
For `a=8`, `F_8 ≈ (2.48, 6.44)`; for `a=6`, `F_6` is all of `[2,6]` (this is
the cap-7 exclusion).  For large `a`, `F_a` is a wide interval and the mean
must lie near `2` or near `a`.  A continuity/window-average argument would
then force a global dichotomy: either the Abel mean is near 2 at almost all
scales, or near `a`.

Two-point law at the boundary: for `a=8`, a mixture `{2,8}` with mass
`p≈0.08` on 8 has mean `2.48` and `k≈1.074`; it lies exactly on the allowed
boundary.  Its generating function is
`g² = 2/(1−z) + 6G` with `G` a 0/1 set of density `p`; the leading residue is
`2.48`, and `g` can have 0/1 coefficients with the required `√N` partial
sums.  The singularity/Tauberian argument does **not** rule it out: a 0/1
series can have `F(r)~√μ(1−r)^{−1/2}` (the Tauberian theorem gives the
partial sums, not the individual coefficients), and Erdős–Fuchs only forces
the exceptional set to be `Ω(N^{1/4}log^{−1/2}N)`, which the sparse/two-point
model can satisfy.

Third cumulant: for `{b,a}`, the third central moment is
`(a−μ)(μ−b)(a+b−2μ)`, which changes sign at `μ=(a+b)/2`; the cap does not
fix its sign, and the finite two-point witnesses at different means realize
both signs.  No universal skewness barrier.

**New reduction from the dichotomy.**  For a counterexample with cap `a`, the
barrier plus the cap bound force the Abel mean at every subsequential scale
outside `F_a`.  For the first open case `a=8` (cap 8, i.e. `limsup≥9`), this
is the necessary condition

`μ ≤ 2.48`  or  `μ ≥ 6.44`  at every scale.

This is a genuine extra constraint: a cap-8 counterexample must have an
*extreme* Abel mean at every scale.  Equivalently, `limsup r ≥ 9` follows if
one proves that no cap-8 interval covers exist for all `L` with the Abel mean
avoiding `(2.48,6.44)`.  This is a sharper finite target than the full cap-8
problem, but it is still a global-extension statement, not a single-scale
inequality.  (For `a=6`, `F_6` is all of `[2,6]`, which is the cap-7
exclusion.)

No growing barrier was found from the dichotomy, the singularity, or the
third cumulant.  The precise reason is A6: the two-point law is finitely
realizable and satisfies the singularity/EF constraints, so any contradiction
must use the *global extension*, not a single-scale inequality.

## A8. The precise surviving obstruction

The fourth-order argument uses exactly:
1. the support `r ∈ [2,a]` (cap),
2. the Abel means `μ`, `ν` and the centered ratio `k=(ν−μ²)/μ`,
3. the holomorphic profiles and the SDP lower bound `k≥1.074`.

The support bound is maximized by the two-point law, and that law is
finitely realizable by a 0/1 convolution (A6).  The sixth/eighth moments see
`1_A*r` and diverge under the normalization that makes the profiles finite
(A2).  The periodic lifts are a different density regime (A4).  Erdős–Fuchs
only gives a sparse-exception lower bound, not a contradiction (A5).  The
dilation correlation is flat (A3).  Therefore:

> **Any proof of `limsup r = ∞` must use a functional of the 0/1 convolution
> that is not a single-scale moment of `r` (nor a fixed-order Taylor moment
> of the deleted `f`).  The two natural candidates are (i) a cross-scale
> inequality relating the Abel distributions at two different scales, or
> (ii) a higher-order additive-energy/corner inequality that sees
> `1_A * r` without dividing by the divergent normalization.**

This is the precise obstruction.  The paper-level `limsup r ≥ 8` and the
exact cap-7 certificate remain valid; the full target is not reached.

## Scripts and exact data

- `scratch/erdos28_twovalued.py` — two-valued 0/1 convolution search.
- `scratch/erdos28_attacks.py` — higher-moment scaling, periodic lift,
  dilation correlation.
- `scratch/erdos28_attacks2.py` — cumulative-average error and support
  bound values.
