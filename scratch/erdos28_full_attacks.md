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

## A7. Correction: the cap-8 mean condition is interior, not extreme

The cap bound is `k ≤ (a−μ)(μ−2)/μ` and the barrier is `k ≥ 1.07403`.  A
counterexample requires

`(a−μ)(μ−2)/μ ≥ 1.07403`.

For `a=8` this holds **iff**

`2.4835 < μ < 6.4425`.

So a cap-8 counterexample must have its Abel mean **inside** `F_8`, not
outside it.  The earlier statement of F7 ("outside `F_8`") was sign-reversed;
the extremes `μ≤2.4835` and `μ≥6.4425` are the ones the barrier already
forbids.  The correct consequences are:

- The extreme-mean finite search (low `μ≤2.49` or high `μ≥6.43`) targets
  covers that cannot be limits of a counterexample; excluding them would
  only re-derive a consequence of the barrier, not prove cap 8.
- The correct finite target would be the *interior* mean, but the general
  cap-8 covers live there: the cap-7 L=345 witness has Abel mean `3.358` at
  `t=1/345` (uniform mean `5.11`), inside `F_8`, and it extends to L≥365.
  There is no finite threshold in the interior.
- Finite data from the mean-constrained CP-SAT (`erdos28_cpsat_mean.py`):
  low-mean cap-8 covers exist at L=20,30,40,50,60,75,100 with
  `μ=2.451,2.360,2.452,2.349,2.410,2.376,2.483` (all at or below the
  forbidden boundary); the high branch `μ≥6.43` was INFEASIBLE at L=20,30,40
  (truncated mean).  These are forbidden extremes, not counterexample
  candidates.
- The two-point `{2,8}` law with density `p` has
  `(8−μ)(μ−2)/μ≥1.074` exactly for `p∈[0.0805,0.740]`; it is the extremal
  *interior* model and is not excluded by the barrier.

**F7 therefore does not yield `limsup r ≥ 9`.**  Its finite extreme-mean
search is the wrong target; the interior is populated.  This is a precise
negative result and a correction to the earlier F7 formulation.

## A7b. Six F8 mechanisms (cross-scale / higher-order)

The surviving obstruction (A8) is that the fourth-order hierarchy is capped
and the sixth moment diverges.  Six mechanisms were tried against it:

1. **Two-point Abel-density path.**  For a two-point `{2,8}` model, the
   barrier is a quadratic condition on the Abel density `p_t` of the level 8,
   giving `p_t∈[0.0805,0.740]` at every scale.  A set of density `1/2` (or any
   `p_t` staying in the interval) satisfies it; complete monotonicity of
   `p_t` does not force a crossing.  No contradiction.
2. **Third-order additive energy / corner counts.**  `Σr³≤aΣr²≤a²k²`, while
   the corners theorem at density `1/√N` gives only `Ω(√N)` corners.  For
   fixed `a` the upper bound `a²N` is far larger; no growth.
3. **Centered sixth cumulant.**  `E|f(0)|⁶≍t^{−1/2}`; after subtracting the
   divergent `1_A*r` terms the remainder is a cumulant of the local `r`.
   The two-point model's cumulants are explicit and the cap allows them; no
   holomorphic lower bound is known.  (The sixth-order profile is not derived
   by the corrected transfer.)
4. **Root-of-unity level identity.**  `S_even=1/(1−z)−g(z²)−S_0` at a root
   `ζ` relates the level series to `g(ζ²)`.  The naive mod-3 contradiction
   fails because the values at `ζ` are Abel sums of divergent series; finite
   two-point witnesses satisfy the identity exactly, so no local
   contradiction.
5. **Difference positive-definiteness.**  `d(t)=|A∩(A−t)|` is positive
   definite and `Σr²=Σd²`, but the cap bounds `r`, not `d`; the coverage
   forces the sumset to be large but leaves `d` spread out
   (`max d ≳ k/√a`).  No contradiction.
6. **Two-point finite thresholds in `a`.**  Exact `g=4` threshold 69;
   `g=6 ≥46`; `g=8 ≥31` (L=30 NONE, L=35–50 timeout).  The two-point
   thresholds do not grow with `a` in the observed range, while the general
   interval thresholds do (cap 5: 70; cap 7: ≥365).  The two-point law is
   not the extremal finite object for `a≥8`; no reduction to it.

None of the six gives a growing barrier.  The A8 obstruction stands.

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
- `scratch/erdos28_cpsat_mean.py` — cap-8 covers with the (truncated) Abel
  mean constraint; used to test the F7 extreme-mean regimes.
- `scratch/erdos28_attacks.py` — higher-moment scaling, periodic lift,
  dilation correlation.
- `scratch/erdos28_attacks2.py` — cumulative-average error and support
  bound values.
