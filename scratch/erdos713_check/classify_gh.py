"""Quantitative counterexample: t-fold generalized hexagon H(q).

Split Cayley hexagon H(q) (Tits): a generalized hexagon of order (q,q) with
  v = b = (q^6 - 1)/(q - 1) = q^5 + q^4 + q^3 + q^2 + q + 1,
  each line has q+1 points, each point is on q+1 lines,
  incidence graph girth 12.

The t-fold incidence graph G_t has
  n = v + t b = (1+t) v,
  E = t b (q+1) = t v (q+1).

Claim (proved via classify_abstract.py): for 4 <= t <= 9, G_t is F-free.
  - primal: the six F-triples would give a quotient incidence pattern; every
    partition of the six triples except the all-one-line star has a cycle of
    length <= 10, impossible in girth 12; the star needs 12 distinct copies,
    more than t.
  - dual: needs 10 distinct copies of a single line, more than t.

The high-codegree core is the whole graph: collinear point pairs have
codegree t >= 4, and every vertex is a common neighbour of such a pair.
So e(B)/|B| = E/n = t(q+1)/(1+t) -> infinity: the classification's
"e(B) = O(|B|)" fails.

But the coefficient is
  E / n^{3/2} = t(q+1) / ((1+t)^{3/2} sqrt(v)) -> 0,
and W = t * b * C(q+1,2) (for q >= 3) is o(n^2).  So the family does not
threaten the sqrt(3)/2 upper limit or W = o(n^2).
"""

import math


def hexagon_params(q, t=4):
    v = (q ** 6 - 1) // (q - 1)
    b = v
    k = q + 1
    e = b * k
    n = v + t * b
    E = t * e
    coeff = E / n ** 1.5
    W = t * b * k * (k - 1) // 2 if k >= 4 else 0
    return dict(q=q, v=v, b=b, k=k, e=e, t=t, n=n, E=E, coeff=coeff, W=W, Wn2=W / n ** 2)


if __name__ == "__main__":
    print(f"{'q':>4} {'v=b':>14} {'k':>4} {'t':>3} {'n':>16} {'E':>18} {'E/n^1.5':>10} {'e/n':>8} {'W/n^2':>10}")
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 16, 25, 49, 121):
        d = hexagon_params(q)
        print(f"{d['q']:>4} {d['v']:>14} {d['k']:>4} {d['t']:>3} {d['n']:>16} {d['E']:>18} "
              f"{d['coeff']:>10.5f} {d['E']/d['n']:>8.3f} {d['Wn2']:>10.5f}")
    print()
    print("asymptotics: E/n -> (t/(1+t))(q+1), E/n^1.5 ~ (t/(1+t)^1.5) q^{-1.5}, W/n^2 ~ t/(2(1+t)^2) q^{-3}")
    for q in (2, 3, 5, 10, 30):
        d = hexagon_params(q)
        asymp = d['t'] / (1 + d['t']) ** 1.5 * q ** -1.5
        asympW = d['t'] / (2 * (1 + d['t']) ** 2) * q ** -3
        print(f"  q={q:>3}: coeff={d['coeff']:.6f} asymp={asymp:.6f}   W/n^2={d['Wn2']:.6f} asymp={asympW:.6f}")
