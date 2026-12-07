# Desk note #1781144 (DONE/DEAD END) — Erdos713.i H-ext checker pass

Worktree `erdos713-hwext`, branch `worker/erdos713-hwext`, commits
`9dca321cd6`, `bb1bfeb259`, `33cb9b66a5` (pushed to origin).

No W-ext or target claim.

## New proved results

1. **Constant-codegree-3 classification.** A finite simple graph in which
   every pair has exactly three common neighbours is `K5`, or a 12-regular
   graph on 45 vertices with spectrum `12, 3^20, (-3)^24`.  No infinite
   constant-codegree-3 family; the `(45,12,3)` case is at most one finite
   graph.  The same trace argument for general `lambda` shows an infinite
   constant-codegree family has coefficient `sqrt(lambda)/2` with `lambda`
   unbounded, never `sqrt(3)/2`.
2. **Max-codegree-3 extremal deficit.** If max codegree <= 3 and
   `e >= (sqrt(3)/2 - eps)m^{3/2}`, then all but `O(eps m^2)` pairs have
   codegree 3, and `W = 3|M_3|`.  So `W = Theta(m^2)` forces almost every pair
   to have codegree 3 and at least two completions.  Lean-checked:
   codegree-2 pairs have at most 1 completion, codegree-3 pairs at most 3.
3. **4-lemma localization.** In the 24 verified `Q=27` SAT certificates the
   two outside vertices are the witnesses of a single F-triple (`w50,w51` 21
   times, `w00,w01` 3 times); all 20 core vertices used lie at distance <= 3
   from the 4-set `T`.  The exact-core transfer is a bounded-radius local
   model-existence statement.
4. **Cross-outside constant.** `T = sum_y r_y d_H(y) <= (max r_y) 2e(H) =
   O(Q e(H))`.  With the spectral cap and `m = o(Q^2)`, this is `o(n^2)`
   exactly when `e(H) = O(m^{3/2})`: the cross-outside gap is exactly the
   subquadratic piece.

## Dead ends

* A general 4-common-neighbour lemma is false: the `K_{2,4}` 3-sum with
  `PG(2,q)` is F-free, has a codegree-4 pair, coefficient `-> 0.354`.
* The naive complete-multipartite extension of the complete-bipartite
  F-criterion is false: `K_{9,9,9}` and `K_{9,9,2,2}` contain F.
* The Q=27 single-full-column SAT test did not finish; the interface only
  needs `r_y = O(Q)`.

## Intact

P_Q Q=9/27 statistics and `W=0`; Q=27 4-lemma orbit hash
`98b7149b...1993f`, 24/24 SAT mappings; charging (A) exhaustive n<=6 plus
random n=7..10, zero failures; dense-coefficient long-line lemma and all
prior lemmas.

## Exact frontier

```text
W-ext <= (dense-coefficient long-line lemma: PROVED)
       + (high-W extraction: OPEN; max-codegree-3 case = near-constant-
          codegree-3 stability; codegree>=4 case = book/attachment interface)
       + (4-lemma exact-core transfer: OPEN; bounded-radius local model)
       + (cross-outside/interface: OPEN; exactly the subquadratic piece).
```

Full detail and reproduction: `scratch/erdos713_hwext/HWEXT_LOG.md`.
