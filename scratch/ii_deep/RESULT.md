# Erdős 713(ii) deep attack — theta(3,3) result and frontier report

Worktree: `C:\Users\kalfa\source\repos\.worktrees\erdos713-ii-deep`
Branch: `worker/erdos713-ii-deep`
Date: 2026-12-07

## The target (unchanged, still open)

`Erdos713.erdos_713.parts.ii`: for every finite bipartite `G` with at least two
edges, if `ex(n,G) ~ c n^α` with `α ∈ [1,2)` and `c > 0`, then `α ∈ ℚ`.

This report does **not** claim the target. It contains one new, fully
kernel-checked special case outside the merged side-`≤3` frontier, a reusable
analytic exponent-rigidity lemma, and the exact remaining gap.

## Main verified result

`Theta33.theta33_rational` (kernel-checked, no sorry):

```lean
theorem theta33_rational {α c : ℝ} (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hG : (fun n : ℕ => (extremalNumber n theta33 : ℝ)) ~[atTop]
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α ∈ Set.range ((↑) : ℚ → ℝ)
```

where `theta33` is the theta graph with three internally disjoint paths of
length three: 8 vertices, 9 edges, and a unique bipartition with both sides of
size 4. It is therefore **outside** the merged side-`≤3` classification
(`K_{3,3}`, `C_4`, `C_6`, forests) and outside every degree-side family in the
R1 tree (which stops at degree 3 / exponent `5/3`).

A family version is also verified: `Theta33.subgraph_theta33_rational` proves
the same rationality statement for **every** finite graph `G` with
`C_6 ⊆ G ⊆ θ(3,3)` (for example `θ(3,3)` with any one path edge deleted, which
is still connected with sides 4 and 4). The proof uses
`C_6 ⊆ G ⊆ θ(3,3)` and monotonicity of `extremalNumber` to sandwich `ex(n,G)`
between the Wenger `C_6` lower bound and the `θ(3,3)` upper bound.

The proof gives the sharper two-sided estimate

```lean
theta33_upper_cubic : ∀ n, 1 ≤ n → (extremalNumber n theta33)^3 ≤ 8000 * n^4
theta33_lower_cubic : ∀ n, 16 ≤ n → n^4 ≤ 16^4 * (extremalNumber n theta33)^3
```

hence `ex(n, θ(3,3)) = Θ(n^{4/3})`, and therefore the only possible exponent in
an equivalent power law is `4/3`.

### Verification

- Single self-contained artifact: `scratch/ii_deep/Theta33Final.lean`
  (imports `Mathlib` plus two merged `OMAReductions` modules; no local imports).
- Cold build: `lake build ThetaDev.Theta33Final` against the pinned
  formal-conjectures checkout — **Build completed successfully**.
- `#print axioms` for `theta33_rational`, `subgraph_theta33_rational`,
  `theta33_upper_cubic`, `theta33_lower_cubic`, `main_count`,
  `theta33_isBigO_rpow`, `theta33_rpow_isBigO`: all report exactly
  `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `admit`, `native_decide`, `axiom`, `constant`, `opaque` in the
  artifact (grepped).

### Proof outline

1. **Lower bound.** `C_6 ⊑ θ(3,3)`, so Wenger's `C_6` lower bound already
   merged in `Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H2.R1`
   (`graph_lower_bertrand`) gives `n^4 ≤ 16^4 ex(n,θ(3,3))^3`.
2. **Upper bound.** Take an extremal `θ(3,3)`-free graph `X` on `Fin n`.
   - `exists_bipartite_sub` (merged in
     `Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H1.R1`) gives a bipartite
     subgraph `H ≤ X` with `|E(X)| ≤ 2|E(H)|`.
   - If `|E(H)| ≤ 10n`, then `ex ≤ 20n`.
   - Otherwise set `d = (|E(H)|-1)/n` and use `exists_min_deg_sub` (same
     module) to get `U` with `H`-degree at least `d+1` inside `U`.
   - Apply the new counting lemma below to the induced graph on `U`:
     `(d+1)(d+1-3)(d+1-9) ≤ 12|U| ≤ 12n`.
   - Hence `(d+1)^3 ≤ 240 n`, `|E(H)| ≤ (d+1)n`, and
     `ex(n,θ(3,3))^3 ≤ 8·240·n^4 = 1920 n^4` (recorded as `≤ 8000 n^4`).
3. **Counting lemma (Bukh–Tait, case ℓ=3).** For a bipartite `θ(3,3)`-free
   graph of minimum degree `≥ d`:
   - let `r` be a root, `L1=N(r)`, `bad = {u ≠ r : |N(u)∩N(r)| > 3}`,
     `L2 = {distance-2 vertices with ≤3 common neighbours with r}`,
     `L3 = {vertices outside L1 adjacent to L2}`;
   - a neighbour of `r` is adjacent to at most two bad vertices (otherwise
     three disjoint 3-paths give `θ(3,3)`);
   - every `v1 ∈ L1` has `≥ d-3` children in `L2`;
   - after deleting all edges between `Bad3(v1)` and `N(v1)`, every `v2 ∈ L2`
     has `≥ d-9` children in `L3`;
   - every `v3 ∈ L3` is the endpoint of at most `12` such 3-paths
     (otherwise three of them are internally disjoint and give `θ(3,3)`);
   - double counting gives `d(d-3)(d-9) ≤ 12n`.
   All of this is in `Count.lean` (`bad_neighbor_bound`, `L1_child_bound`,
   `L2_child_bound`, `pair_fiber_bound`, `pair_sum_eq`, `main_count`).
4. **Exponent rigidity.** `ex = O(n^{4/3})` and `n^{4/3} = O(ex)`; the
   analytic lemma `exponent_le_of_bounded_ratio` (also verified here) converts
   `ex ~ c n^α` into `α ≤ 4/3` and `4/3 ≤ α`.

## Ten approaches attempted; outcomes

1. **Open reduction-tree steps (R1.H2, R2.H2, R3.H1, R3.H2).** Audited every
   leaf and the deeper splits at `3/2` and `5/3`. All leaves are the open
   problem in different vocabulary (K33-free min-degree-2 graphs in
   `(3/2,5/3)`, or both sides with degree `≥4` in `(5/3,2)`). No leaf was
   proved; the `R1.H2.R1.H1` disconnected split is already an open PR (#4036)
   and was **not** duplicated.
2. **Side-`≤3` reconstruction / extension.** The MBimrose side-`≤3` package is
   not merged into `OMAReductions`. Instead of re-proving it, this run extended
   the *frontier* with a genuinely new graph: `θ(3,3)` (both sides 4, exponent
   `4/3`), using the merged Wenger `C_6` lower bound and the merged max-cut /
   min-degree lemmas.
3. **Parts.i structural classification (books, rings, joins, cores).** Read
   `scratch/erdos713_check/RESEARCH_LOG.md` and the parts.i reductions. They
   concern the 713(i) *existence* problem, girth 8+ cores, and the Wang–Zhao
   host; the `F`-free charging/`W` tools do not transfer to 713(ii) without the
   side-`≤3` core classification. No new case obtained from them.
4. **Doubling/scale criterion.** Formalized the correct analytic form
   (`exponent_le_of_bounded_ratio`): a bounded ratio `n^a = O(n^b)` forces
   `a ≤ b`. No fixed bipartite `G` with a provable exact `q`-scaling identity
   `ex(qn,G) = q^p ex(n,G)` was found; without such an identity the criterion
   is only a restatement.
5. **Integrality/integer-valuedness.** `ex(n,G)` is integer-valued, but
   `round(c n^α)` is an integer sequence equivalent to `c n^α` for irrational
   `α` (Schildkrote's dead-end note), so no general analytic argument exists.
   A structural input (extremal-graph classification) is unavoidable.
6. **Counterexample search.** Checked the known borderline graphs: `C_8`,
   `K_{4,4}`, `K_{4,7}`, `θ(3,3)`, the Heawood graph. No graph with a proved
   irrational exponent exists. `C_8`'s exponent is not known (upper `5/4`,
   lower `4/3`); `K_{4,4}` is between `5/3` and `7/4`; `K_{4,7}` and
   `θ(3,3)` are the first new rational cases (`7/4` and `4/3`). No disproof.
7. **Disconnected/block decomposition.** The component-split inequality is
   PR #4036 (open, checked elsewhere); the root R1.H1 peel step is merged and
   turns leaves/pendants into `O(n)` error. The exponent is a finite maximum of
   component exponents, but this does not settle connected cores.
8. **Finite-order / large-`n` transition.** The `θ(3,3)` bounds give an exact
   cubic transition (`ex^3 ≤ 8000 n^4`, `n^4 ≤ 16^4 ex^3`). For general `G` no
   gap theorem excluding irrational `α` was found; known exponent intervals
   (`C_8`, `K_{4,4}`) are too wide.
9. **Known exact-extremal families.** Forests (`1`), `C_4` (`3/2`), `C_6`
   (`4/3`, Wenger), `K_{3,3}` (`5/3`, Brown/Füredi), `K_{s,t}` for
   `t > (s-1)!` (`2-1/s`, ARS norm graphs). The first family not already
   formalized in this repo that is reachable with merged tools is `θ(3,3)`;
   this run formalized it. `K_{4,7}` would need the ARS norm-graph
   construction (finite-field norm, K_{4,7}-freeness), which is the next
   concrete larger target but is a substantial independent formalization.
10. **Weakest explicit sublemma.** The weakest missing piece for the target is
    a general upper bound for connected bipartite cores of minimum degree `≥2`
    (equivalently, a classification of extremal graphs in the `(3/2,2)` range).
    This run instead proved the complete exponent theorem for `θ(3,3)`, which
    is a valid new verified special case and a template for the general
    `θ(3,t)` family.

## Exact remaining gap

The unrestricted target is **not proved**. It would follow from any of:

- a proof of R1.H2 (connected min-degree-2 core) in the range `(3/2,2)`, or
- a proof of R2.H2 / R3.H1 / R3.H2, or
- a general theorem that `ex(n,G) = Θ(n^r)` for all bipartite `G` with a
  rational `r`, or
- a counterexample: a fixed bipartite `G` with a proved irrational `α` and
  positive equivalent.

The verified family is all `G` with `C_6 ⊆ G ⊆ θ(3,3)`; it is finite up to
isomorphism (subgraphs of an 8-vertex graph). Generalizing the counting to
`θ(3,t)` for all `t ≥ 3` (an infinite family) is mechanical — replace the
hard-coded 3 by a parameter `t` in `bad`, `L2`, the child bounds
`d-t`, `d-t²`, the path bound `2t(t-1)` and the final
`d(d-t)(d-t²) ≤ 2t(t-1)n`, and use `Fin t` paths in the copy assembly — but
is not done here. `K_{4,7}`/ARS (finite-field norm graph) is the next larger
open formalization target; it would give exponent `7/4` and a family with
both sides at least 4 and unbounded degree.

## Files and reproducibility

- `Theta33Final.lean` — self-contained verified artifact (theorem + proof).
- `Theta33Copy.lean`, `Count.lean`, `Upper.lean`, `Main.lean` — development
  modules (split for iteration).
- `assemble.py` — concatenates the modules into the final file.
- `lean.sh`, `dev.sh`, `sync.ps1` — local build harness against the pinned
  formal-conjectures checkout.
- `stage_lower.sh`, `stage_upper.sh` — stage the two merged `OMAReductions`
  chains used by the proof.

No release, no submission, no change to the lead's proof file. The target
remains open.
