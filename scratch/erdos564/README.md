# Erdos 564 deep-attack artifacts

These files are a research record, not a submission of the target.  The target
file `proofs/Erdos564.erdos_564.lean` is untouched and still contains the
lead's `sorry`.

## Checked Lean files

* `Erdos564LCA.lean`
  * `tournament_lca_mono`: for every tournament `G` on `d` levels and every
    colour `b`, the two-colour LCA colouring on `2^d` binary vertices has a
    `b`-monochromatic set of size `d + 1`.
  * `tournament_lca_no_mono_free`: no `b`-mono `n`-set implies `d + 1 < n`.
  * `symmetric_lca_subcube`: a monochromatic clique on the levels gives a
    monochromatic subcube of size `2^t`.
* `Erdos564Switch.lean`
  * `avoid_by_surjective_tests`: the simultaneous-avoidance step of the
    pair-switch reduction.

Compile from the worktree root (the file path must be absolute because the
wrapper changes into the formal-conjectures checkout):

```
.\.oma\lean.cmd "C:\Users\kalfa\source\repos\.worktrees\erdos564-deep\scratch\erdos564\Erdos564LCA.lean"
.\.oma\lean.cmd "C:\Users\kalfa\source\repos\.worktrees\erdos564-deep\scratch\erdos564\Erdos564Switch.lean"
```

Expected: exit code 0 and no output.  Lean 4.33.1, Mathlib pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## SAT scripts

The scripts use `pysat` (Glucose3).  They search for a pair colouring
`G : Fin d -> Fin d -> Bool` whose LCA colouring on `2^d` vertices has no
monochromatic `k`-set.

* `sat_general_d5.py 5 6`: SAT, max mono 5 on 32 vertices.
* `sat_general_d5.py 5 5`: SAT, symmetric witness, max mono 4 on 32 vertices.
* `sat_general_zero.py 6 5`: UNSAT, every `G` on 6 levels has a mono 5-set on
  64 vertices.
* `sat_general_zero.py 6 6`: SAT, max mono 5 on 64 vertices; the witness is in
  `REPORT.md` and is the universal-vertex extension of the 5-level witness.

`tournament_lca.py` contains the basic LCA colouring and SAT helpers;
`explicit_tournament.py` checks the explicit `d+1` tournament construction;
`symmetric_lca.py` and `sym_exhaustive5.py` test the symmetric subfamily.
`cegis_lca.py d k limit seed` is a lazy-constraint search for a mixed `G`
(found a `d=6, k=6` witness in 466 iterations with seed 0 and 80 with seed 1).
`cyclic_search.py d k` exhausts the cyclic subfamily `G(u,v)=f((v-u) mod d)`;
it has no good member at `d=7, k=6`.

## Report

`REPORT.md` is the full map: existing reductions, the checked no-goes, the
finite SAT boundary, the exact open input R2.H2, and the approach ledger.
