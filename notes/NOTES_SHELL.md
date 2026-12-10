# NOTES_SHELL (plan item E: shell data, and the final assembly)

Status: DONE (9 December 2026): `PairFoldShellData.lean` (`shell_exterior`), final theorems in `Greendlinger.lean`.

## Design (decided after reading the code)

Goal: for the seed with `hne hcyc hc h2` and every small shell face `f` of
`pairFoldLinkCornerMapData ... (pairFoldFaceKindData ...)`, a `ShellRedexData P w (faces f)`, then the final theorem
(`Greendlinger.lean`): `CyclicallyReducedGreendlingerProperty`, `CyclicGreendlingerProperty`, `cyclicDehnWordProblem_correct`.

IMPORTANT correction to the brief: an exposed relator side is NOT always a surviving letter of the literal boundary at its own
position. Its edge class contains exactly one boundary incidence, but that incidence may be a surviving STEM letter of another balloon
(a "hair"): the side is cancelled against a stem letter whose stem mate survives. So the exposed arc must be matched with the reduced
boundary walk through the quotient graph, not through literal adjacency.

Plan (all in the finite pair-fold graph, no use of `reduceWalkByFoldedPairs`):
* `D k` = the finite dart of the `k`-th surviving boundary occurrence (`hh.mapDart (surv[k], false)`); its label is `w[k]`.
* consecutive survivors compose: `target (D k) = source (D (k+1))`, and cyclically (the letters between consecutive survivors are
  nested cancellation pairs; each pair `(a,c)` gives `vertex a = vertex (c+1)` in the quotient: a segment lemma by strong induction).
* an exposed side `s` has a boundary incidence whose dart is the polygon-forward dart `fwd s`, so `D k = fwd s` for some `k`;
* next exposed side across a FLAT corner (exactly two edge ends `fwd s'` and `rev (fwd s)`): `D (k+1) = fwd s'` because the other
  possibility `D (k+1) = rev (D k)` would make `w` non-reduced (cyclically reduced at the wrap).
* the shell face: exposed run `p, ..., p+L-1` (from `X = {p}`), internal arcs from the non-flat corners after the run.
