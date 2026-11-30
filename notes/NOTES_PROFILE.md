# NOTES_PROFILE: status of `SmallCancellation/PairFoldProfile.lean`

Status: DONE for items A, B, C, D of FINISH_PLAN.md "Remaining" (the face classification, item C of the
plan, is an input `PairFoldFaceKindData`). One new file, 703 lines, no existing file edited, no sorry, no
axiom, no native_decide; axioms of the main results: propext, Classical.choice, Quot.sound.
Compile: `compile_work.py --only=SmallCancellation.PairFoldProfile` gives `rc=0 errors=0 warnings=0`.
TODO for the owner: add `import SmallCancellation.PairFoldProfile` to `SmallCancellation.lean`.
Imports of the new file: PairFoldEuler, PairFoldLinkComponents, VertexLinks.
Hypotheses used everywhere: `seed : MinimalAreaRelatorBoundarySeed P.relators w`, `hne : w ≠ 1`,
`hcyc : FreeGroup.IsCyclicallyReduced w.toWord` (nothing else; P's relators are cyclically reduced by
`SymmetrizedPresentation`, and `ReducedRelatorBalloonData.boundary_reduced` is used inside the seed).

## Key mathematical point (differs slightly from the brief)

Both side conditions of `VertexLinkProfile` follow from ONE fact, `corners ≤ darts` plus
**every vertex has at least two oriented edge ends** (no leaf vertex):
* defect 0: `darts = corners ≥ 2`;  defect 1: `corners = darts - 1 ≥ 1`.
No component analysis of the link (Euler defect per component) and no looplessness is needed for the
profile. `corners ≤ darts` is the existing `pairFoldCellLinkAt_corner_card_le_dart_card`.
The "no leaf" proof is NOT the brief's argument "the boundary walk visits v" (a vertex need not lie on the
reduced boundary walk). It is: a vertex with a single edge end `d` is the image of a raw position `p` of
the flattened balloon word. If `p` is a cut position between balloons, then `p ~ 0` through the endpoint
joins, so `v` is the base vertex, and the closed reduced boundary walk would leave along `d` and return
along `d⁻¹` (last letter inverse to first: contradicts `hcyc`). Otherwise the two raw darts at `p` map to `d`
and `d` (reversed), so two adjacent letters of one reduced balloon word would be inverse. No counterexample
to the side conditions was found; they are TRUE as stated.

## Statements (all in namespace `GreendlingerDehn`, `MinimalAreaRelatorBoundarySeed.` prefix omitted)

Walk/word lemmas:
* `LabelledWalk.exists_first_dart'`, `LabelledWalk.exists_last_dart'` (first/last dart of a nonempty walk).
* `reducedWord_consecutive_not_inverse'`, `cyclicReducedWord_last_not_inverse_head'` (copies of private lemmas).
* `flatWord bs := (bs.map fun b => b.label.rawWord).flatten`, `flatWord_cons`.
* `flatten_balloons_adjacent_not_inverse bs i h : i + 1 ∉ balloonCutPositions bs → (flatWord bs)[i] ≠ inverseLetter ((flatWord bs)[i+1])`.
* `balloonCut_eqvGen_zero n J bs o : (∀ pair ∈ reducedBalloonEndpointPairs bs, (o+pair.1, o+pair.2) ∈ J) → ∀ c ∈ balloonCutPositions bs, EqvGen (BoundaryVertexJoinGenerator n J) (o+c) o`.

No leaf:
* `pairFoldFinite_exists_two_darts seed hne hcyc v : ∃ e e', source e = v ∧ source e' = v ∧ e ≠ e'` (finite graph).
* `pairFoldVertexLinkDart_two_le seed hne hcyc v : 2 ≤ Fintype.card (seed.PairFoldVertexLinkDart hne v)`.

(A) Profile:
* `VertexLinkProfile.kindOfCounts c d` (circle if `d - c = 0`, interval if `= 1`, else disconnected) and the three iff lemmas
  `kindOfCounts_eq_circle_iff / _interval_iff / _disconnected_iff`.
* `VertexLinkProfile.ofCounts c d (hle : c ≤ d) (h2 : 2 ≤ d) : VertexLinkProfile` (`corners := c`, `darts := d`, `rfl` simp lemmas).
* `pairFoldCornerCount seed hne v`, `pairFoldDartCount seed hne v` (the two `Fintype.card`s, with the explicit instances
  `pairFoldFaceCornerAtVertexFintype`, `pairFoldVertexLinkDartFintype`).
* `pairFoldCornerCount_le_dartCount`, `two_le_pairFoldDartCount seed hne hcyc v`.
* `pairFoldVertexLinkProfile seed hne hcyc v : VertexLinkProfile := ofCounts (cornerCount) (dartCount) ..`.
* `pairFoldVertexLinkProfile_kind_eq_circle_iff` (`dartCount = cornerCount`), `_interval_iff` (`dartCount = cornerCount + 1`),
  `_disconnected_iff` (`cornerCount + 2 ≤ dartCount`).

(B) Dart total:
* `DartGraph.natCard_dart_eq_two_mul_natCard_unorientedClass G (hfree : ∀ d, G.reverse d ≠ d)`.
* `pairFoldGraph_reverse_ne`, `natCard_pairFoldDart_eq_two_mul`, `sum_pairFoldDartCount`,
  `sum_pairFoldDartCount_eq_two_mul seed hne [Fintype V] [Fintype E] : ∑ v, pairFoldDartCount hne v = 2 * Fintype.card seed.PairFoldEdgeClass`.

(C) Corners and faces:
* instance `pairFoldFiniteVertexDecidableEq` (classical `DecidableEq` on the finite vertex type).
* `pairFoldCornerOccurrence seed hne hcyc c : seed.PairFoldFaceCornerAtVertex hne c.1` (via `Fintype.equivFin`),
  `pairFoldCornerFace seed hne hcyc c : Fin seed.boundary.reducedBalloons.length` (the balloon index of the relator side).
* `pairFoldFaceCornerList seed hne hcyc f : List FaceCorner` (exactly the list in `LinkCornerMapData.faceCorners`).
* `pairFoldLinkCornerEquivSide : LinkCorner link ≃ seed.RelatorSideOccurrence`, `pairFoldCornerFace_eq` (rfl),
  `card_pairFoldCornerFace_fiber : card of corners of face f = relator length of balloon f`,
  `length_pairFoldFaceCornerList : (pairFoldFaceCornerList f).length = (reducedBalloons.get f).label.relator.toWord.length`.

(D) Assembly:
* `structure PairFoldFaceKindData seed hne hcyc` with fields `kind : Fin balloons.length → CurvatureFaceKind` and
  `internal_sides`, `external_weight`, `shell_sides`, `shell_exteriorCorners` (stated about `pairFoldFaceCornerList`).
* `pairFoldLinkCornerMapData seed hne hcyc K : LinkCornerMapData seed.pairFoldFiniteGraph.toDartGraph.Vertex seed.PairFoldEdgeClass (Fin seed.boundary.reducedBalloons.length)`
  with `euler := pairFoldFinite_euler`, `darts_total := sum_pairFoldDartCount_eq_two_mul`, `faceCorners := rfl`.
  Then `(...).toLinkCurvatureAccounting` gives the total curvature `≥ 2` ledger.

## Next steps (not done here)
1. Add the import to `SmallCancellation.lean`.
2. Face classification (plan item C): produce a `PairFoldFaceKindData` from the C'(1/6) data. Use `length_pairFoldFaceCornerList`
   (sides of face f = relator length) and `pairFoldVertexLinkProfile_kind_eq_*_iff` for the corner data
   (`cornerDatum`: flat for a circle with 2 corners / interval with 1 corner, interior `2/n`, exterior `1/n`, 0 for disconnected).
3. Plan items D (pieces from minimality), E (shell data), F (infinite relator sets) are untouched.

> UPDATE (face classification round): the kind-based `VertexLinkProfile` described below was replaced by a profile carrying
> per-corner data (`datum`, `angle_ineq`); `ofCounts`, `kindOfCounts` and the `kind` iff lemmas are gone. See `NOTES_CLASSIFY.md`.

