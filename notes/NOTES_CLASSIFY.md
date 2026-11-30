# NOTES_CLASSIFY: face classification of the finite pair-fold complex

File: `SmallCancellation/PairFoldClassify.lean` (new, 1668 lines, no existing file edited, no sorry/axiom/native_decide;
standard axioms only). `compile_sc.py --only=SmallCancellation.PairFoldClassify`: `rc=0 errors=0 warnings=0`.
TODO for the owner: add `import SmallCancellation.PairFoldClassify` to `SmallCancellation.lean`.
Imports: PairFoldProfile, PairFoldPieces, Shell, Mathlib.Data.Finset.Sort.

## Status

Stages 1 (local structure, homogeneity, lockstep), 2 (internal faces, pieces, `7 <= arcCount`, `InternalFacePieceData`),
3 (shells) and 4 (external faces) and 5 (assembly `pairFoldFaceKindData`) are PROVED, under the extra hypotheses listed below.
Two configurations make the classification false or unprovable as the model is stated now (P1, P2); they are isolated as
explicit hypotheses (`NoLollipopFace`, `ExposedCornerPure`) so everything else is unconditional.

## P1: lollipop faces falsify `shell_exteriorCorners` (needs a model change)

`P = <a, b | a^7, b^7>`, `w = a^7 b^7` (cyclically reduced, area 2, C'(1/6)). The complex is two 7-gons sharing one vertex `v`.
Each face has all sides exposed, six flat corners and ONE non-flat corner (at `v`: 4 edge ends, 2 corners, disconnected link,
datum `exterior 0`). So `arcCount = 1`, `exteriorCount = 1`, `weight = 1`: not internal, not external (`weight < 2`), and
`shell 0` needs `2 <= exteriorCount`: false. It is a genuine small shell (exposed arc = whole relator).
Fix (3 lines): `Curvature.lean`: `shell_exteriorCorners : ∀ i, 4 ≤ i → kind = .shell i → 2 ≤ FaceCorner.exteriorCount corners`;
line 359 use `f.shell_exteriorCorners i hlarge hk`; adjust `DiskMap.lean` (265, 283-285) and `PairFoldProfile.lean` (631, 649).
After the change `NoLollipopFace` is no longer needed: `two_le_exteriorCount_of_shell : faceKind f = .shell i → 4 ≤ i → 2 ≤ exteriorCount`
is proved here (a shell with `4 <= i` has `arcCount >= 5`).

## P2: external faces need `ExposedCornerPure` (planarity-type input)

`ExposedCornerPure : ∀ s, partner? s = none → partner? (prev s) = none → (sideDatum s).isFlat ∨ (sideDatum s).angle = 0`
(a corner between two exposed sides is flat or sits at a disconnected link). It is true in a planar diagram but not implied by
anything proved: the profile numbers also allow an interval link (angle `1/c`, `c >= 3`) at such a vertex, whose other link
components are then cycles (a closed ring of faces around a boundary vertex). With it a face with two exposed arcs could have
weight `4/3 < 2`. All other claims about end corners of exposed arcs are proved without it (they are `exterior`, angle `<= 1/2`).
Proving `ExposedCornerPure` for the pair-fold quotient (no vertex has both a cycle component and a path component in its link)
is a new item for the plan (a planarity statement for the quotient of the non-crossing cancellation structure).

## Other things that turned out different from the brief

* The "area one" case must be excluded separately for a face with ALL corners flat and ALL sides exposed (`false_of_degenerate`,
  uses connectivity `pairFoldFiniteVertex_reachable` and `2 <= #balloons`); an all-flat internal face is excluded by C'(1/6).
* The count of exposed arcs and the end-corner accounting need no explicit arcs: `#(exposed arc starts) = #(exposed arc ends)`
  by cyclic reindexing (`card_exposed_start_eq_card_exposed_end`), and `weight >= #exposed arcs` (`card_exposed_le_weight`).
* A corner is flat iff its vertex has exactly two edge ends (`sideDatum_isFlat_iff`).

## Statements (namespace `GreendlingerDehn`, prefix `MinimalAreaRelatorBoundarySeed.` omitted)

Stage 1 (flat vertices):
* `flat_edgeStep_mate` (germ level), `partner_prev_of_flat : dartCount (sideVertex s) = 2 → partner? s = some t → partner? (prev s) = some (next t)`,
  `partner_of_flat_prev` (converse, `partner? s = some (prev t)`), `partner_none_iff_prev_of_flat` (homogeneity at a flat corner),
  `partner_ne_none_of_circle` (circle links have no exposed germ), `sideDatum_isExterior_of_exposed`.
Stage 2 (internal faces, needs `hno : NoMirrorSharedEdges`, `hc : CPrimeSix`):
* `partner_run` (lockstep along flat corners), `letter_of_partner`, `rot_take_eq_mirror_take`, `arc_isPiece : IsPiece P.relators ((rotFrom (sideRel f) a).take len)`,
  `exists_cyclic_gaps` (gap decomposition of a cyclic word), `InternalArcData`, `internalArcData`, `exists_internalArcData`,
  `InternalArcData.seven_le`, `seven_le_arcCount_of_internal : (∀ j, partner? ⟨f,j⟩ ≠ none) → 7 ≤ arcCount (pairFoldFaceCornerList f)`.
Stages 3-4:
* `faceKind` (internal / shell (arcCount-1) / external), `two_le_exteriorCount`, `card_exposed_le_weight` (needs `ExposedCornerPure`),
  `false_of_degenerate`, `degenerate_of_no_exposed_start`, `card_exposed_start_pos`.
Stage 5:
* `pairFoldFaceKindData seed hne hcyc hc hno hpure h2 hnl : seed.PairFoldFaceKindData hne hcyc` (hypotheses `hc : CPrimeSix P.relators`,
  `hno : NoMirrorSharedEdges`, `hpure : ExposedCornerPure`, `h2 : 2 ≤ #balloons`, `hnl : NoLollipopFace`),
* `pairFoldInternalFacePieceData` and `pairFoldInternalData : ∀ f, (faces f).kind = .internal → InternalFacePieceData P (faces f)` for
  `pairFoldLinkCornerMapData ... (pairFoldFaceKindData ...)`.

## Next steps
1. Apply the P1 model change (then drop `hnl`, using `two_le_exteriorCount_of_shell`).
2. Prove `ExposedCornerPure` (planarity of the link of the quotient) or refine the angle assignment per link component.
3. `hno` in general (hairs), plan items E and F.
