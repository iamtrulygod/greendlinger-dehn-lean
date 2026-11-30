# NOTES_CLASSIFY: face classification of the finite pair-fold complex

Status: DONE, with only `hc : CPrimeSix P.relators` and `h2 : 2 ≤ #balloons` as extra hypotheses. Everything builds
(`compile_sc.py`: Curvature, VertexLinks, Shell, DiskMap, PairFoldProfile, PairFoldClassify rebuilt, `errors=0 warnings=0`);
standard axioms only (propext, Classical.choice, Quot.sound); no sorry/native_decide.
Line counts: `PairFoldClassify.lean` 1675, `PairFoldProfile.lean` 1000, `VertexLinks.lean` 221.

Final statement:
`MinimalAreaRelatorBoundarySeed.pairFoldFaceKindData seed hne hcyc hc h2 : seed.PairFoldFaceKindData hne hcyc`
(`hno` is `seed.noMirrorSharedEdges` from PairFoldHairs; `hpure` and `hnl` are gone),
`pairFoldInternalData seed hne hcyc hc h2 f : (face f).kind = .internal → InternalFacePieceData P (face f)` for
`face := (seed.pairFoldLinkCornerMapData hne hcyc (seed.pairFoldFaceKindData hne hcyc hc h2)).faces`.

## The two model changes (M1, M2) done in this round

**M1 (lollipop).** `Curvature.lean`: `CurvatureFace.shell_exteriorCorners : ∀ i, 4 ≤ i → kind = .shell i → 2 ≤ exteriorCount corners`;
`curvature_nonpos_of_not_smallShell` uses it with `hlarge`. `DiskMap.lean` (`FaceClassification.curvatureFace`) and
`PairFoldProfile.lean` (`PairFoldFaceKindData.shell_exteriorCorners`, same shape) adapted. The classification supplies it with
`two_le_exteriorCount_of_shell` (a shell with `4 ≤ i` has `arcCount ≥ 5`); the lollipop face (`a^7 b^7`) is a legitimate `.shell 0`.

**M2 (mixed vertices).** `VertexLinks.lean`: `VertexLinkProfile` now carries the per-corner data:
`corners darts : Nat`, `datum : Fin corners → FaceCorner`, `corners_le_darts`, `angle_ineq : 2 ≤ Σ (datum i).angle + (darts - corners)`.
`VertexLinkKind`, the kind-based `cornerDatum`/`angleSum`/`sum_cornerAngle` are removed; `cornerDatum p i := p.datum i`,
`cornerAngle`, `eulerDefect`, `sum_cornerAngle_add_eulerDefect_ge_two` (= `angle_ineq`) kept, so `LinkCornerMapData` is unchanged.

`PairFoldProfile.lean`: the pair-fold profile is built corner by corner. With `D` edge ends, `C` corners and `z` doubly exposed
corners (`CornerEE`: both adjacent sides have no partner) at a vertex, `cornerDatumOfCounts D C z ee` is
* `D = 2`: flat (so `flat ⇔ D = 2`, unchanged);
* `D = C`: interior `2/C` (circle; here `z = 0`);
* `D = C + 1`: the doubly exposed corner (a single-corner path component of its own) gets `exterior 0`, every other corner
  `exterior (1/(C - z))`;
* `D ≥ C + 2`: `exterior 0`.
(angles are clamped by `FaceCorner.clampExt/clampInt` so no proof is needed in the definition.)
Counting at a vertex, `ee_counting`: `C + z ≤ D`, `z ≤ C`, and `z < C → 2z + 2 ≤ D` (the `2z` edge ends of the doubly exposed corners are
used by no other corner: `cornerEnd_eq_of_ee`; the other corners inject into the remaining ends, and a non-ee corner has two distinct
ends among them). From it `cornerDatumOfCounts_angle_ineq` gives the angle inequality (`z = 1, D = C + 1` forces `C ≥ 3`, so
`1/(C-1) ≤ 1/2`), hence `pairFoldVertexLinkProfile` is a `VertexLinkProfile`. No flaw found in the proposed design: the "rest are
cycles" claim is only used through these counts, which are proved, not assumed.

`PairFoldClassify.lean`: `ExposedCornerPure` is now the THEOREM `exposedCornerPure` (a corner between two exposed sides is flat or
has angle 0, by `cornerDatumOfCounts_ee`). `pairFoldFaceKindData` no longer takes `hpure`, `hnl`, `hno`.

## Statements (namespace `GreendlingerDehn`, prefix `MinimalAreaRelatorBoundarySeed.` omitted)

Stage 1: `flat_edgeStep_mate`, `partner_prev_of_flat`, `partner_of_flat_prev`, `partner_none_iff_prev_of_flat`, `partner_ne_none_of_circle`,
`sideDatum_eq`, `sideDatum_isFlat_iff` (flat iff exactly two edge ends), `sideDatum_isExterior_of_exposed`, `exposedCornerPure`.
Stage 2: `partner_run`, `letter_of_partner`, `rot_take_eq_mirror_take`, `arc_isPiece`, `exists_cyclic_gaps`, `InternalArcData`,
`exists_internalArcData`, `InternalArcData.seven_le`, `seven_le_arcCount_of_internal`, `false_of_allFlat_internal`.
Stages 3-4: `faceKind`, `two_le_exteriorCount`, `two_le_exteriorCount_of_shell`, `card_exposed_le_weight`, `false_of_degenerate`,
`degenerate_of_no_exposed_start`, `card_exposed_start_pos`.
Stage 5: `pairFoldFaceKindData`, `pairFoldInternalFacePieceData`, `pairFoldInternalData`.

## Next steps
Plan items D' (done elsewhere: `noMirrorSharedEdges`), E (shell data `ShellRedexData`) and F (infinite relator sets). The remaining
local input for `CurvatureShellProfileProperty` is now the shell data of the small shells (`shellData`).
