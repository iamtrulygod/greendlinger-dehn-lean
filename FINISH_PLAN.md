# Plan to finish Greendlinger's lemma in this repository (updated 9 Dec 2026: DONE)

**This repository (branch `finish-greendlinger`) is the canonical copy** (the older `-work` copy is superseded). Everything compiles on
Lean 4.37.0-rc1, one file at a time with `lean -o`.

## Done (all with standard axioms only)

1. **Port** to Lean 4.37: two API fixes (`Certificates.lean`, `PairingComponents.lean`).
2. **Bug fix in `ShellRedexData` / `cPrimeSix_shell_gives_cyclicRedex`** (`Shell.lean`). The shell lemma built the redex
   `⟨[], exterior, arcs.flatten, relator, arcs.flatten⟩`, which forced a rotation of `w` to *equal* the relator word,
   so `CurvatureShellProfileProperty` was unsatisfiable for every word of area ≥ 2. Now `ShellRedexData` has a field
   `rest` (the remainder of the rotated boundary after the exterior arc) and the redex is `⟨[], exterior, rest, relator, arcs.flatten⟩`.
3. **Euler inequality with faces**: `PairFoldEuler.lean` (700 lines, written by a Sonnet agent, rechecked):
   `pairFoldFinite_euler : card PairFoldEdgeClass + 1 ≤ card (pairFoldFiniteGraph vertices) + card (Fin balloons.length)`.
4. **Flat corners** (`Curvature.lean`, `VertexLinks.lean`, `DiskMap.lean`): `FaceCorner.flat` (angle 1) for degree-2
   vertices. Curvature is unchanged (a flat corner adds 1 to the angle sum and 1 to the side count), so the pair-fold
   quotient can be used directly with no arc-merging. Circle links may have 2 corners, interval links 1.
5. **Face model** (`CurvatureFace`): the old taxonomy rules were false at cut vertices (a face with arcs b1, u, b2 where b1 and b2
   meet at a cut vertex has 3 arcs and 3 exterior corners but the model demanded ≥ 4). Now:
   * `internal` : `7 ≤ arcCount` (non-flat corners);  * `external` : `2 ≤ FaceCorner.weight corners`
     (`weight = Σ (1 - angle)`, `curvature = 2 - weight`; a cut-vertex corner has angle 0 and weighs 1);
   * `shell i` : `arcCount = i + 1` and `2 ≤ exteriorCount` (a shell may touch the boundary at further vertices).
6. **`Dipole.lean`**: `dipole_cancel : ρ A⁻¹ M A' = 1 → (A (xρ) A⁻¹) M (A' (x⁻¹ρ⁻¹) A'⁻¹) = M`, the group identity behind
   the dipole lemma (two mirror-image faces around a freely-trivial middle can be deleted: area n-2).

7. **Vertex profiles and link-map assembly** (`PairFoldProfile.lean`, 703 lines, agent + rechecked): every vertex has at least two
   edge ends (`pairFoldFinite_exists_two_darts`, from `w` cyclically reduced); `pairFoldVertexLinkProfile`; dart total `= 2 * card E`;
   `cornerFace`; `pairFoldLinkCornerMapData` (type `LinkCornerMapData V E F`, `euler` from `pairFoldFinite_euler`) taking the face
   classification `PairFoldFaceKindData` as input. Both side conditions of `VertexLinkProfile` are true: they follow from
   `corners <= darts` plus the two-edge-ends fact.
8. **Direct mirror-pair exclusion** (`PairFoldPieces.lean`, 933 lines, agent + rechecked): two relator sides matched by one
   cancellation pair cannot be mirror images (`not_mirror_of_sidesCancelled`, via `dipole_cancel` and `area_minimal`), and the
   shared arc is then a piece (`pieceData_of_sidesCancelled`, with the `cyclicPieces` shape).

## Remaining (the single missing hypothesis is still `CurvatureShellProfileProperty`)

C. **Face classification** (produce `PairFoldFaceKindData`): count exposed arcs per face: 0 -> internal (>= 7 arcs from pieces),
   1 -> shell (`arcs = i + 1`, `2 <= ext`), >= 2 -> external (`weight >= 2`).
D'. **Shared edges through stem letters: DONE** (`PairFoldHairs.lean`, 1217 lines, agent + rechecked).
   `MinimalAreaRelatorBoundarySeed.noMirrorSharedEdges : seed.NoMirrorSharedEdges` holds for EVERY minimum-area seed, with no
   extra hypothesis. Method (uniform, no case analysis on hair shapes): re-value the literal positions over the folded edge class of
   the side A (positions carrying the letter `t` get `rho^-1`, the others in the class get `rho`); all cancellation pairs still multiply
   to 1 and survivors are untouched, so the ordered product is still `w` (`FreeReductionShape.prodRange_eq_survivors`); stem copies stay
   inverse, so each balloon block is `S R S^-1`; only the two sides of the pair lie in the class, and mirror makes both blocks trivial;
   deleting them writes `w` as `n - 2` conjugates, contradicting `area_minimal`. The same-balloon case is true as stated
   (torsion-freeness of the free group). `shareEdge_direct_or_stemHair` stays as a harmless extra.
E. **Shell data.** The exposed arc of a shell is a contiguous run of surviving boundary letters (`SurvivingIntervals.lean`); fill
   `ShellRedexData` including `rest`.
F. **Infinite relator sets** (Proposition 105 of the docx: one relator per accepted pair): apply the finite theorem to finite sub-presentations.

Estimate: C 1-2k lines (agent running), E 0.5-1.5k, F small.

## Finished, 9 December 2026

C (face classification), D' (mirror pairs), E (shell data) and the final assembly are done; see the README section "Changes in
this fork" and `AxiomCheck.lean`. The face classification now assumes `CPrimeSixElem` (pieces in the sense of Lyndon and Schupp,
`ElemPiece.lean`), so relators may be proper powers. Main results: `greendlinger_two_parts`, `greendlinger_two_parts_frac`,
`cyclicGreendlinger_of_cPrimeSix`, `cyclicDehnWordProblem_correct_of_cPrimeSix`. The final assembly does not go through
`CurvatureShellProfileProperty`: it uses the pair-fold `LinkCornerMapData` directly and treats area one separately.
Item F (infinite relator sets) is not done here: a word that is 1 in a group with infinitely many relators is a product of
conjugates of finitely many of them, so the finite theorem applies to that finite sub-presentation.
