import SmallCancellation.PairFoldProfile
import SmallCancellation.PairFoldPieces
import SmallCancellation.PairFoldHairs
import SmallCancellation.Shell
import SmallCancellation.ElemPiece
import Mathlib.Data.Finset.Sort

/-!
# Face classification of the finite pair-fold complex

Stage 1: local structure at flat vertices (vertices with exactly two edge ends): arcs of a face
are homogeneous (exposed or internal) and their partners run in lockstep.
-/

namespace GreendlingerDehn

section Local

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The vertex at the corner before a side (the source germ of the polygon side). -/
noncomputable abbrev MinimalAreaRelatorBoundarySeed.sideVertex
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence) : seed.pairFoldFiniteGraph.toDartGraph.Vertex :=
  seed.pairFoldFaceGermVertex hne (s, false)

/-- At a vertex with exactly two edge ends, a folded-edge step between two germs is carried by
the polygon-corner involution to a folded-edge step between the mates (in reversed order). -/
theorem MinimalAreaRelatorBoundarySeed.flat_edgeStep_mate
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (hcard : seed.pairFoldDartCount hne v = 2)
    (a a' : seed.PairFoldFaceGermsAtVertex hne v)
    (h : seed.PairFoldFaceEdgeStepAtVertex hne a a') :
    seed.PairFoldFaceEdgeStepAtVertex hne (seed.pairFoldFaceCornerMateAtVertex hne a')
      (seed.pairFoldFaceCornerMateAtVertex hne a) := by
  have hout : seed.pairFoldFaceGermOutDart hne a = seed.pairFoldFaceGermOutDart hne a' :=
    seed.pairFoldFaceGermOutDart_eq_of_edgeStep hne a a' h
  have h1 := seed.pairFoldFaceGermOutDart_ne_cornerMate hne a
  have h2 := seed.pairFoldFaceGermOutDart_ne_cornerMate hne a'
  have hcard' : Fintype.card (seed.PairFoldVertexLinkDart hne v) = 2 := hcard
  have h3 : seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne a') =
      seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne a) := by
    by_contra hne3
    have := Fintype.two_lt_card_iff.mpr
      ⟨seed.pairFoldFaceGermOutDart hne a,
        seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne a),
        seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne a'),
        h1, fun hh => h2 (hout.symm.trans hh), fun hh => hne3 hh.symm⟩
    omega
  rcases (seed.pairFoldFaceGermOutDart_eq_iff hne _ _).mp h3 with heq | hstep
  · exfalso
    have : a' = a := by
      have := congrArg (seed.pairFoldFaceCornerMateAtVertex hne) heq
      rwa [seed.pairFoldFaceCornerMateAtVertex_involutive,
        seed.pairFoldFaceCornerMateAtVertex_involutive] at this
    exact h.1.1 (congrArg (fun g => g.1.1) this.symm)
  · exact hstep

/-- At a vertex with two edge ends, a partner of a side forces the partner of the previous side
(lockstep): `partner (prev s) = next (partner s)`. -/
theorem MinimalAreaRelatorBoundarySeed.partner_prev_of_flat
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence)
    (hf : seed.pairFoldDartCount hne (seed.sideVertex hne s) = 2)
    {t : seed.RelatorSideOccurrence} (h : seed.pairFoldFaceSidePartner? s = some t) :
    seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev s) =
      some (seed.pairFoldFaceSideNext t) := by
  have hshare := seed.pairFoldFaceSidePartner?_spec s t h
  have hstep : seed.PairFoldFaceEdgeStep (s, false) (t, true) := ⟨hshare, by simp⟩
  have hv : seed.pairFoldFaceGermVertex hne (t, true) = seed.sideVertex hne s :=
    (seed.pairFoldFaceEdgeStep_vertex_eq hne hstep).symm
  let a : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne s) := ⟨(s, false), rfl⟩
  let a' : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne s) := ⟨(t, true), hv⟩
  have h2 := seed.flat_edgeStep_mate hne hf a a' hstep
  have hshare' : seed.PairFoldFaceSidesShareEdge (seed.pairFoldFaceSideNext t)
      (seed.pairFoldFaceSidePrev s) := h2.1
  exact seed.pairFoldFaceSidePartner?_of_shareEdge _ _
    (seed.pairFoldFaceSidesShareEdge_symm hshare')

/-- The converse lockstep: `partner s = prev (partner (prev s))`. -/
theorem MinimalAreaRelatorBoundarySeed.partner_of_flat_prev
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence)
    (hf : seed.pairFoldDartCount hne (seed.sideVertex hne s) = 2)
    {t : seed.RelatorSideOccurrence}
    (h : seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev s) = some t) :
    seed.pairFoldFaceSidePartner? s = some (seed.pairFoldFaceSidePrev t) := by
  have hshare := seed.pairFoldFaceSidePartner?_spec _ t h
  have hstep : seed.PairFoldFaceEdgeStep (seed.pairFoldFaceSidePrev s, true) (t, false) :=
    ⟨hshare, by simp⟩
  have hvs : seed.pairFoldFaceGermVertex hne (seed.pairFoldFaceSidePrev s, true) =
      seed.sideVertex hne s := by
    have := seed.pairFoldFaceCornerMate_vertex hne (s, false)
    simpa [MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate] using this
  have hv : seed.pairFoldFaceGermVertex hne (t, false) = seed.sideVertex hne s :=
    (seed.pairFoldFaceEdgeStep_vertex_eq hne hstep).symm.trans hvs
  let a : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne s) :=
    ⟨(seed.pairFoldFaceSidePrev s, true), hvs⟩
  let a' : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne s) := ⟨(t, false), hv⟩
  have h2 := seed.flat_edgeStep_mate hne hf a a' hstep
  have hshare' : seed.PairFoldFaceSidesShareEdge (seed.pairFoldFaceSidePrev t)
      (seed.pairFoldFaceSideNext (seed.pairFoldFaceSidePrev s)) := h2.1
  have hnp : seed.pairFoldFaceSideNext (seed.pairFoldFaceSidePrev s) = s := by
    simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceSideNext,
      MinimalAreaRelatorBoundarySeed.pairFoldFaceSidePrev]
  rw [hnp] at hshare'
  exact seed.pairFoldFaceSidePartner?_of_shareEdge _ _
    (seed.pairFoldFaceSidesShareEdge_symm hshare')

/-! ### Corner data: flat, exterior, angle -/

/-- A flat corner. -/
def FaceCorner.isFlat : FaceCorner → Bool
  | .flat => true
  | _ => false

/-- An exterior corner. -/
def FaceCorner.isExterior : FaceCorner → Bool
  | .exterior _ _ => true
  | _ => false

@[simp] theorem FaceCorner.isFlat_flat : FaceCorner.flat.isFlat = true := rfl
@[simp] theorem FaceCorner.isFlat_exterior (a : ℚ) (h : a ≤ 1 / 2) :
    (FaceCorner.exterior a h).isFlat = false := rfl
@[simp] theorem FaceCorner.isFlat_interior (a : ℚ) (h : a ≤ 2 / 3) :
    (FaceCorner.interior a h).isFlat = false := rfl
@[simp] theorem FaceCorner.isExterior_flat : FaceCorner.flat.isExterior = false := rfl
@[simp] theorem FaceCorner.isExterior_exterior (a : ℚ) (h : a ≤ 1 / 2) :
    (FaceCorner.exterior a h).isExterior = true := rfl
@[simp] theorem FaceCorner.isExterior_interior (a : ℚ) (h : a ≤ 2 / 3) :
    (FaceCorner.interior a h).isExterior = false := rfl

theorem FaceCorner.angle_le_half_of_isExterior (c : FaceCorner) (h : c.isExterior = true) :
    c.angle ≤ 1 / 2 := by
  cases c with
  | exterior a ha => exact ha
  | interior a ha => simp [FaceCorner.isExterior] at h
  | flat => simp [FaceCorner.isExterior] at h

theorem FaceCorner.arcCount_eq_sum (L : List FaceCorner) :
    FaceCorner.arcCount L = (L.map fun c => if c.isFlat then 0 else 1).sum := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
      unfold FaceCorner.arcCount at ih ⊢
      cases c <;> simp [FaceCorner.exteriorCount, FaceCorner.interiorCount] <;> omega

theorem FaceCorner.exteriorCount_eq_sum (L : List FaceCorner) :
    FaceCorner.exteriorCount L = (L.map fun c => if c.isExterior then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
      cases c <;> simp [FaceCorner.exteriorCount, ih, Nat.add_comm]

theorem FaceCorner.weight_eq_sum (L : List FaceCorner) :
    FaceCorner.weight L = (L.map fun c => 1 - c.angle).sum := by
  induction L with
  | nil => rfl
  | cons c cs ih => simp [FaceCorner.weight, ih]

theorem FaceCorner.isFlat_eq_true_iff (c : FaceCorner) : c.isFlat = true ↔ c = .flat := by
  cases c <;> simp

theorem cornerDatumOfCounts_isExterior (D C z : Nat) (ee : Bool) (h2 : D ≠ 2) (h : D ≠ C) :
    (cornerDatumOfCounts D C z ee).isExterior = true := by
  by_cases h1 : D = C + 1
  · cases ee
    · rw [cdc_ne D C z h2 h h1]; rfl
    · rw [cdc_ee D C z h2 h h1]; rfl
  · rw [cdc_big D C z ee h2 h h1]; rfl

/-! ### The datum of the corner before a side -/

/-- The corner datum of the corner before the side `s`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.sideDatum
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (s : seed.RelatorSideOccurrence) : FaceCorner :=
  let c := (seed.pairFoldLinkCornerEquivSide hne hcyc).symm s
  (seed.pairFoldVertexLinkProfile hne hcyc c.1).cornerDatum c.2

theorem MinimalAreaRelatorBoundarySeed.sideDatum_eq
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (s : seed.RelatorSideOccurrence) :
    seed.sideDatum hne hcyc s =
      seed.vertexCornerDatum hne (seed.sideVertex hne s) ⟨s, rfl⟩ := by
  unfold MinimalAreaRelatorBoundarySeed.sideDatum
  show seed.vertexCornerDatum hne (seed.sideVertex hne s)
    ((@Fintype.equivFin _ (seed.pairFoldFaceCornerAtVertexFintype hne
      (seed.sideVertex hne s))).symm
      ((@Fintype.equivFin _ (seed.pairFoldFaceCornerAtVertexFintype hne
      (seed.sideVertex hne s))) ⟨s, rfl⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem MinimalAreaRelatorBoundarySeed.sideDatum_isFlat_iff
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (s : seed.RelatorSideOccurrence) :
    (seed.sideDatum hne hcyc s).isFlat = true ↔
      seed.pairFoldDartCount hne (seed.sideVertex hne s) = 2 := by
  rw [seed.sideDatum_eq, FaceCorner.isFlat_eq_true_iff]
  unfold MinimalAreaRelatorBoundarySeed.vertexCornerDatum
  exact cornerDatumOfCounts_eq_flat_iff _ _ _ _

theorem MinimalAreaRelatorBoundarySeed.sideDatum_isExterior
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (s : seed.RelatorSideOccurrence)
    (hk : seed.pairFoldDartCount hne (seed.sideVertex hne s) ≠
      seed.pairFoldCornerCount hne (seed.sideVertex hne s))
    (hd : seed.pairFoldDartCount hne (seed.sideVertex hne s) ≠ 2) :
    (seed.sideDatum hne hcyc s).isExterior = true := by
  rw [seed.sideDatum_eq]
  unfold MinimalAreaRelatorBoundarySeed.vertexCornerDatum
  exact cornerDatumOfCounts_isExterior _ _ _ _ hd hk

/-! ### Circle vertices have no exposed germs -/

/-- At a vertex whose link is a circle (`darts = corners`), every side at a corner has a partner,
on both sides of the corner. -/
theorem MinimalAreaRelatorBoundarySeed.partner_ne_none_of_circle
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence)
    (hcirc : seed.pairFoldDartCount hne (seed.sideVertex hne s) =
      seed.pairFoldCornerCount hne (seed.sideVertex hne s)) :
    seed.pairFoldFaceSidePartner? s ≠ none ∧
      seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev s) ≠ none := by
  classical
  set v := seed.sideVertex hne s with hv
  let g : seed.PairFoldFaceCornerAtVertex hne v → seed.PairFoldFaceGermsAtVertex hne v :=
    fun c => ⟨(c.1, false), c.2⟩
  let φ : seed.PairFoldFaceCornerAtVertex hne v → seed.PairFoldVertexLinkDart hne v :=
    fun c => seed.pairFoldFaceGermOutDart hne (g c)
  let ψ : seed.PairFoldFaceCornerAtVertex hne v → seed.PairFoldVertexLinkDart hne v :=
    fun c => seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne (g c))
  have hg : Function.Injective g := by
    intro c c' h
    exact Subtype.ext (congrArg (fun x => x.1.1) h)
  have hφ : Function.Injective φ := by
    intro c c' h
    rcases (seed.pairFoldFaceGermOutDart_eq_iff hne _ _).mp h with h1 | h1
    · exact hg h1
    · exact absurd rfl h1.2
  have hψ : Function.Injective ψ := by
    intro c c' h
    rcases (seed.pairFoldFaceGermOutDart_eq_iff hne _ _).mp h with h1 | h1
    · apply hg
      have := congrArg (seed.pairFoldFaceCornerMateAtVertex hne) h1
      rwa [seed.pairFoldFaceCornerMateAtVertex_involutive,
        seed.pairFoldFaceCornerMateAtVertex_involutive] at this
    · exact absurd rfl h1.2
  have hcard : Fintype.card (seed.PairFoldFaceCornerAtVertex hne v) =
      Fintype.card (seed.PairFoldVertexLinkDart hne v) := hcirc.symm
  have hφs : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, hcard⟩).2
  have hψs : Function.Surjective ψ :=
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ, hcard⟩).2
  constructor
  · intro hnone
    obtain ⟨c, hc⟩ := hψs (seed.pairFoldFaceGermOutDart hne (g ⟨s, rfl⟩))
    rcases (seed.pairFoldFaceGermOutDart_eq_iff hne _ _).mp hc with h1 | h1
    · have := congrArg (fun x => x.1.2) h1
      simp [g, MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMateAtVertex,
        MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate] at this
    · have hs := seed.pairFoldFaceEdgeMate?_of_edgeStep _ _ h1
      have hsh : seed.PairFoldFaceSidesShareEdge s
          (seed.pairFoldFaceSidePrev c.1) := by
        have := h1.1
        exact seed.pairFoldFaceSidesShareEdge_symm this
      rw [seed.pairFoldFaceSidePartner?_of_shareEdge _ _ hsh] at hnone
      exact absurd hnone (by simp)
  · intro hnone
    obtain ⟨c, hc⟩ := hφs (seed.pairFoldFaceGermOutDart hne
      (seed.pairFoldFaceCornerMateAtVertex hne (g ⟨s, rfl⟩)))
    rcases (seed.pairFoldFaceGermOutDart_eq_iff hne _ _).mp hc with h1 | h1
    · have := congrArg (fun x => x.1.2) h1
      simp [g, MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMateAtVertex,
        MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate] at this
    · have hsh : seed.PairFoldFaceSidesShareEdge (seed.pairFoldFaceSidePrev s) c.1 :=
        seed.pairFoldFaceSidesShareEdge_symm h1.1
      rw [seed.pairFoldFaceSidePartner?_of_shareEdge _ _ hsh] at hnone
      exact absurd hnone (by simp)

/-- Homogeneity at a flat corner: the two sides next to a corner at a vertex with two edge ends
are both exposed or both have a partner. -/
theorem MinimalAreaRelatorBoundarySeed.partner_none_iff_prev_of_flat
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence)
    (hf : seed.pairFoldDartCount hne (seed.sideVertex hne s) = 2) :
    seed.pairFoldFaceSidePartner? s = none ↔
      seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev s) = none := by
  constructor
  · intro h
    cases h' : seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev s) with
    | none => rfl
    | some t =>
        rw [seed.partner_of_flat_prev hne s hf h'] at h
        exact absurd h (by simp)
  · intro h
    cases h' : seed.pairFoldFaceSidePartner? s with
    | none => rfl
    | some t =>
        rw [seed.partner_prev_of_flat hne s hf h'] at h
        exact absurd h (by simp)

/-- A corner next to an exposed side is exterior unless it is flat. -/
theorem MinimalAreaRelatorBoundarySeed.sideDatum_isExterior_of_exposed
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (s : seed.RelatorSideOccurrence)
    (hexp : seed.pairFoldFaceSidePartner? s = none ∨
      seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev s) = none)
    (hnf : (seed.sideDatum hne hcyc s).isFlat = false) :
    (seed.sideDatum hne hcyc s).isExterior = true := by
  apply seed.sideDatum_isExterior hne hcyc s
  · intro hk
    obtain ⟨h1, h2⟩ := seed.partner_ne_none_of_circle hne s hk
    rcases hexp with h | h
    · exact h1 h
    · exact h2 h
  · intro hd
    have := (seed.sideDatum_isFlat_iff hne hcyc s).mpr hd
    rw [hnf] at this
    exact absurd this (by simp)

/-! ### Corner lists as sums over the sides of a face -/

/-- Any additive statistic of the corner list of a face is the sum over the sides of the face of
the statistic of the corner datum before each side. -/
theorem MinimalAreaRelatorBoundarySeed.cornerList_sum
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) {β : Type*} [AddCommMonoid β]
    (g : FaceCorner → β) (f : Fin seed.boundary.reducedBalloons.length) :
    ((seed.pairFoldFaceCornerList hne hcyc f).map g).sum =
      ∑ j : Fin (seed.sideRel f).length, g (seed.sideDatum hne hcyc ⟨f, j⟩) := by
  classical
  unfold MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerList
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_filter]
  let e := seed.pairFoldLinkCornerEquivSide hne hcyc
  have h1 : (∑ c : LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc),
      if seed.pairFoldCornerFace hne hcyc c = f then
        (g ∘ fun c => (seed.pairFoldVertexLinkProfile hne hcyc c.1).cornerDatum c.2) c else 0) =
      ∑ s : seed.RelatorSideOccurrence,
        if s.1 = f then g (seed.sideDatum hne hcyc s) else 0 := by
    apply Fintype.sum_equiv e
    intro c
    have hf : seed.pairFoldCornerFace hne hcyc c = (e c).1 := rfl
    have hd : (seed.pairFoldVertexLinkProfile hne hcyc c.1).cornerDatum c.2 =
        seed.sideDatum hne hcyc (e c) := by
      unfold MinimalAreaRelatorBoundarySeed.sideDatum
      simp only [e]
      rw [Equiv.symm_apply_apply]
    simp only [Function.comp, hf, hd]
  rw [h1, Fintype.sum_sigma]
  simp
  rfl

theorem MinimalAreaRelatorBoundarySeed.arcCount_cornerList
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) =
      ∑ j : Fin (seed.sideRel f).length,
        if (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat then 0 else 1 := by
  rw [FaceCorner.arcCount_eq_sum]
  exact seed.cornerList_sum hne hcyc (fun c => if c.isFlat then 0 else 1) f

theorem MinimalAreaRelatorBoundarySeed.exteriorCount_cornerList
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    FaceCorner.exteriorCount (seed.pairFoldFaceCornerList hne hcyc f) =
      ∑ j : Fin (seed.sideRel f).length,
        if (seed.sideDatum hne hcyc ⟨f, j⟩).isExterior then 1 else 0 := by
  rw [FaceCorner.exteriorCount_eq_sum]
  exact seed.cornerList_sum hne hcyc (fun c => if c.isExterior then 1 else 0) f

theorem MinimalAreaRelatorBoundarySeed.weight_cornerList
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    FaceCorner.weight (seed.pairFoldFaceCornerList hne hcyc f) =
      ∑ j : Fin (seed.sideRel f).length, (1 - (seed.sideDatum hne hcyc ⟨f, j⟩).angle) := by
  rw [FaceCorner.weight_eq_sum]
  exact seed.cornerList_sum hne hcyc (fun c => 1 - c.angle) f

/-! ### Cyclic indexing of the sides of a face -/

theorem succ_mod_eq' (j n : Nat) (hn : 0 < n) :
    (j + 1) % n = if j % n + 1 < n then j % n + 1 else 0 := by
  have hj := Nat.div_add_mod j n
  have hlt := Nat.mod_lt j hn
  set r := j % n
  set q := j / n
  have hjq : j + 1 = n * q + (r + 1) := by omega
  rw [hjq, Nat.mul_add_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : r + 1 = n := by omega
    rw [this, Nat.mod_self]

theorem MinimalAreaRelatorBoundarySeed.sideRel_length_pos
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) : 0 < (seed.sideRel f).length := by
  apply List.length_pos_of_ne_nil
  intro h
  exact P.nontrivial _ (seed.boundary.reducedBalloons.get f).label.relator_mem
    (FreeGroup.toWord_eq_nil_iff.mp h)

/-- The side of face `f` at cyclic position `j`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.sideAt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Nat) : seed.RelatorSideOccurrence :=
  ⟨f, ⟨j % (seed.sideRel f).length, Nat.mod_lt _ (seed.sideRel_length_pos f)⟩⟩

theorem MinimalAreaRelatorBoundarySeed.sideAt_next
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Nat) :
    seed.pairFoldFaceSideNext (seed.sideAt f j) = seed.sideAt f (j + 1) := by
  have hn := seed.sideRel_length_pos f
  unfold MinimalAreaRelatorBoundarySeed.sideAt MinimalAreaRelatorBoundarySeed.pairFoldFaceSideNext
  congr 1
  apply Fin.ext
  simp only [cyclicNextFin]
  rw [succ_mod_eq' _ _ hn]
  split_ifs <;> rfl

theorem MinimalAreaRelatorBoundarySeed.sideAt_prev_succ
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Nat) :
    seed.pairFoldFaceSidePrev (seed.sideAt f (j + 1)) = seed.sideAt f j := by
  rw [← seed.sideAt_next f j]
  simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceSideNext,
    MinimalAreaRelatorBoundarySeed.pairFoldFaceSidePrev]

theorem MinimalAreaRelatorBoundarySeed.sideAt_add_length
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Nat) :
    seed.sideAt f (j + (seed.sideRel f).length) = seed.sideAt f j := by
  unfold MinimalAreaRelatorBoundarySeed.sideAt
  simp

theorem MinimalAreaRelatorBoundarySeed.sideAt_prev
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Nat) :
    seed.pairFoldFaceSidePrev (seed.sideAt f j) =
      seed.sideAt f (j + ((seed.sideRel f).length - 1)) := by
  have hn := seed.sideRel_length_pos f
  have h := seed.sideAt_prev_succ f (j + ((seed.sideRel f).length - 1))
  have e : j + ((seed.sideRel f).length - 1) + 1 = j + (seed.sideRel f).length := by omega
  rw [e, seed.sideAt_add_length] at h
  exact h

theorem MinimalAreaRelatorBoundarySeed.sideAt_of_lt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Fin (seed.sideRel f).length) :
    seed.sideAt f j.val = ⟨f, j⟩ := by
  unfold MinimalAreaRelatorBoundarySeed.sideAt
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt j.2)

/-- A side has at most one partner. -/
theorem MinimalAreaRelatorBoundarySeed.partner_inj
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {s s' t : seed.RelatorSideOccurrence}
    (h : seed.pairFoldFaceSidePartner? s = some t)
    (h' : seed.pairFoldFaceSidePartner? s' = some t) : s = s' := by
  have h1 := seed.pairFoldFaceSidePartner?_of_shareEdge t s
    (seed.pairFoldFaceSidesShareEdge_symm (seed.pairFoldFaceSidePartner?_spec s t h))
  have h2 := seed.pairFoldFaceSidePartner?_of_shareEdge t s'
    (seed.pairFoldFaceSidesShareEdge_symm (seed.pairFoldFaceSidePartner?_spec s' t h'))
  rw [h1] at h2
  exact Option.some.inj h2

end Local

/-! ### Word-level lemmas: letters of a rotation and of a mirror reading -/

section Words

variable {β : Type*}

theorem rotFrom_eq_rotate (rel : Word β) (a : Nat) (ha : a < rel.length) :
    rotFrom rel a = rel.rotate a :=
  (List.rotate_eq_drop_append_take ha.le).symm

theorem rotFrom_length (rel : Word β) (a : Nat) (ha : a < rel.length) :
    (rotFrom rel a).length = rel.length := by
  rw [rotFrom_eq_rotate rel a ha, List.length_rotate]

theorem rotFrom_getElem (rel : Word β) (a : Nat) (ha : a < rel.length) (k : Nat)
    (hk : k < (rotFrom rel a).length) :
    (rotFrom rel a)[k] = rel[(k + a) % rel.length]'(Nat.mod_lt _ (by omega)) := by
  rw [List.getElem_of_eq (rotFrom_eq_rotate rel a ha) hk, List.getElem_rotate]

theorem mirrorFrom_length (rel : Word β) (b : Nat) :
    (mirrorFrom rel b).length = rel.length := by
  have h : (rel.drop (b + 1) ++ rel.take (b + 1)).length = rel.length := by
    simp only [List.length_append, List.length_drop, List.length_take]
    omega
  show (FreeGroup.invRev (rel.drop (b + 1) ++ rel.take (b + 1))).length = _
  rw [FreeGroup.invRev_length]
  exact h

theorem invRev_getElem' (l : List (β × Bool)) (k : Nat) (hk : k < (FreeGroup.invRev l).length) :
    (FreeGroup.invRev l)[k] =
      inverseLetter (l[l.length - 1 - k]'(by rw [FreeGroup.invRev_length] at hk; omega)) := by
  have hk2 : k < (List.map (fun g : β × Bool => (g.1, !g.2)) l).reverse.length := hk
  show (List.map (fun g : β × Bool => (g.1, !g.2)) l).reverse[k]'hk2 = _
  rw [List.getElem_reverse, List.getElem_map]
  simp [inverseLetter]

theorem mirrorFrom_getElem (rel : Word β) (b : Nat) (hb : b < rel.length) (k : Nat)
    (hk : k < (mirrorFrom rel b).length) :
    (mirrorFrom rel b)[k] =
      inverseLetter (rel[(b + rel.length - k) % rel.length]'(Nat.mod_lt _ (by omega))) := by
  have hlen := mirrorFrom_length rel b
  have hrot : rotEnd rel b = rel.rotate (b + 1) := by
    unfold rotEnd
    exact (List.rotate_eq_drop_append_take (by omega)).symm
  have hlenR : (rotEnd rel b).length = rel.length := by rw [hrot, List.length_rotate]
  have h2 := invRev_getElem' (rotEnd rel b) k hk
  change (FreeGroup.invRev (rotEnd rel b))[k]'hk = _ at h2
  change (FreeGroup.invRev (rotEnd rel b))[k]'hk = _
  rw [h2]
  congr 1
  rw [List.getElem_of_eq hrot, List.getElem_rotate]
  have e : (rotEnd rel b).length - 1 - k + (b + 1) = b + rel.length - k := by omega
  congr 2

end Words

theorem getElem_idx_congr' {γ : Type*} (l : List γ) {i j : Nat} (h : i = j) (hi : i < l.length)
    (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h
  rfl

theorem mod_aux' (b n k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    (b + (n - 1) * k) % n = (b + n - k) % n := by
  have h1 : (b + (n - 1) * k) + k ≡ (b + n - k) + k [MOD n] := by
    have e1 : (b + (n - 1) * k) + k = b + n * k := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have e2 : (b + n - k) + k = b + n := by omega
    rw [e1, e2]
    show (b + n * k) % n = (b + n) % n
    rw [Nat.add_mul_mod_self_left, Nat.add_mod_right]
  exact Nat.ModEq.add_right_cancel' k h1

section ArcPiece

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- Partners run in lockstep along a run of flat corners. -/
theorem MinimalAreaRelatorBoundarySeed.partner_run
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (f g : Fin seed.boundary.reducedBalloons.length) (a b : Nat)
    (h0 : seed.pairFoldFaceSidePartner? (seed.sideAt f a) = some (seed.sideAt g b)) (k : Nat)
    (hflat : ∀ t, 0 < t → t ≤ k →
      seed.pairFoldDartCount hne (seed.sideVertex hne (seed.sideAt f (a + t))) = 2) :
    seed.pairFoldFaceSidePartner? (seed.sideAt f (a + k)) =
      some (seed.sideAt g (b + ((seed.sideRel g).length - 1) * k)) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
      have ih' := ih (fun t ht htk => hflat t ht (by omega))
      have hf := hflat (k + 1) (by omega) le_rfl
      have hprev : seed.pairFoldFaceSidePartner?
          (seed.pairFoldFaceSidePrev (seed.sideAt f (a + (k + 1)))) =
            some (seed.sideAt g (b + ((seed.sideRel g).length - 1) * k)) := by
        rw [← Nat.add_assoc, seed.sideAt_prev_succ]
        exact ih'
      have := seed.partner_of_flat_prev hne _ hf hprev
      rw [this, seed.sideAt_prev]
      have e : b + ((seed.sideRel g).length - 1) * k + ((seed.sideRel g).length - 1) =
          b + ((seed.sideRel g).length - 1) * (k + 1) := by ring
      rw [e]

/-- The letters on the two sides of a shared folded edge are inverse. -/
theorem MinimalAreaRelatorBoundarySeed.letter_of_partner
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {sA sB : seed.RelatorSideOccurrence}
    (h : seed.pairFoldFaceSidePartner? sA = some sB) :
    (seed.sideRel sB.1)[sB.2] = inverseLetter ((seed.sideRel sA.1)[sA.2]) := by
  have hshare := seed.pairFoldFaceSidePartner?_spec sA sB h
  exact seed.pairFoldFaceSideLetters_inverse sA sB hshare.2 hshare.1

theorem MinimalAreaRelatorBoundarySeed.sideAt_congr_mod
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) {j j' : Nat}
    (h : j % (seed.sideRel f).length = j' % (seed.sideRel f).length) :
    seed.sideAt f j = seed.sideAt f j' := by
  unfold MinimalAreaRelatorBoundarySeed.sideAt
  congr 1
  exact Fin.ext h

/-- Equal-length prefixes of the forward reading of `f` from `a` and the backward reading of
`g` from `b`, along a lockstep chain of partners. -/
theorem MinimalAreaRelatorBoundarySeed.rot_take_eq_mirror_take
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f g : Fin seed.boundary.reducedBalloons.length) (a b len : Nat)
    (ha : a < (seed.sideRel f).length) (hb : b < (seed.sideRel g).length)
    (hlf : len ≤ (seed.sideRel f).length) (hlg : len ≤ (seed.sideRel g).length)
    (hchain : ∀ k < len, seed.pairFoldFaceSidePartner? (seed.sideAt f (a + k)) =
      some (seed.sideAt g (b + ((seed.sideRel g).length - 1) * k))) :
    (rotFrom (seed.sideRel f) a).take len = (mirrorFrom (seed.sideRel g) b).take len := by
  have hnf := seed.sideRel_length_pos f
  have hng := seed.sideRel_length_pos g
  apply List.ext_getElem
  · simp only [List.length_take, rotFrom_length _ _ ha, mirrorFrom_length]
    omega
  · intro k h1 h2
    have hk : k < len := by
      simp only [List.length_take, rotFrom_length _ _ ha] at h1
      omega
    rw [List.getElem_take, List.getElem_take, rotFrom_getElem _ _ ha,
      mirrorFrom_getElem _ _ hb]
    have hl := seed.letter_of_partner (hchain k hk)
    -- `hl : relg[(sideAt g (b + (ng-1) k)).2] = inverseLetter relf[(sideAt f (a+k)).2]`
    have hi : (b + ((seed.sideRel g).length - 1) * k) % (seed.sideRel g).length =
        (b + (seed.sideRel g).length - k) % (seed.sideRel g).length :=
      mod_aux' b _ k hng (by omega)
    have hl' : (seed.sideRel g)[(b + (seed.sideRel g).length - k) % (seed.sideRel g).length]'
        (Nat.mod_lt _ hng) =
        inverseLetter ((seed.sideRel f)[(a + k) % (seed.sideRel f).length]'(Nat.mod_lt _ hnf)) := by
      have e := getElem_idx_congr' (seed.sideRel g) hi
        (Nat.mod_lt _ hng) (Nat.mod_lt _ hng)
      rw [← e]
      exact hl
    rw [hl', inverseLetter_inverseLetter]
    exact getElem_idx_congr' _ (by rw [Nat.add_comm]) _ _

/-- The common prefix of a rotation and of a mirror reading that differ is a piece in the sense of
Lyndon and Schupp (a common prefix of two different relators). -/
theorem isElemPiece_of_common_prefix_of_not_mirror (P : SymmetrizedPresentation α)
    {rA rB : FreeGroup α} (hA : rA ∈ P.relators) (hB : rB ∈ P.relators) (a b : Nat)
    (hne : rotFrom rA.toWord a ≠ mirrorFrom rB.toWord b)
    {u tA tB : Word α} (hu : u ≠ [])
    (hprefA : rotFrom rA.toWord a = u ++ tA)
    (hprefB : mirrorFrom rB.toWord b = u ++ tB) :
    IsElemPiece P.relators u := by
  obtain ⟨r, hr, hrw⟩ := exists_relator_rotFrom P hA a
  obtain ⟨s, hs, hsw⟩ := exists_relator_mirrorFrom P hB b
  refine ⟨hu, r, hr, s, hs, ?_, tA, tB, hrw.trans hprefA, hsw.trans hprefB⟩
  intro hrs
  apply hne
  rw [← hrw, ← hsw, hrs]

/-- **An internal arc is a piece in the sense of Lyndon and Schupp.** A run of `len` consecutive
sides of the face `f`, starting at `a`, all of whose interior corners are flat and whose first side
has a partner, reads as a common prefix of two different relators (a rotation of the relator of
`f` and a backward reading of the relator of the partner face). -/
theorem MinimalAreaRelatorBoundarySeed.arc_isElemPiece
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hno : seed.NoMirrorSharedEdges)
    (f : Fin seed.boundary.reducedBalloons.length) (a len : Nat)
    (ha : a < (seed.sideRel f).length) (hlen : 0 < len) (hlf : len ≤ (seed.sideRel f).length)
    (hint : seed.pairFoldFaceSidePartner? (seed.sideAt f a) ≠ none)
    (hflat : ∀ t, 0 < t → t < len →
      seed.pairFoldDartCount hne (seed.sideVertex hne (seed.sideAt f (a + t))) = 2) :
    IsElemPiece P.relators ((rotFrom (seed.sideRel f) a).take len) := by
  have hnf := seed.sideRel_length_pos f
  obtain ⟨t, ht⟩ : ∃ t, seed.pairFoldFaceSidePartner? (seed.sideAt f a) = some t :=
    Option.ne_none_iff_exists'.mp hint
  obtain ⟨g, bf⟩ := t
  have hng := seed.sideRel_length_pos g
  have h0 : seed.pairFoldFaceSidePartner? (seed.sideAt f a) = some (seed.sideAt g bf.val) := by
    rw [seed.sideAt_of_lt]
    exact ht
  have hchain : ∀ k < len, seed.pairFoldFaceSidePartner? (seed.sideAt f (a + k)) =
      some (seed.sideAt g (bf.val + ((seed.sideRel g).length - 1) * k)) := by
    intro k hk
    exact seed.partner_run hne f g a bf.val h0 k (fun t' h1 h2 => hflat t' h1 (by omega))
  have hlg : len ≤ (seed.sideRel g).length := by
    by_contra hlt
    have hlt' : (seed.sideRel g).length < len := by omega
    have h1 := hchain (seed.sideRel g).length hlt'
    have e : seed.sideAt g (bf.val + ((seed.sideRel g).length - 1) * (seed.sideRel g).length) =
        seed.sideAt g bf.val := by
      apply seed.sideAt_congr_mod
      rw [Nat.add_mul_mod_self_right]
    rw [e] at h1
    have h2 := seed.partner_inj h1 h0
    have h3 : (a + (seed.sideRel g).length) % (seed.sideRel f).length =
        a % (seed.sideRel f).length := by
      have := congrArg (fun x => x.2.val) h2
      simpa [MinimalAreaRelatorBoundarySeed.sideAt] using this
    rw [Nat.mod_eq_of_lt ha] at h3
    by_cases hc : a + (seed.sideRel g).length < (seed.sideRel f).length
    · rw [Nat.mod_eq_of_lt hc] at h3
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      omega
  have hshare := seed.pairFoldFaceSidePartner?_spec _ _ ht
  have hmir := hno _ _ hshare
  have e1 : (seed.sideAt f a).2.val = a := Nat.mod_eq_of_lt ha
  have e2 : (⟨g, bf⟩ : seed.RelatorSideOccurrence).2.val = bf.val := rfl
  have hmir' : rotFrom (seed.sideRel f) a ≠ mirrorFrom (seed.sideRel g) bf.val := by
    simpa [MinimalAreaRelatorBoundarySeed.sideAt, Nat.mod_eq_of_lt ha] using hmir
  have hpre := seed.rot_take_eq_mirror_take f g a bf.val len ha bf.2 hlf hlg hchain
  have hurot : (rotFrom (seed.sideRel f) a).length = (seed.sideRel f).length :=
    rotFrom_length _ _ ha
  have hu : (rotFrom (seed.sideRel f) a).take len ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, hurot, List.length_nil] at this
    omega
  exact isElemPiece_of_common_prefix_of_not_mirror P
    (seed.boundary.reducedBalloons.get f).label.relator_mem
    (seed.boundary.reducedBalloons.get g).label.relator_mem a bf.val hmir' hu
    (u := (rotFrom (seed.sideRel f) a).take len)
    (tA := (rotFrom (seed.sideRel f) a).drop len)
    (tB := (mirrorFrom (seed.sideRel g) bf.val).drop len)
    (List.take_append_drop len _).symm
    (by rw [hpre]; exact (List.take_append_drop len _).symm)

/-- **An internal arc is a piece.** A run of `len` consecutive sides of the face `f`, starting at
`a`, all of whose interior corners are flat and whose first side has a partner, reads as a
piece (it is a common prefix of two distinct relator rotations). -/
theorem MinimalAreaRelatorBoundarySeed.arc_isPiece
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hno : seed.NoMirrorSharedEdges)
    (f : Fin seed.boundary.reducedBalloons.length) (a len : Nat)
    (ha : a < (seed.sideRel f).length) (hlen : 0 < len) (hlf : len ≤ (seed.sideRel f).length)
    (hint : seed.pairFoldFaceSidePartner? (seed.sideAt f a) ≠ none)
    (hflat : ∀ t, 0 < t → t < len →
      seed.pairFoldDartCount hne (seed.sideVertex hne (seed.sideAt f (a + t))) = 2) :
    IsPiece P.relators ((rotFrom (seed.sideRel f) a).take len) :=
  (seed.arc_isElemPiece hne hno f a len ha hlen hlf hint hflat).isPiece

end ArcPiece

/-! ### Gap decomposition of a cyclic word at a nonempty set of cut positions -/

/-- consecutive differences with starting points -/
def gapsOf : List Nat → List (Nat × Nat)
  | x :: y :: t => (x, y - x) :: gapsOf (y :: t)
  | _ => []

theorem gapsOf_length : ∀ (L : List Nat), L ≠ [] → (gapsOf L).length + 1 = L.length
  | [], h => absurd rfl h
  | [x], _ => by simp [gapsOf]
  | x :: y :: t, _ => by
      have := gapsOf_length (y :: t) (by simp)
      simp only [gapsOf, List.length_cons] at this ⊢
      omega

theorem gapsOf_sum : ∀ (x : Nat) (t : List Nat), (x :: t).Pairwise (· < ·) →
    ((gapsOf (x :: t)).map Prod.snd).sum = (x :: t).getLast (by simp) - x
  | x, [], _ => by simp [gapsOf]
  | x, y :: t, h => by
      have h' := (List.pairwise_cons.mp h)
      have hxy : x < y := h'.1 y (by simp)
      have ih := gapsOf_sum y t h'.2
      have hlast : (x :: y :: t).getLast (by simp) = (y :: t).getLast (by simp) := by
        simp [List.getLast_cons]
      have hy : y ≤ (y :: t).getLast (by simp) := by
        have hm := List.getLast_mem (l := y :: t) (by simp)
        rcases List.mem_cons.mp hm with h1 | h1
        · omega
        · exact ((List.pairwise_cons.mp h'.2).1 _ h1).le
      simp only [gapsOf, List.map_cons, List.sum_cons]
      rw [ih, hlast]
      omega

theorem gapsOf_spec : ∀ (L : List Nat), L.Pairwise (· < ·) → ∀ p ∈ gapsOf L,
    p.1 ∈ L ∧ 0 < p.2 ∧ p.1 + p.2 ∈ L ∧ ∀ s ∈ L, ¬ (p.1 < s ∧ s < p.1 + p.2)
  | [], _, p, hp => by simp [gapsOf] at hp
  | [x], _, p, hp => by simp [gapsOf] at hp
  | x :: y :: t, h, p, hp => by
      have h' := List.pairwise_cons.mp h
      have hxy : x < y := h'.1 y (by simp)
      simp only [gapsOf, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨by simp, by simp; omega, by simp; right; left; omega, ?_⟩
        intro s hs ⟨h1, h2⟩
        simp only [List.mem_cons] at hs
        rcases hs with rfl | rfl | hs
        · simp at h1
        · simp at h2; omega
        · have := (List.pairwise_cons.mp h'.2).1 s hs
          simp at h2; omega
      · obtain ⟨m1, m2, m3, m4⟩ := gapsOf_spec (y :: t) h'.2 p hp
        refine ⟨List.mem_cons_of_mem _ m1, m2, List.mem_cons_of_mem _ m3, ?_⟩
        intro s hs ⟨h1, h2⟩
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · have := h'.1 p.1 m1
          omega
        · exact m4 s (List.mem_cons.mpr hs) ⟨h1, h2⟩

theorem exists_cyclic_gaps (n : Nat) (T : Finset Nat) (hT : ∀ x ∈ T, x < n)
    (hne : T.Nonempty) :
    ∃ gaps : List (Nat × Nat),
      gaps.length = T.card ∧ (gaps.map Prod.snd).sum = n ∧
      ∀ ag ∈ gaps, ag.1 ∈ T ∧ 0 < ag.2 ∧ ag.2 ≤ n ∧
        ∀ t, 0 < t → t < ag.2 → (ag.1 + t) % n ∉ T := by
  classical
  have hsorted : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hnodup : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  have hlt : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hsorted.and hnodup).imp (fun {a b} h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ x, x ∈ T.sort (· ≤ ·) ↔ x ∈ T := fun x => Finset.mem_sort _
  have hlen : (T.sort (· ≤ ·)).length = T.card := Finset.length_sort _
  obtain ⟨hd, tl, hl⟩ : ∃ hd tl, T.sort (· ≤ ·) = hd :: tl := by
    cases h : T.sort (· ≤ ·) with
    | nil =>
        rw [h] at hlen
        have := Finset.card_pos.mpr hne
        simp at hlen; omega
    | cons a b => exact ⟨a, b, rfl⟩
  rw [hl] at hsorted hnodup hlt hlen
  rw [hl] at hmem
  have hmin : ∀ x ∈ T, hd ≤ x := by
    intro x hx
    have := (hmem x).mpr hx
    rcases List.mem_cons.mp this with rfl | h
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hlt).1 x h).le
  have hhdT : hd ∈ T := (hmem hd).mp (by simp)
  have hhd : hd < n := hT hd hhdT
  let L : List Nat := (hd :: tl) ++ [hd + n]
  have hLpair : L.Pairwise (· < ·) := by
    simp only [L]
    rw [List.pairwise_append]
    refine ⟨hlt, by simp, ?_⟩
    intro a ha b hb
    simp at hb
    subst hb
    have := hT a ((hmem a).mp ha)
    omega
  have hL : L = hd :: (tl ++ [hd + n]) := by simp [L]
  refine ⟨gapsOf L, ?_, ?_, ?_⟩
  · have h1 := gapsOf_length L (by simp [L])
    have hL' : L.length = tl.length + 2 := by simp [L]
    simp only [List.length_cons] at hlen
    omega
  · rw [hL] at hLpair ⊢
    rw [gapsOf_sum _ _ hLpair]
    simp
  · intro ag hag
    obtain ⟨m1, m2, m3, m4⟩ := gapsOf_spec L hLpair ag hag
    have hag1 : ag.1 ∈ T := by
      have : ag.1 ∈ hd :: tl := by
        simp only [L, List.mem_append, List.mem_singleton] at m1
        rcases m1 with h | h
        · exact h
        · exfalso
          -- ag.1 = hd + n, but then ag.1 + ag.2 > hd + n is not in L
          have h2 := m3
          simp only [L, List.mem_append, List.mem_singleton] at h2
          rcases h2 with h2 | h2
          · have := hT _ ((hmem _).mp h2); omega
          · omega
        
      exact (hmem _).mp this
    have hbound : ag.1 + ag.2 ≤ hd + n := by
      have h3 := m3
      simp only [L, List.mem_append, List.mem_singleton] at h3
      rcases h3 with h3 | h3
      · have := hT _ ((hmem _).mp h3); omega
      · omega
    have hge := hmin _ hag1
    refine ⟨hag1, m2, by omega, ?_⟩
    intro t ht1 ht2 hmemT
    by_cases hc : ag.1 + t < n
    · rw [Nat.mod_eq_of_lt hc] at hmemT
      have hmemL : ag.1 + t ∈ L := by
        simp only [L, List.mem_append]
        left; exact (hmem _).mpr hmemT
      exact m4 _ hmemL ⟨by omega, by omega⟩
    · have h4 : (ag.1 + t) % n = ag.1 + t - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h4] at hmemT
      have := hmin _ hmemT
      omega

/-! ### Arcs of a face and internal faces -/

section Arcs

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The cyclic positions of the non-flat corners of the face `f`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.nonflatSet
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) : Finset Nat :=
  (Finset.univ.filter fun j : Fin (seed.sideRel f).length =>
    (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat = false).image Fin.val

theorem MinimalAreaRelatorBoundarySeed.mem_nonflatSet
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) (x : Nat) :
    x ∈ seed.nonflatSet hne hcyc f ↔
      ∃ h : x < (seed.sideRel f).length,
        (seed.sideDatum hne hcyc ⟨f, ⟨x, h⟩⟩).isFlat = false := by
  unfold MinimalAreaRelatorBoundarySeed.nonflatSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.2, hj⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

theorem MinimalAreaRelatorBoundarySeed.nonflatSet_lt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) {x : Nat}
    (hx : x ∈ seed.nonflatSet hne hcyc f) : x < (seed.sideRel f).length :=
  ((seed.mem_nonflatSet hne hcyc f x).mp hx).1

/-- The arc count of a face is the number of non-flat corners. -/
theorem MinimalAreaRelatorBoundarySeed.arcCount_eq_card_nonflatSet
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) =
      (seed.nonflatSet hne hcyc f).card := by
  rw [seed.arcCount_cornerList hne hcyc f]
  unfold MinimalAreaRelatorBoundarySeed.nonflatSet
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases h : (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat <;> simp

/-- The cut data of the arcs of an internal face: a list of pieces, one for each non-flat
corner, covering the relator word. -/
structure MinimalAreaRelatorBoundarySeed.InternalArcData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) where
  arcs : List (Word α)
  length_eq : arcs.length = FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f)
  perimeter_eq : (seed.sideRel f).length = (arcs.map List.length).sum
  pieces : ∀ u ∈ arcs, IsElemPiece P.relators u
  cyclicPieces : ∀ u ∈ arcs, ∃ arcPre arcSuf tail,
    seed.sideRel f = arcPre ++ arcSuf ∧ arcSuf ++ arcPre = u ++ tail

/-- A face all of whose corners are flat, with all sides internal, is impossible. -/
theorem MinimalAreaRelatorBoundarySeed.false_of_allFlat_internal
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hc : CPrimeSixElem P.relators) (hno : seed.NoMirrorSharedEdges)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hint : ∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none)
    (hflat : ∀ j : Fin (seed.sideRel f).length, (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat = true) :
    False := by
  have hn := seed.sideRel_length_pos f
  have e0 : seed.sideAt f 0 = ⟨f, ⟨0, hn⟩⟩ := seed.sideAt_of_lt f ⟨0, hn⟩
  have hpiece := seed.arc_isElemPiece hne hno f 0 (seed.sideRel f).length hn hn le_rfl
    (by rw [e0]; exact hint _)
    (fun t ht1 ht2 => by
      have h1 := (seed.sideDatum_isFlat_iff hne hcyc ⟨f, ⟨t, ht2⟩⟩).mp (hflat ⟨t, ht2⟩)
      have e : seed.sideAt f (0 + t) = ⟨f, ⟨t, ht2⟩⟩ := by
        rw [Nat.zero_add]
        exact seed.sideAt_of_lt f ⟨t, ht2⟩
      rw [e]
      exact h1)
  have hu : (rotFrom (seed.sideRel f) 0).take (seed.sideRel f).length = seed.sideRel f := by
    simp [rotFrom]
  rw [hu] at hpiece
  have h6 := cPrimeSixElem_piece_lt_perimeter hc hpiece
    (perimeter := (seed.sideRel f).length)
    ⟨(seed.boundary.reducedBalloons.get f).label.relator,
      (seed.boundary.reducedBalloons.get f).label.relator_mem, [],
      (List.append_nil _).symm, rfl⟩
  omega

/-- **Arc data of an internal face with a non-flat corner.** The arcs between consecutive
non-flat corners of a face all of whose sides have a partner are pieces. -/
noncomputable def MinimalAreaRelatorBoundarySeed.internalArcData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (hno : seed.NoMirrorSharedEdges)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hint : ∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none)
    (hT : (seed.nonflatSet hne hcyc f).Nonempty) :
    seed.InternalArcData hne hcyc f := by
  classical
  have hn := seed.sideRel_length_pos f
  have hgaps := exists_cyclic_gaps (seed.sideRel f).length (seed.nonflatSet hne hcyc f)
    (fun x hx => seed.nonflatSet_lt hne hcyc f hx) hT
  let gaps := Classical.choose hgaps
  obtain ⟨hlen, hsum, hspec⟩ := Classical.choose_spec hgaps
  have hlenArc : ∀ ag ∈ gaps, ((rotFrom (seed.sideRel f) ag.1).take ag.2).length = ag.2 := by
    intro ag hag
    obtain ⟨h1, h2, h3, h4⟩ := hspec ag hag
    have ha := seed.nonflatSet_lt hne hcyc f h1
    rw [List.length_take, rotFrom_length _ _ ha]
    omega
  refine ⟨gaps.map (fun ag => (rotFrom (seed.sideRel f) ag.1).take ag.2), ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, hlen, seed.arcCount_eq_card_nonflatSet hne hcyc f]
  · rw [List.map_map]
    have : ((List.map ((fun u => u.length) ∘ fun ag => (rotFrom (seed.sideRel f) ag.1).take ag.2)
        gaps)) = gaps.map Prod.snd := by
      apply List.map_congr_left
      intro ag hag
      exact hlenArc ag hag
    rw [this, hsum]
  · intro u hu
    obtain ⟨ag, hag, rfl⟩ := List.mem_map.mp hu
    obtain ⟨h1, h2, h3, h4⟩ := hspec ag hag
    have ha := seed.nonflatSet_lt hne hcyc f h1
    apply seed.arc_isElemPiece hne hno f ag.1 ag.2 ha h2 h3
    · have e : seed.sideAt f ag.1 = ⟨f, ⟨ag.1, ha⟩⟩ := seed.sideAt_of_lt f ⟨ag.1, ha⟩
      rw [e]
      exact hint _
    · intro t ht1 ht2
      have hm := h4 t ht1 ht2
      have hx : (ag.1 + t) % (seed.sideRel f).length < (seed.sideRel f).length :=
        Nat.mod_lt _ hn
      have hflat : (seed.sideDatum hne hcyc ⟨f, ⟨(ag.1 + t) % (seed.sideRel f).length, hx⟩⟩).isFlat
          = true := by
        by_contra hcon
        apply hm
        rw [seed.mem_nonflatSet hne hcyc f]
        exact ⟨hx, by simpa using hcon⟩
      exact (seed.sideDatum_isFlat_iff hne hcyc _).mp hflat
  · intro u hu
    obtain ⟨ag, hag, rfl⟩ := List.mem_map.mp hu
    exact cyclicOccurrence_of_prefix_rotFrom (seed.sideRel f) ag.1
      (u := (rotFrom (seed.sideRel f) ag.1).take ag.2)
      (t := (rotFrom (seed.sideRel f) ag.1).drop ag.2) (List.take_append_drop _ _).symm

/-- Seven arcs: the pieces of an internal face cover a relator of a `C'(1/6)` presentation, so
there are at least seven of them. -/
theorem MinimalAreaRelatorBoundarySeed.InternalArcData.seven_le
    {seed : MinimalAreaRelatorBoundarySeed P.relators w} {hne : w ≠ 1}
    {hcyc : FreeGroup.IsCyclicallyReduced w.toWord}
    {f : Fin seed.boundary.reducedBalloons.length}
    (d : seed.InternalArcData hne hcyc f) (hc : CPrimeSixElem P.relators) :
    7 ≤ FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) := by
  have hprefix : ∀ u ∈ d.arcs, ∃ r ∈ P.relators, ∃ tail,
      r.toWord = u ++ tail ∧ r.toWord.length = (seed.sideRel f).length := by
    intro u hu
    obtain ⟨arcPre, arcSuf, tail, hcut, hocc⟩ := d.cyclicPieces u hu
    obtain ⟨r, hr, hrot⟩ := P.rotateRelator
      (seed.boundary.reducedBalloons.get f).label.relator_mem hcut
    refine ⟨r, hr, tail, hrot.trans hocc, ?_⟩
    rw [hrot]
    have := congrArg List.length hcut
    simp only [List.length_append] at this ⊢
    rw [show (seed.sideRel f).length = arcPre.length + arcSuf.length from this]
    omega
  have h7 := cPrimeSixElem_fullBoundary_has_seven_arcs hc d.perimeter_eq
    (seed.sideRel_length_pos f) d.pieces hprefix
  rw [← d.length_eq]
  exact h7

/-- Internal faces carry arc data (the degenerate case of a face with only flat corners is
excluded by `C'(1/6)`). -/
theorem MinimalAreaRelatorBoundarySeed.exists_internalArcData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hc : CPrimeSixElem P.relators) (hno : seed.NoMirrorSharedEdges)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hint : ∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none) :
    Nonempty (seed.InternalArcData hne hcyc f) := by
  by_cases hT : (seed.nonflatSet hne hcyc f).Nonempty
  · exact ⟨seed.internalArcData hne hcyc hno f hint hT⟩
  · exfalso
    refine seed.false_of_allFlat_internal hne hcyc hc hno f hint (fun j => ?_)
    by_contra hj
    exact hT ⟨j.val, (seed.mem_nonflatSet hne hcyc f j.val).mpr ⟨j.2, by simpa using hj⟩⟩

theorem MinimalAreaRelatorBoundarySeed.seven_le_arcCount_of_internal
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hc : CPrimeSixElem P.relators) (hno : seed.NoMirrorSharedEdges)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hint : ∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none) :
    7 ≤ FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) := by
  obtain ⟨d⟩ := seed.exists_internalArcData hne hcyc hc hno f hint
  exact d.seven_le hc

end Arcs

/-! ### Exposed sides and non-flat corners around a face -/

section Counting

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The `j`-th side of the face `f` is exposed (its folded edge is a boundary edge). -/
def MinimalAreaRelatorBoundarySeed.ExpAt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Fin (seed.sideRel f).length) : Prop :=
  seed.pairFoldFaceSidePartner? ⟨f, j⟩ = none

/-- The corner before the `j`-th side of `f` is not flat. -/
def MinimalAreaRelatorBoundarySeed.NFAt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Fin (seed.sideRel f).length) : Prop :=
  (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat = false

/-- The cyclic predecessor as a permutation of the positions of a face. -/
def prevEquivFin (n : Nat) : Fin n ≃ Fin n where
  toFun := cyclicPrevFin
  invFun := cyclicNextFin
  left_inv := cyclicNextFin_cyclicPrevFin
  right_inv := cyclicPrevFin_cyclicNextFin

/-- Homogeneity: at a flat corner, the two adjacent sides are both exposed or both not. -/
theorem MinimalAreaRelatorBoundarySeed.expAt_iff_of_flat
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) (j : Fin (seed.sideRel f).length)
    (hj : ¬ seed.NFAt hne hcyc f j) :
    seed.ExpAt f j ↔ seed.ExpAt f (cyclicPrevFin j) := by
  have hflat : (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat = true := by
    unfold MinimalAreaRelatorBoundarySeed.NFAt at hj
    simpa using hj
  exact seed.partner_none_iff_prev_of_flat hne ⟨f, j⟩
    ((seed.sideDatum_isFlat_iff hne hcyc ⟨f, j⟩).mp hflat)

/-- The number of exposed arcs equals the number of corners that follow an exposed arc. -/
theorem MinimalAreaRelatorBoundarySeed.card_exposed_start_eq_card_exposed_end
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card =
      (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧
        seed.ExpAt f (cyclicPrevFin j)).card := by
  simp only [Finset.card_filter]
  have hre : (∑ j, if seed.ExpAt f j then 1 else 0) =
      ∑ j, if seed.ExpAt f (cyclicPrevFin j) then 1 else 0 :=
    (Equiv.sum_comp (prevEquivFin (seed.sideRel f).length)
      (fun j => if seed.ExpAt f j then 1 else 0)).symm
  have hsplit : ∀ (g : Fin (seed.sideRel f).length → Prop),
      (∑ j, if g j then 1 else 0) =
        (∑ j, if seed.NFAt hne hcyc f j ∧ g j then 1 else 0) +
          ∑ j, if ¬ seed.NFAt hne hcyc f j ∧ g j then 1 else 0 := by
    intro g
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : seed.NFAt hne hcyc f j <;> by_cases h2 : g j <;> simp [h1, h2]
  have hflat : (∑ j, if ¬ seed.NFAt hne hcyc f j ∧ seed.ExpAt f j then 1 else 0) =
      ∑ j, if ¬ seed.NFAt hne hcyc f j ∧ seed.ExpAt f (cyclicPrevFin j) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : seed.NFAt hne hcyc f j
    · simp [h1]
    · have := seed.expAt_iff_of_flat hne hcyc f j h1
      simp only [h1, not_false_eq_true, true_and]
      simp only [this]
  have h1 := hsplit (seed.ExpAt f)
  have h2 := hsplit (fun j => seed.ExpAt f (cyclicPrevFin j))
  omega

/-- A face whose corners all preserve exposure is entirely exposed or entirely internal. -/
theorem MinimalAreaRelatorBoundarySeed.expAt_const
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (f : Fin seed.boundary.reducedBalloons.length)
    (h : ∀ j : Fin (seed.sideRel f).length, seed.ExpAt f j ↔ seed.ExpAt f (cyclicPrevFin j))
    (j j' : Fin (seed.sideRel f).length) : seed.ExpAt f j ↔ seed.ExpAt f j' := by
  have key : ∀ i : Nat, seed.pairFoldFaceSidePartner? (seed.sideAt f i) = none ↔
      seed.pairFoldFaceSidePartner? (seed.sideAt f 0) = none := by
    intro i
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
        refine Iff.trans ?_ ih
        have hh := h ⟨(i + 1) % (seed.sideRel f).length, Nat.mod_lt _ (seed.sideRel_length_pos f)⟩
        have e : seed.pairFoldFaceSidePrev (seed.sideAt f (i + 1)) = seed.sideAt f i :=
          seed.sideAt_prev_succ f i
        unfold MinimalAreaRelatorBoundarySeed.ExpAt at hh
        change seed.pairFoldFaceSidePartner? (seed.sideAt f (i + 1)) = none ↔
          seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev (seed.sideAt f (i + 1))) = none
          at hh
        rwa [e] at hh
  have hj : ∀ j : Fin (seed.sideRel f).length, seed.ExpAt f j ↔
      seed.pairFoldFaceSidePartner? (seed.sideAt f 0) = none := by
    intro j
    have := key j.val
    rw [seed.sideAt_of_lt f j] at this
    exact this
  exact (hj j).trans (hj j').symm

/-- If a face has some exposed side but no exposed arc, then all sides are exposed and all
corners are flat. -/
theorem MinimalAreaRelatorBoundarySeed.degenerate_of_no_exposed_start
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hX : (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j) = ∅)
    (j0 : Fin (seed.sideRel f).length) (h0 : seed.ExpAt f j0) :
    (∀ j, seed.ExpAt f j) ∧ (∀ j, ¬ seed.NFAt hne hcyc f j) := by
  have hQ := seed.card_exposed_start_eq_card_exposed_end hne hcyc f
  rw [hX, Finset.card_empty] at hQ
  have hQ' := Finset.card_eq_zero.mp hQ.symm
  have hnoX : ∀ j, seed.NFAt hne hcyc f j → ¬ seed.ExpAt f j := by
    intro j hj hjx
    have : j ∈ (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j) := by
      simp [hj, hjx]
    rw [hX] at this
    exact absurd this (by simp)
  have hnoQ : ∀ j, seed.NFAt hne hcyc f j → ¬ seed.ExpAt f (cyclicPrevFin j) := by
    intro j hj hjx
    have : j ∈ (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧
        seed.ExpAt f (cyclicPrevFin j)) := by simp [hj, hjx]
    rw [hQ'] at this
    exact absurd this (by simp)
  have hconst := seed.expAt_const f (fun j => by
    by_cases hj : seed.NFAt hne hcyc f j
    · exact ⟨fun h => absurd h (hnoX j hj), fun h => absurd h (hnoQ j hj)⟩
    · exact seed.expAt_iff_of_flat hne hcyc f j hj)
  have hall : ∀ j, seed.ExpAt f j := fun j => (hconst j0 j).mp h0
  exact ⟨hall, fun j hj => hnoX j hj (hall j)⟩

theorem FaceCorner.angle_le_one (c : FaceCorner) : c.angle ≤ 1 := by
  cases c with
  | exterior a h => simp only [FaceCorner.angle]; linarith
  | interior a h => simp only [FaceCorner.angle]; linarith
  | flat => simp [FaceCorner.angle]

/-- Planarity-type input on links: a corner between two exposed sides is flat or has
angle zero (its vertex has a disconnected link). -/
def MinimalAreaRelatorBoundarySeed.ExposedCornerPure
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) : Prop :=
  ∀ s : seed.RelatorSideOccurrence, seed.pairFoldFaceSidePartner? s = none →
    seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev s) = none →
    (seed.sideDatum hne hcyc s).isFlat = true ∨ (seed.sideDatum hne hcyc s).angle = 0

/-- **A corner between two exposed sides is flat or has angle zero.** Such a corner is a
single-corner path component of the link, so by the counting at its vertex the datum assigned to
it is flat (two edge ends) or exterior of angle `0`. -/
theorem MinimalAreaRelatorBoundarySeed.exposedCornerPure
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) : seed.ExposedCornerPure hne hcyc := by
  classical
  intro s h1 h2
  rw [seed.sideDatum_eq]
  unfold MinimalAreaRelatorBoundarySeed.vertexCornerDatum
  have hee : seed.CornerEE hne
      (⟨s, rfl⟩ : seed.PairFoldFaceCornerAtVertex hne (seed.sideVertex hne s)) := ⟨h1, h2⟩
  have hz : 1 ≤ seed.pairFoldEECount hne (seed.sideVertex hne s) := by
    unfold MinimalAreaRelatorBoundarySeed.pairFoldEECount
    exact Finset.card_pos.mpr ⟨⟨s, rfl⟩, by simpa using hee⟩
  have hcount := (seed.ee_counting hne (seed.sideVertex hne s)).1
  have hdec : decide (seed.CornerEE hne
      (⟨s, rfl⟩ : seed.PairFoldFaceCornerAtVertex hne (seed.sideVertex hne s))) = true :=
    decide_eq_true hee
  rw [hdec]
  rcases cornerDatumOfCounts_ee _ _ _ hcount hz with h | h
  · left
    rw [h]
    rfl
  · right
    exact h

/-- Weight of a face with exposed arcs: at least the number of exposed arcs. -/
theorem MinimalAreaRelatorBoundarySeed.card_exposed_le_weight
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hpure : seed.ExposedCornerPure hne hcyc)
    (f : Fin seed.boundary.reducedBalloons.length) :
    ((Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card : ℚ) ≤
      FaceCorner.weight (seed.pairFoldFaceCornerList hne hcyc f) := by
  rw [seed.weight_cornerList hne hcyc f]
  have hcard := seed.card_exposed_start_eq_card_exposed_end hne hcyc f
  have hpt : ∀ j : Fin (seed.sideRel f).length,
      (1 / 2 : ℚ) * ((if seed.NFAt hne hcyc f j ∧ seed.ExpAt f j then 1 else 0) +
        (if seed.NFAt hne hcyc f j ∧ seed.ExpAt f (cyclicPrevFin j) then 1 else 0)) ≤
        1 - (seed.sideDatum hne hcyc ⟨f, j⟩).angle := by
    intro j
    have hang := FaceCorner.angle_le_one (seed.sideDatum hne hcyc ⟨f, j⟩)
    by_cases hnf : seed.NFAt hne hcyc f j
    · by_cases h1 : seed.ExpAt f j <;> by_cases h2 : seed.ExpAt f (cyclicPrevFin j)
      · rcases hpure ⟨f, j⟩ h1 h2 with hfl | hz
        · exact absurd hfl (by unfold MinimalAreaRelatorBoundarySeed.NFAt at hnf; simp [hnf])
        · simp [hnf, h1, h2, hz]; norm_num
      · have hext := seed.sideDatum_isExterior_of_exposed hne hcyc ⟨f, j⟩ (Or.inl h1) hnf
        have := FaceCorner.angle_le_half_of_isExterior _ hext
        simp [hnf, h1, h2]; linarith
      · have hext := seed.sideDatum_isExterior_of_exposed hne hcyc ⟨f, j⟩ (Or.inr h2) hnf
        have := FaceCorner.angle_le_half_of_isExterior _ hext
        simp [hnf, h1, h2]; linarith
      · simp [hnf, h1, h2]; linarith
    · have hfl : (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat = true := by
        unfold MinimalAreaRelatorBoundarySeed.NFAt at hnf
        simpa using hnf
      have : (seed.sideDatum hne hcyc ⟨f, j⟩).angle = 1 := by
        cases hd : seed.sideDatum hne hcyc ⟨f, j⟩ <;> simp [hd] at hfl; simp [FaceCorner.angle]
      simp [hnf, this]
  calc ((Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card : ℚ)
      = (1 / 2 : ℚ) * (((Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧
          seed.ExpAt f j).card : ℚ) + ((Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧
          seed.ExpAt f (cyclicPrevFin j)).card : ℚ)) := by
        rw [← hcard]; ring
    _ = ∑ j : Fin (seed.sideRel f).length, (1 / 2 : ℚ) *
          ((if seed.NFAt hne hcyc f j ∧ seed.ExpAt f j then 1 else 0) +
            (if seed.NFAt hne hcyc f j ∧ seed.ExpAt f (cyclicPrevFin j) then 1 else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => hpt j)

theorem MinimalAreaRelatorBoundarySeed.arcCount_eq_card_NF
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) =
      (Finset.univ.filter fun j => seed.NFAt hne hcyc f j).card := by
  rw [seed.arcCount_cornerList hne hcyc f, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  unfold MinimalAreaRelatorBoundarySeed.NFAt
  cases h : (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat <;> simp

/-- A face with exactly one exposed arc and at least two non-flat corners has at least two
exterior corners: both ends of the exposed arc. -/
theorem MinimalAreaRelatorBoundarySeed.two_le_exteriorCount
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hX : (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card = 1)
    (hm : 2 ≤ FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f)) :
    2 ≤ FaceCorner.exteriorCount (seed.pairFoldFaceCornerList hne hcyc f) := by
  have hQc := seed.card_exposed_start_eq_card_exposed_end hne hcyc f
  rw [hX] at hQc
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hX
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hQc.symm
  have hpX : ∀ j, seed.NFAt hne hcyc f j ∧ seed.ExpAt f j ↔ j = p := by
    intro j
    have := Finset.ext_iff.mp hp j
    simpa using this
  have hqQ : ∀ j, seed.NFAt hne hcyc f j ∧ seed.ExpAt f (cyclicPrevFin j) ↔ j = q := by
    intro j
    have := Finset.ext_iff.mp hq j
    simpa using this
  rw [seed.exteriorCount_cornerList hne hcyc f]
  by_cases hpq : p = q
  · exfalso
    subst hpq
    have hconst := seed.expAt_const f (fun j => by
      by_cases hj : seed.NFAt hne hcyc f j
      · have h1 := hpX j
        have h2 := hqQ j
        constructor
        · intro h; have := (h1.mp ⟨hj, h⟩); exact (h2.mpr this).2
        · intro h; have := (h2.mp ⟨hj, h⟩); exact (h1.mpr this).2
      · exact seed.expAt_iff_of_flat hne hcyc f j hj) 
    have hpe : seed.ExpAt f p := ((hpX p).mpr rfl).2
    have hsub : (Finset.univ.filter fun j => seed.NFAt hne hcyc f j) ⊆ {p} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      exact (hpX j).mp ⟨hj, (hconst p j).mp hpe⟩
    have := Finset.card_le_card hsub
    rw [seed.arcCount_eq_card_NF hne hcyc f] at hm
    simp at this
    omega
  · have hsub : ({p, q} : Finset (Fin (seed.sideRel f).length)) ⊆
        Finset.univ.filter fun j => (seed.sideDatum hne hcyc ⟨f, j⟩).isExterior = true := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl
      · obtain ⟨h1, h2⟩ := (hpX j).mpr rfl
        exact seed.sideDatum_isExterior_of_exposed hne hcyc ⟨f, j⟩ (Or.inl h2) h1
      · obtain ⟨h1, h2⟩ := (hqQ j).mpr rfl
        exact seed.sideDatum_isExterior_of_exposed hne hcyc ⟨f, j⟩ (Or.inr h2) h1
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hpq] at this
    rw [← Finset.card_filter]
    exact this

end Counting

/-! ### A face with only flat corners and only exposed sides is the whole complex -/

section Degenerate

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The target of the out-dart of a germ is the vertex of the opposite germ of the same side. -/
theorem MinimalAreaRelatorBoundarySeed.target_germOutDart
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (germ : seed.PairFoldFaceGermsAtVertex hne v) :
    seed.pairFoldFiniteGraph.toDartGraph.target (seed.pairFoldFaceGermOutDart hne germ).1 =
      seed.pairFoldFaceGermVertex hne (germ.1.1, !germ.1.2) := by
  rcases germ with ⟨⟨side, b⟩, hv⟩
  have h := seed.pairFoldFaceGermVertex_eq_incidenceEndpoint hne (side, !b)
  cases b
  · simp only [Bool.not_false] at h ⊢
    simp only [ite_true] at h
    simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceGermOutDart, h]
    exact seed.pairFoldFiniteGraph.toDartGraph.target_reverse _
  · simp only [Bool.not_true] at h ⊢
    simp at h
    simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceGermOutDart, h]

/-- At a vertex with two edge ends, every edge end is one of the two ends of any corner. -/
theorem MinimalAreaRelatorBoundarySeed.flat_dart_cases
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (hcard : seed.pairFoldDartCount hne v = 2)
    (g : seed.PairFoldFaceGermsAtVertex hne v) (x : seed.PairFoldVertexLinkDart hne v) :
    x = seed.pairFoldFaceGermOutDart hne g ∨
      x = seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne g) := by
  by_contra hcon
  obtain ⟨hc1, hc2⟩ := not_or.mp hcon
  have hcard' : Fintype.card (seed.PairFoldVertexLinkDart hne v) = 2 := hcard
  have := Fintype.two_lt_card_iff.mpr ⟨seed.pairFoldFaceGermOutDart hne g,
    seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne g), x,
    seed.pairFoldFaceGermOutDart_ne_cornerMate hne g, fun h => hc1 h.symm,
    fun h => hc2 h.symm⟩
  omega

/-- The vertex lies on the polygon of the face `f`. -/
def MinimalAreaRelatorBoundarySeed.InFace
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (f : Fin seed.boundary.reducedBalloons.length)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) : Prop :=
  ∃ j : Fin (seed.sideRel f).length, seed.sideVertex hne ⟨f, j⟩ = v

/-- If all corners of `f` are flat, the polygon of `f` is closed under edges. -/
theorem MinimalAreaRelatorBoundarySeed.inFace_closed
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hflat : ∀ j, ¬ seed.NFAt hne hcyc f j)
    (e : seed.pairFoldFiniteGraph.toDartGraph.Dart)
    (he : seed.InFace hne f (seed.pairFoldFiniteGraph.toDartGraph.source e)) :
    seed.InFace hne f (seed.pairFoldFiniteGraph.toDartGraph.target e) := by
  obtain ⟨j, hj⟩ := he
  have hfl : (seed.sideDatum hne hcyc ⟨f, j⟩).isFlat = true := by
    have := hflat j
    unfold MinimalAreaRelatorBoundarySeed.NFAt at this
    simpa using this
  have hcard := (seed.sideDatum_isFlat_iff hne hcyc ⟨f, j⟩).mp hfl
  let g : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne ⟨f, j⟩) := ⟨(⟨f, j⟩, false), rfl⟩
  have hx : seed.pairFoldFiniteGraph.toDartGraph.source e = seed.sideVertex hne ⟨f, j⟩ := hj.symm
  rcases seed.flat_dart_cases hne hcard g ⟨e, hx⟩ with h | h
  · have he' : e = (seed.pairFoldFaceGermOutDart hne g).1 := congrArg Subtype.val h
    rw [he', seed.target_germOutDart hne g]
    refine ⟨cyclicNextFin j, ?_⟩
    have := seed.pairFoldFaceCornerMate_vertex hne (⟨f, j⟩, true)
    simpa [MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate,
      MinimalAreaRelatorBoundarySeed.pairFoldFaceSideNext, g] using this
  · have he' : e = (seed.pairFoldFaceGermOutDart hne
        (seed.pairFoldFaceCornerMateAtVertex hne g)).1 := congrArg Subtype.val h
    rw [he', seed.target_germOutDart hne]
    refine ⟨cyclicPrevFin j, ?_⟩
    simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMateAtVertex,
      MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate,
      MinimalAreaRelatorBoundarySeed.pairFoldFaceSidePrev, g]

/-- Walks preserve membership in the polygon of a face whose corners are all flat. -/
theorem MinimalAreaRelatorBoundarySeed.inFace_walk
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hflat : ∀ j, ¬ seed.NFAt hne hcyc f j)
    {u v : seed.pairFoldFiniteGraph.toDartGraph.Vertex} {word : Word α}
    (walk : LabelledWalk seed.pairFoldFiniteGraph u v word) :
    seed.InFace hne f u ↔ seed.InFace hne f v := by
  induction walk with
  | nil => exact Iff.rfl
  | @cons u v w' d hs ht tailWord tail ih =>
      refine Iff.trans ?_ ih
      subst hs
      subst ht
      constructor
      · intro h
        exact seed.inFace_closed hne hcyc f hflat d h
      · intro h
        have h' := seed.inFace_closed hne hcyc f hflat
          (seed.pairFoldFiniteGraph.toDartGraph.reverse d)
          (by rw [seed.pairFoldFiniteGraph.toDartGraph.source_reverse]; exact h)
        rwa [seed.pairFoldFiniteGraph.toDartGraph.target_reverse] at h'

/-- A face with only flat corners and only exposed sides, together with another face, is
impossible: the polygon of such a face is a connected component of the 1-skeleton, but the
1-skeleton is connected. -/
theorem MinimalAreaRelatorBoundarySeed.false_of_degenerate
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (h2 : 2 ≤ seed.boundary.reducedBalloons.length)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hall : ∀ j, seed.ExpAt f j) (hflat : ∀ j, ¬ seed.NFAt hne hcyc f j) : False := by
  obtain ⟨g, hgf⟩ : ∃ g : Fin seed.boundary.reducedBalloons.length, g ≠ f := by
    by_cases hf0 : f.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by
        have := congrArg Fin.val h
        simp at this
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by
        have := congrArg Fin.val h
        simp at this
        omega⟩
  have hng := seed.sideRel_length_pos g
  have hnf := seed.sideRel_length_pos f
  let sg : seed.RelatorSideOccurrence := ⟨g, ⟨0, hng⟩⟩
  obtain ⟨w1, ⟨walk1⟩⟩ := seed.pairFoldFiniteVertex_reachable hne
    (seed.sideVertex hne ⟨f, ⟨0, hnf⟩⟩)
  obtain ⟨w2, ⟨walk2⟩⟩ := seed.pairFoldFiniteVertex_reachable hne (seed.sideVertex hne sg)
  have hbase : seed.InFace hne f (seed.pairFoldFiniteBasepoint hne) :=
    (seed.inFace_walk hne hcyc f hflat walk1).mpr ⟨⟨0, hnf⟩, rfl⟩
  obtain ⟨j', hv⟩ := (seed.inFace_walk hne hcyc f hflat walk2).mp hbase
  have hfl : (seed.sideDatum hne hcyc ⟨f, j'⟩).isFlat = true := by
    have := hflat j'
    unfold MinimalAreaRelatorBoundarySeed.NFAt at this
    simpa using this
  have hcard : seed.pairFoldDartCount hne (seed.sideVertex hne sg) = 2 := by
    rw [← hv]
    exact (seed.sideDatum_isFlat_iff hne hcyc ⟨f, j'⟩).mp hfl
  let γ : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne sg) := ⟨(sg, false), rfl⟩
  let γ1 : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne sg) :=
    ⟨(⟨f, j'⟩, false), hv⟩
  rcases seed.flat_dart_cases hne hcard γ1 (seed.pairFoldFaceGermOutDart hne γ) with h | h
  · rcases (seed.pairFoldFaceGermOutDart_eq_iff hne γ γ1).mp h with h' | h'
    · exact hgf (congrArg (fun x => x.1.1.1) h')
    · have hsh := seed.pairFoldFaceSidePartner?_of_shareEdge _ _
        (seed.pairFoldFaceSidesShareEdge_symm h'.1)
      exact absurd (hall j') (by unfold MinimalAreaRelatorBoundarySeed.ExpAt; rw [hsh]; simp)
  · rcases (seed.pairFoldFaceGermOutDart_eq_iff hne γ
        (seed.pairFoldFaceCornerMateAtVertex hne γ1)).mp h with h' | h'
    · have := congrArg (fun x => x.1.2) h'
      simp [γ, γ1, MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMateAtVertex,
        MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate] at this
    · have hsh := seed.pairFoldFaceSidePartner?_of_shareEdge _ _
        (seed.pairFoldFaceSidesShareEdge_symm h'.1)
      have hx := hall (cyclicPrevFin j')
      unfold MinimalAreaRelatorBoundarySeed.ExpAt at hx
      have hsh' : seed.pairFoldFaceSidePartner? ⟨f, cyclicPrevFin j'⟩ = some sg := by
        simpa [γ, γ1, MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMateAtVertex,
          MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate,
          MinimalAreaRelatorBoundarySeed.pairFoldFaceSidePrev] using hsh
      rw [hsh'] at hx
      exact absurd hx (by simp)

end Degenerate

/-! ### The classification -/

section Classify

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The kind of a face: internal if all its sides have a partner; a shell if it has exactly one
exposed arc (its internal arcs number `arcCount - 1`); external otherwise. -/
noncomputable def MinimalAreaRelatorBoundarySeed.faceKind
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) : CurvatureFaceKind :=
  if ∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none then
    .internal
  else if (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card = 1 then
    .shell (FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) - 1)
  else .external

theorem MinimalAreaRelatorBoundarySeed.faceKind_eq_internal
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length)
    (h : seed.faceKind hne hcyc f = .internal) :
    ∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none := by
  unfold MinimalAreaRelatorBoundarySeed.faceKind at h
  split_ifs at h with h1 h2
  exact h1

theorem MinimalAreaRelatorBoundarySeed.faceKind_eq_shell
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) (i : Nat)
    (h : seed.faceKind hne hcyc f = .shell i) :
    (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card = 1 ∧
      i = FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) - 1 := by
  unfold MinimalAreaRelatorBoundarySeed.faceKind at h
  split_ifs at h with h1 h2
  exact ⟨h2, (CurvatureFaceKind.shell.inj h).symm⟩

theorem MinimalAreaRelatorBoundarySeed.faceKind_eq_external
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length)
    (h : seed.faceKind hne hcyc f = .external) :
    ¬ (∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none) ∧
      (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card ≠ 1 := by
  unfold MinimalAreaRelatorBoundarySeed.faceKind at h
  split_ifs at h with h1 h2
  exact ⟨h1, h2⟩

/-- A face with an exposed side and without an exposed arc would be degenerate; this is
impossible in a complex with at least two faces. -/
theorem MinimalAreaRelatorBoundarySeed.card_exposed_start_pos
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (h2 : 2 ≤ seed.boundary.reducedBalloons.length)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hnot : ¬ (∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none)) :
    0 < (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card := by
  by_contra hzero
  have hX : (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  obtain ⟨j0, hj0⟩ : ∃ j : Fin (seed.sideRel f).length, seed.ExpAt f j := by
    by_contra hc
    apply hnot
    intro j hj
    exact hc ⟨j, hj⟩
  obtain ⟨hall, hflat⟩ := seed.degenerate_of_no_exposed_start hne hcyc f hX j0 hj0
  exact seed.false_of_degenerate hne hcyc h2 f hall hflat

theorem MinimalAreaRelatorBoundarySeed.one_le_arcCount_of_exposed_start
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hX : (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card = 1) :
    1 ≤ FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) := by
  rw [seed.arcCount_eq_card_NF hne hcyc f, ← hX]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.1

/-- A shell with at least four internal arcs has at least two exterior corners. -/
theorem MinimalAreaRelatorBoundarySeed.two_le_exteriorCount_of_shell
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) (i : Nat)
    (h : seed.faceKind hne hcyc f = .shell i) (hi : 4 ≤ i) :
    2 ≤ FaceCorner.exteriorCount (seed.pairFoldFaceCornerList hne hcyc f) := by
  obtain ⟨hX, hi'⟩ := seed.faceKind_eq_shell hne hcyc f i h
  exact seed.two_le_exteriorCount hne hcyc f hX (by omega)

/-- **The face classification of the finite pair-fold complex.** -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldFaceKindData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hc : CPrimeSixElem P.relators)
    (h2 : 2 ≤ seed.boundary.reducedBalloons.length) :
    seed.PairFoldFaceKindData hne hcyc where
  kind := seed.faceKind hne hcyc
  internal_sides := fun f h =>
    seed.seven_le_arcCount_of_internal hne hcyc hc seed.noMirrorSharedEdges f
      (seed.faceKind_eq_internal hne hcyc f h)
  external_weight := fun f h => by
    obtain ⟨hnot, hX⟩ := seed.faceKind_eq_external hne hcyc f h
    have hpos := seed.card_exposed_start_pos hne hcyc h2 f hnot
    have hge : 2 ≤ (Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card := by
      omega
    have hw := seed.card_exposed_le_weight hne hcyc (seed.exposedCornerPure hne hcyc) f
    have hge' : (2 : ℚ) ≤
        ((Finset.univ.filter fun j => seed.NFAt hne hcyc f j ∧ seed.ExpAt f j).card : ℚ) := by
      exact_mod_cast hge
    linarith
  shell_sides := fun f i h => by
    obtain ⟨hX, hi⟩ := seed.faceKind_eq_shell hne hcyc f i h
    have := seed.one_le_arcCount_of_exposed_start hne hcyc f hX
    omega
  shell_exteriorCorners := fun f i hi h =>
    seed.two_le_exteriorCount_of_shell hne hcyc f i h hi

/-- The piece data of an internal face, for the `CurvatureFace` assembled from the corner list. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldInternalFacePieceData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hc : CPrimeSixElem P.relators)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hint : ∀ j : Fin (seed.sideRel f).length, seed.pairFoldFaceSidePartner? ⟨f, j⟩ ≠ none)
    (face : CurvatureFace) (hface : face.corners = seed.pairFoldFaceCornerList hne hcyc f) :
    InternalFacePieceData P face :=
  let d := Classical.choice
    (seed.exists_internalArcData hne hcyc hc seed.noMirrorSharedEdges f hint)
  { relator := (seed.boundary.reducedBalloons.get f).label.relator
    relator_mem := (seed.boundary.reducedBalloons.get f).label.relator_mem
    arcs := d.arcs
    sides_eq := by
      change FaceCorner.arcCount face.corners = d.arcs.length
      rw [hface]
      exact d.length_eq.symm
    perimeter_eq := d.perimeter_eq
    perimeter_pos := seed.sideRel_length_pos f
    pieces := fun u hu => (d.pieces u hu).isPiece
    cyclicPieces := d.cyclicPieces }

/-- The internal-face piece data of the assembled link-corner map, ready for
`CurvatureShellProfile.internalData`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldInternalData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hc : CPrimeSixElem P.relators)
    (h2 : 2 ≤ seed.boundary.reducedBalloons.length)
    (f : Fin seed.boundary.reducedBalloons.length)
    (hf : ((seed.pairFoldLinkCornerMapData hne hcyc
      (seed.pairFoldFaceKindData hne hcyc hc h2)).faces f).kind = .internal) :
    InternalFacePieceData P ((seed.pairFoldLinkCornerMapData hne hcyc
      (seed.pairFoldFaceKindData hne hcyc hc h2)).faces f) :=
  seed.pairFoldInternalFacePieceData hne hcyc hc f
    (seed.faceKind_eq_internal hne hcyc f hf) _ rfl

end Classify

end GreendlingerDehn
