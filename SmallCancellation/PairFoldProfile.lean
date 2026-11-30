import SmallCancellation.PairFoldEuler
import SmallCancellation.PairFoldLinkComponents
import SmallCancellation.VertexLinks

/-!
# Vertex-link profiles of the finite pair-fold complex

Part 1: no vertex of the finite pair-fold graph has fewer than two oriented edge ends
(`pairFoldVertexLinkDart_two_le`). This is the single fact needed for both side conditions
of `VertexLinkProfile` (`defect 0 ⇒ corners ≥ 2`, `defect 1 ⇒ corners ≥ 1`).
-/

namespace GreendlingerDehn

/-! ### Two small walk lemmas -/

theorem LabelledWalk.exists_first_dart' {α : Type*} {G : LabelledDartGraph α}
    {u v : G.toDartGraph.Vertex} {word : Word α}
    (walk : LabelledWalk G u v word) (h : word ≠ []) :
    ∃ d, G.toDartGraph.source d = u ∧ G.label d = word.head h := by
  cases walk with
  | nil => exact absurd rfl h
  | cons d hs ht tail => exact ⟨d, hs, rfl⟩

theorem LabelledWalk.exists_last_dart' {α : Type*} {G : LabelledDartGraph α}
    {u v : G.toDartGraph.Vertex} {word : Word α}
    (walk : LabelledWalk G u v word) (h : word ≠ []) :
    ∃ d, G.toDartGraph.target d = v ∧ G.label d = word.getLast h := by
  induction walk with
  | nil => exact absurd rfl h
  | @cons u v w d hs ht tailWord tail ih =>
      by_cases htw : tailWord = []
      · subst htw
        cases tail
        exact ⟨d, ht, by simp⟩
      · obtain ⟨e, he1, he2⟩ := ih htw
        exact ⟨e, he1, by rw [he2]; simp [List.getLast_cons htw]⟩

/-! ### Reduced words and cyclically reduced words -/

theorem reducedWord_consecutive_not_inverse'
    {α : Type*} {word : Word α} (hred : FreeGroup.IsReduced word)
    (i : Nat) (hi : i + 1 < word.length) :
    word[i] ≠ inverseLetter word[i + 1] := by
  change List.IsChain
    (fun a b : Letter α => a.1 = b.1 → a.2 = b.2) word at hred
  rw [List.isChain_iff_getElem] at hred
  have hadj := hred i hi
  intro hinv
  have hgen : (word[i]).1 = (word[i + 1]).1 := by
    have h := congrArg Prod.fst hinv
    simpa [inverseLetter] using h
  have hbit := hadj hgen
  have hflip : (word[i]).2 = !(word[i + 1]).2 := by
    have h := congrArg Prod.snd hinv
    simpa [inverseLetter] using h
  cases hb : (word[i + 1]).2 <;> simp_all

theorem cyclicReducedWord_last_not_inverse_head'
    {α : Type*} {word : Word α} (hcyc : FreeGroup.IsCyclicallyReduced word)
    (hne : word ≠ []) :
    word.getLast hne ≠ inverseLetter (word.head hne) := by
  have hlast : word.getLast hne ∈ word.getLast? := by
    simp [List.getLast?_eq_getLast_of_ne_nil hne]
  have hhead : word.head hne ∈ word.head? := by
    rw [List.head?_eq_some_head hne]
    simp
  intro hinv
  have hgen : (word.getLast hne).1 = (word.head hne).1 := by
    have h := congrArg Prod.fst hinv
    simpa [inverseLetter] using h
  have hbit := hcyc.2 _ hlast _ hhead hgen
  have hflip : (word.getLast hne).2 = !(word.head hne).2 := by
    have h := congrArg Prod.snd hinv
    simpa [inverseLetter] using h
  cases hb : (word.head hne).2 <;> simp_all

/-! ### The flattened balloon boundary -/

section Flatten

variable {α : Type*} [Fintype α] [DecidableEq α] {P : SymmetrizedPresentation α}

/-- The flattened word of a list of balloons. -/
def flatWord (bs : List (ReducedRelatorBalloonData P)) : Word α :=
  (bs.map fun b => b.label.rawWord).flatten

theorem flatWord_cons (b : ReducedRelatorBalloonData P)
    (tail : List (ReducedRelatorBalloonData P)) :
    flatWord (b :: tail) = b.label.rawWord ++ flatWord tail := by
  simp [flatWord]

/-- Two adjacent letters of the flattened balloon word that do not straddle a cut position
are not inverse: they lie in one reduced balloon boundary. -/
theorem flatten_balloons_adjacent_not_inverse :
    ∀ (bs : List (ReducedRelatorBalloonData P)) (i : Nat) (h : i + 1 < (flatWord bs).length),
      i + 1 ∉ balloonCutPositions bs →
      (flatWord bs)[i]'(by omega) ≠ inverseLetter ((flatWord bs)[i + 1]'h)
  | [], i, h, _ => by simp [flatWord] at h
  | b :: tail, i, h, hcut => by
      have hflat := flatWord_cons b tail
      by_cases hlt : i + 1 < b.label.rawWord.length
      · have e1 : (flatWord (b :: tail))[i]'(by omega) = b.label.rawWord[i]'(by omega) := by
          simp only [hflat]
          exact List.getElem_append_left (by omega)
        have e2 : (flatWord (b :: tail))[i + 1]'h = b.label.rawWord[i + 1]'hlt := by
          simp only [hflat]
          exact List.getElem_append_left hlt
        rw [e1, e2]
        exact reducedWord_consecutive_not_inverse' b.boundary_reduced i hlt
      · by_cases heq : i + 1 = b.label.rawWord.length
        · exfalso
          apply hcut
          simp only [balloonCutPositions, Finset.mem_insert, Finset.mem_image]
          right
          exact ⟨0, zero_mem_balloonCutPositions tail, by omega⟩
        · have hge : b.label.rawWord.length ≤ i := by omega
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
          have hj : j + 1 < (flatWord tail).length := by
            rw [hflat] at h
            simp only [List.length_append] at h
            omega
          have hcut' : j + 1 ∉ balloonCutPositions tail := by
            intro hmem
            apply hcut
            simp only [balloonCutPositions, Finset.mem_insert, Finset.mem_image]
            right
            exact ⟨j + 1, hmem, by omega⟩
          have ih := flatten_balloons_adjacent_not_inverse tail j hj hcut'
          have e1 : (flatWord (b :: tail))[b.label.rawWord.length + j]'(by omega) =
              (flatWord tail)[j]'(by omega) := by
            simp only [hflat]
            rw [List.getElem_append_right (by omega)]
            simp
          have e2 : (flatWord (b :: tail))[b.label.rawWord.length + j + 1]'h =
              (flatWord tail)[j + 1]'hj := by
            simp only [hflat]
            rw [List.getElem_append_right (by omega)]
            simp only [show b.label.rawWord.length + j + 1 - b.label.rawWord.length = j + 1 by omega]
          rw [e1, e2]
          exact ih

/-- Every cut position of a list of balloons is identified with the starting position
through the endpoint joins, once those joins are present (shifted by `o`). -/
theorem balloonCut_eqvGen_zero (n : Nat) (J : List (Nat × Nat)) :
    ∀ (bs : List (ReducedRelatorBalloonData P)) (o : Nat),
      (∀ pair ∈ reducedBalloonEndpointPairs bs, (o + pair.1, o + pair.2) ∈ J) →
      ∀ c ∈ balloonCutPositions bs,
        Relation.EqvGen (BoundaryVertexJoinGenerator n J) (o + c) o
  | [], o, _, c, hc => by
      simp only [balloonCutPositions, Finset.mem_singleton] at hc
      subst hc
      exact Relation.EqvGen.refl _
  | b :: tail, o, hJ, c, hc => by
      have hhead : (o + 0, o + b.label.rawWord.length) ∈ J :=
        hJ (0, b.label.rawWord.length) (by simp [reducedBalloonEndpointPairs])
      have hrel : Relation.EqvGen (BoundaryVertexJoinGenerator n J)
          (o + b.label.rawWord.length) o :=
        Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (Or.inr ⟨(o + 0, o + b.label.rawWord.length), hhead, rfl, rfl⟩))
      simp only [balloonCutPositions, Finset.mem_insert, Finset.mem_image] at hc
      rcases hc with rfl | ⟨c', hc', rfl⟩
      · exact Relation.EqvGen.refl _
      · have hJ' : ∀ pair ∈ reducedBalloonEndpointPairs tail,
            (o + b.label.rawWord.length + pair.1, o + b.label.rawWord.length + pair.2) ∈ J := by
          intro pair hpair
          have := hJ ((wordPathSuffixHom b.label.rawWord
              ((tail.map fun x => x.label.rawWord).flatten)).mapVertex pair.1,
            (wordPathSuffixHom b.label.rawWord
              ((tail.map fun x => x.label.rawWord).flatten)).mapVertex pair.2)
            (by
              simp only [reducedBalloonEndpointPairs, List.mem_cons, List.mem_map]
              exact Or.inr ⟨pair, hpair, rfl⟩)
          have e1 : (wordPathSuffixHom b.label.rawWord
              ((tail.map fun x => x.label.rawWord).flatten)).mapVertex pair.1 =
              b.label.rawWord.length + pair.1 := rfl
          have e2 : (wordPathSuffixHom b.label.rawWord
              ((tail.map fun x => x.label.rawWord).flatten)).mapVertex pair.2 =
              b.label.rawWord.length + pair.2 := rfl
          rw [e1, e2] at this
          simpa [Nat.add_assoc] using this
        have ih := balloonCut_eqvGen_zero n J tail (o + b.label.rawWord.length) hJ' c' hc'
        have : o + (b.label.rawWord.length + c') = o + b.label.rawWord.length + c' := by omega
        rw [this]
        exact Relation.EqvGen.trans _ _ _ ih hrel

end Flatten

/-! ### No vertex of the finite pair-fold graph has fewer than two edge ends -/

section Seed

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- Every vertex of the finite pair-fold graph carries two distinct oriented edge ends.

A vertex with a single edge end `d` is the image of a raw boundary position `p`.
If `p` is a cut position between balloons, it is the base vertex, and the closed boundary
walk would leave along `d` and return along `d⁻¹`, which contradicts cyclic reducedness of
`w`. Otherwise both raw letters next to `p` lie in one reduced balloon word and are mapped to
`d` and `d⁻¹`, so they would be inverse letters of a reduced word. -/
theorem MinimalAreaRelatorBoundarySeed.pairFoldFinite_exists_two_darts
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    ∃ e e' : seed.pairFoldFiniteGraph.toDartGraph.Dart,
      seed.pairFoldFiniteGraph.toDartGraph.source e = v ∧
      seed.pairFoldFiniteGraph.toDartGraph.source e' = v ∧ e ≠ e' := by
  classical
  by_contra hcon
  let G := seed.pairFoldFiniteGraph.toDartGraph
  have hsingle : ∀ e e' : G.Dart, G.source e = v → G.source e' = v → e = e' := by
    intro e e' he he'
    by_contra hee
    exact hcon ⟨e, e', he, he', hee⟩
  let hh := LabelledGraphHom.comp (seed.pairFoldFiniteHom hne)
    seed.boundaryOccurrenceDartPairFold.hom
  -- a dart leaving `v`
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : G.Dart, G.source d₀ = v := by
    let _ := seed.pairFoldDartFintype
    obtain ⟨d, hd⟩ := seed.boundaryOccurrenceDartPairFold.graph.activeVertex_incident v
    rcases hd with hs | ht
    · exact ⟨d, Subtype.ext hs⟩
    · exact ⟨seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.reverse d,
        Subtype.ext
          ((seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.source_reverse d).trans ht)⟩
  -- the raw dart over it
  obtain ⟨r, hr⟩ : ∃ r : seed.balloonBoundaryGraph.toDartGraph.Dart, hh.mapDart r = d₀ := by
    obtain ⟨r, hr⟩ := seed.boundaryOccurrenceDartPairFold.hom_surjective d₀
    exact ⟨r, hr⟩
  have hv : hh.mapVertex (seed.balloonBoundaryGraph.toDartGraph.source r) = v := by
    refine (hh.map_source r).symm.trans ?_
    rw [hr]
    exact hd₀
  obtain ⟨p, hpN, hrp⟩ : ∃ p : Nat, p ≤ seed.boundary.reducedLiteralBoundary.length ∧
      seed.balloonBoundaryGraph.toDartGraph.source r =
        Quotient.mk (BoundaryVertexJoinSetoid seed.boundary.reducedLiteralBoundary.length
          seed.balloonEndpointPairs) p := by
    refine ⟨if r.2 then r.1.val + 1 else r.1.val, ?_, rfl⟩
    have := r.1.isLt
    split_ifs <;> omega
  rw [hrp] at hv
  have hword : w.toWord ≠ [] := fun h => hne (FreeGroup.toWord_eq_nil_iff.mp h)
  by_cases hcut : p ∈ balloonCutPositions seed.boundary.reducedBalloons
  · -- the base vertex
    have hq : (Quotient.mk (BoundaryVertexJoinSetoid seed.boundary.reducedLiteralBoundary.length
          seed.balloonEndpointPairs) p : WordBoundaryVertexWithJoins
            seed.boundary.reducedLiteralBoundary seed.balloonEndpointPairs) =
        Quotient.mk (BoundaryVertexJoinSetoid seed.boundary.reducedLiteralBoundary.length
          seed.balloonEndpointPairs) 0 := by
      apply Quotient.sound
      have h := balloonCut_eqvGen_zero seed.boundary.reducedLiteralBoundary.length
        seed.balloonEndpointPairs seed.boundary.reducedBalloons 0
        (by
          intro pair hpair
          have hpe : ((0 : Nat) + pair.1, (0 : Nat) + pair.2) = pair := by simp
          rw [hpe]
          exact hpair) p hcut
      have h' : Relation.EqvGen (BoundaryVertexJoinGenerator
          seed.boundary.reducedLiteralBoundary.length seed.balloonEndpointPairs) p 0 := by
        simpa using h
      exact h'
    have hbase : v = seed.pairFoldFiniteBasepoint hne := by
      rw [← hv, hq]
      rfl
    obtain ⟨d₁, hd₁s, hd₁l⟩ := (seed.pairFoldFiniteBoundaryLoop hne).exists_first_dart' hword
    obtain ⟨d₂, hd₂t, hd₂l⟩ := (seed.pairFoldFiniteBoundaryLoop hne).exists_last_dart' hword
    have h1 : G.source d₁ = v := hd₁s.trans hbase.symm
    have h2 : G.source (G.reverse d₂) = v :=
      ((G.source_reverse d₂).trans hd₂t).trans hbase.symm
    have heq := hsingle d₁ (G.reverse d₂) h1 h2
    have hlab := seed.pairFoldFiniteGraph.label_reverse d₂
    rw [heq, hlab, hd₂l] at hd₁l
    apply cyclicReducedWord_last_not_inverse_head' hcyc hword
    rw [← hd₁l, inverseLetter_inverseLetter]
  · -- an interior position of one reduced balloon word
    have h0 : p ≠ 0 := by
      rintro rfl
      exact hcut (zero_mem_balloonCutPositions _)
    have hN : p ≠ seed.boundary.reducedLiteralBoundary.length := by
      intro hp
      apply hcut
      rw [hp]
      exact total_mem_balloonCutPositions seed.boundary.reducedBalloons
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
    have hlt : i + 1 < seed.boundary.reducedLiteralBoundary.length := by omega
    let r₁ : seed.balloonBoundaryGraph.toDartGraph.Dart := (⟨i + 1, hlt⟩, false)
    let r₂ : seed.balloonBoundaryGraph.toDartGraph.Dart := (⟨i, by omega⟩, true)
    have hs₁ : seed.balloonBoundaryGraph.toDartGraph.source r₁ =
        Quotient.mk (BoundaryVertexJoinSetoid seed.boundary.reducedLiteralBoundary.length
          seed.balloonEndpointPairs) (i + 1) := rfl
    have hs₂ : seed.balloonBoundaryGraph.toDartGraph.source r₂ =
        Quotient.mk (BoundaryVertexJoinSetoid seed.boundary.reducedLiteralBoundary.length
          seed.balloonEndpointPairs) (i + 1) := rfl
    have hd₁ : G.source (hh.mapDart r₁) = v := by
      rw [hh.map_source, hs₁]; exact hv
    have hd₂ : G.source (hh.mapDart r₂) = v := by
      rw [hh.map_source, hs₂]; exact hv
    have heq := hsingle _ _ hd₁ hd₂
    have hl := congrArg seed.pairFoldFiniteGraph.label heq
    rw [hh.map_label, hh.map_label] at hl
    have hadj := flatten_balloons_adjacent_not_inverse seed.boundary.reducedBalloons i
      hlt (by simpa using hcut)
    apply hadj
    change seed.boundary.reducedLiteralBoundary[i]'(by omega) =
      inverseLetter (seed.boundary.reducedLiteralBoundary[i + 1]'hlt)
    have e1 : seed.balloonBoundaryGraph.label r₁ =
        seed.boundary.reducedLiteralBoundary[i + 1]'hlt := rfl
    have e2 : seed.balloonBoundaryGraph.label r₂ =
        inverseLetter (seed.boundary.reducedLiteralBoundary[i]'(by omega)) := rfl
    have hl' : seed.boundary.reducedLiteralBoundary[i + 1]'hlt =
        inverseLetter (seed.boundary.reducedLiteralBoundary[i]'(by omega)) :=
      e1.symm.trans (hl.trans e2)
    rw [hl', inverseLetter_inverseLetter]

theorem MinimalAreaRelatorBoundarySeed.pairFoldVertexLinkDart_two_le
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    2 ≤ Fintype.card (seed.PairFoldVertexLinkDart hne v) := by
  obtain ⟨e, e', he, he', hee'⟩ := seed.pairFoldFinite_exists_two_darts hne hcyc v
  have h : 1 < Fintype.card (seed.PairFoldVertexLinkDart hne v) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨e, he⟩, ⟨e', he'⟩, fun h => hee' (congrArg Subtype.val h)⟩
  omega

end Seed

/-! ### The profile: counts, doubly exposed corners and the corner data -/

section Profile

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The number of face corners at a vertex of the finite pair-fold graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldCornerCount
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) : Nat :=
  @Fintype.card (seed.PairFoldFaceCornerAtVertex hne v)
    (seed.pairFoldFaceCornerAtVertexFintype hne v)

/-- The number of oriented edge ends (darts leaving the vertex). -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldDartCount
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) : Nat :=
  @Fintype.card (seed.PairFoldVertexLinkDart hne v)
    (seed.pairFoldVertexLinkDartFintype hne v)

theorem MinimalAreaRelatorBoundarySeed.pairFoldCornerCount_le_dartCount
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    seed.pairFoldCornerCount hne v ≤ seed.pairFoldDartCount hne v :=
  seed.pairFoldCellLinkAt_corner_card_le_dart_card hne v

theorem MinimalAreaRelatorBoundarySeed.two_le_pairFoldDartCount
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    2 ≤ seed.pairFoldDartCount hne v := by
  have h := seed.pairFoldVertexLinkDart_two_le hne hcyc v
  unfold MinimalAreaRelatorBoundarySeed.pairFoldDartCount
  convert h

/-! Corner ends and doubly exposed corners. -/

/-- One of the two end germs of a corner: `true` is its source germ, `false` its mate. -/
noncomputable def MinimalAreaRelatorBoundarySeed.cornerGerm
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (c : seed.PairFoldFaceCornerAtVertex hne v) (b : Bool) :
    seed.PairFoldFaceGermsAtVertex hne v :=
  if b then ⟨(c.1, false), c.2⟩
  else seed.pairFoldFaceCornerMateAtVertex hne ⟨(c.1, false), c.2⟩

/-- One of the two edge ends of a corner. -/
noncomputable def MinimalAreaRelatorBoundarySeed.cornerEnd
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (c : seed.PairFoldFaceCornerAtVertex hne v) (b : Bool) :
    seed.PairFoldVertexLinkDart hne v :=
  seed.pairFoldFaceGermOutDart hne (seed.cornerGerm hne c b)

/-- A corner whose two adjacent sides are both exposed (have no partner): its two edge ends
carry no other corner, so it is a single-corner path component of the link. -/
def MinimalAreaRelatorBoundarySeed.CornerEE
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (c : seed.PairFoldFaceCornerAtVertex hne v) : Prop :=
  seed.pairFoldFaceSidePartner? c.1 = none ∧
    seed.pairFoldFaceSidePartner? (seed.pairFoldFaceSidePrev c.1) = none

theorem MinimalAreaRelatorBoundarySeed.cornerGerm_val
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (c : seed.PairFoldFaceCornerAtVertex hne v) :
    (seed.cornerGerm hne c true).1 = (c.1, false) ∧
      (seed.cornerGerm hne c false).1 = (seed.pairFoldFaceSidePrev c.1, true) := by
  constructor
  · simp [MinimalAreaRelatorBoundarySeed.cornerGerm]
  · simp [MinimalAreaRelatorBoundarySeed.cornerGerm,
      MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMateAtVertex,
      MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate]

theorem MinimalAreaRelatorBoundarySeed.cornerGerm_inj
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    {c c' : seed.PairFoldFaceCornerAtVertex hne v} {x y : Bool}
    (h : seed.cornerGerm hne c' y = seed.cornerGerm hne c x) : c' = c ∧ y = x := by
  have h' := congrArg Subtype.val h
  obtain ⟨h1, h2⟩ := seed.cornerGerm_val hne c
  obtain ⟨h1', h2'⟩ := seed.cornerGerm_val hne c'
  cases x <;> cases y
  · rw [h2, h2'] at h'
    have hs : seed.pairFoldFaceSidePrev c'.1 = seed.pairFoldFaceSidePrev c.1 :=
      congrArg Prod.fst h'
    have : c'.1 = c.1 := by
      have := congrArg seed.pairFoldFaceSideNext hs
      simpa [MinimalAreaRelatorBoundarySeed.pairFoldFaceSideNext,
        MinimalAreaRelatorBoundarySeed.pairFoldFaceSidePrev] using this
    exact ⟨Subtype.ext this, rfl⟩
  · rw [h1', h2] at h'
    exact absurd (congrArg Prod.snd h') (by simp)
  · rw [h2', h1] at h'
    exact absurd (congrArg Prod.snd h') (by simp)
  · rw [h1, h1'] at h'
    exact ⟨Subtype.ext (congrArg Prod.fst h'), rfl⟩

/-- A germ whose side is exposed is the only germ over its edge end. -/
theorem MinimalAreaRelatorBoundarySeed.exposed_germ_unique
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (g g' : seed.PairFoldFaceGermsAtVertex hne v)
    (hg : seed.pairFoldFaceSidePartner? g.1.1 = none)
    (h : seed.pairFoldFaceGermOutDart hne g' = seed.pairFoldFaceGermOutDart hne g) :
    g' = g := by
  rcases (seed.pairFoldFaceGermOutDart_eq_iff hne g' g).mp h with h1 | h1
  · exact h1
  · exfalso
    have := seed.pairFoldFaceSidePartner?_of_shareEdge _ _
      (seed.pairFoldFaceSidesShareEdge_symm h1.1)
    rw [hg] at this
    exact absurd this (by simp)

/-- The edge ends of a doubly exposed corner belong to no other corner. -/
theorem MinimalAreaRelatorBoundarySeed.cornerEnd_eq_of_ee
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    {c c' : seed.PairFoldFaceCornerAtVertex hne v} (hc : seed.CornerEE hne c) {x y : Bool}
    (h : seed.cornerEnd hne c' y = seed.cornerEnd hne c x) : c' = c ∧ y = x := by
  apply seed.cornerGerm_inj hne
  apply seed.exposed_germ_unique hne _ _ _ h
  obtain ⟨h1, h2⟩ := seed.cornerGerm_val hne c
  cases x
  · rw [h2]; exact hc.2
  · rw [h1]; exact hc.1

theorem MinimalAreaRelatorBoundarySeed.cornerEnd_ne
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex}
    (c : seed.PairFoldFaceCornerAtVertex hne v) :
    seed.cornerEnd hne c true ≠ seed.cornerEnd hne c false := by
  have := seed.pairFoldFaceGermOutDart_ne_cornerMate hne (seed.cornerGerm hne c true)
  simpa [MinimalAreaRelatorBoundarySeed.cornerEnd, MinimalAreaRelatorBoundarySeed.cornerGerm]
    using this

theorem MinimalAreaRelatorBoundarySeed.cornerEnd_true_injective
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex} :
    Function.Injective (fun c : seed.PairFoldFaceCornerAtVertex hne v =>
      seed.cornerEnd hne c true) := by
  intro c c' h
  rcases (seed.pairFoldFaceGermOutDart_eq_iff hne _ _).mp h with h1 | h1
  · exact (seed.cornerGerm_inj hne h1.symm).1.symm
  · exact absurd rfl h1.2

open Classical in
/-- The number of doubly exposed corners at a vertex. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldEECount
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) : Nat :=
  (Finset.univ.filter fun c : seed.PairFoldFaceCornerAtVertex hne v => seed.CornerEE hne c).card

open Classical in
/-- **Counting at a vertex.** Each doubly exposed corner is a single-corner path component, using
two edge ends of the vertex that no other corner uses. Hence `corners + #ee ≤ darts`, and if some
corner is not doubly exposed, two further edge ends remain. -/
theorem MinimalAreaRelatorBoundarySeed.ee_counting
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    seed.pairFoldCornerCount hne v + seed.pairFoldEECount hne v ≤ seed.pairFoldDartCount hne v ∧
      seed.pairFoldEECount hne v ≤ seed.pairFoldCornerCount hne v ∧
      (seed.pairFoldEECount hne v < seed.pairFoldCornerCount hne v →
        2 * seed.pairFoldEECount hne v + 2 ≤ seed.pairFoldDartCount hne v) := by
  let EE := Finset.univ.filter fun c : seed.PairFoldFaceCornerAtVertex hne v =>
    seed.CornerEE hne c
  let NE := Finset.univ.filter fun c : seed.PairFoldFaceCornerAtVertex hne v =>
    ¬ seed.CornerEE hne c
  let eeDarts : Finset (seed.PairFoldVertexLinkDart hne v) :=
    (EE ×ˢ (Finset.univ : Finset Bool)).image fun p => seed.cornerEnd hne p.1 p.2
  have hC : EE.card + NE.card = seed.pairFoldCornerCount hne v := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (seed.PairFoldFaceCornerAtVertex hne v)))
      (fun c => seed.CornerEE hne c)
    rw [Finset.card_univ] at this
    exact this
  have hz : seed.pairFoldEECount hne v = EE.card := rfl
  have hinj : Set.InjOn (fun p : seed.PairFoldFaceCornerAtVertex hne v × Bool =>
      seed.cornerEnd hne p.1 p.2) ↑(EE ×ˢ (Finset.univ : Finset Bool)) := by
    rintro ⟨c, x⟩ hp ⟨c', y⟩ hp' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, EE] at hp hp'
    have h' : seed.cornerEnd hne c x = seed.cornerEnd hne c' y := h
    obtain ⟨h1, h2⟩ := seed.cornerEnd_eq_of_ee hne hp h'.symm
    subst h1
    subst h2
    rfl
  have hcardEE : eeDarts.card = 2 * EE.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
      Fintype.card_bool]
    ring
  have hnotin : ∀ c ∈ NE, ∀ b, seed.cornerEnd hne c b ∉ eeDarts := by
    intro c hc b hmem
    simp only [NE, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hmem
    simp only [EE, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp
    have hcp := (seed.cornerEnd_eq_of_ee hne hp hpe.symm).1
    exact hc (hcp ▸ hp)
  have hsd : (Finset.univ \ eeDarts).card + eeDarts.card =
      seed.pairFoldDartCount hne v := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    rfl
  have hle : NE.card ≤ (Finset.univ \ eeDarts).card := by
    apply Finset.card_le_card_of_injOn (fun c => seed.cornerEnd hne c true)
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, hnotin c (Finset.mem_coe.mp hc) true⟩
    · exact (seed.cornerEnd_true_injective hne).injOn
  refine ⟨by omega, by omega, fun hlt => ?_⟩
  have hne' : NE.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨c, hc⟩ := hne'
  have h2 : 1 < (Finset.univ \ eeDarts).card := by
    apply Finset.one_lt_card.mpr
    refine ⟨seed.cornerEnd hne c true, ?_, seed.cornerEnd hne c false, ?_,
      seed.cornerEnd_ne hne c⟩
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact hnotin c hc true
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact hnotin c hc false
  omega

/-! The numerical corner datum. -/

/-- An exterior corner with the angle `a`, clamped to the cap `1/2`. -/
def FaceCorner.clampExt (a : ℚ) : FaceCorner := .exterior (min a (1 / 2)) (min_le_right _ _)

/-- An interior corner with the angle `a`, clamped to the cap `2/3`. -/
def FaceCorner.clampInt (a : ℚ) : FaceCorner := .interior (min a (2 / 3)) (min_le_right _ _)

@[simp] theorem FaceCorner.clampExt_angle (a : ℚ) : (FaceCorner.clampExt a).angle = min a (1 / 2) :=
  rfl

@[simp] theorem FaceCorner.clampInt_angle (a : ℚ) : (FaceCorner.clampInt a).angle = min a (2 / 3) :=
  rfl

/-- The corner datum at a vertex with `D` edge ends, `C` corners and `z` doubly exposed corners:
flat at a vertex with two edge ends; interior `2/C` at a circle link (`D = C`); at a link with
`D = C + 1` the doubly exposed corner (a path component of its own) gets angle `0` and the other
corners share the angle `1` equally; angle `0` when `D ≥ C + 2`. -/
noncomputable def cornerDatumOfCounts (D C z : Nat) (ee : Bool) : FaceCorner :=
  if D = 2 then .flat
  else if D = C then FaceCorner.clampInt (2 / (C : ℚ))
  else if D = C + 1 then
    (if ee then FaceCorner.clampExt 0 else FaceCorner.clampExt (1 / ((C - z : Nat) : ℚ)))
  else FaceCorner.clampExt 0

theorem cornerDatumOfCounts_eq_flat_iff (D C z : Nat) (ee : Bool) :
    cornerDatumOfCounts D C z ee = .flat ↔ D = 2 := by
  unfold cornerDatumOfCounts
  split_ifs <;> simp_all [FaceCorner.clampInt, FaceCorner.clampExt]

theorem cdc_two (D C z : Nat) (ee : Bool) (h : D = 2) :
    cornerDatumOfCounts D C z ee = .flat := (cornerDatumOfCounts_eq_flat_iff D C z ee).mpr h

theorem cdc_circle (D C z : Nat) (ee : Bool) (h2 : D ≠ 2) (h : D = C) :
    cornerDatumOfCounts D C z ee = FaceCorner.clampInt (2 / (C : ℚ)) := by
  subst h
  simp [cornerDatumOfCounts, h2]

theorem cdc_ee (D C z : Nat) (h2 : D ≠ 2) (h : D ≠ C) (h1 : D = C + 1) :
    cornerDatumOfCounts D C z true = FaceCorner.clampExt 0 := by
  subst h1
  simp [cornerDatumOfCounts, h2]

theorem cdc_ne (D C z : Nat) (h2 : D ≠ 2) (h : D ≠ C) (h1 : D = C + 1) :
    cornerDatumOfCounts D C z false = FaceCorner.clampExt (1 / ((C - z : Nat) : ℚ)) := by
  subst h1
  simp [cornerDatumOfCounts, h2]

theorem cdc_big (D C z : Nat) (ee : Bool) (h2 : D ≠ 2) (h : D ≠ C) (h1 : D ≠ C + 1) :
    cornerDatumOfCounts D C z ee = FaceCorner.clampExt 0 := by
  unfold cornerDatumOfCounts
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The local angle inequality for the numerical corner data. -/
theorem cornerDatumOfCounts_angle_ineq (D C z : Nat) (h1 : C ≤ D) (h2 : 2 ≤ D)
    (h3 : C + z ≤ D) (hzC : z ≤ C) (h4 : z < C → 2 * z + 2 ≤ D) :
    (2 : ℚ) ≤ (z : ℚ) * (cornerDatumOfCounts D C z true).angle +
      ((C - z : Nat) : ℚ) * (cornerDatumOfCounts D C z false).angle + ((D - C : Nat) : ℚ) := by
  have hcz : ((C - z : Nat) : ℚ) = (C : ℚ) - (z : ℚ) := by rw [Nat.cast_sub hzC]
  have hdc : ((D - C : Nat) : ℚ) = (D : ℚ) - (C : ℚ) := by rw [Nat.cast_sub h1]
  by_cases hD2 : D = 2
  · have hA : ∀ b, (cornerDatumOfCounts D C z b).angle = 1 := by
      intro b
      rw [cdc_two D C z b hD2]
      rfl
    rw [hA true, hA false, hcz, hdc]
    have : (D : ℚ) = 2 := by exact_mod_cast hD2
    linarith
  by_cases hDC : D = C
  · have hz0 : z = 0 := by omega
    have hD3 : (3 : ℚ) ≤ C := by exact_mod_cast (show 3 ≤ C by omega)
    have hA : (cornerDatumOfCounts D C z false).angle = 2 / (C : ℚ) := by
      rw [cdc_circle D C z false hD2 hDC, FaceCorner.clampInt_angle]
      apply min_eq_left
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hCpos : (C : ℚ) ≠ 0 := by positivity
    have hDCq : (D : ℚ) = C := by exact_mod_cast hDC
    rw [hA, hdc, hcz, hz0, hDCq]
    simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero, sub_self, add_zero]
    rw [mul_div_cancel₀ _ hCpos]
  by_cases hDC1 : D = C + 1
  · have hz1 : z ≤ 1 := by omega
    have hC2 : 2 ≤ C := by omega
    have hAEE : (cornerDatumOfCounts D C z true).angle = 0 := by
      rw [cdc_ee D C z hD2 hDC hDC1, FaceCorner.clampExt_angle]
      norm_num
    have hd1 : (D : ℚ) - C = 1 := by
      have : (D : ℚ) = C + 1 := by exact_mod_cast hDC1
      linarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz1 with hz | hz
    · have hC2' : (2 : ℚ) ≤ C := by exact_mod_cast hC2
      have hA : (cornerDatumOfCounts D C z false).angle = 1 / (C : ℚ) := by
        rw [cdc_ne D C z hD2 hDC hDC1, FaceCorner.clampExt_angle, hz, Nat.sub_zero]
        apply min_eq_left
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [hA, hAEE, hdc, hcz, hz, hd1]
      have hCpos : (C : ℚ) ≠ 0 := by positivity
      simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
      rw [mul_one_div_cancel hCpos]
      norm_num
    · have hC3 : 3 ≤ C := by
        have := h4 (by omega)
        omega
      have hC3' : (3 : ℚ) ≤ C := by exact_mod_cast hC3
      have hCz : (C : ℚ) - 1 ≠ 0 := by linarith
      have hA : (cornerDatumOfCounts D C z false).angle = 1 / ((C : ℚ) - 1) := by
        rw [cdc_ne D C z hD2 hDC hDC1, FaceCorner.clampExt_angle, hz,
          Nat.cast_sub (by omega), Nat.cast_one]
        apply min_eq_left
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      rw [hA, hAEE, hdc, hcz, hz, hd1]
      simp only [Nat.cast_one, mul_zero, zero_add]
      rw [mul_one_div_cancel hCz]
      norm_num
  · have hD : C + 2 ≤ D := by omega
    have hA : ∀ b, (cornerDatumOfCounts D C z b).angle = 0 := by
      intro b
      rw [cdc_big D C z b hD2 hDC hDC1, FaceCorner.clampExt_angle]
      norm_num
    rw [hA true, hA false, hdc]
    have : (C : ℚ) + 2 ≤ D := by exact_mod_cast hD
    simp only [mul_zero, zero_add]
    linarith

/-- A doubly exposed corner has a flat datum or angle zero, whenever `z ≥ 1`. -/
theorem cornerDatumOfCounts_ee (D C z : Nat) (h3 : C + z ≤ D) (hz : 1 ≤ z) :
    cornerDatumOfCounts D C z true = .flat ∨ (cornerDatumOfCounts D C z true).angle = 0 := by
  by_cases hD2 : D = 2
  · exact Or.inl (cdc_two D C z true hD2)
  · right
    have hDC : D ≠ C := by omega
    by_cases hDC1 : D = C + 1
    · rw [cdc_ee D C z hD2 hDC hDC1, FaceCorner.clampExt_angle]
      norm_num
    · rw [cdc_big D C z true hD2 hDC hDC1, FaceCorner.clampExt_angle]
      norm_num

open Classical in
/-- The corner datum at a corner of a vertex of the finite pair-fold graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.vertexCornerDatum
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex)
    (c : seed.PairFoldFaceCornerAtVertex hne v) : FaceCorner :=
  cornerDatumOfCounts (seed.pairFoldDartCount hne v) (seed.pairFoldCornerCount hne v)
    (seed.pairFoldEECount hne v) (decide (seed.CornerEE hne c))

open Classical in
/-- The vertex-link profile at a vertex of the finite pair-fold graph: `corners` is the
number of face corners at the vertex, `darts` the number of oriented edge ends, and the datum of
a corner is `vertexCornerDatum`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldVertexLinkProfile
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) : VertexLinkProfile where
  corners := seed.pairFoldCornerCount hne v
  darts := seed.pairFoldDartCount hne v
  datum i := seed.vertexCornerDatum hne v
    ((@Fintype.equivFin _ (seed.pairFoldFaceCornerAtVertexFintype hne v)).symm i)
  corners_le_darts := seed.pairFoldCornerCount_le_dartCount hne v
  angle_ineq := by
    let e := (@Fintype.equivFin _ (seed.pairFoldFaceCornerAtVertexFintype hne v)).symm
    have hsum : (∑ i : Fin (seed.pairFoldCornerCount hne v),
        (seed.vertexCornerDatum hne v (e i)).angle) =
        ∑ c : seed.PairFoldFaceCornerAtVertex hne v, (seed.vertexCornerDatum hne v c).angle :=
      Equiv.sum_comp e (fun c => (seed.vertexCornerDatum hne v c).angle)
    have hcases : ∀ c : seed.PairFoldFaceCornerAtVertex hne v,
        (seed.vertexCornerDatum hne v c).angle =
          if seed.CornerEE hne c then
            (cornerDatumOfCounts (seed.pairFoldDartCount hne v) (seed.pairFoldCornerCount hne v)
              (seed.pairFoldEECount hne v) true).angle
          else
            (cornerDatumOfCounts (seed.pairFoldDartCount hne v) (seed.pairFoldCornerCount hne v)
              (seed.pairFoldEECount hne v) false).angle := by
      intro c
      unfold MinimalAreaRelatorBoundarySeed.vertexCornerDatum
      by_cases h : seed.CornerEE hne c <;> simp [h]
    have hC : (Finset.univ.filter fun c : seed.PairFoldFaceCornerAtVertex hne v =>
        seed.CornerEE hne c).card +
        (Finset.univ.filter fun c : seed.PairFoldFaceCornerAtVertex hne v =>
          ¬ seed.CornerEE hne c).card = seed.pairFoldCornerCount hne v := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (seed.PairFoldFaceCornerAtVertex hne v)))
        (fun c => seed.CornerEE hne c)
      rw [Finset.card_univ] at this
      exact this
    have hsplit : (∑ c : seed.PairFoldFaceCornerAtVertex hne v,
        (seed.vertexCornerDatum hne v c).angle) =
        (seed.pairFoldEECount hne v : ℚ) *
          (cornerDatumOfCounts (seed.pairFoldDartCount hne v) (seed.pairFoldCornerCount hne v)
            (seed.pairFoldEECount hne v) true).angle +
        ((seed.pairFoldCornerCount hne v - seed.pairFoldEECount hne v : Nat) : ℚ) *
          (cornerDatumOfCounts (seed.pairFoldDartCount hne v) (seed.pairFoldCornerCount hne v)
            (seed.pairFoldEECount hne v) false).angle := by
      simp only [hcases]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hz : seed.pairFoldEECount hne v =
          (Finset.univ.filter fun c : seed.PairFoldFaceCornerAtVertex hne v =>
            seed.CornerEE hne c).card := rfl
      have : seed.pairFoldCornerCount hne v - seed.pairFoldEECount hne v =
          (Finset.univ.filter fun c : seed.PairFoldFaceCornerAtVertex hne v =>
            ¬ seed.CornerEE hne c).card := by omega
      rw [this]
      rfl
    have hnum := cornerDatumOfCounts_angle_ineq (seed.pairFoldDartCount hne v)
      (seed.pairFoldCornerCount hne v) (seed.pairFoldEECount hne v)
      (seed.pairFoldCornerCount_le_dartCount hne v) (seed.two_le_pairFoldDartCount hne hcyc v)
      (seed.ee_counting hne v).1 (seed.ee_counting hne v).2.1 (seed.ee_counting hne v).2.2
    change (2 : ℚ) ≤ (∑ i : Fin (seed.pairFoldCornerCount hne v),
        (seed.vertexCornerDatum hne v (e i)).angle) +
      ((seed.pairFoldDartCount hne v - seed.pairFoldCornerCount hne v : Nat) : ℚ)
    rw [hsum, hsplit]
    exact hnum

end Profile

/-! ### The dart count: `∑ v, darts v = 2 * #edges` -/

/-- In a dart graph without fixed darts of reversal, every unoriented edge class consists of
exactly two darts. -/
theorem DartGraph.natCard_dart_eq_two_mul_natCard_unorientedClass (G : DartGraph)
    [Finite G.Dart] [Finite (UnorientedDartClass G)]
    (hfree : ∀ d, G.reverse d ≠ d) :
    Nat.card G.Dart = 2 * Nat.card (UnorientedDartClass G) := by
  classical
  have hfiber : ∀ q : UnorientedDartClass G,
      Nat.card {d : G.Dart // (Quotient.mk (UnorientedDartSetoid G) d : UnorientedDartClass G) = q}
        = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d =>
        rw [Nat.card_eq_two_iff]
        refine ⟨⟨d, rfl⟩, ⟨G.reverse d, unorientedDartClass_eq_of_reverse rfl⟩, ?_, ?_⟩
        · intro h
          exact hfree d (congrArg Subtype.val h).symm
        · ext ⟨e, he⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
          rcases (unorientedDartClass_eq_iff e d).mp he with h | h
          · left; exact Subtype.ext h
          · right; exact Subtype.ext h
  have hFin : Fintype (UnorientedDartClass G) := Fintype.ofFinite _
  calc
    Nat.card G.Dart =
        Nat.card (Σ q : UnorientedDartClass G, {d : G.Dart //
          (Quotient.mk (UnorientedDartSetoid G) d : UnorientedDartClass G) = q}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv
        (fun d : G.Dart => (Quotient.mk (UnorientedDartSetoid G) d : UnorientedDartClass G)))).symm
    _ = ∑ q : UnorientedDartClass G, Nat.card {d : G.Dart //
          (Quotient.mk (UnorientedDartSetoid G) d : UnorientedDartClass G) = q} := by
      rw [Nat.card_sigma]
    _ = ∑ _q : UnorientedDartClass G, 2 := Finset.sum_congr rfl (fun q _ => hfiber q)
    _ = 2 * Nat.card (UnorientedDartClass G) := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

section DartCount

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The darts of the direct pair-fold quotient are not fixed by reversal. -/
theorem MinimalAreaRelatorBoundarySeed.pairFoldGraph_reverse_ne
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (d : seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.Dart) :
    seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.reverse d ≠ d := by
  intro h
  have hlabel := congrArg seed.boundaryOccurrenceDartPairFold.graph.label h
  rw [seed.boundaryOccurrenceDartPairFold.graph.label_reverse] at hlabel
  cases hl : seed.boundaryOccurrenceDartPairFold.graph.label d with
  | mk generator sign =>
      simp [hl, inverseLetter] at hlabel

/-- Twice the number of folded edge classes is the number of darts. -/
theorem MinimalAreaRelatorBoundarySeed.natCard_pairFoldDart_eq_two_mul
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) :
    Nat.card seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.Dart =
      2 * Nat.card seed.PairFoldEdgeClass := by
  let _ := seed.pairFoldDartFintype
  let _ := seed.pairFoldEdgeClassFintype
  exact DartGraph.natCard_dart_eq_two_mul_natCard_unorientedClass _
    seed.pairFoldGraph_reverse_ne

/-- The vertex-link darts of all vertices together are all the darts of the finite
pair-fold graph. -/
theorem MinimalAreaRelatorBoundarySeed.sum_pairFoldDartCount
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    [Fintype seed.pairFoldFiniteGraph.toDartGraph.Vertex] :
    (∑ v : seed.pairFoldFiniteGraph.toDartGraph.Vertex, seed.pairFoldDartCount hne v) =
      Nat.card seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.Dart := by
  classical
  have hdartFinite : Finite seed.pairFoldFiniteGraph.toDartGraph.Dart := by
    let _ := seed.pairFoldDartFintype
    change Finite seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.Dart
    infer_instance
  have h1 : Nat.card seed.boundaryOccurrenceDartPairFold.graph.toDartGraph.Dart =
      Nat.card (Σ v : seed.pairFoldFiniteGraph.toDartGraph.Vertex,
        {d : seed.pairFoldFiniteGraph.toDartGraph.Dart //
          seed.pairFoldFiniteGraph.toDartGraph.source d = v}) :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv
      (seed.pairFoldFiniteGraph.toDartGraph.source))).symm
  rw [h1, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  exact (@Nat.card_eq_fintype_card (seed.PairFoldVertexLinkDart hne v)
    (seed.pairFoldVertexLinkDartFintype hne v)).symm

/-- `darts_total` of `LinkCornerMapData`: the edge ends over all vertices count each folded
edge class twice. -/
theorem MinimalAreaRelatorBoundarySeed.sum_pairFoldDartCount_eq_two_mul
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    [Fintype seed.pairFoldFiniteGraph.toDartGraph.Vertex] [Fintype seed.PairFoldEdgeClass] :
    (∑ v : seed.pairFoldFiniteGraph.toDartGraph.Vertex, seed.pairFoldDartCount hne v) =
      2 * Fintype.card seed.PairFoldEdgeClass := by
  rw [seed.sum_pairFoldDartCount hne, seed.natCard_pairFoldDart_eq_two_mul,
    Nat.card_eq_fintype_card]

end DartCount

/-! ### Corners, faces and the assembled `LinkCornerMapData` -/

section Assembly

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- Decidable equality on the finite vertex type (classical). -/
noncomputable instance MinimalAreaRelatorBoundarySeed.pairFoldFiniteVertexDecidableEq
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) :
    DecidableEq seed.pairFoldFiniteGraph.toDartGraph.Vertex :=
  Classical.decEq _

/-- The corner occurrence (an indexed relator side whose source germ lies at `v`)
represented by the `i`-th corner of the link profile at `v`. The identification of
`Fin corners_v` with the corner occurrences is `Fintype.equivFin`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldCornerOccurrence
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (c : LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc)) :
    seed.PairFoldFaceCornerAtVertex hne c.1 :=
  (@Fintype.equivFin (seed.PairFoldFaceCornerAtVertex hne c.1)
    (seed.pairFoldFaceCornerAtVertexFintype hne c.1)).symm (Fin.cast rfl c.2)

/-- The face (balloon index) of a link corner: the balloon of its relator side. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldCornerFace
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (c : LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc)) :
    Fin seed.boundary.reducedBalloons.length :=
  (seed.pairFoldCornerOccurrence hne hcyc c).1.1

/-- The corner list of a face, exactly as in `LinkCornerMapData.faceCorners`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerList
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) : List FaceCorner :=
  ((Finset.univ.filter fun c : LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc) =>
      seed.pairFoldCornerFace hne hcyc c = f).toList).map
    (fun c => (seed.pairFoldVertexLinkProfile hne hcyc c.1).cornerDatum c.2)

/-- The classification of the faces into kinds, with the hypotheses that
`CurvatureFace` needs about the corner list of each face. This is the input that remains to be
supplied (it is where the small cancellation hypothesis and the shell analysis enter). -/
structure MinimalAreaRelatorBoundarySeed.PairFoldFaceKindData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) where
  kind : Fin seed.boundary.reducedBalloons.length → CurvatureFaceKind
  internal_sides : ∀ f, kind f = .internal →
    7 ≤ FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f)
  external_weight : ∀ f, kind f = .external →
    2 ≤ FaceCorner.weight (seed.pairFoldFaceCornerList hne hcyc f)
  shell_sides : ∀ f i, kind f = .shell i →
    FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) = i + 1
  shell_exteriorCorners : ∀ f i, 4 ≤ i → kind f = .shell i →
    2 ≤ FaceCorner.exteriorCount (seed.pairFoldFaceCornerList hne hcyc f)

/-- The link-corner map data of the finite pair-fold complex, given the face classification. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldLinkCornerMapData
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (K : seed.PairFoldFaceKindData hne hcyc) :
    LinkCornerMapData seed.pairFoldFiniteGraph.toDartGraph.Vertex seed.PairFoldEdgeClass
      (Fin seed.boundary.reducedBalloons.length) where
  link := seed.pairFoldVertexLinkProfile hne hcyc
  cornerFace := seed.pairFoldCornerFace hne hcyc
  faces := fun f =>
    { kind := K.kind f
      corners := seed.pairFoldFaceCornerList hne hcyc f
      internal_sides := K.internal_sides f
      external_weight := K.external_weight f
      shell_sides := K.shell_sides f
      shell_exteriorCorners := K.shell_exteriorCorners f }
  faceCorners := fun _ => rfl
  euler := seed.pairFoldFinite_euler hne
  darts_total := seed.sum_pairFoldDartCount_eq_two_mul hne

/-- The link corners are in bijection with the relator-side occurrences: the corner indexed by
a side is the corner at the quotient vertex of its source germ. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldLinkCornerEquivSide
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) :
    LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc) ≃ seed.RelatorSideOccurrence :=
  (Equiv.sigmaCongrRight (β₂ := fun v => seed.PairFoldFaceCornerAtVertex hne v)
    (fun v => (@Fintype.equivFin (seed.PairFoldFaceCornerAtVertex hne v)
      (seed.pairFoldFaceCornerAtVertexFintype hne v)).symm)).trans
    (Equiv.sigmaFiberEquiv
      (fun side : seed.RelatorSideOccurrence => seed.pairFoldFaceGermVertex hne (side, false)))

theorem MinimalAreaRelatorBoundarySeed.pairFoldCornerFace_eq
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (c : LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc)) :
    seed.pairFoldCornerFace hne hcyc c = (seed.pairFoldLinkCornerEquivSide hne hcyc c).1 :=
  rfl

/-- Face `f` has exactly one corner per side of its relator. -/
theorem MinimalAreaRelatorBoundarySeed.card_pairFoldCornerFace_fiber
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    (Finset.univ.filter fun c : LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc) =>
        seed.pairFoldCornerFace hne hcyc c = f).card =
      (seed.boundary.reducedBalloons.get f).label.relator.toWord.length := by
  classical
  rw [← Fintype.card_subtype]
  let e2 : {c : LinkCorner (seed.pairFoldVertexLinkProfile hne hcyc) //
        seed.pairFoldCornerFace hne hcyc c = f} ≃
      {s : seed.RelatorSideOccurrence // s.1 = f} :=
    Equiv.subtypeEquiv (seed.pairFoldLinkCornerEquivSide hne hcyc)
      (fun c => by rw [seed.pairFoldCornerFace_eq])
  rw [Fintype.card_congr e2, Fintype.card_congr (Equiv.sigmaSubtype f)]
  simp

theorem MinimalAreaRelatorBoundarySeed.length_pairFoldFaceCornerList
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (f : Fin seed.boundary.reducedBalloons.length) :
    (seed.pairFoldFaceCornerList hne hcyc f).length =
      (seed.boundary.reducedBalloons.get f).label.relator.toWord.length := by
  unfold MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerList
  rw [List.length_map, Finset.length_toList]
  exact seed.card_pairFoldCornerFace_fiber hne hcyc f

end Assembly

end GreendlingerDehn
