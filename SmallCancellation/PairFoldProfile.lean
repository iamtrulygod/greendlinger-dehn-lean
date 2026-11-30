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

/-! ### The profile from the counts -/

namespace VertexLinkProfile

/-- The link kind chosen from the Euler defect `darts - corners`: defect `0` is a circle,
defect `1` an interval, and anything larger is disconnected. -/
def kindOfCounts (corners darts : Nat) : VertexLinkKind :=
  if darts - corners = 0 then .circle
  else if darts - corners = 1 then .interval else .disconnected

theorem kindOfCounts_eq_circle_iff (c d : Nat) :
    kindOfCounts c d = .circle ↔ d - c = 0 := by
  unfold kindOfCounts
  split_ifs with h0 h1 <;> simp [h0]

theorem kindOfCounts_eq_interval_iff (c d : Nat) :
    kindOfCounts c d = .interval ↔ d - c = 1 := by
  unfold kindOfCounts
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · simp [h1]

theorem kindOfCounts_eq_disconnected_iff (c d : Nat) :
    kindOfCounts c d = .disconnected ↔ 2 ≤ d - c := by
  unfold kindOfCounts
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The vertex-link profile of a pair of counts, provided the two local side conditions
hold: `corners ≤ darts`, and at least two edge ends. These give `corners ≥ 2` in the circle
case and `corners ≥ 1` in the interval case. -/
def ofCounts (corners darts : Nat) (hle : corners ≤ darts) (h2 : 2 ≤ darts) :
    VertexLinkProfile where
  kind := kindOfCounts corners darts
  corners := corners
  darts := darts
  circle_darts := by
    intro h
    have := (kindOfCounts_eq_circle_iff corners darts).mp h
    omega
  circle_min_corners := by
    intro h
    have := (kindOfCounts_eq_circle_iff corners darts).mp h
    omega
  interval_darts := by
    intro h
    have := (kindOfCounts_eq_interval_iff corners darts).mp h
    omega
  interval_min_corners := by
    intro h
    have := (kindOfCounts_eq_interval_iff corners darts).mp h
    omega
  disconnected_euler := by
    intro h
    have := (kindOfCounts_eq_disconnected_iff corners darts).mp h
    omega

@[simp] theorem ofCounts_corners (c d : Nat) (hle : c ≤ d) (h2 : 2 ≤ d) :
    (ofCounts c d hle h2).corners = c := rfl

@[simp] theorem ofCounts_darts (c d : Nat) (hle : c ≤ d) (h2 : 2 ≤ d) :
    (ofCounts c d hle h2).darts = d := rfl

end VertexLinkProfile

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

/-- The vertex-link profile at a vertex of the finite pair-fold graph: `corners` is the
number of face corners at the vertex, `darts` the number of oriented edge ends, and the kind
is selected by the Euler defect `darts - corners`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairFoldVertexLinkProfile
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) : VertexLinkProfile :=
  VertexLinkProfile.ofCounts (seed.pairFoldCornerCount hne v) (seed.pairFoldDartCount hne v)
    (seed.pairFoldCornerCount_le_dartCount hne v) (seed.two_le_pairFoldDartCount hne hcyc v)

theorem MinimalAreaRelatorBoundarySeed.pairFoldVertexLinkProfile_kind_eq_circle_iff
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    (seed.pairFoldVertexLinkProfile hne hcyc v).kind = .circle ↔
      seed.pairFoldDartCount hne v = seed.pairFoldCornerCount hne v := by
  have hle := seed.pairFoldCornerCount_le_dartCount hne v
  change VertexLinkProfile.kindOfCounts _ _ = _ ↔ _
  rw [VertexLinkProfile.kindOfCounts_eq_circle_iff]
  omega

theorem MinimalAreaRelatorBoundarySeed.pairFoldVertexLinkProfile_kind_eq_interval_iff
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    (seed.pairFoldVertexLinkProfile hne hcyc v).kind = .interval ↔
      seed.pairFoldDartCount hne v = seed.pairFoldCornerCount hne v + 1 := by
  have hle := seed.pairFoldCornerCount_le_dartCount hne v
  change VertexLinkProfile.kindOfCounts _ _ = _ ↔ _
  rw [VertexLinkProfile.kindOfCounts_eq_interval_iff]
  omega

theorem MinimalAreaRelatorBoundarySeed.pairFoldVertexLinkProfile_kind_eq_disconnected_iff
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (v : seed.pairFoldFiniteGraph.toDartGraph.Vertex) :
    (seed.pairFoldVertexLinkProfile hne hcyc v).kind = .disconnected ↔
      seed.pairFoldCornerCount hne v + 2 ≤ seed.pairFoldDartCount hne v := by
  have hle := seed.pairFoldCornerCount_le_dartCount hne v
  change VertexLinkProfile.kindOfCounts _ _ = _ ↔ _
  rw [VertexLinkProfile.kindOfCounts_eq_disconnected_iff]
  omega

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
  shell_exteriorCorners : ∀ f i, kind f = .shell i →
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
