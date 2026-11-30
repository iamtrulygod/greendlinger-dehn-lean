import SmallCancellation.PairFoldFiniteComplex
import SmallCancellation.PairFoldIncidenceLedger
import SmallCancellation.FiniteFoldEuler

/-!
# Euler inequality for the finite pair-fold complex

For a minimum-area boundary seed with nontrivial target word, the finite
incident-vertex graph of the direct pair-fold quotient satisfies
`E + 1 ≤ V + F`, where `E` is the type of folded unoriented edge classes,
`V` the finite vertex type and `F` the indexed relator balloons (the faces).

The joined boundary graph has `N` edge classes and at least `N + 1 - n`
vertices (the `n` balloon joins imply the polygon closure). The sequential
stem-then-cancellation quotient has nondecreasing `V - E`
(`finiteSupportFoldedBoundary_euler_data`). The direct quotient is compared
with it through two label-preserving graph maps: one from the sequential
quotient that is surjective on darts (so the direct quotient has no more edge
classes), and one back that is surjective on vertices (so the direct quotient
has no fewer vertices). Both come from the universal properties of the
successive folds.
-/

namespace GreendlingerDehn

universe u v

namespace LabelledDartPairFoldResult

/-- Existence form of the descent through a successive pair fold, with the
two computation rules on darts and on vertices. -/
theorem exists_descend {α : Type u} :
    ∀ (n : Nat) {G H : LabelledDartGraph.{u, v} α} (f : LabelledGraphHom G H)
      (pairs : List (LabelledDartPair G)), pairs.length = n →
      (∀ pair ∈ pairs,
        f.mapDart pair.second = H.toDartGraph.reverse (f.mapDart pair.first)) →
      ∃ g : LabelledGraphHom (foldAll G pairs).graph H,
        (∀ d, g.mapDart ((foldAll G pairs).hom.mapDart d) = f.mapDart d) ∧
        (∀ x, g.mapVertex ((foldAll G pairs).hom.mapVertex x) = f.mapVertex x)
  | 0, G, H, f, pairs, hlen, hf => by
      have hnil : pairs = [] := List.length_eq_zero_iff.mp hlen
      subst hnil
      rw [foldAll.eq_1]
      exact ⟨f, fun d => rfl, fun x => rfl⟩
  | n + 1, G, H, f, pairs, hlen, hf => by
      cases pairs with
      | nil => simp at hlen
      | cons pair rest =>
          let firstHom := LabelledGraphHom.fold G pair.first pair.second pair.inverse_labels
          let transported := rest.map (LabelledDartPair.map firstHom)
          let ffirst := LabelledGraphHom.descendFold pair.first pair.second
            pair.inverse_labels f (hf pair List.mem_cons_self)
          have htransported : ∀ p ∈ transported,
              ffirst.mapDart p.second = H.toDartGraph.reverse (ffirst.mapDart p.first) := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨original, horiginal, rfl⟩
            change f.mapDart original.second =
              H.toDartGraph.reverse (f.mapDart original.first)
            exact hf original (List.mem_cons_of_mem pair horiginal)
          have hlen' : transported.length = n := by
            have h : rest.length = n := Nat.succ.inj hlen
            simpa [transported] using h
          obtain ⟨g, hgD, hgV⟩ := exists_descend n ffirst transported hlen' htransported
          rw [foldAll.eq_2]
          refine ⟨g, ?_, ?_⟩
          · intro d
            exact hgD (firstHom.mapDart d)
          · intro x
            exact hgV (firstHom.mapVertex x)

/-- The vertex map of a successive pair fold is surjective. -/
theorem foldAll_mapVertex_surjective {α : Type u} :
    ∀ (n : Nat) {G : LabelledDartGraph.{u, v} α} (pairs : List (LabelledDartPair G)),
      pairs.length = n → Function.Surjective (foldAll G pairs).hom.mapVertex
  | 0, G, pairs, hlen => by
      have hnil : pairs = [] := List.length_eq_zero_iff.mp hlen
      subst hnil
      rw [foldAll.eq_1]
      exact fun x => ⟨x, rfl⟩
  | n + 1, G, pairs, hlen => by
      cases pairs with
      | nil => simp at hlen
      | cons pair rest =>
          let firstHom := LabelledGraphHom.fold G pair.first pair.second pair.inverse_labels
          let transported := rest.map (LabelledDartPair.map firstHom)
          have hlen' : transported.length = n := by
            have h : rest.length = n := Nat.succ.inj hlen
            simpa [transported] using h
          have ih := foldAll_mapVertex_surjective n transported hlen'
          rw [foldAll.eq_2]
          exact ih.comp (Quotient.mk_surjective)

end LabelledDartPairFoldResult

namespace LabelledWalk

/-- The vertex map of a free-cancellation replay is surjective. -/
theorem foldSequence_mapVertex_surjective {α : Type*} {raw reduced : Word α}
    (steps : FreeCancellationSequence raw reduced) :
    ∀ {G : LabelledDartGraph α} {u v : G.toDartGraph.Vertex}
      (walk : LabelledWalk G u v raw),
      Function.Surjective (foldSequence steps walk).hom.mapVertex := by
  induction steps with
  | refl word =>
      intro G u v walk
      exact fun x => ⟨x, rfl⟩
  | @cons raw middle reduced step rest ih =>
      intro G u v walk
      have h1 : Function.Surjective (foldCancellation step walk).hom.mapVertex := by
        cases step with
        | cancel pre post a => exact Quotient.mk_surjective
      exact (ih (foldCancellation step walk).walk).comp h1

end LabelledWalk

/-- A label-preserving map that is surjective on darts cannot increase the
number of unoriented edge classes, and one that is surjective on vertices
cannot increase the vertex count. -/
theorem LabelledGraphHom.edgeClass_card_le_of_surjective {α : Type*}
    {X Y : LabelledDartGraph α} [Finite X.toDartGraph.Dart]
    (f : LabelledGraphHom X Y) (hf : Function.Surjective f.mapDart) :
    Nat.card (UnorientedDartClass Y.toDartGraph) ≤
      Nat.card (UnorientedDartClass X.toDartGraph) := by
  classical
  let q : UnorientedDartClass X.toDartGraph → UnorientedDartClass Y.toDartGraph :=
    Quotient.map f.mapDart (by
      intro a b hab
      rcases hab with h | h
      · exact Or.inl (congrArg f.mapDart h)
      · right
        calc
          f.mapDart a = f.mapDart (X.toDartGraph.reverse b) := congrArg f.mapDart h
          _ = Y.toDartGraph.reverse (f.mapDart b) := (f.map_reverse b).symm)
  have hq : Function.Surjective q := by
    intro y
    refine Quotient.inductionOn y ?_
    intro d
    obtain ⟨a, ha⟩ := hf d
    exact ⟨Quotient.mk _ a, by
      change Quotient.mk _ (f.mapDart a) = Quotient.mk _ d
      rw [ha]⟩
  have : Finite (UnorientedDartClass X.toDartGraph) :=
    Finite.of_surjective (Quotient.mk (UnorientedDartSetoid X.toDartGraph))
      Quotient.mk_surjective
  exact Nat.card_le_card_of_surjective q hq

/-- Collapsing a finite set `S` of positions that contains all join endpoints
and both ends of the path loses at most `|S| - 1` active vertices. -/
theorem boundaryJoins_endpointFinset_card_ge {α : Type*} (word : Word α)
    (joins : List (Nat × Nat))
    [Fintype (wordBoundaryGraphWithJoins word joins).toDartGraph.Dart]
    (S : Finset Nat) (h0 : 0 ∈ S) (hN : word.length ∈ S)
    (hjoins : ∀ pair ∈ joins, pair.1 ∈ S ∧ pair.2 ∈ S) (hpos : 0 < word.length) :
    word.length + 2 ≤
      (wordBoundaryGraphWithJoins word joins).endpointFinset.card + S.card := by
  classical
  let c : Nat → Nat := fun p => if p ∈ S then 0 else p
  have hc : ∀ x y, (BoundaryVertexJoinSetoid word.length joins).r x y → c x = c y := by
    intro x y hxy
    change Relation.EqvGen (BoundaryVertexJoinGenerator word.length joins) x y at hxy
    induction hxy with
    | rel x y h =>
        rcases h with h | h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [c, hN]
        · rcases h with ⟨pair, hpair, rfl, rfl⟩
          have hp := hjoins pair hpair
          simp [c, hp.1, hp.2]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let c' : WordBoundaryVertexWithJoins word joins → Nat := Quotient.lift c hc
  let E := (wordBoundaryGraphWithJoins word joins).endpointFinset
  have hmem : ∀ p, p ≤ word.length →
      (Quotient.mk (BoundaryVertexJoinSetoid word.length joins) p :
        WordBoundaryVertexWithJoins word joins) ∈ E := by
    intro p hp
    rcases Nat.lt_or_ge p word.length with hlt | hge
    · have h := (wordBoundaryGraphWithJoins word joins).source_mem_endpointFinset
        ((⟨p, hlt⟩, false) : Fin word.length × Bool)
      exact h
    · have hpN : p = word.length := le_antisymm hp hge
      have hlt : word.length - 1 < word.length := by omega
      have h := (wordBoundaryGraphWithJoins word joins).target_mem_endpointFinset
        ((⟨word.length - 1, hlt⟩, false) : Fin word.length × Bool)
      have hsub : word.length - 1 + 1 = p := by omega
      have e : (wordBoundaryGraphWithJoins word joins).toDartGraph.target
          ((⟨word.length - 1, hlt⟩, false) : Fin word.length × Bool) =
          (Quotient.mk (BoundaryVertexJoinSetoid word.length joins) p :
            WordBoundaryVertexWithJoins word joins) := by
        change Quotient.mk _ (word.length - 1 + 1) = _
        rw [hsub]
      rw [← e]
      exact h
  let A := Finset.range (word.length + 1)
  let I := A.image c
  have hI : I ⊆ E.image c' := by
    intro y hy
    obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hy
    have hp : p ≤ word.length := by
      have := Finset.mem_range.mp hpA
      omega
    exact Finset.mem_image.mpr ⟨_, hmem p hp, rfl⟩
  have hsub : insert 0 (A \ S) ⊆ I := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_image.mpr ⟨0, by simp [A], by simp [c]⟩
    · obtain ⟨hyA, hyS⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_image.mpr ⟨y, hyA, by simp [c, hyS]⟩
  have h0notin : 0 ∉ A \ S := by simp [h0]
  have h1 : (A \ S).card + 1 ≤ I.card := by
    rw [← Finset.card_insert_of_notMem h0notin]
    exact Finset.card_le_card hsub
  have h2 : A.card - S.card ≤ (A \ S).card := Finset.le_card_sdiff S A
  have h3 : I.card ≤ E.card := (Finset.card_le_card hI).trans Finset.card_image_le
  have hA : A.card = word.length + 1 := Finset.card_range _
  change word.length + 2 ≤ E.card + S.card
  omega

/-- The cut positions between consecutive balloons in the flattened boundary,
including both ends. -/
def balloonCutPositions {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} :
    List (ReducedRelatorBalloonData P) → Finset Nat
  | [] => {0}
  | b :: tail =>
      insert 0 ((balloonCutPositions tail).image (fun p => b.label.rawWord.length + p))

theorem balloonCutPositions_card_le {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} :
    ∀ bs : List (ReducedRelatorBalloonData P),
      (balloonCutPositions bs).card ≤ bs.length + 1
  | [] => by simp [balloonCutPositions]
  | b :: tail => by
      have ih := balloonCutPositions_card_le tail
      calc
        (balloonCutPositions (b :: tail)).card ≤
            ((balloonCutPositions tail).image
              (fun p => b.label.rawWord.length + p)).card + 1 := by
          simp only [balloonCutPositions]
          exact Finset.card_insert_le _ _
        _ ≤ (balloonCutPositions tail).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ (b :: tail).length + 1 := by simp; omega

theorem zero_mem_balloonCutPositions {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} :
    ∀ bs : List (ReducedRelatorBalloonData P), 0 ∈ balloonCutPositions bs
  | [] => by simp [balloonCutPositions]
  | b :: tail => by simp [balloonCutPositions]

theorem total_mem_balloonCutPositions {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} :
    ∀ bs : List (ReducedRelatorBalloonData P),
      ((bs.map fun b => b.label.rawWord).flatten).length ∈ balloonCutPositions bs
  | [] => by simp [balloonCutPositions]
  | b :: tail => by
      have ih := total_mem_balloonCutPositions tail
      simp only [balloonCutPositions, List.map_cons, List.flatten_cons, List.length_append,
        Finset.mem_insert, Finset.mem_image]
      right
      exact ⟨_, ih, rfl⟩

theorem reducedBalloonEndpointPairs_mem_cut {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} :
    ∀ bs : List (ReducedRelatorBalloonData P),
      ∀ pair ∈ reducedBalloonEndpointPairs bs,
        pair.1 ∈ balloonCutPositions bs ∧ pair.2 ∈ balloonCutPositions bs
  | [] => by simp [reducedBalloonEndpointPairs]
  | b :: tail => by
      intro pair hpair
      have ih := reducedBalloonEndpointPairs_mem_cut tail
      simp only [reducedBalloonEndpointPairs, List.mem_cons, List.mem_map] at hpair
      rcases hpair with rfl | ⟨q, hq, rfl⟩
      · refine ⟨?_, ?_⟩
        · simp [balloonCutPositions]
        · simp only [balloonCutPositions, Finset.mem_insert, Finset.mem_image]
          right
          exact ⟨0, zero_mem_balloonCutPositions tail, by simp⟩
      · obtain ⟨h1, h2⟩ := ih q hq
        change b.label.rawWord.length + q.1 ∈ balloonCutPositions (b :: tail) ∧
          b.label.rawWord.length + q.2 ∈ balloonCutPositions (b :: tail)
        refine ⟨?_, ?_⟩
        · simp only [balloonCutPositions, Finset.mem_insert, Finset.mem_image]
          right
          exact ⟨q.1, h1, rfl⟩
        · simp only [balloonCutPositions, Finset.mem_insert, Finset.mem_image]
          right
          exact ⟨q.2, h2, rfl⟩


/-- The occurrence path has one unoriented edge class per source position. -/
theorem wordPathGraph_edgeClass_card {α : Type*} (word : Word α) :
    Nat.card (UnorientedDartClass (wordPathGraph word).toDartGraph) = word.length := by
  let e : UnorientedDartClass (wordPathGraph word).toDartGraph ≃ Fin word.length :=
    { toFun := Quotient.lift (fun d => d.1) (by
        intro a b hab
        rcases hab with h | h
        · rw [h]
        · rw [h]
          rfl)
      invFun := fun i => Quotient.mk _ (i, false)
      left_inv := by
        intro q
        refine Quotient.inductionOn q ?_
        rintro ⟨i, b⟩
        cases b
        · rfl
        · apply Quotient.sound
          exact Or.inr rfl
      right_inv := fun i => rfl }
  rw [Nat.card_congr e]
  simp

/-- The finite joined boundary graph has exactly one unoriented edge class per
literal boundary letter. -/
theorem MinimalAreaRelatorBoundarySeed.finiteBalloonBoundary_edgeClass_card
    {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} {w : FreeGroup α}
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) :
    Nat.card (UnorientedDartClass seed.finiteBalloonBoundaryGraph.toDartGraph) =
      seed.boundary.reducedLiteralBoundary.length :=
  wordPathGraph_edgeClass_card seed.boundary.reducedLiteralBoundary

/-- Joining one pair of vertices per balloon leaves at least
`N + 1 - n` vertices on the finite joined boundary graph. -/
theorem MinimalAreaRelatorBoundarySeed.finiteBalloonBoundary_vertex_card_ge
    {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} {w : FreeGroup α}
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    seed.boundary.reducedLiteralBoundary.length + 1 ≤
      Nat.card seed.finiteBalloonBoundaryGraph.toDartGraph.Vertex +
        seed.boundary.reducedBalloons.length := by
  classical
  obtain ⟨d⟩ := seed.balloonBoundaryDart_nonempty hne
  have hpos : 0 < seed.boundary.reducedLiteralBoundary.length := d.1.pos
  have h := @boundaryJoins_endpointFinset_card_ge α
    seed.boundary.reducedLiteralBoundary seed.balloonEndpointPairs
    seed.balloonBoundaryDartFintype
    (balloonCutPositions seed.boundary.reducedBalloons)
    (zero_mem_balloonCutPositions _) (total_mem_balloonCutPositions _)
    (reducedBalloonEndpointPairs_mem_cut _) hpos
  have hcard := balloonCutPositions_card_le seed.boundary.reducedBalloons
  have h' : seed.boundary.reducedLiteralBoundary.length + 2 ≤
      (@LabelledDartGraph.endpointFinset α seed.balloonBoundaryGraph
        seed.balloonBoundaryDartFintype).card +
        (balloonCutPositions seed.boundary.reducedBalloons).card := h
  have hvertex : Nat.card seed.finiteBalloonBoundaryGraph.toDartGraph.Vertex =
      (@LabelledDartGraph.endpointFinset α seed.balloonBoundaryGraph
        seed.balloonBoundaryDartFintype).card := by
    change Nat.card (@LabelledDartGraph.ActiveVertex α seed.balloonBoundaryGraph
      seed.balloonBoundaryDartFintype) = _
    simp
  omega


/-- The inclusion of a finite incident-vertex restriction back into its graph. -/
def LabelledDartGraph.endpointRestrictionForget {α : Type*}
    (G : LabelledDartGraph α) [Fintype G.toDartGraph.Dart] :
    LabelledGraphHom G.endpointRestriction G where
  mapVertex := fun x => x.1
  mapDart := fun d => d
  map_reverse := fun _ => rfl
  map_source := fun _ => rfl
  map_target := fun _ => rfl
  map_label := fun _ => rfl

section SeedComparison

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The finite joined boundary graph maps back into the joined boundary graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.finiteBalloonBoundaryForget
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) :
    LabelledGraphHom seed.finiteBalloonBoundaryGraph seed.balloonBoundaryGraph := by
  letI := seed.balloonBoundaryDartFintype
  exact seed.balloonBoundaryGraph.endpointRestrictionForget

/-- The finite joined boundary graph maps into the finite pair-fold graph by
the direct quotient map. -/
noncomputable def MinimalAreaRelatorBoundarySeed.finiteToPairFoldHom
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    LabelledGraphHom seed.finiteBalloonBoundaryGraph seed.pairFoldFiniteGraph :=
  LabelledGraphHom.comp (seed.pairFoldFiniteHom hne)
    (LabelledGraphHom.comp seed.boundaryOccurrenceDartPairFold.hom
      seed.finiteBalloonBoundaryForget)

/-- The stem folds of the finite joined boundary graph, carried out first in
the sequential replay. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairedStemWalk
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :=
  WalkFoldResult.foldPairs (seed.finiteBalloonStemPairs hne)
    (seed.finiteBalloonBoundaryLoop hne)

/-- The literal boundary positions as darts of the stem-folded graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.pairedStemSourceDarts
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (i : Fin seed.boundary.reducedLiteralBoundary.length) :
    (seed.pairedStemWalk hne).graph.toDartGraph.Dart :=
  (seed.pairedStemWalk hne).hom.mapDart
    ((seed.finiteBalloonBoundaryHom hne).mapDart (i, false))

theorem MinimalAreaRelatorBoundarySeed.pairedStemWalk_darts
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    (seed.pairedStemWalk hne).walk.darts =
      (List.finRange seed.boundary.reducedLiteralBoundary.length).map
        (seed.pairedStemSourceDarts hne) := by
  have h1 := LabelledWalk.darts_map (seed.pairedStemWalk hne).hom
    (seed.finiteBalloonBoundaryLoop hne)
  have h2 := LabelledWalk.darts_map (seed.finiteBalloonBoundaryHom hne)
    seed.balloonBoundaryLoop
  have h3 : seed.balloonBoundaryLoop.darts =
      (List.finRange seed.boundary.reducedLiteralBoundary.length).map
        fun i => (i, false) :=
    wordBoundaryLoopWithJoins_darts _ _
  have h4 : (seed.finiteBalloonBoundaryLoop hne).darts =
      ((List.finRange seed.boundary.reducedLiteralBoundary.length).map
        fun i => (i, false)).map (seed.finiteBalloonBoundaryHom hne).mapDart := by
    rw [← h3]
    exact h2
  change ((seed.finiteBalloonBoundaryLoop hne).map
      (seed.pairedStemWalk hne).hom).darts = _
  rw [h1, h4]
  exact (congrArg (List.map (seed.pairedStemWalk hne).hom.mapDart)
    (List.map_map ..)).trans (List.map_map ..)

end SeedComparison


section SeedComparisonMaps

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The two letters of a replay cancellation pair are inverse in the joined
boundary graph. -/
theorem MinimalAreaRelatorBoundarySeed.traceLabels
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (p : Fin seed.boundary.reducedLiteralBoundary.length ×
      Fin seed.boundary.reducedLiteralBoundary.length)
    (hp : p ∈ (LabelledWalk.sourcePositionTrace
      seed.boundary.reducedLiteralBoundaryShape.to_cancellationSequence).pairs) :
    seed.balloonBoundaryGraph.label (p.1, false) =
      inverseLetter (seed.balloonBoundaryGraph.label (p.2, false)) :=
  LabelledWalk.sourcePositionTrace_pairs_inverseLabels
    seed.boundary.reducedLiteralBoundaryShape.to_cancellationSequence
    (wordPathWalk seed.boundary.reducedLiteralBoundary) (fun i => (i, false))
    (wordPathWalk_darts seed.boundary.reducedLiteralBoundary) p hp

/-- The direct fold's cancellation pairs are exactly the forward darts at the
source-position pairs of the executable cancellation replay. -/
theorem MinimalAreaRelatorBoundarySeed.mem_boundaryCancellationDartPairs_iff
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (pair : LabelledDartPair seed.balloonBoundaryGraph) :
    pair ∈ seed.boundaryCancellationDartPairs ↔
      ∃ p ∈ (LabelledWalk.sourcePositionTrace
          seed.boundary.reducedLiteralBoundaryShape.to_cancellationSequence).pairs,
        pair.first = (p.1, false) ∧ pair.second = (p.2, false) := by
  rw [seed.boundaryCancellationDartPairs_perm_replay.mem_iff]
  unfold MinimalAreaRelatorBoundarySeed.boundaryReplayCancellationDartPairs
  constructor
  · intro h
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hq0
    exact ⟨p, hp, rfl, rfl⟩
  · rintro ⟨p, hp, h1, h2⟩
    apply List.mem_map.mpr
    refine ⟨⟨(p.1, false), (p.2, false), seed.traceLabels p hp⟩, ?_, ?_⟩
    · apply List.mem_map.mpr
      exact ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
    · cases pair
      simp only [LabelledDartPair.map] at h1 h2 ⊢
      subst h1
      subst h2
      rfl

end SeedComparisonMaps


section SeedComparisonHoms

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The sequential stem-then-cancellation quotient maps onto the direct
pair-fold quotient on darts. -/
theorem MinimalAreaRelatorBoundarySeed.sequential_to_pairFold
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    ∃ f : LabelledGraphHom (seed.finiteSupportFoldedBoundaryWalk hne).graph
        seed.pairFoldFiniteGraph, Function.Surjective f.mapDart := by
  classical
  let steps := seed.boundary.reducedLiteralBoundaryShape.to_cancellationSequence
  let φ := seed.finiteToPairFoldHom hne
  have hφ : ∀ pair ∈ seed.finiteBalloonStemPairs hne,
      φ.mapDart pair.second =
        seed.pairFoldFiniteGraph.toDartGraph.reverse (φ.mapDart pair.first) := by
    intro pair hpair
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpair
    exact seed.boundaryOccurrenceDartPairFold_stem_reverse q hq
  obtain ⟨ψ, hψD, -⟩ := LabelledDartPairFoldResult.exists_descend _ φ
    (seed.finiteBalloonStemPairs hne) rfl hφ
  have hfolded : ∀ p ∈ (LabelledWalk.sourcePositionTrace steps).pairs,
      ψ.mapDart (seed.pairedStemSourceDarts hne p.2) =
        seed.pairFoldFiniteGraph.toDartGraph.reverse
          (ψ.mapDart (seed.pairedStemSourceDarts hne p.1)) := by
    intro p hp
    let pair : LabelledDartPair seed.balloonBoundaryGraph :=
      ⟨(p.1, false), (p.2, false), seed.traceLabels p hp⟩
    have hpair : pair ∈ seed.boundaryCancellationDartPairs :=
      (seed.mem_boundaryCancellationDartPairs_iff pair).mpr ⟨p, hp, rfl, rfl⟩
    have hrev := seed.boundaryOccurrenceDartPairFold_cancellation_reverse pair hpair
    exact (hψD _).trans (hrev.trans
      (congrArg seed.pairFoldFiniteGraph.toDartGraph.reverse (hψD _).symm))
  obtain ⟨f, hf⟩ := LabelledWalk.foldSequence_factor_through_map
    seed.boundary.reducedLiteralBoundary steps
    (List.finRange seed.boundary.reducedLiteralBoundary.length) (by simp)
    (seed.pairedStemWalk hne).walk (seed.pairedStemSourceDarts hne)
    (seed.pairedStemWalk_darts hne) ψ hfolded
  refine ⟨f, ?_⟩
  let S := seed.finiteSupportFoldedBoundaryWalk hne
  let h01 := seed.finiteBalloonBoundaryHom hne
  have key : ∀ d : seed.balloonBoundaryGraph.toDartGraph.Dart,
      f.mapDart (S.hom.mapDart (h01.mapDart d)) =
        seed.boundaryOccurrenceDartPairFold.hom.mapDart d := by
    rintro ⟨i, b⟩
    have hfalse : f.mapDart (S.hom.mapDart (h01.mapDart (i, false))) =
        seed.boundaryOccurrenceDartPairFold.hom.mapDart (i, false) :=
      (hf i).trans (hψD _)
    cases b
    · exact hfalse
    · have e2 : h01.mapDart (seed.balloonBoundaryGraph.toDartGraph.reverse (i, false)) =
          seed.finiteBalloonBoundaryGraph.toDartGraph.reverse
            (h01.mapDart (i, false)) := (h01.map_reverse _).symm
      have e3 : S.hom.mapDart (seed.finiteBalloonBoundaryGraph.toDartGraph.reverse
          (h01.mapDart (i, false))) =
          S.graph.toDartGraph.reverse (S.hom.mapDart (h01.mapDart (i, false))) :=
        (S.hom.map_reverse _).symm
      have e4 : f.mapDart (S.graph.toDartGraph.reverse
          (S.hom.mapDart (h01.mapDart (i, false)))) =
          seed.pairFoldFiniteGraph.toDartGraph.reverse
            (f.mapDart (S.hom.mapDart (h01.mapDart (i, false)))) :=
        (f.map_reverse _).symm
      have e5 := seed.boundaryOccurrenceDartPairFold.hom.map_reverse (i, false)
      change f.mapDart (S.hom.mapDart (h01.mapDart
        (seed.balloonBoundaryGraph.toDartGraph.reverse (i, false)))) =
        seed.boundaryOccurrenceDartPairFold.hom.mapDart
          (seed.balloonBoundaryGraph.toDartGraph.reverse (i, false))
      rw [e2, e3, e4, hfalse]
      exact e5
  intro y
  obtain ⟨d, hd⟩ := seed.boundaryOccurrenceDartPairFold.hom_surjective y
  exact ⟨S.hom.mapDart (h01.mapDart d), (key d).trans hd⟩

/-- The direct pair-fold quotient maps onto the sequential quotient on
vertices. -/
theorem MinimalAreaRelatorBoundarySeed.pairFold_to_sequential
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    ∃ g : LabelledGraphHom seed.pairFoldFiniteGraph
        (seed.finiteSupportFoldedBoundaryWalk hne).graph,
      Function.Surjective g.mapVertex := by
  classical
  let steps := seed.boundary.reducedLiteralBoundaryShape.to_cancellationSequence
  let S := seed.finiteSupportFoldedBoundaryWalk hne
  let h01 := seed.finiteBalloonBoundaryHom hne
  let F0 := LabelledGraphHom.comp S.hom h01
  have hF0 : ∀ pair ∈ seed.boundaryBalloonStemPairs ++ seed.boundaryCancellationDartPairs,
      F0.mapDart pair.second = S.graph.toDartGraph.reverse (F0.mapDart pair.first) := by
    intro pair hpair
    rcases List.mem_append.mp hpair with hs | hc
    · exact WalkFoldResult.foldPairsThenReduce_pair_reverse
        (seed.finiteBalloonStemPairs hne) steps (seed.finiteBalloonBoundaryLoop hne)
        (LabelledDartPair.map h01 pair) (List.mem_map.mpr ⟨pair, hs, rfl⟩)
    · obtain ⟨p, hp, h1, h2⟩ := (seed.mem_boundaryCancellationDartPairs_iff pair).mp hc
      have hfold := LabelledWalk.sourcePositionTrace_pairs_folded steps
        (seed.pairedStemWalk hne).walk (seed.pairedStemSourceDarts hne)
        (seed.pairedStemWalk_darts hne) p hp
      have h1' : F0.mapDart pair.first =
          (LabelledWalk.foldSequence steps (seed.pairedStemWalk hne).walk).hom.mapDart
            (seed.pairedStemSourceDarts hne p.1) := by
        rw [h1]
        rfl
      have h2' : F0.mapDart pair.second =
          (LabelledWalk.foldSequence steps (seed.pairedStemWalk hne).walk).hom.mapDart
            (seed.pairedStemSourceDarts hne p.2) := by
        rw [h2]
        rfl
      rw [h1', h2']
      exact hfold
  obtain ⟨g0, -, hg0V⟩ := LabelledDartPairFoldResult.exists_descend _ F0
    (seed.boundaryBalloonStemPairs ++ seed.boundaryCancellationDartPairs) rfl hF0
  let forgetD : LabelledGraphHom seed.pairFoldFiniteGraph
      seed.boundaryOccurrenceDartPairFold.graph := by
    letI := seed.pairFoldDartFintype
    exact seed.boundaryOccurrenceDartPairFold.graph.endpointRestrictionForget
  refine ⟨LabelledGraphHom.comp g0 forgetD, ?_⟩
  have hS : Function.Surjective S.hom.mapVertex :=
    (LabelledWalk.foldSequence_mapVertex_surjective steps
      (seed.pairedStemWalk hne).walk).comp
      (LabelledDartPairFoldResult.foldAll_mapVertex_surjective _
        (seed.finiteBalloonStemPairs hne) rfl)
  intro w'
  obtain ⟨a, ha⟩ := hS w'
  obtain ⟨x, hx⟩ := a
  obtain ⟨d, hd⟩ := @LabelledDartGraph.activeVertex_incident α seed.balloonBoundaryGraph
    seed.balloonBoundaryDartFintype ⟨x, hx⟩
  have hmem : seed.boundaryOccurrenceDartPairFold.hom.mapVertex x ∈
      (@LabelledDartGraph.endpointFinset α seed.boundaryOccurrenceDartPairFold.graph
        seed.pairFoldDartFintype) := by
    rcases hd with hs | ht
    · have h := seed.boundaryOccurrenceDartPairFold.graph.source_mem_endpointFinset
        (seed.boundaryOccurrenceDartPairFold.hom.mapDart d)
      rw [seed.boundaryOccurrenceDartPairFold.hom.map_source, hs] at h
      exact h
    · have h := seed.boundaryOccurrenceDartPairFold.graph.target_mem_endpointFinset
        (seed.boundaryOccurrenceDartPairFold.hom.mapDart d)
      rw [seed.boundaryOccurrenceDartPairFold.hom.map_target, ht] at h
      exact h
  refine ⟨⟨seed.boundaryOccurrenceDartPairFold.hom.mapVertex x, hmem⟩, ?_⟩
  have hx' : h01.mapVertex x = ⟨x, hx⟩ := by
    apply Subtype.ext
    simp [h01, MinimalAreaRelatorBoundarySeed.finiteBalloonBoundaryHom,
      LabelledDartGraph.endpointRestrictionHom, LabelledDartGraph.endpointMap, hx]
  calc
    g0.mapVertex (seed.boundaryOccurrenceDartPairFold.hom.mapVertex x) =
        F0.mapVertex x := hg0V x
    _ = S.hom.mapVertex (h01.mapVertex x) := rfl
    _ = w' := by rw [hx']; exact ha

end SeedComparisonHoms


section SeedEuler

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The vertices of the finite pair-fold graph form a finite type: they are
the quotient vertices incident to a dart. -/
noncomputable instance MinimalAreaRelatorBoundarySeed.pairFoldFiniteVertexFintype
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) :
    Fintype seed.pairFoldFiniteGraph.toDartGraph.Vertex := by
  letI := seed.pairFoldDartFintype
  change Fintype seed.boundaryOccurrenceDartPairFold.graph.ActiveVertex
  infer_instance

/-- Euler inequality for the finite pair-fold complex of a minimum-area
boundary seed, counted with `Nat.card`: the edge classes of the direct
quotient, plus one, are at most its vertices plus the number of relator
faces. -/
theorem MinimalAreaRelatorBoundarySeed.pairFoldFinite_euler_natCard
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    Nat.card seed.PairFoldEdgeClass + 1 ≤
      Nat.card seed.pairFoldFiniteGraph.toDartGraph.Vertex +
        seed.boundary.reducedBalloons.length := by
  classical
  obtain ⟨hStartV, hStartD, hFinalV, hFinalD, heuler⟩ :=
    seed.finiteSupportFoldedBoundary_euler_data hne
  obtain ⟨f, hf⟩ := seed.sequential_to_pairFold hne
  obtain ⟨g, hg⟩ := seed.pairFold_to_sequential hne
  have hE : Nat.card (UnorientedDartClass seed.pairFoldFiniteGraph.toDartGraph) ≤
      Nat.card (UnorientedDartClass
        (seed.finiteSupportFoldedBoundaryWalk hne).graph.toDartGraph) := by
    have := hFinalD
    exact LabelledGraphHom.edgeClass_card_le_of_surjective f hf
  have hV : Nat.card (seed.finiteSupportFoldedBoundaryWalk hne).graph.toDartGraph.Vertex ≤
      Nat.card seed.pairFoldFiniteGraph.toDartGraph.Vertex :=
    Nat.card_le_card_of_surjective _ hg
  have heuler' : Nat.card seed.finiteBalloonBoundaryGraph.toDartGraph.Vertex +
      Nat.card (UnorientedDartClass
        (seed.finiteSupportFoldedBoundaryWalk hne).graph.toDartGraph) ≤
      Nat.card (seed.finiteSupportFoldedBoundaryWalk hne).graph.toDartGraph.Vertex +
        Nat.card (UnorientedDartClass seed.finiteBalloonBoundaryGraph.toDartGraph) :=
    heuler
  have hstartE := seed.finiteBalloonBoundary_edgeClass_card
  have hstartV := seed.finiteBalloonBoundary_vertex_card_ge hne
  have hEq : Nat.card seed.PairFoldEdgeClass =
      Nat.card (UnorientedDartClass seed.pairFoldFiniteGraph.toDartGraph) := rfl
  omega

/-- Euler inequality `E + 1 ≤ V + F` for the finite pair-fold complex of a
minimum-area boundary seed with nontrivial target word: `E` is the type of
folded unoriented edge classes, `V` the finite vertex set of the incident-vertex
support graph, and `F` the faces (the indexed relator balloons). This is the
`euler` field of `LinkCornerMapData`. -/
theorem MinimalAreaRelatorBoundarySeed.pairFoldFinite_euler
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    [Fintype seed.pairFoldFiniteGraph.toDartGraph.Vertex]
    [Fintype seed.PairFoldEdgeClass] :
    Fintype.card seed.PairFoldEdgeClass + 1 ≤
      Fintype.card seed.pairFoldFiniteGraph.toDartGraph.Vertex +
        Fintype.card (Fin seed.boundary.reducedBalloons.length) := by
  have h := seed.pairFoldFinite_euler_natCard hne
  rw [Nat.card_eq_fintype_card (α := seed.PairFoldEdgeClass),
    Nat.card_eq_fintype_card (α := seed.pairFoldFiniteGraph.toDartGraph.Vertex)] at h
  rw [Fintype.card_fin]
  exact h

end SeedEuler

end GreendlingerDehn
