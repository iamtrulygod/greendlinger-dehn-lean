import SmallCancellation.PairFoldClassify

/-!
# Shell data for the finite pair-fold complex

Section 1: the surviving boundary letters form a closed walk in the finite pair-fold graph
(`bdart`), with the labels of the reduced boundary word `w`.
-/

namespace GreendlingerDehn

section Boundary

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The quotient map from the joined literal boundary graph to the finite pair-fold graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.bQuot
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    LabelledGraphHom seed.balloonBoundaryGraph seed.pairFoldFiniteGraph :=
  LabelledGraphHom.comp (seed.pairFoldFiniteHom hne) seed.boundaryOccurrenceDartPairFold.hom

/-- The image of a literal boundary position in the finite pair-fold graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.bVertex
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) (x : Nat) :
    seed.pairFoldFiniteGraph.toDartGraph.Vertex :=
  (seed.bQuot hne).mapVertex
    (Quotient.mk (BoundaryVertexJoinSetoid seed.boundary.reducedLiteralBoundary.length
      seed.balloonEndpointPairs) x)

theorem MinimalAreaRelatorBoundarySeed.bQuot_source
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (i : Fin seed.boundary.reducedLiteralBoundary.length) :
    seed.pairFoldFiniteGraph.toDartGraph.source ((seed.bQuot hne).mapDart (i, false)) =
      seed.bVertex hne i.val := by
  have h := (seed.bQuot hne).map_source (i, false)
  exact h

theorem MinimalAreaRelatorBoundarySeed.bQuot_target
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (i : Fin seed.boundary.reducedLiteralBoundary.length) :
    seed.pairFoldFiniteGraph.toDartGraph.target ((seed.bQuot hne).mapDart (i, false)) =
      seed.bVertex hne (i.val + 1) := by
  have h := (seed.bQuot hne).map_target (i, false)
  exact h

theorem MinimalAreaRelatorBoundarySeed.bQuot_label
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (i : Fin seed.boundary.reducedLiteralBoundary.length) :
    seed.pairFoldFiniteGraph.label ((seed.bQuot hne).mapDart (i, false)) =
      seed.boundary.reducedLiteralBoundary[i] :=
  (seed.bQuot hne).map_label (i, false)

/-- The closing join: the first and last positions of the literal boundary coincide. -/
theorem MinimalAreaRelatorBoundarySeed.bVertex_zero_eq_last
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    seed.bVertex hne 0 = seed.bVertex hne seed.boundary.reducedLiteralBoundary.length := by
  unfold MinimalAreaRelatorBoundarySeed.bVertex
  exact congrArg (seed.bQuot hne).mapVertex
    (wordBoundary_endpoints_eq_withJoins seed.boundary.reducedLiteralBoundary
      seed.balloonEndpointPairs)

/-- The folded walk reads the image of the `i`-th literal boundary dart at step `i`. -/
theorem MinimalAreaRelatorBoundarySeed.foldedWalk_darts_get
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (i : Fin seed.boundary.reducedLiteralBoundary.length) :
    seed.boundaryOccurrenceDartPairFold.walk.darts[i.val]? =
      some (seed.boundaryOccurrenceDartPairFold.hom.mapDart (i, false)) := by
  let folded := seed.boundaryOccurrenceDartPairFold
  have hsource : seed.balloonBoundaryLoop.darts[i.val]? = some (i, false) := by
    change (wordBoundaryLoopWithJoins seed.boundary.reducedLiteralBoundary
      seed.balloonEndpointPairs).darts[i.val]? = some (i, false)
    exact wordBoundaryLoopWithJoins_darts_get
      seed.boundary.reducedLiteralBoundary seed.balloonEndpointPairs i
  have hmap := LabelledWalk.darts_map folded.hom seed.balloonBoundaryLoop
  change (seed.balloonBoundaryLoop.map folded.hom).darts[i.val]? = _
  have hlist := congrArg (fun ds : List _ => ds[i.val]?) hmap
  rw [List.getElem?_map] at hlist
  rw [hlist]
  exact congrArg (Option.map folded.hom.mapDart) hsource

/-- A global cancellation pair is read as a pair of opposite darts in the quotient. -/
theorem MinimalAreaRelatorBoundarySeed.bQuot_pair_reverse
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {p : Nat × Nat} (hp : p ∈ seed.boundary.reducedLiteralBoundaryShape.cancellationPairs)
    (i j : Fin seed.boundary.reducedLiteralBoundary.length)
    (hi : i.val = p.1) (hj : j.val = p.2) :
    (seed.bQuot hne).mapDart (j, false) =
      seed.pairFoldFiniteGraph.toDartGraph.reverse ((seed.bQuot hne).mapDart (i, false)) := by
  obtain ⟨d₁, d₂, h1, h2, hrev⟩ := seed.boundaryOccurrenceDartPairFold_cancellationOppositeDarts hp
  have e1 := seed.foldedWalk_darts_get i
  have e2 := seed.foldedWalk_darts_get j
  rw [hi] at e1
  rw [hj] at e2
  rw [h1] at e1
  rw [h2] at e2
  have hd1 := Option.some.inj e1
  have hd2 := Option.some.inj e2
  subst hd1
  subst hd2
  have := congrArg (seed.pairFoldFiniteHom hne).mapDart hrev
  rw [← (seed.pairFoldFiniteHom hne).map_reverse] at this
  exact this

end Boundary

/-! ### Balanced segments between survivors -/

section Seg

theorem mem_pairEndpoints_iff {pairs : List (Nat × Nat)} {x : Nat} :
    x ∈ pairEndpoints pairs ↔ ∃ p ∈ pairs, x = p.1 ∨ x = p.2 := by
  unfold pairEndpoints
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- If a segment `[a, a+d)` consists of endpoints of cancellation pairs lying inside it, then
the vertices at its two ends coincide whenever each pair `(x, y)` identifies `vq x` with
`vq (y + 1)`. -/
theorem seg_vertex_eq {γ β : Type*} {raw reduced : Word γ}
    (trace : IndexedBoundaryTrace raw reduced) (vq : Nat → β)
    (hv : ∀ p ∈ trace.cancellationPairs, vq p.1 = vq (p.2 + 1)) :
    ∀ d a, (∀ x, a ≤ x → x < a + d → ∃ p ∈ trace.cancellationPairs,
        (p.1 = x ∨ p.2 = x) ∧ a ≤ p.1 ∧ p.2 < a + d) → vq a = vq (a + d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a H
    by_cases hd : d = 0
    · subst hd
      simp
    · obtain ⟨p, hp, hx, hap, hp2⟩ := H a le_rfl (by omega)
      have hfwd := (trace.pairs_inBounds p hp).1
      have hp1 : p.1 = a := by omega
      have hstep := hv p hp
      rw [hp1] at hstep
      have hrest := ih (a + d - (p.2 + 1)) (by omega) (p.2 + 1) (by
        intro x hx1 hx2
        obtain ⟨q, hq, hqx, haq, hq2⟩ := H x (by omega) (by omega)
        refine ⟨q, hq, hqx, ?_, by omega⟩
        by_contra hlt
        have hq1 : q.1 ≤ p.2 := by omega
        have hqx2 : q.2 = x := by omega
        have hqne : p ≠ q := by
          intro h
          subst h
          omega
        obtain ⟨e1, e2, e3, e4⟩ := trace.pair_endpoints_ne hp hq hqne
        have hqfwd := (trace.pairs_inBounds q hq).1
        rcases trace.pairs_noncrossing p hp q hq with h | h | h | h <;> omega)
      rw [hstep]
      have : p.2 + 1 + (a + d - (p.2 + 1)) = a + d := by omega
      rw [this] at hrest
      exact hrest

/-- A segment between two survivors (or the ends of the word) is balanced. -/
theorem gap_vertex_eq {γ β : Type*} {raw reduced : Word γ}
    (trace : IndexedBoundaryTrace raw reduced) (vq : Nat → β)
    (hv : ∀ p ∈ trace.cancellationPairs, vq p.1 = vq (p.2 + 1))
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ raw.length)
    (hnosurv : ∀ x, a ≤ x → x < b → x ∉ trace.survivorOccurrences.map Prod.fst)
    (hleft : a = 0 ∨ a - 1 ∈ trace.survivorOccurrences.map Prod.fst)
    (hright : b = raw.length ∨ b ∈ trace.survivorOccurrences.map Prod.fst) :
    vq a = vq b := by
  have key := seg_vertex_eq trace vq hv (b - a) a (by
    intro x hx1 hx2
    have hxlt : x < raw.length := by omega
    have hxe : x ∈ pairEndpoints trace.cancellationPairs := by
      rcases trace.sourcePositions_partition x hxlt with h | h
      · exact h
      · exact absurd h (hnosurv x hx1 (by omega))
    obtain ⟨p, hp, hxp⟩ := mem_pairEndpoints_iff.mp hxe
    have hbd := trace.pairs_inBounds p hp
    have hdisj1 := trace.endpoints_disjoint_survivors p.1
      (mem_pairEndpoints_iff.mpr ⟨p, hp, Or.inl rfl⟩)
    have hdisj2 := trace.endpoints_disjoint_survivors p.2
      (mem_pairEndpoints_iff.mpr ⟨p, hp, Or.inr rfl⟩)
    have hinside : ∀ y ∈ trace.survivorOccurrences.map Prod.fst, ¬ (p.1 < y ∧ y < p.2) := by
      intro y hy ⟨h1, h2⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
      exact trace.no_survivor_inside_pair p hp o ho h1 h2
    refine ⟨p, hp, by omega, ?_, ?_⟩
    · by_contra hlt
      rcases hleft with h0 | hsv
      · omega
      · have hne1 := hdisj1 _ hsv
        have := hinside _ hsv
        omega
    · by_contra hge
      rcases hright with hN | hsv
      · omega
      · have hne2 := hdisj2 _ hsv
        have := hinside _ hsv
        omega)
  have e : a + (b - a) = b := by omega
  rw [e] at key
  exact key

end Seg

/-! ### The surviving boundary letters as a closed walk -/

section Survivors

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The literal positions of the surviving letters, in order. -/
noncomputable def MinimalAreaRelatorBoundarySeed.survPos
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) : List Nat :=
  seed.reducedLollipopBoundaryTrace.survivorOccurrences.map Prod.fst

theorem MinimalAreaRelatorBoundarySeed.survPos_length
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) :
    seed.survPos.length = w.toWord.length := by
  simp [MinimalAreaRelatorBoundarySeed.survPos,
    seed.reducedLollipopBoundaryTrace.survivors_length]

theorem MinimalAreaRelatorBoundarySeed.survPos_idx_lt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (k : Fin seed.survPos.length) :
    k.val < seed.reducedLollipopBoundaryTrace.survivorOccurrences.length := by
  have := k.2
  simpa [MinimalAreaRelatorBoundarySeed.survPos] using this

theorem MinimalAreaRelatorBoundarySeed.survPos_getElem
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (k : Fin seed.survPos.length) :
    seed.survPos[k] =
      (seed.reducedLollipopBoundaryTrace.survivorOccurrences[k.val]'(seed.survPos_idx_lt k)).1 := by
  exact List.getElem_map Prod.fst

theorem MinimalAreaRelatorBoundarySeed.survPos_lt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (k : Fin seed.survPos.length) :
    seed.survPos[k] < seed.boundary.reducedLiteralBoundary.length := by
  rw [seed.survPos_getElem]
  exact seed.reducedLollipopBoundaryTrace.survivors_inBounds _
    (List.getElem_mem (seed.survPos_idx_lt k))

theorem MinimalAreaRelatorBoundarySeed.survPos_mono
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) {j k : Nat}
    (hj : j < seed.survPos.length) (hk : k < seed.survPos.length) (h : j < k) :
    seed.survPos[j] < seed.survPos[k] := by
  have hstrict : List.Pairwise (fun i j : Nat => i < j) seed.survPos :=
    seed.reducedLollipopBoundaryTrace.survivorPositions_strict
  exact List.pairwise_iff_getElem.mp hstrict j k hj hk h

/-- The `k`-th surviving letter carries the `k`-th letter of the reduced word. -/
theorem MinimalAreaRelatorBoundarySeed.survPos_letter
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (k : Fin seed.survPos.length) :
    seed.boundary.reducedLiteralBoundary[seed.survPos[k]]'(seed.survPos_lt k) =
      w.toWord[k.val]'(by rw [← seed.survPos_length]; exact k.2) := by
  have hk : k.val < seed.reducedLollipopBoundaryTrace.survivorOccurrences.length := by
    have := k.2
    simpa [MinimalAreaRelatorBoundarySeed.survPos] using this
  set o := seed.reducedLollipopBoundaryTrace.survivorOccurrences[k.val] with ho
  have hmem : o ∈ seed.reducedLollipopBoundaryTrace.survivorOccurrences := List.getElem_mem hk
  have hsrc := seed.reducedLollipopBoundaryTrace.survivors_are_sourceLetters o hmem
  have hlab := congrArg (fun xs : List (Letter α) => xs[k.val]?)
    seed.reducedLollipopBoundaryTrace.survivors_labels
  simp only [List.getElem?_map] at hlab
  have hposo : seed.survPos[k] = o.1 := seed.survPos_getElem k
  have hk2 : k.val < w.toWord.length := by rw [← seed.survPos_length]; exact k.2
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2] at hlab
  simp only [Option.map_some, Option.some.injEq] at hlab
  have : seed.boundary.reducedLiteralBoundary[o.1]? = some o.2 := hsrc
  have hbd := seed.survPos_lt k
  rw [List.getElem?_eq_getElem (hposo ▸ hbd)] at this
  have h3 : seed.boundary.reducedLiteralBoundary[o.1]'(hposo ▸ hbd) = o.2 :=
    Option.some.inj this
  calc seed.boundary.reducedLiteralBoundary[seed.survPos[k]]'(seed.survPos_lt k)
      = seed.boundary.reducedLiteralBoundary[o.1]'(hposo ▸ hbd) := by simp [hposo]
    _ = o.2 := h3
    _ = _ := hlab

/-- The dart of the `k`-th surviving letter in the finite pair-fold graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.bdFin
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (k : Fin seed.survPos.length) : seed.pairFoldFiniteGraph.toDartGraph.Dart :=
  (seed.bQuot hne).mapDart (⟨seed.survPos[k], seed.survPos_lt k⟩, false)

theorem MinimalAreaRelatorBoundarySeed.bdFin_label
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (k : Fin seed.survPos.length) :
    seed.pairFoldFiniteGraph.label (seed.bdFin hne k) =
      w.toWord[k.val]'(by rw [← seed.survPos_length]; exact k.2) := by
  unfold MinimalAreaRelatorBoundarySeed.bdFin
  rw [seed.bQuot_label hne]
  exact seed.survPos_letter k

theorem MinimalAreaRelatorBoundarySeed.bdFin_source
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (k : Fin seed.survPos.length) :
    seed.pairFoldFiniteGraph.toDartGraph.source (seed.bdFin hne k) =
      seed.bVertex hne seed.survPos[k] :=
  seed.bQuot_source hne ⟨seed.survPos[k], seed.survPos_lt k⟩

theorem MinimalAreaRelatorBoundarySeed.bdFin_target
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (k : Fin seed.survPos.length) :
    seed.pairFoldFiniteGraph.toDartGraph.target (seed.bdFin hne k) =
      seed.bVertex hne (seed.survPos[k] + 1) :=
  seed.bQuot_target hne ⟨seed.survPos[k], seed.survPos_lt k⟩

theorem MinimalAreaRelatorBoundarySeed.bVertex_pairs
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    ∀ p ∈ seed.reducedLollipopBoundaryTrace.cancellationPairs,
      seed.bVertex hne p.1 = seed.bVertex hne (p.2 + 1) := by
  intro p hp
  have hbd := seed.reducedLollipopBoundaryTrace.pairs_inBounds p hp
  have hp' : p ∈ seed.boundary.reducedLiteralBoundaryShape.cancellationPairs := hp
  have hrev := seed.bQuot_pair_reverse hne hp' ⟨p.1, by omega⟩ ⟨p.2, hbd.2⟩ rfl rfl
  have h1 := seed.bQuot_source hne ⟨p.1, by omega⟩
  have h2 := seed.bQuot_target hne ⟨p.2, hbd.2⟩
  rw [hrev, seed.pairFoldFiniteGraph.toDartGraph.target_reverse, h1] at h2
  exact h2

/-- Between consecutive survivors the cancelled letters return to the same vertex. -/
theorem MinimalAreaRelatorBoundarySeed.bdFin_compose
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (k : Nat) (hk : k + 1 < seed.survPos.length) :
    seed.pairFoldFiniteGraph.toDartGraph.target (seed.bdFin hne ⟨k, by omega⟩) =
      seed.pairFoldFiniteGraph.toDartGraph.source (seed.bdFin hne ⟨k + 1, hk⟩) := by
  rw [seed.bdFin_target, seed.bdFin_source]
  have hk0 : k < seed.survPos.length := by omega
  have hlt : seed.survPos[k]'hk0 < seed.survPos[k + 1]'hk :=
    seed.survPos_mono hk0 hk (Nat.lt_succ_self k)
  have hbd : seed.survPos[k + 1]'hk < seed.boundary.reducedLiteralBoundary.length :=
    seed.survPos_lt ⟨k + 1, hk⟩
  show seed.bVertex hne (seed.survPos[k]'hk0 + 1) = seed.bVertex hne (seed.survPos[k + 1]'hk)
  apply gap_vertex_eq seed.reducedLollipopBoundaryTrace (seed.bVertex hne)
    (seed.bVertex_pairs hne) _ _ (by omega) hbd.le
  · intro x hx1 hx2 hmem
    obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hmem
    have hj' : j < seed.survPos.length := by
      simpa [MinimalAreaRelatorBoundarySeed.survPos] using hj
    have hxj' : seed.survPos[j]'hj' = x := by
      simpa [MinimalAreaRelatorBoundarySeed.survPos] using hxj
    rcases Nat.lt_or_ge k j with h | h
    · rcases Nat.lt_or_ge (k + 1) j with h2 | h2
      · have := seed.survPos_mono hk hj' h2
        omega
      · have : j = k + 1 := by omega
        subst this
        omega
    · rcases Nat.lt_or_ge j k with h2 | h2
      · have := seed.survPos_mono hj' hk0 h2
        omega
      · have : j = k := by omega
        subst this
        omega
  · right
    exact List.mem_map.mpr ⟨_, List.getElem_mem (seed.survPos_idx_lt ⟨k, hk0⟩), by
      have := seed.survPos_getElem ⟨k, hk0⟩
      simpa using this.symm⟩
  · right
    exact List.mem_map.mpr ⟨_, List.getElem_mem (seed.survPos_idx_lt ⟨k + 1, hk⟩), by
      have := seed.survPos_getElem ⟨k + 1, hk⟩
      simpa using this.symm⟩

/-- The last surviving letter ends at the vertex where the first one starts (closing the loop). -/
theorem MinimalAreaRelatorBoundarySeed.bdFin_wrap
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hM : 0 < seed.survPos.length) :
    seed.pairFoldFiniteGraph.toDartGraph.target
        (seed.bdFin hne ⟨seed.survPos.length - 1, by omega⟩) =
      seed.pairFoldFiniteGraph.toDartGraph.source (seed.bdFin hne ⟨0, hM⟩) := by
  rw [seed.bdFin_target, seed.bdFin_source]
  set M := seed.survPos.length with hMdef
  have hl : M - 1 < M := by omega
  have hbdLast : seed.survPos[M - 1]'hl < seed.boundary.reducedLiteralBoundary.length :=
    seed.survPos_lt ⟨M - 1, hl⟩
  have hbd0 : seed.survPos[0]'hM < seed.boundary.reducedLiteralBoundary.length :=
    seed.survPos_lt ⟨0, hM⟩
  show seed.bVertex hne (seed.survPos[M - 1]'hl + 1) = seed.bVertex hne (seed.survPos[0]'hM)
  have htail : seed.bVertex hne (seed.survPos[M - 1]'hl + 1) =
      seed.bVertex hne seed.boundary.reducedLiteralBoundary.length := by
    apply gap_vertex_eq seed.reducedLollipopBoundaryTrace (seed.bVertex hne)
      (seed.bVertex_pairs hne) _ _ (by omega) le_rfl
    · intro x hx1 hx2 hmem
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hmem
      have hj' : j < M := by simpa [MinimalAreaRelatorBoundarySeed.survPos, hMdef] using hj
      have hxj' : seed.survPos[j]'hj' = x := by
        simpa [MinimalAreaRelatorBoundarySeed.survPos] using hxj
      rcases Nat.lt_or_ge j (M - 1) with h | h
      · have := seed.survPos_mono hj' hl h
        omega
      · have : j = M - 1 := by omega
        subst this
        omega
    · right
      have h1 := seed.survPos_getElem ⟨M - 1, hl⟩
      refine List.mem_map.mpr ⟨_, List.getElem_mem (seed.survPos_idx_lt ⟨M - 1, hl⟩), ?_⟩
      exact h1.symm
    · left
      rfl
  have hhead : seed.bVertex hne 0 = seed.bVertex hne (seed.survPos[0]'hM) := by
    apply gap_vertex_eq seed.reducedLollipopBoundaryTrace (seed.bVertex hne)
      (seed.bVertex_pairs hne) _ _ (by omega) hbd0.le
    · intro x hx1 hx2 hmem
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hmem
      have hj' : j < M := by simpa [MinimalAreaRelatorBoundarySeed.survPos, hMdef] using hj
      have hxj' : seed.survPos[j]'hj' = x := by
        simpa [MinimalAreaRelatorBoundarySeed.survPos] using hxj
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        omega
      · have := seed.survPos_mono hM hj' h
        omega
    · left
      rfl
    · right
      have h1 := seed.survPos_getElem ⟨0, hM⟩
      refine List.mem_map.mpr ⟨_, List.getElem_mem (seed.survPos_idx_lt ⟨0, hM⟩), ?_⟩
      exact h1.symm
  rw [htail, ← seed.bVertex_zero_eq_last hne, hhead]

/-- The surviving boundary letters, read cyclically. -/
noncomputable def MinimalAreaRelatorBoundarySeed.cdart
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hM : 0 < seed.survPos.length) (k : Nat) :
    seed.pairFoldFiniteGraph.toDartGraph.Dart :=
  seed.bdFin hne ⟨k % seed.survPos.length, Nat.mod_lt _ hM⟩

theorem MinimalAreaRelatorBoundarySeed.cdart_add_period
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hM : 0 < seed.survPos.length) (k : Nat) :
    seed.cdart hne hM (k + seed.survPos.length) = seed.cdart hne hM k := by
  unfold MinimalAreaRelatorBoundarySeed.cdart
  simp

theorem succ_mod_of_lt' (j n : Nat) (hn : 0 < n) (h : j % n + 1 < n) :
    (j + 1) % n = j % n + 1 := by
  have := succ_mod_eq' j n hn
  split_ifs at this
  exact this

theorem succ_mod_of_ge' (j n : Nat) (hn : 0 < n) (h : ¬ j % n + 1 < n) :
    (j + 1) % n = 0 := by
  have := succ_mod_eq' j n hn
  split_ifs at this
  exact this

theorem MinimalAreaRelatorBoundarySeed.cdart_compose
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hM : 0 < seed.survPos.length) (k : Nat) :
    seed.pairFoldFiniteGraph.toDartGraph.target (seed.cdart hne hM k) =
      seed.pairFoldFiniteGraph.toDartGraph.source (seed.cdart hne hM (k + 1)) := by
  unfold MinimalAreaRelatorBoundarySeed.cdart
  have hlt := Nat.mod_lt k hM
  by_cases h : k % seed.survPos.length + 1 < seed.survPos.length
  · have hmod := succ_mod_of_lt' k seed.survPos.length hM h
    have e : (⟨(k + 1) % seed.survPos.length, Nat.mod_lt _ hM⟩ : Fin seed.survPos.length) =
        ⟨k % seed.survPos.length + 1, h⟩ := Fin.ext hmod
    rw [e]
    exact seed.bdFin_compose hne _ h
  · have hmod := succ_mod_of_ge' k seed.survPos.length hM h
    have e : (⟨(k + 1) % seed.survPos.length, Nat.mod_lt _ hM⟩ : Fin seed.survPos.length) =
        ⟨0, hM⟩ := Fin.ext hmod
    have e2 : (⟨k % seed.survPos.length, Nat.mod_lt _ hM⟩ : Fin seed.survPos.length) =
        ⟨seed.survPos.length - 1, by omega⟩ := Fin.ext (by show k % seed.survPos.length = seed.survPos.length - 1; omega)
    rw [e, e2]
    exact seed.bdFin_wrap hne hM

theorem MinimalAreaRelatorBoundarySeed.cdart_label
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hM : 0 < seed.survPos.length) (k : Nat) :
    seed.pairFoldFiniteGraph.label (seed.cdart hne hM k) =
      w.toWord[k % seed.survPos.length]'(by
        rw [seed.survPos_length] at hM ⊢
        exact Nat.mod_lt _ hM) := by
  unfold MinimalAreaRelatorBoundarySeed.cdart
  exact seed.bdFin_label hne ⟨k % seed.survPos.length, Nat.mod_lt _ hM⟩

/-- Consecutive boundary letters are not inverse (the boundary word is cyclically reduced). -/
theorem MinimalAreaRelatorBoundarySeed.cdart_not_inverse
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hM : 0 < seed.survPos.length) (k : Nat) :
    seed.cdart hne hM (k + 1) ≠
      seed.pairFoldFiniteGraph.toDartGraph.reverse (seed.cdart hne hM k) := by
  intro h
  have hl := congrArg seed.pairFoldFiniteGraph.label h
  rw [seed.pairFoldFiniteGraph.label_reverse, seed.cdart_label, seed.cdart_label] at hl
  have hMw : seed.survPos.length = w.toWord.length := seed.survPos_length
  have hlt := Nat.mod_lt k hM
  by_cases hc : k % seed.survPos.length + 1 < seed.survPos.length
  · have hmod := succ_mod_of_lt' k seed.survPos.length hM hc
    have hred := reducedWord_consecutive_not_inverse'
      (FreeGroup.isReduced_toWord : FreeGroup.IsReduced w.toWord)
      (k % seed.survPos.length) (by omega)
    apply hred
    have hl' : w.toWord[(k + 1) % seed.survPos.length]'(by omega) =
        inverseLetter (w.toWord[k % seed.survPos.length]'(by omega)) := hl
    have e : w.toWord[(k + 1) % seed.survPos.length]'(by omega) =
        w.toWord[k % seed.survPos.length + 1]'(by omega) := by
      congr 1
    rw [e] at hl'
    rw [hl', inverseLetter_inverseLetter]
  · have hmod := succ_mod_of_ge' k seed.survPos.length hM hc
    have hwne : w.toWord ≠ [] := fun h0 => hne (FreeGroup.toWord_eq_nil_iff.mp h0)
    apply cyclicReducedWord_last_not_inverse_head' hcyc hwne
    have hl' : w.toWord[(k + 1) % seed.survPos.length]'(by omega) =
        inverseLetter (w.toWord[k % seed.survPos.length]'(by omega)) := hl
    have e1 : w.toWord[(k + 1) % seed.survPos.length]'(by omega) = w.toWord.head hwne := by
      rw [List.head_eq_getElem_zero hwne]
      congr 1
    have e2 : w.toWord[k % seed.survPos.length]'(by omega) = w.toWord.getLast hwne := by
      rw [List.getLast_eq_getElem hwne]
      congr 1
      omega
    rw [e1, e2] at hl'
    rw [hl']
    exact (inverseLetter_inverseLetter _).symm

end Survivors

/-! ### Polygon sides as darts, exposed sides on the boundary walk -/

section Sides

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The polygon-forward dart of a relator side in the finite pair-fold graph. -/
noncomputable def MinimalAreaRelatorBoundarySeed.sideFwd
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence) : seed.pairFoldFiniteGraph.toDartGraph.Dart :=
  seed.pairFoldFiniteGraph.toDartGraph.reverse
    (seed.pairFoldFiniteIncidenceDart hne (Sum.inl s))

theorem MinimalAreaRelatorBoundarySeed.sideFwd_source
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence) :
    seed.pairFoldFiniteGraph.toDartGraph.source (seed.sideFwd hne s) = seed.sideVertex hne s := by
  have h := seed.pairFoldFaceGermVertex_eq_incidenceEndpoint hne (s, false)
  simp only [Bool.false_eq_true, ite_false] at h
  unfold MinimalAreaRelatorBoundarySeed.sideFwd MinimalAreaRelatorBoundarySeed.sideVertex
  rw [seed.pairFoldFiniteGraph.toDartGraph.source_reverse]
  exact h.symm

theorem MinimalAreaRelatorBoundarySeed.sideFwd_target
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence) :
    seed.pairFoldFiniteGraph.toDartGraph.target (seed.sideFwd hne s) =
      seed.pairFoldFaceGermVertex hne (s, true) := by
  have h := seed.pairFoldFaceGermVertex_eq_incidenceEndpoint hne (s, true)
  simp only [ite_true] at h
  unfold MinimalAreaRelatorBoundarySeed.sideFwd
  rw [seed.pairFoldFiniteGraph.toDartGraph.target_reverse]
  exact h.symm

theorem MinimalAreaRelatorBoundarySeed.sideFwd_label
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence) :
    seed.pairFoldFiniteGraph.label (seed.sideFwd hne s) = (seed.sideRel s.1)[s.2] := by
  unfold MinimalAreaRelatorBoundarySeed.sideFwd
  rw [seed.pairFoldFiniteGraph.label_reverse, seed.pairFoldFiniteIncidenceDart_label hne,
    seed.pairFoldIncidenceDart_label_side]
  exact inverseLetter_inverseLetter _

theorem MinimalAreaRelatorBoundarySeed.germOutDart_val_false
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex} (s : seed.RelatorSideOccurrence)
    (hv : seed.pairFoldFaceGermVertex hne (s, false) = v) :
    (seed.pairFoldFaceGermOutDart hne ⟨(s, false), hv⟩).1 = seed.sideFwd hne s := by
  simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceGermOutDart,
    MinimalAreaRelatorBoundarySeed.sideFwd]

theorem MinimalAreaRelatorBoundarySeed.germOutDart_val_true
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    {v : seed.pairFoldFiniteGraph.toDartGraph.Vertex} (s : seed.RelatorSideOccurrence)
    (hv : seed.pairFoldFaceGermVertex hne (s, true) = v) :
    (seed.pairFoldFaceGermOutDart hne ⟨(s, true), hv⟩).1 =
      seed.pairFoldFiniteGraph.toDartGraph.reverse (seed.sideFwd hne s) := by
  simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceGermOutDart,
    MinimalAreaRelatorBoundarySeed.sideFwd]
  exact (seed.pairFoldFiniteGraph.toDartGraph.reverse_involutive _).symm

/-- An exposed relator side is read by the boundary: its forward dart is a surviving boundary
letter (possibly a stem letter of another balloon sharing its folded edge). -/
theorem MinimalAreaRelatorBoundarySeed.exists_bdFin_of_exposed
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (s : seed.RelatorSideOccurrence) (hexp : seed.pairFoldFaceSidePartner? s = none) :
    ∃ k : Fin seed.survPos.length, seed.bdFin hne k = seed.sideFwd hne s := by
  classical
  let e := seed.pairFoldIncidenceEdgeClass (Sum.inl s)
  let used : seed.PairFoldUsedEdge := ⟨e, ⟨Sum.inl s, rfl⟩⟩
  have hcard : Nat.card (seed.PairFoldIncidenceFiber e) = 2 :=
    seed.pairFoldIncidenceFiber_card_eq_two used
  let a : seed.PairFoldIncidenceFiber e := ⟨Sum.inl s, rfl⟩
  have hex : ∃ b : seed.PairFoldIncidenceFiber e, b ≠ a := by
    by_contra hcon
    have hcon' : ∀ b : seed.PairFoldIncidenceFiber e, b = a :=
      fun b => by_contra (fun hb => hcon ⟨b, hb⟩)
    have hsub : Subsingleton (seed.PairFoldIncidenceFiber e) :=
      ⟨fun x y => (hcon' x).trans (hcon' y).symm⟩
    have hle : Nat.card (seed.PairFoldIncidenceFiber e) ≤ 1 := by
      have := Finite.card_le_one_iff_subsingleton.mpr hsub
      exact this
    omega
  obtain ⟨b, hba⟩ := hex
  obtain ⟨x, hx⟩ := b
  cases x with
  | inl s' =>
      exfalso
      have hshare : seed.PairFoldFaceSidesShareEdge s s' := by
        refine ⟨fun h => hba (by subst h; rfl), ?_⟩
        exact hx.symm
      have := seed.pairFoldFaceSidePartner?_of_shareEdge s s' hshare
      rw [hexp] at this
      exact absurd this (by simp)
  | inr i =>
      have hop := seed.pairFoldFiniteIncidenceDart_opposite_of_ne hne e a ⟨Sum.inr i, hx⟩
        (Ne.symm hba)
      have hi : i.1.val ∈ seed.survPos := i.2
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp hi
      refine ⟨⟨k, hk⟩, ?_⟩
      have hdart : seed.bdFin hne ⟨k, hk⟩ =
          seed.pairFoldFiniteIncidenceDart hne (Sum.inr i) := by
        unfold MinimalAreaRelatorBoundarySeed.bdFin
        have : (⟨seed.survPos[(⟨k, hk⟩ : Fin seed.survPos.length)],
            seed.survPos_lt ⟨k, hk⟩⟩ : Fin seed.boundary.reducedLiteralBoundary.length) =
            i.1 := Fin.ext hki
        rw [this]
        rfl
      rw [hdart]
      change seed.pairFoldFiniteIncidenceDart hne (Sum.inr i) =
        seed.pairFoldFiniteGraph.toDartGraph.reverse
          (seed.pairFoldFiniteIncidenceDart hne (Sum.inl s)) at *
      exact hop

/-- **Step lemma.** If the boundary walk traverses the forward dart of a side `s`, and the vertex
at the corner between `s` and the next side has exactly two edge ends, then the boundary walk
continues along the forward dart of the next side: the other edge end would be the reverse of the
dart just traversed, which a reduced word cannot do. -/
theorem MinimalAreaRelatorBoundarySeed.cdart_step
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (hM : 0 < seed.survPos.length)
    (s : seed.RelatorSideOccurrence)
    (hf : seed.pairFoldDartCount hne (seed.sideVertex hne (seed.pairFoldFaceSideNext s)) = 2)
    (k : Nat) (hk : seed.cdart hne hM k = seed.sideFwd hne s) :
    seed.cdart hne hM (k + 1) = seed.sideFwd hne (seed.pairFoldFaceSideNext s) := by
  obtain ⟨s', hs'⟩ : ∃ s', s' = seed.pairFoldFaceSideNext s := ⟨_, rfl⟩
  rw [← hs'] at hf ⊢
  have hsrc : seed.pairFoldFiniteGraph.toDartGraph.source (seed.cdart hne hM (k + 1)) =
      seed.sideVertex hne s' := by
    rw [← seed.cdart_compose hne hM k, hk, seed.sideFwd_target]
    have h1 := (seed.pairFoldFaceCornerMate_vertex hne (s, true)).symm
    simp only [MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate, ite_true] at h1
    rw [hs']
    exact h1
  let g : seed.PairFoldFaceGermsAtVertex hne (seed.sideVertex hne s') := ⟨(s', false), rfl⟩
  rcases seed.flat_dart_cases hne hf g ⟨seed.cdart hne hM (k + 1), hsrc⟩ with h | h
  · have hv : seed.cdart hne hM (k + 1) = (seed.pairFoldFaceGermOutDart hne g).1 :=
      congrArg Subtype.val h
    rw [hv]
    exact seed.germOutDart_val_false hne s' rfl
  · exfalso
    have hv : seed.cdart hne hM (k + 1) =
        (seed.pairFoldFaceGermOutDart hne (seed.pairFoldFaceCornerMateAtVertex hne g)).1 :=
      congrArg Subtype.val h
    have hmate : (seed.pairFoldFaceCornerMateAtVertex hne g).1 =
        (seed.pairFoldFaceSidePrev s', true) := by
      simp [g, MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMateAtVertex,
        MinimalAreaRelatorBoundarySeed.pairFoldFaceCornerMate]
    have hprev : seed.pairFoldFaceSidePrev s' = s := by
      rw [hs']
      simp [MinimalAreaRelatorBoundarySeed.pairFoldFaceSideNext,
        MinimalAreaRelatorBoundarySeed.pairFoldFaceSidePrev]
    have hval : (seed.pairFoldFaceGermOutDart hne
        (seed.pairFoldFaceCornerMateAtVertex hne g)).1 =
        seed.pairFoldFiniteGraph.toDartGraph.reverse (seed.sideFwd hne s) := by
      rcases hgm : seed.pairFoldFaceCornerMateAtVertex hne g with ⟨⟨t, b⟩, hvt⟩
      rw [hgm] at hmate
      obtain ⟨ht, hb⟩ := Prod.mk.inj hmate
      rw [hprev] at ht
      subst ht
      subst hb
      exact seed.germOutDart_val_true hne _ hvt
    apply seed.cdart_not_inverse hne hcyc hM k
    rw [hk, ← hval]
    exact hv

end Sides

end GreendlingerDehn
