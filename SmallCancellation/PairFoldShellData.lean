import SmallCancellation.PairFoldShell
import SmallCancellation.ElemPiece

/-!
# Shell data for the finite pair-fold complex (plan item E)

For a face of kind `.shell i` of the classification in `PairFoldClassify.lean`:

* its exposed arc is read by consecutive surviving letters of the boundary, that is, it is a cyclic
  subword `(rotFrom w.toWord k).take L` of the boundary word (`exists_boundary_run`);
* after the rotation of its relator that starts at the exposed arc, the relator is the exposed arc
  followed by the `i` internal arcs, each a piece in the sense of Lyndon and Schupp
  (`shell_exterior`).

Distinct sides have distinct forward darts (`sideFwd_injective`), so the exposed arcs of two
different faces sit at disjoint places of the cyclic boundary word (`face_eq_of_cdart`).
-/

namespace GreendlingerDehn

/-! ### Words -/

section Words

variable {β : Type*}

/-- A rotation of a cyclically reduced word is reduced: `mk` does not change it. -/
theorem toWord_mk_rotFrom [DecidableEq β] (w : FreeGroup β)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (k : Nat) :
    (FreeGroup.mk (rotFrom w.toWord k)).toWord = rotFrom w.toWord k := by
  rw [FreeGroup.toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  have h2 := (hcyc.flatten_replicate 2).isReduced
  have e : (List.replicate 2 w.toWord).flatten = w.toWord ++ w.toWord := by
    simp [List.replicate]
  rw [e] at h2
  apply h2.infix
  refine ⟨w.toWord.take k, w.toWord.drop k, ?_⟩
  have h := List.take_append_drop k w.toWord
  show w.toWord.take k ++ (w.toWord.drop k ++ w.toWord.take k) ++ w.toWord.drop k = _
  simp only [List.append_assoc]
  rw [h, ← List.append_assoc, h]

/-- A cyclic subword of a rotation is a prefix of another rotation. -/
theorem drop_take_rotFrom (rel : Word β) (p c len : Nat) (hp : p < rel.length)
    (hcl : c + len ≤ rel.length) :
    ((rotFrom rel p).drop c).take len = (rotFrom rel ((p + c) % rel.length)).take len := by
  have hn : 0 < rel.length := by omega
  have ha : (p + c) % rel.length < rel.length := Nat.mod_lt _ hn
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, rotFrom_length _ _ hp, rotFrom_length _ _ ha]
    omega
  · intro k h1 h2
    rw [List.getElem_take, List.getElem_take, List.getElem_drop, rotFrom_getElem _ _ hp,
      rotFrom_getElem _ _ ha]
    apply getElem_idx_congr'
    rw [Nat.add_mod_mod]
    congr 1
    omega

/-- Cutting a word at consecutive cut points: the pieces between consecutive points of a strictly
increasing list concatenate to the stretch between its first and last points. -/
theorem flatten_gapsOf_segs (R : List β) : ∀ (x : Nat) (t : List Nat),
    (x :: t).Pairwise (· < ·) →
    ((gapsOf (x :: t)).map (fun g => (R.drop g.1).take g.2)).flatten =
      (R.drop x).take ((x :: t).getLast (by simp) - x)
  | x, [], _ => by simp [gapsOf]
  | x, y :: t, h => by
      have h' := List.pairwise_cons.mp h
      have hxy : x < y := h'.1 y (by simp)
      have ih := flatten_gapsOf_segs R y t h'.2
      have hlast : (x :: y :: t).getLast (by simp) = (y :: t).getLast (by simp) := by
        simp [List.getLast_cons]
      have hy : y ≤ (y :: t).getLast (by simp) := by
        have hm := List.getLast_mem (l := y :: t) (by simp)
        rcases List.mem_cons.mp hm with h1 | h1
        · omega
        · exact ((List.pairwise_cons.mp h'.2).1 _ h1).le
      simp only [gapsOf, List.map_cons, List.flatten_cons]
      rw [ih, hlast]
      have e : (y :: t).getLast (by simp) - x = (y - x) + ((y :: t).getLast (by simp) - y) := by
        omega
      rw [e, List.take_add, List.drop_drop]
      congr 3
      omega

end Words

/-! ### Modular arithmetic on cyclic positions -/

theorem add_mod_of_lt' (p y N : Nat) (hp : p < N) (hy : y < N) :
    (p + y) % N = if p + y < N then p + y else p + y - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem add_mod_inj' {p y y' N : Nat} (hp : p < N) (hy : y < N) (hy' : y' < N)
    (h : (p + y) % N = (p + y') % N) : y = y' := by
  rw [add_mod_of_lt' p y N hp hy, add_mod_of_lt' p y' N hp hy'] at h
  split_ifs at h <;> omega

theorem exists_add_mod_eq' (p x N : Nat) (hp : p < N) (hx : x < N) :
    ∃ y < N, (p + y) % N = x := by
  by_cases h : p ≤ x
  · exact ⟨x - p, by omega, by rw [show p + (x - p) = x by omega, Nat.mod_eq_of_lt hx]⟩
  · refine ⟨x + N - p, by omega, ?_⟩
    rw [show p + (x + N - p) = x + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

section ShellData

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- Distinct relator sides have distinct forward darts in the finite pair-fold graph. -/
theorem MinimalAreaRelatorBoundarySeed.sideFwd_injective
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1) :
    Function.Injective (seed.sideFwd hne) := by
  intro s s' h
  have hd : seed.pairFoldFiniteIncidenceDart hne (Sum.inl s) =
      seed.pairFoldFiniteIncidenceDart hne (Sum.inl s') := by
    have := congrArg seed.pairFoldFiniteGraph.toDartGraph.reverse h
    unfold MinimalAreaRelatorBoundarySeed.sideFwd at this
    rwa [seed.pairFoldFiniteGraph.toDartGraph.reverse_involutive,
      seed.pairFoldFiniteGraph.toDartGraph.reverse_involutive] at this
  have hd' : seed.pairFoldIncidenceDart (Sum.inl s) =
      seed.pairFoldIncidenceDart (Sum.inl s') := hd
  have hcls : ∀ x : seed.RelatorSideOccurrence, seed.pairFoldIncidenceEdgeClass (Sum.inl x) =
      Quotient.mk (UnorientedDartSetoid seed.boundaryOccurrenceDartPairFold.graph.toDartGraph)
        (seed.pairFoldIncidenceDart (Sum.inl x)) := by
    intro x
    exact (unorientedDartClass_eq_of_reverse rfl).symm
  by_contra hss
  let e := seed.pairFoldIncidenceEdgeClass (Sum.inl s)
  let a : seed.PairFoldIncidenceFiber e := ⟨Sum.inl s, rfl⟩
  let b : seed.PairFoldIncidenceFiber e := ⟨Sum.inl s', by
    show seed.pairFoldIncidenceEdgeClass (Sum.inl s') = seed.pairFoldIncidenceEdgeClass (Sum.inl s)
    rw [hcls, hcls, hd']⟩
  have hab : a ≠ b := by
    intro hab
    apply hss
    have := congrArg Subtype.val hab
    exact Sum.inl.inj this
  have hop := seed.pairFoldFiniteIncidenceDart_opposite_of_ne hne e a b hab
  change seed.pairFoldFiniteIncidenceDart hne (Sum.inl s') =
    seed.pairFoldFiniteGraph.toDartGraph.reverse
      (seed.pairFoldFiniteIncidenceDart hne (Sum.inl s)) at hop
  rw [← hd] at hop
  have hl := congrArg seed.pairFoldFiniteGraph.label hop
  rw [seed.pairFoldFiniteGraph.label_reverse] at hl
  have key : ∀ x : Letter α, x ≠ inverseLetter x := by
    intro x hx
    obtain ⟨x1, x2⟩ := x
    cases x2 <;> simp [inverseLetter] at hx
  exact key _ hl

/-- **An exposed run on the boundary.** A run of `L` sides of face `f` from `p`, the first exposed
and the corners inside the run flat, is read by `L` consecutive surviving boundary letters. -/
theorem MinimalAreaRelatorBoundarySeed.exists_boundary_run
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (hM : 0 < seed.survPos.length)
    (f : Fin seed.boundary.reducedBalloons.length) (p L : Nat)
    (hexp : seed.pairFoldFaceSidePartner? (seed.sideAt f p) = none)
    (hflat : ∀ t, 0 < t → t < L →
      seed.pairFoldDartCount hne (seed.sideVertex hne (seed.sideAt f (p + t))) = 2) :
    ∃ k < seed.survPos.length, ∀ t < L,
      seed.cdart hne hM (k + t) = seed.sideFwd hne (seed.sideAt f (p + t)) := by
  obtain ⟨k0, hk0⟩ := seed.exists_bdFin_of_exposed hne (seed.sideAt f p) hexp
  refine ⟨k0.val, k0.2, ?_⟩
  have hc0 : seed.cdart hne hM k0.val = seed.sideFwd hne (seed.sideAt f p) := by
    have e : (⟨k0.val % seed.survPos.length, Nat.mod_lt _ hM⟩ : Fin seed.survPos.length) = k0 :=
      Fin.ext (Nat.mod_eq_of_lt k0.2)
    unfold MinimalAreaRelatorBoundarySeed.cdart
    rw [e]
    exact hk0
  intro t ht
  induction t with
  | zero => simpa using hc0
  | succ t ih =>
      have ih' := ih (by omega)
      have hf := hflat (t + 1) (by omega) ht
      have e1 : p + (t + 1) = (p + t) + 1 := by omega
      have e2 : k0.val + (t + 1) = (k0.val + t) + 1 := by omega
      rw [e1, ← seed.sideAt_next] at hf ⊢
      rw [e2]
      exact seed.cdart_step hne hcyc hM _ hf _ ih'

/-- Two boundary positions with the same residue that read sides of faces `f` and `g` force
`f = g`. -/
theorem MinimalAreaRelatorBoundarySeed.face_eq_of_cdart
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hM : 0 < seed.survPos.length)
    {f g : Fin seed.boundary.reducedBalloons.length} {a b j j' : Nat}
    (ha : seed.cdart hne hM j = seed.sideFwd hne (seed.sideAt f a))
    (hb : seed.cdart hne hM j' = seed.sideFwd hne (seed.sideAt g b))
    (hjj : j % seed.survPos.length = j' % seed.survPos.length) : f = g := by
  have hc : seed.cdart hne hM j = seed.cdart hne hM j' := by
    unfold MinimalAreaRelatorBoundarySeed.cdart
    congr 1
    exact Fin.ext hjj
  rw [ha, hb] at hc
  have := seed.sideFwd_injective hne hc
  exact congrArg Sigma.fst this

/-- **The exterior data of a shell face.** A face of kind `.shell i` has a relator `r` (a rotation
of the relator of the face) that is a cyclic subword of the boundary word of length
`0 < L ≤ |w|`, followed by `i` pieces; and the subword is read by sides of `f`. -/
theorem MinimalAreaRelatorBoundarySeed.shell_exterior
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord) (hM : 0 < seed.survPos.length)
    (f : Fin seed.boundary.reducedBalloons.length) (i : Nat)
    (hkind : seed.faceKind hne hcyc f = .shell i) :
    ∃ (k L : Nat) (r : FreeGroup α) (arcs : List (Word α)),
      k < seed.survPos.length ∧ 0 < L ∧ L ≤ seed.survPos.length ∧
      r ∈ P.relators ∧ r.toWord = (rotFrom w.toWord k).take L ++ arcs.flatten ∧
      arcs.length = i ∧
      (∀ u ∈ arcs, IsElemPiece P.relators u) ∧
      (∀ u ∈ arcs, ∃ arcPre arcSuf tail,
        r.toWord = arcPre ++ arcSuf ∧ arcSuf ++ arcPre = u ++ tail) ∧
      ∀ t < L, ∃ a, seed.cdart hne hM (k + t) = seed.sideFwd hne (seed.sideAt f a) := by
  classical
  obtain ⟨hX, hi⟩ := seed.faceKind_eq_shell hne hcyc f i hkind
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hX
  have hpX : ∀ j, seed.NFAt hne hcyc f j ∧ seed.ExpAt f j ↔ j = p := by
    intro j
    have := Finset.ext_iff.mp hp j
    simpa using this
  have hNpos : 0 < (seed.sideRel f).length := seed.sideRel_length_pos f
  have hcardT : FaceCorner.arcCount (seed.pairFoldFaceCornerList hne hcyc f) =
      (seed.nonflatSet hne hcyc f).card :=
    seed.arcCount_eq_card_nonflatSet hne hcyc f
  have hmemT : ∀ j : Fin (seed.sideRel f).length,
      j.val ∈ seed.nonflatSet hne hcyc f ↔ seed.NFAt hne hcyc f j := by
    intro j
    rw [seed.mem_nonflatSet]
    constructor
    · rintro ⟨h, h'⟩
      exact h'
    · intro h
      exact ⟨j.2, h⟩
  -- flat corners away from the non-flat set
  have hflatOf : ∀ x : Nat, x % (seed.sideRel f).length ∉ seed.nonflatSet hne hcyc f →
      seed.pairFoldDartCount hne (seed.sideVertex hne (seed.sideAt f x)) = 2 := by
    intro x hx
    have hlt : x % (seed.sideRel f).length < (seed.sideRel f).length := Nat.mod_lt _ hNpos
    have hfl : (seed.sideDatum hne hcyc ⟨f, ⟨x % (seed.sideRel f).length, hlt⟩⟩).isFlat =
        true := by
      by_contra hc
      apply hx
      rw [seed.mem_nonflatSet]
      exact ⟨hlt, by simpa using hc⟩
    exact (seed.sideDatum_isFlat_iff hne hcyc _).mp hfl
  -- the non-flat positions, counted from `p`
  let T' : Finset Nat := (Finset.range (seed.sideRel f).length).filter
    (fun y => (p.val + y) % (seed.sideRel f).length ∈ seed.nonflatSet hne hcyc f)
  have hmemT' : ∀ y, y ∈ T' ↔ y < (seed.sideRel f).length ∧
      (p.val + y) % (seed.sideRel f).length ∈ seed.nonflatSet hne hcyc f := by
    intro y
    simp [T']
  have hpT : p.val ∈ seed.nonflatSet hne hcyc f := (hmemT p).mpr ((hpX p).mpr rfl).1
  have h0T' : 0 ∈ T' := by
    rw [hmemT']
    refine ⟨hNpos, ?_⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt p.2]
    exact hpT
  have hcardT' : T'.card = (seed.nonflatSet hne hcyc f).card := by
    apply Finset.card_bij (fun y _ => (p.val + y) % (seed.sideRel f).length)
    · intro y hy
      exact ((hmemT' y).mp hy).2
    · intro y1 hy1 y2 hy2 h
      exact add_mod_inj' p.2 ((hmemT' y1).mp hy1).1 ((hmemT' y2).mp hy2).1 h
    · intro x hx
      have hxN := seed.nonflatSet_lt hne hcyc f hx
      obtain ⟨y, hy, hyx⟩ := exists_add_mod_eq' p.val x _ p.2 hxN
      exact ⟨y, (hmemT' y).mpr ⟨hy, by rw [hyx]; exact hx⟩, hyx⟩
  -- sort the rotated non-flat positions: `0 = c₀ < c₁ < … < cᵢ < N`
  have hsorted : (T'.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T' (· ≤ ·)
  have hnodup : (T'.sort (· ≤ ·)).Nodup := Finset.sort_nodup T' (· ≤ ·)
  have hlt : (T'.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hsorted.and hnodup).imp (fun {a b} h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ x, x ∈ T'.sort (· ≤ ·) ↔ x ∈ T' := fun x => Finset.mem_sort _
  have hlen : (T'.sort (· ≤ ·)).length = T'.card := Finset.length_sort _
  obtain ⟨hd, tl, hl⟩ : ∃ hd tl, T'.sort (· ≤ ·) = hd :: tl := by
    cases h : T'.sort (· ≤ ·) with
    | nil =>
        have := (hmem 0).mpr h0T'
        rw [h] at this
        simp at this
    | cons a b => exact ⟨a, b, rfl⟩
  rw [hl] at hlt hmem hlen
  have hhd0 : hd = 0 := by
    have h0 := (hmem 0).mpr h0T'
    rcases List.mem_cons.mp h0 with h | h
    · exact h.symm
    · have := (List.pairwise_cons.mp hlt).1 0 h
      omega
  subst hhd0
  have htlT' : ∀ x ∈ tl, x ∈ T' := fun x hx => (hmem x).mp (List.mem_cons_of_mem _ hx)
  have htlpos : ∀ x ∈ tl, 0 < x := fun x hx => (List.pairwise_cons.mp hlt).1 x hx
  have htlN : ∀ x ∈ tl, x < (seed.sideRel f).length := fun x hx => ((hmemT' x).mp (htlT' x hx)).1
  obtain ⟨c1, rest, hcr⟩ : ∃ c1 rest, tl ++ [(seed.sideRel f).length] = c1 :: rest := by
    cases tl with
    | nil => exact ⟨_, [], rfl⟩
    | cons a b => exact ⟨a, b ++ [(seed.sideRel f).length], rfl⟩
  have hLpair : (0 :: c1 :: rest).Pairwise (· < ·) := by
    rw [← hcr, ← List.cons_append]
    rw [List.pairwise_append]
    refine ⟨hlt, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rcases List.mem_cons.mp ha with h | h
    · omega
    · exact htlN a h
  have hCpos : ∀ x ∈ c1 :: rest, 0 < x := fun x hx => (List.pairwise_cons.mp hLpair).1 x hx
  have hCle : ∀ x ∈ c1 :: rest, x ≤ (seed.sideRel f).length := by
    intro x hx
    rw [← hcr] at hx
    rcases List.mem_append.mp hx with h | h
    · exact (htlN x h).le
    · simp only [List.mem_singleton] at h
      omega
  have hClast : (c1 :: rest).getLast (by simp) = (seed.sideRel f).length := by
    have : (c1 :: rest).getLast (by simp) = (tl ++ [(seed.sideRel f).length]).getLast (by simp) := by
      simp only [hcr]
    rw [this]
    simp
  have hCmemT' : ∀ x ∈ c1 :: rest, x < (seed.sideRel f).length → x ∈ T' := by
    intro x hx hxN
    rw [← hcr] at hx
    rcases List.mem_append.mp hx with h | h
    · exact htlT' x h
    · simp only [List.mem_singleton] at h
      omega
  have hT'C : ∀ x ∈ T', x ≠ 0 → x ∈ c1 :: rest := by
    intro x hx hx0
    have := (hmem x).mpr hx
    rcases List.mem_cons.mp this with h | h
    · exact absurd h hx0
    · rw [← hcr]
      exact List.mem_append_left _ h
  have hc1pos : 0 < c1 := hCpos c1 (by simp)
  have hc1N : c1 ≤ (seed.sideRel f).length := hCle c1 (by simp)
  -- the exterior run of the face
  have hexpP : seed.pairFoldFaceSidePartner? (seed.sideAt f p.val) = none := by
    rw [seed.sideAt_of_lt f p]
    exact ((hpX p).mpr rfl).2
  have hflatExt : ∀ t, 0 < t → t < c1 →
      seed.pairFoldDartCount hne (seed.sideVertex hne (seed.sideAt f (p.val + t))) = 2 := by
    intro t ht1 ht2
    apply hflatOf
    intro hmemt
    have htT' : t ∈ T' := (hmemT' t).mpr ⟨by omega, hmemt⟩
    have htC := hT'C t htT' (by omega)
    rcases List.mem_cons.mp htC with h | h
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hLpair).2).1 t h
      omega
  obtain ⟨k, hk, hrun⟩ := seed.exists_boundary_run hne hcyc hM f p.val c1 hexpP hflatExt
  have hLM : c1 ≤ seed.survPos.length := by
    by_contra hcon
    have h1 := hrun seed.survPos.length (by omega)
    have h0 := hrun 0 hc1pos
    simp only [Nat.add_zero] at h0
    rw [seed.cdart_add_period, h0] at h1
    have hs := seed.sideFwd_injective hne h1
    have hmod : (p.val + 0) % (seed.sideRel f).length =
        (p.val + seed.survPos.length) % (seed.sideRel f).length := by
      have := congrArg (fun x => x.2.val) hs
      simpa [MinimalAreaRelatorBoundarySeed.sideAt] using this
    have hmeq : seed.survPos.length ≡ 0 [MOD (seed.sideRel f).length] := by
      have h2 : p.val + seed.survPos.length ≡ p.val + 0 [MOD (seed.sideRel f).length] :=
        hmod.symm
      exact Nat.ModEq.add_left_cancel' p.val h2
    have hdvd : (seed.sideRel f).length ∣ seed.survPos.length :=
      (Nat.modEq_zero_iff_dvd).mp hmeq
    have := Nat.le_of_dvd hM hdvd
    omega
  -- the relator of the face, rotated to start at `p`
  obtain ⟨r, hr, hrw⟩ := exists_relator_rotFrom P
    (seed.boundary.reducedBalloons.get f).label.relator_mem p.val
  have hrw' : r.toWord = rotFrom (seed.sideRel f) p.val := hrw
  have hRlen : (rotFrom (seed.sideRel f) p.val).length = (seed.sideRel f).length :=
    rotFrom_length _ _ p.2
  -- the cut
  let seg : Nat × Nat → Word α := fun g => ((rotFrom (seed.sideRel f) p.val).drop g.1).take g.2
  let arcs : List (Word α) := (gapsOf (c1 :: rest)).map seg
  have hflat_all : (arcs.flatten) = (rotFrom (seed.sideRel f) p.val).drop c1 := by
    have h := flatten_gapsOf_segs (rotFrom (seed.sideRel f) p.val) c1 rest
      (List.pairwise_cons.mp hLpair).2
    rw [hClast] at h
    show ((gapsOf (c1 :: rest)).map seg).flatten = _
    rw [h]
    apply List.take_of_length_le
    rw [List.length_drop, hRlen]
  have hext : (rotFrom w.toWord k).take c1 = (rotFrom (seed.sideRel f) p.val).take c1 := by
    have hMw : seed.survPos.length = w.toWord.length := seed.survPos_length
    have hkw : k < w.toWord.length := by omega
    apply List.ext_getElem
    · simp only [List.length_take, rotFrom_length _ _ hkw, hRlen]
      omega
    · intro t h1 h2
      have ht : t < c1 := by
        simp only [List.length_take] at h1
        omega
      rw [List.getElem_take, List.getElem_take, rotFrom_getElem _ _ hkw,
        rotFrom_getElem _ _ p.2]
      have hl := congrArg seed.pairFoldFiniteGraph.label (hrun t ht)
      rw [seed.cdart_label, seed.sideFwd_label] at hl
      have hl' : w.toWord[(k + t) % seed.survPos.length]'(by
          rw [hMw]; exact Nat.mod_lt _ (by omega)) =
          (seed.sideRel f)[(p.val + t) % (seed.sideRel f).length]'(Nat.mod_lt _ hNpos) := hl
      calc w.toWord[(t + k) % w.toWord.length]'(Nat.mod_lt _ (by omega))
          = w.toWord[(k + t) % seed.survPos.length]'(by
              rw [hMw]; exact Nat.mod_lt _ (by omega)) :=
            getElem_idx_congr' _ (by rw [hMw, Nat.add_comm]) _ _
        _ = (seed.sideRel f)[(p.val + t) % (seed.sideRel f).length]'(Nat.mod_lt _ hNpos) := hl'
        _ = (seed.sideRel f)[(t + p.val) % (seed.sideRel f).length]'(Nat.mod_lt _ hNpos) :=
            getElem_idx_congr' _ (by rw [Nat.add_comm]) _ _
  have hword : r.toWord = (rotFrom w.toWord k).take c1 ++ arcs.flatten := by
    rw [hrw', hext, hflat_all, List.take_append_drop]
  -- each arc gap
  have hgap : ∀ g ∈ gapsOf (c1 :: rest), 0 < g.1 ∧ 0 < g.2 ∧
      g.1 + g.2 ≤ (seed.sideRel f).length ∧ g.1 ∈ T' ∧ ∀ t, 0 < t → t < g.2 → g.1 + t ∉ T' := by
    intro g hg
    obtain ⟨m1, m2, m3, m4⟩ := gapsOf_spec (c1 :: rest) (List.pairwise_cons.mp hLpair).2 g hg
    have hpos := hCpos g.1 m1
    have hle := hCle _ m3
    refine ⟨hpos, m2, hle, hCmemT' g.1 m1 (by omega), ?_⟩
    intro t ht1 ht2 hmemt
    exact m4 (g.1 + t) (hT'C _ hmemt (by omega)) ⟨by omega, by omega⟩
  have harc_piece : ∀ g ∈ gapsOf (c1 :: rest), IsElemPiece P.relators (seg g) := by
    intro g hg
    obtain ⟨g1pos, g2pos, hgle, hgT', hgint⟩ := hgap g hg
    have ha : (p.val + g.1) % (seed.sideRel f).length < (seed.sideRel f).length :=
      Nat.mod_lt _ hNpos
    have hseg : seg g = (rotFrom (seed.sideRel f) ((p.val + g.1) % (seed.sideRel f).length)).take
        g.2 := drop_take_rotFrom _ _ _ _ p.2 hgle
    rw [hseg]
    apply seed.arc_isElemPiece hne seed.noMirrorSharedEdges f _ g.2 ha g2pos (by omega)
    · let j : Fin (seed.sideRel f).length := ⟨(p.val + g.1) % (seed.sideRel f).length, ha⟩
      have hj : seed.sideAt f j.val = ⟨f, j⟩ := seed.sideAt_of_lt f j
      rw [hj]
      intro hnone
      have hNF : seed.NFAt hne hcyc f j := (hmemT j).mp ((hmemT' g.1).mp hgT').2
      have hjp : j = p := (hpX j).mp ⟨hNF, hnone⟩
      have hval : (p.val + g.1) % (seed.sideRel f).length =
          (p.val + 0) % (seed.sideRel f).length := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt p.2]
        exact congrArg Fin.val hjp
      have := add_mod_inj' p.2 (by omega) hNpos hval
      omega
    · intro t ht1 ht2
      have e : seed.sideAt f ((p.val + g.1) % (seed.sideRel f).length + t) =
          seed.sideAt f (p.val + (g.1 + t)) := by
        apply seed.sideAt_congr_mod
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [e]
      apply hflatOf
      intro hmemt
      exact hgint t ht1 ht2 ((hmemT' _).mpr ⟨by omega, hmemt⟩)
  refine ⟨k, c1, r, arcs, hk, hc1pos, hLM, hr, hword, ?_, ?_, ?_, ?_⟩
  · -- the number of arcs
    have h1 := gapsOf_length (c1 :: rest) (by simp)
    have h2 : (c1 :: rest).length = tl.length + 1 := by
      rw [← hcr]
      simp
    simp only [List.length_cons] at hlen
    simp only [arcs, List.length_map]
    rw [hi, hcardT, ← hcardT', ← hlen]
    simp only [List.length_cons] at h1 h2
    omega
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    exact harc_piece g hg
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    refine ⟨(rotFrom (seed.sideRel f) p.val).take g.1, (rotFrom (seed.sideRel f) p.val).drop g.1,
      ((rotFrom (seed.sideRel f) p.val).drop g.1).drop g.2 ++
        (rotFrom (seed.sideRel f) p.val).take g.1, ?_, ?_⟩
    · rw [hrw', List.take_append_drop]
    · show _ = ((rotFrom (seed.sideRel f) p.val).drop g.1).take g.2 ++ _
      rw [← List.append_assoc, List.take_append_drop]
  · intro t ht
    exact ⟨p.val + t, hrun t ht⟩

end ShellData

end GreendlingerDehn
