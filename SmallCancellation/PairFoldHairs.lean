import SmallCancellation.PairFoldPieces

/-!
# Mirror pairs through stem hairs

`NoMirrorSharedEdges` for every pair of relator sides sharing a folded edge, including those joined
only through an alternating path of cancellation pairs and stem pairs (stem "hairs").

The proof does not analyse hair shapes.  Let `Comp` be the set of literal positions lying over the
shared edge class and `t` the letter of side `A`.  Replace the value of every position of `Comp`
carrying `t` by `ρ⁻¹` and the value of every position carrying `t⁻¹` by `ρ`, where `t ρ` is the
relator of `A` rotated to start at the side.  Cancellation pairs still multiply to `1`, so the
ordered product over the whole literal boundary is still `w`; the stem pairs stay inverse to each
other, so every balloon block is a conjugate of its relator, except the blocks of `A` and `B`,
which become `1`.  This gives `w` as a product of `n - 2` relator conjugates.
-/

namespace GreendlingerDehn

section ProdRange

variable {G : Type*} [Group G]

/-- Ordered product of `e` over the positions `off, off + 1, …, off + len - 1`. -/
def prodRange (e : Nat → G) (off : Nat) : Nat → G
  | 0 => 1
  | n + 1 => prodRange e off n * e (off + n)

@[simp] theorem prodRange_zero (e : Nat → G) (off : Nat) : prodRange e off 0 = 1 := rfl

theorem prodRange_succ (e : Nat → G) (off n : Nat) :
    prodRange e off (n + 1) = prodRange e off n * e (off + n) := rfl

theorem prodRange_add (e : Nat → G) (off m n : Nat) :
    prodRange e off (m + n) = prodRange e off m * prodRange e (off + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, prodRange_succ, prodRange_succ, ih, mul_assoc, Nat.add_assoc]

theorem prodRange_one (e : Nat → G) (off : Nat) : prodRange e off 1 = e off := by
  simp [prodRange]

theorem prodRange_cons (e : Nat → G) (off n : Nat) :
    prodRange e off (n + 1) = e off * prodRange e (off + 1) n := by
  rw [Nat.add_comm n 1, prodRange_add, prodRange_one]

theorem prodRange_congr {e e' : Nat → G} {off len : Nat}
    (h : ∀ i, i < len → e (off + i) = e' (off + i)) :
    prodRange e off len = prodRange e' off len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    rw [prodRange_succ, prodRange_succ, ih (fun i hi => h i (by omega)),
      h n (by omega)]

/-- If the values on a block `[b, b + len)` are the inverses of the values on `[a, a + len)` in
reversed order, the block product is the inverse of the other block product. -/
theorem prodRange_inv_reverse (e : Nat → G) (a b : Nat) :
    ∀ len : Nat, (∀ d, d < len → e (b + (len - 1 - d)) = (e (a + d))⁻¹) →
      prodRange e b len = (prodRange e a len)⁻¹ := by
  intro len
  induction len generalizing a with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h0 : e (b + n) = (e a)⁻¹ := by
      have := h 0 (by omega)
      simpa using this
    have h1 : prodRange e b n = (prodRange e (a + 1) n)⁻¹ := by
      apply ih (a + 1)
      intro d hd
      have := h (d + 1) (by omega)
      have e1 : n + 1 - 1 - (d + 1) = n - 1 - d := by omega
      rw [e1] at this
      rw [this]
      congr 2
      omega
    rw [prodRange_succ, prodRange_cons, h1, h0, mul_inv_rev]

end ProdRange

section ShapeProduct

variable {G : Type*} [Group G] {α : Type*}

/-- **Positional substitution along a free reduction.** If a position valuation `e` multiplies to
`1` on every cancellation pair of a reduction tree, the ordered product of `e` over all source
positions equals the product of `e` over the surviving positions. -/
theorem FreeReductionShape.prodRange_eq_survivors {raw reduced : Word α}
    (h : FreeReductionShape raw reduced) (e : Nat → G) :
    ∀ off : Nat,
      (∀ p ∈ h.cancellationPairs, e (off + p.1) * e (off + p.2) = 1) →
      prodRange e off raw.length =
        (h.survivorOccurrences.map fun o => e (off + o.1)).prod := by
  induction h with
  | empty =>
    intro off _
    simp [FreeReductionShape.survivorOccurrences]
  | letter a =>
    intro off _
    simp [FreeReductionShape.survivorOccurrences, prodRange_one]
  | @append u u' v v' left right ihl ihr =>
    intro off hpairs
    have hleft : ∀ p ∈ left.cancellationPairs, e (off + p.1) * e (off + p.2) = 1 := by
      intro p hp
      apply hpairs
      simp only [FreeReductionShape.cancellationPairs, List.mem_append]
      exact Or.inl hp
    have hright : ∀ p ∈ right.cancellationPairs,
        e (off + u.length + p.1) * e (off + u.length + p.2) = 1 := by
      intro p hp
      have := hpairs (u.length + p.1, u.length + p.2) (by
        simp only [FreeReductionShape.cancellationPairs, List.mem_append]
        refine Or.inr ?_
        simp only [shiftCancellationPairs, List.mem_map]
        exact ⟨p, hp, rfl⟩)
      simpa [Nat.add_assoc, FreeReductionShape.inputWord] using this
    simp only [List.length_append, prodRange_add, FreeReductionShape.survivorOccurrences,
      List.map_append, List.prod_append, shiftLetterOccurrences, List.map_map]
    rw [ihl off hleft, ihr (off + u.length) hright]
    congr 2
    apply List.map_congr_left
    intro o _
    simp [FreeReductionShape.inputWord, Nat.add_assoc]
  | @bracket a inner suffix result hinner hsuffix ihinner ihsuffix =>
    intro off hpairs
    have hroot := hpairs (0, inner.length + 1) (by
      simp [FreeReductionShape.cancellationPairs, FreeReductionShape.inputWord])
    have hin : ∀ p ∈ hinner.cancellationPairs,
        e (off + 1 + p.1) * e (off + 1 + p.2) = 1 := by
      intro p hp
      have := hpairs (1 + p.1, 1 + p.2) (by
        simp only [FreeReductionShape.cancellationPairs, List.mem_cons, List.mem_append]
        refine Or.inr (Or.inl ?_)
        simp only [shiftCancellationPairs, List.mem_map]
        exact ⟨p, hp, rfl⟩)
      simpa [Nat.add_assoc] using this
    have hsuf : ∀ p ∈ hsuffix.cancellationPairs,
        e (off + (inner.length + 2) + p.1) * e (off + (inner.length + 2) + p.2) = 1 := by
      intro p hp
      have := hpairs (inner.length + 2 + p.1, inner.length + 2 + p.2) (by
        simp only [FreeReductionShape.cancellationPairs, List.mem_cons, List.mem_append]
        refine Or.inr (Or.inr ?_)
        simp only [shiftCancellationPairs, List.mem_map]
        exact ⟨p, hp, by simp [FreeReductionShape.inputWord]⟩)
      simpa [Nat.add_assoc, FreeReductionShape.inputWord] using this
    have hinnerProd := ihinner (off + 1) hin
    have hnil : hinner.survivorOccurrences = [] := by
      have hl := hinner.survivorOccurrences_length
      simpa using hl
    rw [hnil] at hinnerProd
    simp only [List.map_nil, List.prod_nil] at hinnerProd
    have hlen : (([a] ++ inner) ++ [inverseLetter a] ++ suffix).length =
        (1 + inner.length + 1) + suffix.length := by
      simp [List.length_append]
      omega
    rw [hlen, prodRange_add, prodRange_succ, prodRange_add, prodRange_one, hinnerProd]
    simp only [FreeReductionShape.survivorOccurrences, shiftLetterOccurrences, List.map_map]
    have hsufProd := ihsuffix (off + (inner.length + 2)) hsuf
    have e1 : off + (1 + inner.length + 1) = off + (inner.length + 2) := by omega
    have e2 : off + (1 + inner.length) = off + inner.length + 1 := by omega
    have hr : e off * e (off + inner.length + 1) = 1 := by
      simpa [FreeReductionShape.inputWord, Nat.add_assoc] using hroot
    rw [e1, hsufProd, e2]
    simp only [mul_one]
    rw [hr, one_mul]
    congr 2
    funext o
    simp [FreeReductionShape.inputWord, Nat.add_assoc]

end ShapeProduct

section HairClass

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The label of the folded image of a forward literal occurrence is its literal letter. -/
theorem MinimalAreaRelatorBoundarySeed.foldLabel_litLetter
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (p : Fin seed.boundary.reducedLiteralBoundary.length) :
    seed.boundaryOccurrenceDartPairFold.graph.label
        (seed.boundaryOccurrenceDartPairFold.hom.mapDart (p, false)) =
      seed.boundary.reducedLiteralBoundary[p] := by
  exact seed.boundaryOccurrenceDartPairFold.hom.map_label (p, false)

/-- Occurrences over one folded edge carry equal or inverse letters. -/
theorem MinimalAreaRelatorBoundarySeed.litLetter_eq_or_inverse_of_edgeClass_eq
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {p q : Fin seed.boundary.reducedLiteralBoundary.length}
    (h : seed.pairFoldEdgeClassAt p = seed.pairFoldEdgeClassAt q) :
    seed.boundary.reducedLiteralBoundary[p] = seed.boundary.reducedLiteralBoundary[q] ∨
      seed.boundary.reducedLiteralBoundary[p] =
        inverseLetter seed.boundary.reducedLiteralBoundary[q] := by
  have h' := (unorientedDartClass_eq_iff _ _).1 h
  rcases h' with h1 | h1
  · left
    have := congrArg seed.boundaryOccurrenceDartPairFold.graph.label h1
    rwa [seed.foldLabel_litLetter, seed.foldLabel_litLetter] at this
  · right
    have := congrArg seed.boundaryOccurrenceDartPairFold.graph.label h1
    rw [seed.foldLabel_litLetter, seed.boundaryOccurrenceDartPairFold.graph.label_reverse,
      seed.foldLabel_litLetter] at this
    exact this

/-- Cancellation pairs lie over one folded edge. -/
theorem MinimalAreaRelatorBoundarySeed.edgeClass_eq_of_cancellationPair
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) {x y : Nat}
    (hxy : (x, y) ∈ seed.boundary.reducedLiteralBoundaryShape.cancellationPairs)
    (hx : x < seed.boundary.reducedLiteralBoundary.length)
    (hy : y < seed.boundary.reducedLiteralBoundary.length) :
    seed.pairFoldEdgeClassAt ⟨x, hx⟩ = seed.pairFoldEdgeClassAt ⟨y, hy⟩ := by
  have hrel : occurrencePairRel seed.reducedLollipopBoundaryTrace.cancellationOccurrencePairs
      ⟨x, hx⟩ ⟨y, hy⟩ :=
    ⟨_, seed.reducedLollipopBoundaryTrace.mem_cancellationOccurrencePairs
      (p := (x, y)) hxy, Or.inl ⟨rfl, rfl⟩⟩
  have hadj : (twoPairingGraph seed.balloonStemOccurrencePairing
      seed.boundaryCancellationPairing).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
    Or.inr ((seed.reducedLollipopBoundaryTrace.cancellationOccurrencePairing_spec _ _).2 hrel)
  exact seed.edgeClass_eq_of_pairingGraph_adj _ _ hadj

/-- The two copies of a stem letter lie over one folded edge. Positions are the flattened
literal positions `pl k + d` and `pl k + (|g| + |r| + (|g| - (d+1)))`. -/
theorem MinimalAreaRelatorBoundarySeed.edgeClass_eq_of_stemMate
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) (d : Nat)
    (hd : d < (seed.sideStem k).length)
    (p q : Fin seed.boundary.reducedLiteralBoundary.length)
    (hp : p.val = ((seed.boundary.reducedBalloons.take k.val).map
      (fun b => b.label.rawWord)).flatten.length + d)
    (hq : q.val = ((seed.boundary.reducedBalloons.take k.val).map
      (fun b => b.label.rawWord)).flatten.length +
      ((seed.sideStem k).length + (seed.sideRel k).length +
        ((seed.sideStem k).length - (d + 1)))) :
    seed.pairFoldEdgeClassAt p = seed.pairFoldEdgeClassAt q := by
  set b := seed.boundary.reducedBalloons.get k with hb
  let localPair := LabelledDartPair.castWordPath b.label.lollipopBoundary_eq_rawWord
    (lollipopStemPair b.label.conjugator.toWord b.label.relator.toWord ⟨d, hd⟩)
  have hloc : localPair ∈ b.stemPairs := by
    unfold ReducedRelatorBalloonData.stemPairs
    apply List.mem_map.2
    refine ⟨lollipopStemPair b.label.conjugator.toWord b.label.relator.toWord ⟨d, hd⟩, ?_, rfl⟩
    simp [lollipopStemPairs]
  have hglob := reducedBalloonOccurrencePathEmbedding_stemPair_mem
    seed.boundary.reducedBalloons k localPair hloc
  have hmem : (((LabelledDartPair.map
      (reducedBalloonOccurrencePathEmbedding seed.boundary.reducedBalloons k) localPair).first.1),
      ((LabelledDartPair.map
      (reducedBalloonOccurrencePathEmbedding seed.boundary.reducedBalloons k)
        localPair).second.1)) ∈ seed.balloonStemOccurrencePairs := by
    unfold MinimalAreaRelatorBoundarySeed.balloonStemOccurrencePairs
    exact List.mem_map.2 ⟨_, hglob, rfl⟩
  have hfirst := reducedBalloonOccurrencePathEmbedding_position_formula
    seed.boundary.reducedBalloons k
    (Fin.cast (congrArg List.length b.label.lollipopBoundary_eq_rawWord)
      (lollipopStemFirstIndex b.label.conjugator.toWord b.label.relator.toWord ⟨d, hd⟩))
  have hsecond := reducedBalloonOccurrencePathEmbedding_position_formula
    seed.boundary.reducedBalloons k
    (Fin.cast (congrArg List.length b.label.lollipopBoundary_eq_rawWord)
      (lollipopStemMateIndex b.label.conjugator.toWord b.label.relator.toWord ⟨d, hd⟩))
  have hrel : occurrencePairRel seed.balloonStemOccurrencePairs p q := by
    refine ⟨_, hmem, Or.inl ⟨?_, ?_⟩⟩
    · apply Fin.ext
      simp only [LabelledDartPair.map, localPair, LabelledDartPair.castWordPath, lollipopStemPair]
      rw [hfirst, hp]
      simp [lollipopStemFirstIndex]
    · apply Fin.ext
      simp only [LabelledDartPair.map, localPair, LabelledDartPair.castWordPath, lollipopStemPair]
      rw [hsecond, hq]
      simp [lollipopStemMateIndex]
      rfl
  have hadj : (twoPairingGraph seed.balloonStemOccurrencePairing
      seed.boundaryCancellationPairing).Adj p q :=
    Or.inl ((seed.balloonStemOccurrencePairing_spec p q).2 hrel)
  exact seed.edgeClass_eq_of_pairingGraph_adj _ _ hadj

end HairClass

section HairBlocks

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- Length of the flattened words of the balloons before position `k`. -/
noncomputable abbrev MinimalAreaRelatorBoundarySeed.pl
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (k : Nat) : Nat :=
  ((seed.boundary.reducedBalloons.take k).map (fun b => b.label.rawWord)).flatten.length

theorem MinimalAreaRelatorBoundarySeed.rawWord_length
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) :
    (seed.boundary.reducedBalloons.get k).label.rawWord.length =
      2 * (seed.sideStem k).length + (seed.sideRel k).length :=
  (seed.boundary.reducedBalloons.get k).label.rawWord_length_eq

/-- The literal boundary is the balloon words laid out in order. -/
theorem MinimalAreaRelatorBoundarySeed.litWord_getElem?_block
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) (x : Nat)
    (hx : x < (seed.boundary.reducedBalloons.get k).label.rawWord.length) :
    seed.boundary.reducedLiteralBoundary[seed.pl k.val + x]? =
      (seed.boundary.reducedBalloons.get k).label.rawWord[x]? := by
  have hsplit := reducedBalloonWords_flatten_split_at seed.boundary.reducedBalloons k
  have hW : seed.boundary.reducedLiteralBoundary =
      ((seed.boundary.reducedBalloons.take k.val).map (fun b => b.label.rawWord)).flatten ++
        (seed.boundary.reducedBalloons.get k).label.rawWord ++
        ((seed.boundary.reducedBalloons.drop (k.val + 1)).map
          (fun b => b.label.rawWord)).flatten := hsplit
  rw [hW, List.append_assoc, List.getElem?_append_right (by simp [MinimalAreaRelatorBoundarySeed.pl]),
    List.getElem?_append_left (by simpa [MinimalAreaRelatorBoundarySeed.pl] using hx)]
  simp [MinimalAreaRelatorBoundarySeed.pl]

theorem MinimalAreaRelatorBoundarySeed.rawWord_eq
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) :
    (seed.boundary.reducedBalloons.get k).label.rawWord =
      seed.sideStem k ++ seed.sideRel k ++ FreeGroup.invRev (seed.sideStem k) :=
  (seed.boundary.reducedBalloons.get k).label.rawWord_eq_append'

/-- Letters of a stem and of its mate on the return side. -/
theorem MinimalAreaRelatorBoundarySeed.litWord_stem
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) (d : Nat)
    (hd : d < (seed.sideStem k).length) :
    seed.boundary.reducedLiteralBoundary[seed.pl k.val + d]? =
        some (seed.sideStem k)[d] ∧
      seed.boundary.reducedLiteralBoundary[seed.pl k.val +
        ((seed.sideStem k).length + (seed.sideRel k).length +
          ((seed.sideStem k).length - (d + 1)))]? =
        some (inverseLetter (seed.sideStem k)[d]) := by
  have hlen := seed.rawWord_length k
  constructor
  · rw [seed.litWord_getElem?_block k d (by omega), seed.rawWord_eq k,
      List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left hd]
    simp
  · rw [seed.litWord_getElem?_block k _ (by omega), seed.rawWord_eq k,
      List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp only [List.length_append]
    have e : (seed.sideStem k).length + (seed.sideRel k).length +
        ((seed.sideStem k).length - (d + 1)) - ((seed.sideStem k).length +
          (seed.sideRel k).length) = (seed.sideStem k).length - (d + 1) := by omega
    rw [e]
    have hrl : (seed.sideStem k).length - (d + 1) <
        (List.map (fun g : Letter α => (g.1, !g.2)) (seed.sideStem k)).length := by
      simp only [List.length_map]; omega
    have e2 : (seed.sideStem k).length - 1 - ((seed.sideStem k).length - (d + 1)) = d := by
      omega
    unfold FreeGroup.invRev
    rw [List.getElem?_reverse hrl]
    simp only [List.getElem?_map, List.length_map, e2]
    simp [List.getElem?_eq_getElem hd, inverseLetter]

/-- Letters of the relator part of a balloon. -/
theorem MinimalAreaRelatorBoundarySeed.litWord_rel
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) (d : Nat)
    (hd : d < (seed.sideRel k).length) :
    seed.boundary.reducedLiteralBoundary[seed.pl k.val + ((seed.sideStem k).length + d)]? =
      some (seed.sideRel k)[d] := by
  have hlen := seed.rawWord_length k
  rw [seed.litWord_getElem?_block k _ (by omega), seed.rawWord_eq k,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega)]
  simp [List.getElem?_eq_getElem hd]

end HairBlocks

section BlockProds

variable {G : Type*} [Group G] {γ : Type*}

/-- The block products of a position valuation over consecutive words. -/
def blockProds (e : Nat → G) : Nat → List (List γ) → List G
  | _, [] => []
  | off, w :: ws => prodRange e off w.length :: blockProds e (off + w.length) ws

theorem blockProds_length (e : Nat → G) (ws : List (List γ)) (off : Nat) :
    (blockProds e off ws).length = ws.length := by
  induction ws generalizing off with
  | nil => rfl
  | cons w ws ih => simp [blockProds, ih]

theorem prodRange_flatten (e : Nat → G) (ws : List (List γ)) (off : Nat) :
    prodRange e off ws.flatten.length = (blockProds e off ws).prod := by
  induction ws generalizing off with
  | nil => simp [blockProds]
  | cons w ws ih =>
    simp only [List.flatten_cons, List.length_append, blockProds, List.prod_cons]
    rw [prodRange_add, ih]

theorem blockProds_getElem (e : Nat → G) (ws : List (List γ)) (off k : Nat)
    (hk : k < (blockProds e off ws).length) :
    (blockProds e off ws)[k] =
      prodRange e (off + (ws.take k).flatten.length) (ws[k]'(by
        rwa [blockProds_length] at hk)).length := by
  induction ws generalizing off k with
  | nil => simp [blockProds] at hk
  | cons w ws ih =>
    cases k with
    | zero => simp [blockProds]
    | succ k =>
      have hk' : k < (blockProds e (off + w.length) ws).length := by
        simp only [blockProds, List.length_cons] at hk
        omega
      simp only [blockProds, List.getElem_cons_succ, List.take_succ_cons, List.flatten_cons,
        List.length_append]
      rw [ih _ _ hk', Nat.add_assoc]

/-- Deleting two unit entries from a list of group elements keeps the product. -/
theorem list_erase_two (l : List G) {i j : Nat} (hij : i < j) (hj : j < l.length)
    (hi1 : l[i]'(by omega) = 1) (hj1 : l[j] = 1) :
    ∃ l' : List G, l'.length + 2 = l.length ∧ l'.prod = l.prod ∧
      ∀ x ∈ l', ∃ k, ∃ hk : k < l.length, k ≠ i ∧ k ≠ j ∧ l[k] = x := by
  have hsplit := list_split_two l hij hj
  set pre := l.take i with hpre
  set mid := (l.drop (i + 1)).take (j - i - 1) with hmid
  set post := l.drop (j + 1) with hpost
  refine ⟨pre ++ (mid ++ post), ?_, ?_, ?_⟩
  · have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · conv_rhs => rw [hsplit]
    simp [hi1, hj1, List.prod_append]
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · obtain ⟨n, hn, hxn⟩ := List.mem_iff_getElem.1 hx
      have hn' : n < i := (by simpa [hpre] using hn : n < i ∧ n < l.length).1
      refine ⟨n, by omega, by omega, by omega, ?_⟩
      rw [← hxn]
      simp [hpre]
    · obtain ⟨n, hn, hxn⟩ := List.mem_iff_getElem.1 hx
      have hn' : n < j - i - 1 := by
        have := hn
        simp only [hmid, List.length_take, List.length_drop] at this
        omega
      have hlt : i + 1 + n < l.length := by omega
      refine ⟨i + 1 + n, hlt, by omega, by omega, ?_⟩
      rw [← hxn]
      simp [hmid, List.getElem_take, List.getElem_drop]
    · obtain ⟨n, hn, hxn⟩ := List.mem_iff_getElem.1 hx
      have hn' : j + 1 + n < l.length := by
        have := hn
        simp only [hpost, List.length_drop] at this
        omega
      refine ⟨j + 1 + n, hn', by omega, by omega, ?_⟩
      rw [← hxn]
      simp [hpost, List.getElem_drop]

end BlockProds

section HairMisc

variable {α : Type*}

theorem letter_ne_inverseLetter (x : Letter α) : x ≠ inverseLetter x := by
  intro h
  have := congrArg Prod.snd h
  simp [inverseLetter] at this

theorem prod_map_mk_singleton (l : List (Nat × Letter α)) :
    (l.map fun o => FreeGroup.mk [o.2]).prod = FreeGroup.mk (l.map Prod.snd) := by
  induction l with
  | nil => simp [FreeGroup.one_eq_mk]
  | cons o l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [FreeGroup.mul_mk]
    rfl

end HairMisc

section HairMisc3

variable {α : Type*}

/-- Parts of a mirror pair of cuts: the letters are inverse, and the cyclic remainder of the first
relator read from its cut is the inverse of the second relator minus its cut letter. -/
theorem mirror_parts {ri rj : Word α} {a b : Nat} (ha : a < ri.length) (hb : b < rj.length)
    (h : rotFrom ri a = mirrorFrom rj b) :
    rj[b] = inverseLetter ri[a] ∧
      ri.drop (a + 1) ++ ri.take a =
        FreeGroup.invRev (rj.take b) ++ FreeGroup.invRev (rj.drop (b + 1)) := by
  obtain ⟨A', xl, ρA, hri, hA⟩ := split_at_index ha
  obtain ⟨B1, yl, B2, hrj, hB⟩ := split_at_index hb
  subst hA hB hri hrj
  rw [rotFrom_decomp, mirrorFrom_decomp] at h
  obtain ⟨hxy, hword⟩ := List.cons.inj h
  have h3 : (A' ++ xl :: ρA).drop (A'.length + 1) = ρA := by simp
  have h4 : (B1 ++ yl :: B2).take B1.length = B1 := by simp
  have h5 : (B1 ++ yl :: B2).drop (B1.length + 1) = B2 := by simp
  have h6 : (A' ++ xl :: ρA).take A'.length = A' := by simp
  refine ⟨?_, ?_⟩
  · have e1 : (B1 ++ yl :: B2)[B1.length] = yl := by simp
    have e2 : (A' ++ xl :: ρA)[A'.length] = xl := by simp
    rw [e1, e2, hxy]
    simp
  · rw [h3, h4, h5, h6]
    exact hword

end HairMisc3

section HairMisc2

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem prodRange_letters (e : Nat → FreeGroup α) :
    ∀ (r : Word α) (off : Nat),
      (∀ i (hi : i < r.length), e (off + i) = FreeGroup.mk [r[i]]) →
        prodRange e off r.length = FreeGroup.mk r := by
  intro r
  induction r with
  | nil => intro off _; simp [FreeGroup.one_eq_mk]
  | cons x r ih =>
    intro off h
    rw [List.length_cons, prodRange_cons]
    have h0 : e off = FreeGroup.mk [x] := h 0 (by simp)
    have h1 : prodRange e (off + 1) r.length = FreeGroup.mk r := by
      apply ih
      intro i hi
      have := h (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    rw [h0, h1, FreeGroup.mul_mk]
    rfl


/-- Product of a valuation over a relator word in which one position is replaced. -/
theorem prodRange_rel_single {γ : Type*} [DecidableEq γ] (e : Nat → FreeGroup γ)
    (r : Word γ) (off a : Nat) (ha : a < r.length) (v : FreeGroup γ)
    (hspec : e (off + a) = v)
    (hother : ∀ d (hd : d < r.length), d ≠ a → e (off + d) = FreeGroup.mk [r[d]]) :
    prodRange e off r.length =
      FreeGroup.mk (r.take a) * v * FreeGroup.mk (r.drop (a + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, r.length = a + (n + 1) := ⟨r.length - a - 1, by omega⟩
  have htake : prodRange e off a = FreeGroup.mk (r.take a) := by
    have hl : (r.take a).length = a := by simp; omega
    have := prodRange_letters e (r.take a) off (by
      intro i hi
      have hi' : i < a := by rw [hl] at hi; exact hi
      have := hother i (by omega) (by omega)
      rw [this]
      simp [List.getElem_take])
    rwa [hl] at this
  have hdrop : prodRange e (off + a + 1) n = FreeGroup.mk (r.drop (a + 1)) := by
    have hl : (r.drop (a + 1)).length = n := by simp; omega
    have := prodRange_letters e (r.drop (a + 1)) (off + a + 1) (by
      intro i hi
      have hi' : i < n := by rw [hl] at hi; exact hi
      have h1 := hother (a + 1 + i) (by omega) (by omega)
      have h2 : off + a + 1 + i = off + (a + 1 + i) := by omega
      rw [h2, h1]
      simp [List.getElem_drop])
    rwa [hl] at this
  rw [hn, prodRange_add, prodRange_cons, htake, hdrop, hspec]
  simp [mul_assoc]

end HairMisc2

section HairVal

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

open Classical in
/-- The substituted position valuation: positions over the edge class of `A` carrying the letter
`xl` get the value `ρ⁻¹`, those carrying another letter get `ρ`; all other positions keep their
literal letter. -/
noncomputable def MinimalAreaRelatorBoundarySeed.hairVal
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (A : seed.RelatorSideOccurrence) (xl : Letter α) (ρ : FreeGroup α) (p : Nat) :
    FreeGroup α :=
  if h : p < seed.boundary.reducedLiteralBoundary.length then
    if seed.pairFoldEdgeClassAt ⟨p, h⟩ =
        seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) then
      (if seed.boundary.reducedLiteralBoundary[p] = xl then ρ⁻¹ else ρ)
    else FreeGroup.mk [seed.boundary.reducedLiteralBoundary[p]]
  else 1

section
variable (seed : MinimalAreaRelatorBoundarySeed P.relators w)
  (A : seed.RelatorSideOccurrence) (xl : Letter α) (ρ : FreeGroup α)

theorem MinimalAreaRelatorBoundarySeed.hairVal_out {p : Nat}
    (h : p < seed.boundary.reducedLiteralBoundary.length)
    (hc : seed.pairFoldEdgeClassAt ⟨p, h⟩ ≠
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A)) :
    seed.hairVal A xl ρ p = FreeGroup.mk [seed.boundary.reducedLiteralBoundary[p]] := by
  classical
  simp [MinimalAreaRelatorBoundarySeed.hairVal, h, hc]

theorem MinimalAreaRelatorBoundarySeed.hairVal_x {p : Nat}
    (h : p < seed.boundary.reducedLiteralBoundary.length)
    (hc : seed.pairFoldEdgeClassAt ⟨p, h⟩ =
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A))
    (hl : seed.boundary.reducedLiteralBoundary[p] = xl) :
    seed.hairVal A xl ρ p = ρ⁻¹ := by
  classical
  simp [MinimalAreaRelatorBoundarySeed.hairVal, h, hc, hl]

theorem MinimalAreaRelatorBoundarySeed.hairVal_y {p : Nat}
    (h : p < seed.boundary.reducedLiteralBoundary.length)
    (hc : seed.pairFoldEdgeClassAt ⟨p, h⟩ =
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A))
    (hl : seed.boundary.reducedLiteralBoundary[p] ≠ xl) :
    seed.hairVal A xl ρ p = ρ := by
  classical
  simp [MinimalAreaRelatorBoundarySeed.hairVal, h, hc, hl]

end

end HairVal

section HairShared

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- A relator side over the edge class of a shared pair is one of the two sides. -/
theorem MinimalAreaRelatorBoundarySeed.side_eq_of_edgeClass_eq
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B C : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (hC : seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition C) =
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A)) :
    C = A ∨ C = B := by
  by_cases hCA : C = A
  · exact Or.inl hCA
  · right
    have hAC : seed.PairFoldFaceSidesShareEdge A C := ⟨fun h => hCA h.symm, hC.symm⟩
    exact (seed.pairFoldFaceSidesShareEdge_unique A B C hshare hAC).symm

/-- No surviving boundary occurrence lies over the edge class of a shared pair. -/
theorem MinimalAreaRelatorBoundarySeed.survivor_not_sharedEdge
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (v : seed.PairFoldBoundaryOccurrence) :
    seed.pairFoldEdgeClassAt v.1 ≠
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) := by
  classical
  intro hv
  let edge := seed.pairFoldIncidenceEdgeClass (Sum.inl A)
  let used : seed.PairFoldUsedEdge := ⟨edge, ⟨Sum.inl A, rfl⟩⟩
  let fiber := seed.PairFoldIncidenceFiber edge
  let _inst := seed.pairFoldIncidenceFiberFintype edge
  let a : fiber := ⟨Sum.inl A, rfl⟩
  let b : fiber := ⟨Sum.inl B, hshare.2.symm⟩
  let c : fiber := ⟨Sum.inr v, hv⟩
  have hab : a ≠ b := by
    intro h
    exact hshare.1 (Sum.inl.inj (congrArg Subtype.val h))
  have hac : a ≠ c := by
    intro h
    exact Sum.inl_ne_inr (congrArg Subtype.val h)
  have hbc : b ≠ c := by
    intro h
    exact Sum.inl_ne_inr (congrArg Subtype.val h)
  let f : Fin 3 → fiber := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else c
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hcard : Fintype.card fiber = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact seed.pairFoldIncidenceFiber_card_eq_two used
  have hle : 3 ≤ Fintype.card fiber := by
    simpa [f] using Fintype.card_le_of_injective f hf
  omega

/-- Cancellation pairs still multiply to `1` after the substitution. -/
theorem MinimalAreaRelatorBoundarySeed.hairVal_pair
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (A : seed.RelatorSideOccurrence) (xl : Letter α) (ρ : FreeGroup α)
    (hxl : seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] = xl)
    {x y : Nat}
    (hxy : (x, y) ∈ seed.boundary.reducedLiteralBoundaryShape.cancellationPairs) :
    seed.hairVal A xl ρ x * seed.hairVal A xl ρ y = 1 := by
  have hb := seed.boundary.reducedLiteralBoundaryShape.cancellationPairs_inBounds (x, y) hxy
  have hx : x < seed.boundary.reducedLiteralBoundary.length := by
    have := hb.1; have := hb.2
    simp only [FreeReductionShape.inputWord] at *
    omega
  have hy : y < seed.boundary.reducedLiteralBoundary.length := hb.2
  obtain ⟨a, hax, hay⟩ :=
    seed.boundary.reducedLiteralBoundaryShape.cancellationPairs_are_inverseLetterOccurrences
      (x, y) hxy
  have hax' : seed.boundary.reducedLiteralBoundary[x] = a := by
    rw [List.getElem?_eq_getElem hx] at hax
    exact Option.some.inj hax
  have hay' : seed.boundary.reducedLiteralBoundary[y] = inverseLetter a := by
    rw [List.getElem?_eq_getElem hy] at hay
    exact Option.some.inj hay
  have hclass := seed.edgeClass_eq_of_cancellationPair hxy hx hy
  by_cases hc : seed.pairFoldEdgeClassAt ⟨x, hx⟩ =
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A)
  · have hc' : seed.pairFoldEdgeClassAt ⟨y, hy⟩ =
        seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) := hclass.symm.trans hc
    have hlet := seed.litLetter_eq_or_inverse_of_edgeClass_eq hc
    rw [hxl] at hlet
    rcases hlet with h1 | h1
    · have ha : a = xl := hax'.symm.trans h1
      have hyx : seed.boundary.reducedLiteralBoundary[y] ≠ xl := by
        rw [hay', ha]
        exact (letter_ne_inverseLetter xl).symm
      rw [seed.hairVal_x A xl ρ hx hc h1, seed.hairVal_y A xl ρ hy hc' hyx]
      group
    · have ha : a = inverseLetter xl := hax'.symm.trans h1
      have hxx : seed.boundary.reducedLiteralBoundary[x] ≠ xl := by
        rw [hax', ha]
        exact (letter_ne_inverseLetter xl).symm
      have hyy : seed.boundary.reducedLiteralBoundary[y] = xl := by
        rw [hay', ha]
        simp
      rw [seed.hairVal_y A xl ρ hx hc hxx, seed.hairVal_x A xl ρ hy hc' hyy]
      group
  · have hc' : seed.pairFoldEdgeClassAt ⟨y, hy⟩ ≠
        seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) :=
      fun h => hc (hclass.trans h)
    rw [seed.hairVal_out A xl ρ hx hc, seed.hairVal_out A xl ρ hy hc', hax', hay',
      mk_singleton_inverseLetter]
    group

/-- Survivors keep their literal letter. -/
theorem MinimalAreaRelatorBoundarySeed.hairVal_survivor
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (xl : Letter α) (ρ : FreeGroup α)
    {o : Nat × Letter α}
    (ho : o ∈ seed.boundary.reducedLiteralBoundaryShape.survivorOccurrences) :
    seed.hairVal A xl ρ o.1 = FreeGroup.mk [o.2] := by
  have hbound := seed.boundary.reducedLiteralBoundaryShape.survivorOccurrences_inBounds o ho
  have hsrc := seed.boundary.reducedLiteralBoundaryShape.survivorOccurrences_are_sourceLetters
    o ho
  have hb : o.1 < seed.boundary.reducedLiteralBoundary.length := hbound
  have hnot := seed.survivor_not_sharedEdge hshare
    ⟨⟨o.1, hb⟩, by
      change o.1 ∈ seed.reducedLollipopBoundaryTrace.survivorOccurrences.map Prod.fst
      exact List.mem_map.2 ⟨o, ho, rfl⟩⟩
  rw [seed.hairVal_out A xl ρ hb hnot]
  rw [List.getElem?_eq_getElem hb] at hsrc
  rw [Option.some.inj hsrc]

/-- The substituted valuation still multiplies to `w` over the whole literal boundary. -/
theorem MinimalAreaRelatorBoundarySeed.prodRange_hairVal
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (xl : Letter α) (ρ : FreeGroup α)
    (hxl : seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] = xl) :
    prodRange (seed.hairVal A xl ρ) 0 seed.boundary.reducedLiteralBoundary.length = w := by
  have h := seed.boundary.reducedLiteralBoundaryShape.prodRange_eq_survivors
    (seed.hairVal A xl ρ) 0 (by
      intro p hp
      simpa using seed.hairVal_pair A xl ρ hxl hp)
  rw [h]
  have h2 : (seed.boundary.reducedLiteralBoundaryShape.survivorOccurrences.map
      fun o => seed.hairVal A xl ρ (0 + o.1)) =
      seed.boundary.reducedLiteralBoundaryShape.survivorOccurrences.map
        fun o => FreeGroup.mk [o.2] := by
    apply List.map_congr_left
    intro o ho
    simp only [Nat.zero_add]
    exact seed.hairVal_survivor hshare xl ρ ho
  rw [h2, prod_map_mk_singleton, seed.boundary.reducedLiteralBoundaryShape.survivorOccurrences_labels,
    FreeGroup.mk_toWord]

/-- The two copies of a stem letter carry inverse values after the substitution. -/
theorem MinimalAreaRelatorBoundarySeed.hairVal_stemMate
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (A : seed.RelatorSideOccurrence)
    (xl : Letter α) (ρ : FreeGroup α)
    (hxl : seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] = xl)
    (k : Fin seed.boundary.reducedBalloons.length) (d : Nat)
    (hd : d < (seed.sideStem k).length) :
    seed.hairVal A xl ρ (seed.pl k.val + ((seed.sideStem k).length + (seed.sideRel k).length +
        ((seed.sideStem k).length - (d + 1)))) =
      (seed.hairVal A xl ρ (seed.pl k.val + d))⁻¹ := by
  obtain ⟨hp?, hq?⟩ := seed.litWord_stem k d hd
  obtain ⟨hp, hp'⟩ := List.getElem?_eq_some_iff.1 hp?
  obtain ⟨hq, hq'⟩ := List.getElem?_eq_some_iff.1 hq?
  have hclass := seed.edgeClass_eq_of_stemMate k d hd ⟨_, hp⟩ ⟨_, hq⟩ rfl rfl
  by_cases hc : seed.pairFoldEdgeClassAt ⟨seed.pl k.val + d, hp⟩ =
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A)
  · have hc' : seed.pairFoldEdgeClassAt ⟨_, hq⟩ =
        seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) :=
      hclass.symm.trans hc
    have hlet := seed.litLetter_eq_or_inverse_of_edgeClass_eq hc
    rw [hxl] at hlet
    rcases hlet with h1 | h1
    · have hqx : seed.boundary.reducedLiteralBoundary[
          seed.pl k.val + ((seed.sideStem k).length + (seed.sideRel k).length +
            ((seed.sideStem k).length - (d + 1)))] ≠ xl := by
        rw [hq']
        have : (seed.sideStem k)[d] = xl := hp'.symm.trans h1
        rw [this]
        exact (letter_ne_inverseLetter xl).symm
      rw [seed.hairVal_x A xl ρ hp hc h1, seed.hairVal_y A xl ρ hq hc' hqx, inv_inv]
    · have h1' : seed.boundary.reducedLiteralBoundary[seed.pl k.val + d] =
          inverseLetter xl := h1
      have hpx : seed.boundary.reducedLiteralBoundary[seed.pl k.val + d] ≠ xl := by
        rw [h1']
        exact (letter_ne_inverseLetter xl).symm
      have hqx : seed.boundary.reducedLiteralBoundary[
          seed.pl k.val + ((seed.sideStem k).length + (seed.sideRel k).length +
            ((seed.sideStem k).length - (d + 1)))] = xl := by
        rw [hq']
        have : (seed.sideStem k)[d] = inverseLetter xl := hp'.symm.trans h1
        rw [this]
        simp
      rw [seed.hairVal_y A xl ρ hp hc hpx, seed.hairVal_x A xl ρ hq hc' hqx]
  · have hc' : seed.pairFoldEdgeClassAt ⟨_, hq⟩ ≠
        seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) :=
      fun h => hc (hclass.trans h)
    rw [seed.hairVal_out A xl ρ hq hc', seed.hairVal_out A xl ρ hp hc, hq', hp',
      mk_singleton_inverseLetter]

/-- Relator letters not over the shared edge class keep their literal value. -/
theorem MinimalAreaRelatorBoundarySeed.hairVal_rel_out
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (xl : Letter α) (ρ : FreeGroup α)
    (k : Fin seed.boundary.reducedBalloons.length) (d : Nat)
    (hd : d < (seed.sideRel k).length)
    (hout : (⟨k, ⟨d, hd⟩⟩ : seed.RelatorSideOccurrence) ≠ A ∧
      (⟨k, ⟨d, hd⟩⟩ : seed.RelatorSideOccurrence) ≠ B) :
    seed.hairVal A xl ρ (seed.pl k.val + ((seed.sideStem k).length + d)) =
      FreeGroup.mk [(seed.sideRel k)[d]] := by
  have hp? := seed.litWord_rel k d hd
  obtain ⟨hp, hp'⟩ := List.getElem?_eq_some_iff.1 hp?
  have hnot : seed.pairFoldEdgeClassAt ⟨_, hp⟩ ≠
      seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) := by
    intro hc
    have hpos : seed.relatorSideOccurrencePosition ⟨k, ⟨d, hd⟩⟩ = ⟨_, hp⟩ := by
      apply Fin.ext
      rw [seed.relatorSideOccurrencePosition_val k ⟨d, hd⟩]
      simp [MinimalAreaRelatorBoundarySeed.pl, Nat.add_assoc]
    have hcl : seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition ⟨k, ⟨d, hd⟩⟩) =
        seed.pairFoldEdgeClassAt (seed.relatorSideOccurrencePosition A) := by
      rw [hpos]; exact hc
    rcases seed.side_eq_of_edgeClass_eq hshare hcl with h | h
    · exact hout.1 h
    · exact hout.2 h
  rw [seed.hairVal_out A xl ρ hp hnot, hp']

end HairShared


section SameRelator

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem invRev_cons_letter (x : Letter α) (M : Word α) :
    FreeGroup.invRev (x :: M) = FreeGroup.invRev M ++ [inverseLetter x] := by
  simp [FreeGroup.invRev, inverseLetter]

/-- A reduced word equal to its own inverse word is empty. -/
theorem eq_nil_of_reduced_eq_invRev {M : Word α} (hM : FreeGroup.IsReduced M)
    (h : M = FreeGroup.invRev M) : M = [] := by
  have hg : FreeGroup.mk M = (FreeGroup.mk M)⁻¹ := by
    rw [FreeGroup.inv_mk]
    exact congrArg FreeGroup.mk h
  have hsq : (FreeGroup.mk M) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [hg]
    exact inv_mul_cancel _
  have h1 : FreeGroup.mk M = 1 := sq_eq_one.1 hsq
  have := toWord_mk_reduced hM
  rw [h1] at this
  simpa using this.symm

/-- A single reduced relator word is never a mirror image of itself between two of its cuts. -/
theorem not_mirror_of_reduced_lt {L : Word α} (hL : FreeGroup.IsReduced L) {a b : Nat}
    (hab : a < b) (hb : b < L.length) : rotFrom L a ≠ mirrorFrom L b := by
  intro h
  obtain ⟨A, x, R, hLA, hA⟩ := split_at_index (show a < L.length by omega)
  have hbR : b - a - 1 < R.length := by
    have := congrArg List.length hLA
    simp only [List.length_append, List.length_cons] at this
    omega
  obtain ⟨M, y, B, hR, hM⟩ := split_at_index hbR
  subst hR
  subst hLA
  have hb' : b = (A ++ x :: M).length := by
    simp only [List.length_append, List.length_cons]
    omega
  subst hA
  subst hb'
  have e : A ++ x :: (M ++ y :: B) = (A ++ x :: M) ++ y :: B := by simp
  have h1 := rotFrom_decomp A (M ++ y :: B) x
  have h2 : mirrorFrom (A ++ x :: (M ++ y :: B)) (A ++ x :: M).length =
      inverseLetter y :: (FreeGroup.invRev (A ++ x :: M) ++ FreeGroup.invRev B) := by
    rw [e]
    exact mirrorFrom_decomp (A ++ x :: M) B y
  rw [h1, h2] at h
  obtain ⟨hxy, hword⟩ := List.cons.inj h
  rw [FreeGroup.invRev_append, invRev_cons_letter] at hword
  simp only [List.append_assoc, List.cons_append] at hword
  have hMM : M = FreeGroup.invRev M :=
    (List.append_inj hword (by simp [FreeGroup.invRev_length])).1
  have hMred : FreeGroup.IsReduced M := hL.infix ⟨A ++ [x], y :: B, by simp⟩
  have hMnil := eq_nil_of_reduced_eq_invRev hMred hMM
  subst hMnil
  have hred2 : FreeGroup.IsReduced [x, y] := hL.infix ⟨A, B, by simp⟩
  have := (FreeGroup.isReduced_cons_cons.1 hred2).1
  have hx : x = inverseLetter y := hxy
  subst hx
  simp [inverseLetter] at this

/-- A reduced relator word is never a mirror image of itself between two of its cuts. -/
theorem not_mirror_of_reduced {L : Word α} (hL : FreeGroup.IsReduced L) {a b : Nat}
    (ha : a < L.length) (hb : b < L.length) : rotFrom L a ≠ mirrorFrom L b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact not_mirror_of_reduced_lt hL hab hb
  · intro h
    have := (mirror_parts ha ha h).1
    exact letter_ne_inverseLetter _ this
  · intro h
    exact not_mirror_of_reduced_lt hL hba ha (mirror_symm ha hb h)

end SameRelator

section HairAssembly

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- Each balloon block is a conjugate of its relator block by the stem block. -/
theorem MinimalAreaRelatorBoundarySeed.prodRange_hairVal_block
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (A : seed.RelatorSideOccurrence)
    (xl : Letter α) (ρ : FreeGroup α)
    (hxl : seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] = xl)
    (k : Fin seed.boundary.reducedBalloons.length) :
    prodRange (seed.hairVal A xl ρ) (seed.pl k.val)
        (seed.boundary.reducedBalloons.get k).label.rawWord.length =
      prodRange (seed.hairVal A xl ρ) (seed.pl k.val) (seed.sideStem k).length *
        prodRange (seed.hairVal A xl ρ) (seed.pl k.val + (seed.sideStem k).length)
          (seed.sideRel k).length *
        (prodRange (seed.hairVal A xl ρ) (seed.pl k.val) (seed.sideStem k).length)⁻¹ := by
  rw [seed.rawWord_length k]
  have e : 2 * (seed.sideStem k).length + (seed.sideRel k).length =
      ((seed.sideStem k).length + (seed.sideRel k).length) + (seed.sideStem k).length := by
    omega
  rw [e, prodRange_add, prodRange_add]
  have hinv := prodRange_inv_reverse (seed.hairVal A xl ρ) (seed.pl k.val)
    (seed.pl k.val + ((seed.sideStem k).length + (seed.sideRel k).length))
    (seed.sideStem k).length (by
      intro d hd
      have h := seed.hairVal_stemMate A xl ρ hxl k d hd
      have e2 : seed.pl k.val + ((seed.sideStem k).length + (seed.sideRel k).length) +
          ((seed.sideStem k).length - 1 - d) =
          seed.pl k.val + ((seed.sideStem k).length + (seed.sideRel k).length +
            ((seed.sideStem k).length - (d + 1))) := by omega
      rw [e2]
      exact h)
  rw [hinv]

/-- The relator block of a balloon with no side over the shared edge is its relator. -/
theorem MinimalAreaRelatorBoundarySeed.prodRange_hairVal_rel_other
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (xl : Letter α) (ρ : FreeGroup α)
    (k : Fin seed.boundary.reducedBalloons.length)
    (hkA : k ≠ A.1) (hkB : k ≠ B.1) :
    prodRange (seed.hairVal A xl ρ) (seed.pl k.val + (seed.sideStem k).length)
        (seed.sideRel k).length =
      (seed.boundary.reducedBalloons.get k).label.relator := by
  have h := prodRange_letters (seed.hairVal A xl ρ) (seed.sideRel k)
    (seed.pl k.val + (seed.sideStem k).length) (by
      intro d hd
      have e : seed.pl k.val + (seed.sideStem k).length + d =
          seed.pl k.val + ((seed.sideStem k).length + d) := Nat.add_assoc _ _ _
      rw [e]
      exact seed.hairVal_rel_out hshare xl ρ k d hd
        ⟨fun h => hkA (congrArg (fun x : seed.RelatorSideOccurrence => x.1) h),
        fun h => hkB (congrArg (fun x : seed.RelatorSideOccurrence => x.1) h)⟩)
  rw [h]
  exact FreeGroup.mk_toWord

/-- The relator block of `A` is trivial after the substitution. -/
theorem MinimalAreaRelatorBoundarySeed.prodRange_hairVal_rel_left
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (hne : A.1 ≠ B.1) :
    prodRange (seed.hairVal A (seed.boundary.reducedLiteralBoundary[
        seed.relatorSideOccurrencePosition A])
        (FreeGroup.mk ((seed.sideRel A.1).drop (A.2.val + 1) ++ (seed.sideRel A.1).take A.2.val))
        ) (seed.pl A.1.val + (seed.sideStem A.1).length) (seed.sideRel A.1).length = 1 := by
  set xl := seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] with hxl
  set ρ := FreeGroup.mk ((seed.sideRel A.1).drop (A.2.val + 1) ++
    (seed.sideRel A.1).take A.2.val) with hρ
  have hval : (seed.relatorSideOccurrencePosition A).val =
      seed.pl A.1.val + ((seed.sideStem A.1).length + A.2.val) := by
    rw [seed.relatorSideOccurrencePosition_val A.1 A.2]
    simp [MinimalAreaRelatorBoundarySeed.pl, Nat.add_assoc]
  have hspec : seed.hairVal A xl ρ (seed.pl A.1.val + (seed.sideStem A.1).length + A.2.val) =
      ρ⁻¹ := by
    have e : seed.pl A.1.val + (seed.sideStem A.1).length + A.2.val =
        (seed.relatorSideOccurrencePosition A).val := by rw [hval]; omega
    rw [e]
    exact seed.hairVal_x A xl ρ (seed.relatorSideOccurrencePosition A).isLt rfl hxl.symm
  have hother : ∀ d (hd : d < (seed.sideRel A.1).length), d ≠ A.2.val →
      seed.hairVal A xl ρ (seed.pl A.1.val + (seed.sideStem A.1).length + d) =
        FreeGroup.mk [(seed.sideRel A.1)[d]] := by
    intro d hd hda
    have e : seed.pl A.1.val + (seed.sideStem A.1).length + d =
        seed.pl A.1.val + ((seed.sideStem A.1).length + d) := Nat.add_assoc _ _ _
    rw [e]
    refine seed.hairVal_rel_out hshare xl ρ A.1 d hd ⟨?_, ?_⟩
    · intro h
      exact hda (by simpa using congrArg (fun x : seed.RelatorSideOccurrence => (x.2 : Nat)) h)
    · intro h
      have h2 := congrArg (fun x : seed.RelatorSideOccurrence => x.1) h
      exact hne h2
  have h := prodRange_rel_single (seed.hairVal A xl ρ) (seed.sideRel A.1)
    (seed.pl A.1.val + (seed.sideStem A.1).length) A.2.val A.2.isLt ρ⁻¹ hspec hother
  rw [h, hρ]
  simp only [← FreeGroup.mul_mk]
  group

theorem MinimalAreaRelatorBoundarySeed.litLetter_side
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (C : seed.RelatorSideOccurrence) :
    seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition C] =
      (seed.sideRel C.1)[C.2.val]'C.2.isLt := by
  have h := seed.litWord_rel C.1 C.2.val C.2.isLt
  have e : (seed.relatorSideOccurrencePosition C).val =
      seed.pl C.1.val + ((seed.sideStem C.1).length + C.2.val) := by
    rw [seed.relatorSideOccurrencePosition_val C.1 C.2]
    simp [MinimalAreaRelatorBoundarySeed.pl, Nat.add_assoc]
  rw [← e, List.getElem?_eq_getElem (seed.relatorSideOccurrencePosition C).isLt] at h
  exact Option.some.inj h

/-- The relator block of `B` is trivial after the substitution, when `A` and `B` read as mirror
images. -/
theorem MinimalAreaRelatorBoundarySeed.prodRange_hairVal_rel_right
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (hne : A.1 ≠ B.1)
    (hmirror : rotFrom (seed.sideRel A.1) A.2.val = mirrorFrom (seed.sideRel B.1) B.2.val) :
    prodRange (seed.hairVal A (seed.boundary.reducedLiteralBoundary[
        seed.relatorSideOccurrencePosition A])
        (FreeGroup.mk ((seed.sideRel A.1).drop (A.2.val + 1) ++ (seed.sideRel A.1).take A.2.val))
        ) (seed.pl B.1.val + (seed.sideStem B.1).length) (seed.sideRel B.1).length = 1 := by
  set xl := seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] with hxl
  set ρ := FreeGroup.mk ((seed.sideRel A.1).drop (A.2.val + 1) ++
    (seed.sideRel A.1).take A.2.val) with hρ
  obtain ⟨hlet, hmp⟩ := mirror_parts A.2.isLt B.2.isLt hmirror
  have hval : (seed.relatorSideOccurrencePosition B).val =
      seed.pl B.1.val + ((seed.sideStem B.1).length + B.2.val) := by
    rw [seed.relatorSideOccurrencePosition_val B.1 B.2]
    simp [MinimalAreaRelatorBoundarySeed.pl, Nat.add_assoc]
  have hxlA : xl = (seed.sideRel A.1)[A.2.val]'A.2.isLt := seed.litLetter_side A
  have hlB : seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition B] =
      (seed.sideRel B.1)[B.2.val]'B.2.isLt := seed.litLetter_side B
  have hspec : seed.hairVal A xl ρ (seed.pl B.1.val + (seed.sideStem B.1).length + B.2.val) =
      ρ := by
    have e : seed.pl B.1.val + (seed.sideStem B.1).length + B.2.val =
        (seed.relatorSideOccurrencePosition B).val := by rw [hval]; omega
    rw [e]
    refine seed.hairVal_y A xl ρ (seed.relatorSideOccurrencePosition B).isLt hshare.2.symm ?_
    have hlB' : seed.boundary.reducedLiteralBoundary[
        (seed.relatorSideOccurrencePosition B).val]'(seed.relatorSideOccurrencePosition B).isLt =
        (seed.sideRel B.1)[B.2.val]'B.2.isLt := hlB
    have hlet' : (seed.sideRel B.1)[B.2.val]'B.2.isLt =
        inverseLetter ((seed.sideRel A.1)[A.2.val]'A.2.isLt) := hlet
    rw [hlB', hlet', ← hxlA]
    exact (letter_ne_inverseLetter xl).symm
  have hother : ∀ d (hd : d < (seed.sideRel B.1).length), d ≠ B.2.val →
      seed.hairVal A xl ρ (seed.pl B.1.val + (seed.sideStem B.1).length + d) =
        FreeGroup.mk [(seed.sideRel B.1)[d]] := by
    intro d hd hdb
    have e : seed.pl B.1.val + (seed.sideStem B.1).length + d =
        seed.pl B.1.val + ((seed.sideStem B.1).length + d) := Nat.add_assoc _ _ _
    rw [e]
    refine seed.hairVal_rel_out hshare xl ρ B.1 d hd ⟨?_, ?_⟩
    · intro h
      have h2 := congrArg (fun x : seed.RelatorSideOccurrence => x.1) h
      exact hne h2.symm
    · intro h
      exact hdb (by simpa using congrArg (fun x : seed.RelatorSideOccurrence => (x.2 : Nat)) h)
  have h := prodRange_rel_single (seed.hairVal A xl ρ) (seed.sideRel B.1)
    (seed.pl B.1.val + (seed.sideStem B.1).length) B.2.val B.2.isLt ρ hspec hother
  rw [h, hρ, hmp]
  simp only [← FreeGroup.inv_mk, ← FreeGroup.mul_mk]
  group

theorem MinimalAreaRelatorBoundarySeed.prodRange_hairVal_rel_left'
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (hne : A.1 ≠ B.1) (xl : Letter α) (ρ : FreeGroup α)
    (hxl : seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] = xl)
    (hρ : FreeGroup.mk ((seed.sideRel A.1).drop (A.2.val + 1) ++
      (seed.sideRel A.1).take A.2.val) = ρ) :
    prodRange (seed.hairVal A xl ρ) (seed.pl A.1.val + (seed.sideStem A.1).length)
      (seed.sideRel A.1).length = 1 := by
  subst hxl hρ
  exact seed.prodRange_hairVal_rel_left hshare hne

theorem MinimalAreaRelatorBoundarySeed.prodRange_hairVal_rel_right'
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (hne : A.1 ≠ B.1)
    (hmirror : rotFrom (seed.sideRel A.1) A.2.val = mirrorFrom (seed.sideRel B.1) B.2.val)
    (xl : Letter α) (ρ : FreeGroup α)
    (hxl : seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] = xl)
    (hρ : FreeGroup.mk ((seed.sideRel A.1).drop (A.2.val + 1) ++
      (seed.sideRel A.1).take A.2.val) = ρ) :
    prodRange (seed.hairVal A xl ρ) (seed.pl B.1.val + (seed.sideStem B.1).length)
      (seed.sideRel B.1).length = 1 := by
  subst hxl hρ
  exact seed.prodRange_hairVal_rel_right hshare hne hmirror

/-- **Mirror shared edges contradict minimality (ordered balloons).** -/
theorem MinimalAreaRelatorBoundarySeed.false_of_mirror_shared_edge_lt
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (hlt : A.1.val < B.1.val)
    (hmirror : rotFrom (seed.sideRel A.1) A.2.val = mirrorFrom (seed.sideRel B.1) B.2.val) :
    False := by
  have hne : A.1 ≠ B.1 := by
    intro h
    rw [h] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨xl, hxl⟩ : ∃ xl : Letter α,
      seed.boundary.reducedLiteralBoundary[seed.relatorSideOccurrencePosition A] = xl :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : FreeGroup α, FreeGroup.mk ((seed.sideRel A.1).drop (A.2.val + 1) ++
      (seed.sideRel A.1).take A.2.val) = ρ := ⟨_, rfl⟩
  let ws : List (List (Letter α)) := seed.boundary.reducedBalloons.map fun b => b.label.rawWord
  let bl : List (FreeGroup α) := blockProds (seed.hairVal A xl ρ) 0 ws
  have hblen : bl.length = seed.boundary.reducedBalloons.length := by
    simp [bl, blockProds_length, ws]
  have hprod : bl.prod = w := by
    have := seed.prodRange_hairVal hshare xl ρ hxl
    rw [← this]
    exact (prodRange_flatten (seed.hairVal A xl ρ) ws 0).symm
  have hget : ∀ (k : Fin seed.boundary.reducedBalloons.length),
      bl[k.val]'(by omega) =
        prodRange (seed.hairVal A xl ρ) (seed.pl k.val)
          (seed.boundary.reducedBalloons.get k).label.rawWord.length := by
    intro k
    have hk : k.val < (blockProds (seed.hairVal A xl ρ) 0 ws).length := by
      rw [blockProds_length]
      simp [ws]
    have h := blockProds_getElem (seed.hairVal A xl ρ) ws 0 k.val hk
    rw [h]
    simp [ws, MinimalAreaRelatorBoundarySeed.pl, List.map_take, List.getElem_map,
      List.get_eq_getElem]
  have hi1 : bl[A.1.val]'(by omega) = 1 := by
    rw [hget A.1, seed.prodRange_hairVal_block A xl ρ hxl A.1,
      seed.prodRange_hairVal_rel_left' hshare hne xl ρ hxl hρ]
    simp
  have hj1 : bl[B.1.val]'(by omega) = 1 := by
    rw [hget B.1, seed.prodRange_hairVal_block A xl ρ hxl B.1,
      seed.prodRange_hairVal_rel_right' hshare hne hmirror xl ρ hxl hρ]
    simp
  obtain ⟨l', hlen', hprod', hmem⟩ :=
    list_erase_two bl hlt (by omega) hi1 hj1
  have hlabels : ∀ x ∈ l', IsRelatorConjugate P.relators x := by
    intro x hx
    obtain ⟨k, hk, hkA, hkB, hxk⟩ := hmem x hx
    let kf : Fin seed.boundary.reducedBalloons.length := ⟨k, by omega⟩
    have hkA' : kf ≠ A.1 := fun h => hkA (by simpa [kf] using congrArg Fin.val h)
    have hkB' : kf ≠ B.1 := fun h => hkB (by simpa [kf] using congrArg Fin.val h)
    have hx' : x = prodRange (seed.hairVal A xl ρ) (seed.pl kf.val)
        (seed.boundary.reducedBalloons.get kf).label.rawWord.length := by
      rw [← hxk]
      exact hget kf
    rw [hx', seed.prodRange_hairVal_block A xl ρ hxl kf,
      seed.prodRange_hairVal_rel_other hshare xl ρ kf hkA' hkB']
    exact ⟨_, (seed.boundary.reducedBalloons.get kf).label.relator,
      (seed.boundary.reducedBalloons.get kf).label.relator_mem, rfl⟩
  obtain ⟨c, hc⟩ := exists_certificate_of_conjugate_factor_labels (R := P.relators) l' hlabels
  have hl'prod : l'.prod = w := hprod'.trans hprod
  let c' : RelatorCertificate P.relators w := hl'prod ▸ c
  have hc' : c'.area = l'.length := by
    dsimp [c']
    cases hl'prod
    exact hc
  have hmin := seed.area_minimal c'
  have harea : seed.boundary.reducedBalloons.length = seed.certificate.area :=
    seed.reducedBalloonCount_eq_area
  omega

/-- **Mirror shared edges contradict minimality.** Two relator sides of distinct balloons that
share a folded edge (directly matched by a cancellation pair, or through any alternating path of
cancellation and stem pairs) are not mirror images from that edge. -/
theorem MinimalAreaRelatorBoundarySeed.false_of_mirror_shared_edge
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {A B : seed.RelatorSideOccurrence} (hshare : seed.PairFoldFaceSidesShareEdge A B)
    (hne : A.1 ≠ B.1)
    (hmirror : rotFrom (seed.sideRel A.1) A.2.val = mirrorFrom (seed.sideRel B.1) B.2.val) :
    False := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact seed.false_of_mirror_shared_edge_lt hshare hlt hmirror
  · exact seed.false_of_mirror_shared_edge_lt (seed.pairFoldFaceSidesShareEdge_symm hshare) hgt
      (mirror_symm A.2.isLt B.2.isLt hmirror)

/-- **`NoMirrorSharedEdges` holds for every minimum-area seed.** No extra hypothesis is needed:
two sides of one balloon cannot be mirror images (a reduced relator word is never a mirror image
of itself), and two sides of distinct balloons sharing a folded edge cannot be mirror images by
the substitution argument above. -/
theorem MinimalAreaRelatorBoundarySeed.noMirrorSharedEdges
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) : seed.NoMirrorSharedEdges := by
  intro A B hshare hmirror
  by_cases hsame : A.1 = B.1
  · obtain ⟨i, a⟩ := A
    obtain ⟨j, b⟩ := B
    simp only at hsame
    subst hsame
    exact not_mirror_of_reduced FreeGroup.isReduced_toWord a.isLt b.isLt hmirror
  · exact seed.false_of_mirror_shared_edge hshare hsame hmirror

end HairAssembly


end GreendlingerDehn
