import SmallCancellation.PairFoldFiniteComplex
import SmallCancellation.Dipole

/-!
# Pieces from minimality: the "no mirror pair" lemma

Two relator sides of distinct balloons `i < j` that are joined by a cancellation pair of the
literal boundary cannot read as mirror images from the shared edge: otherwise the dipole identity
(`dipole_cancel`) deletes both balloons and gives a relator certificate of area `n - 2`.

Everything about words is stated for an arbitrary relator word `rel` and cut position `a`:

* `rotFrom rel a`  : the cyclic word of `rel` read forwards from position `a`;
* `rotEnd rel b`   : `rel` rotated so that the letter at `b` comes last;
* `mirrorFrom rel b` : the inverse of `rotEnd rel b` (reading `rel` backwards from `b`, with all
  letters inverted); it is a rotation of `rel⁻¹`.

*Mirror sides* are `rotFrom relA a = mirrorFrom relB b`.

Main results (all for a `MinimalAreaRelatorBoundarySeed`, i.e. a minimum-area certificate):

* `false_of_mirror_null_between` : group-level reduction (area `n - 2` from the pair data);
* `false_of_mirror_null_between_sublist` : the same with some in-between factors rerouted by
  conjugation (shape of the case where the shared edge also carries stems of other balloons);
* `cancellationPair_relatorSides_null_between`, `false_of_mirror_cancellationPair`,
  `not_mirror_of_sidesCancelled` : relator sides matched by a cancellation pair are never mirror
  images;
* `sidesCancelled_balloons_ne` : matched relator sides lie in distinct balloons;
* `pieceData_of_sidesCancelled` : common prefixes of the two readings are pieces, with the
  cyclic-occurrence form of `InternalFacePieceData.cyclicPieces`;
* `shareEdge_direct_or_stemHair` : two relator sides sharing a folded edge are either directly
  matched by a cancellation pair or the edge carries a stem hair (alternating path through stem
  pairs), which is the one case not covered by the above (see `NOTES_PIECES.md`).
-/

namespace GreendlingerDehn

section WordLevel

variable {α : Type*}

/-- The cyclic word of `rel` read forwards from position `a`. -/
def rotFrom (rel : Word α) (a : Nat) : Word α := rel.drop a ++ rel.take a

/-- `rel` rotated so that the letter at position `b` comes last. -/
def rotEnd (rel : Word α) (b : Nat) : Word α := rel.drop (b + 1) ++ rel.take (b + 1)

/-- The inverse of `rotEnd rel b`: `rel` read backwards from `b`. -/
def mirrorFrom (rel : Word α) (b : Nat) : Word α := FreeGroup.invRev (rotEnd rel b)

theorem rotFrom_def (rel : Word α) (a : Nat) : rotFrom rel a = rel.drop a ++ rel.take a := rfl

theorem mirrorFrom_eq_append (rel : Word α) (b : Nat) :
    mirrorFrom rel b =
      FreeGroup.invRev (rel.take (b + 1)) ++ FreeGroup.invRev (rel.drop (b + 1)) := by
  simp [mirrorFrom, rotEnd, FreeGroup.invRev_append]

/-- Reading `rel` backwards from `b` is a rotation of the inverse word. -/
theorem mirrorFrom_eq_rotFrom_invRev (rel : Word α) (b : Nat) :
    mirrorFrom rel b = rotFrom (FreeGroup.invRev rel) (rel.length - (b + 1)) := by
  have hsplit : FreeGroup.invRev rel =
      FreeGroup.invRev (rel.drop (b + 1)) ++ FreeGroup.invRev (rel.take (b + 1)) := by
    conv_lhs => rw [← List.take_append_drop (b + 1) rel]
    rw [FreeGroup.invRev_append]
  have hlen : (FreeGroup.invRev (rel.drop (b + 1))).length = rel.length - (b + 1) := by
    simp [FreeGroup.invRev_length]
  rw [mirrorFrom_eq_append, rotFrom, hsplit, ← hlen]
  simp [List.drop_left', List.take_left']

/-- The cyclic-occurrence form required by `InternalFacePieceData.cyclicPieces`, for the
forward reading of the relator from position `a`. -/
theorem cyclicOccurrence_of_prefix_rotFrom (rel : Word α) (a : Nat) {u t : Word α}
    (h : rotFrom rel a = u ++ t) :
    ∃ arcPre arcSuf tail, rel = arcPre ++ arcSuf ∧ arcSuf ++ arcPre = u ++ tail :=
  ⟨rel.take a, rel.drop a, t, (List.take_append_drop a rel).symm, h⟩

/-- The cyclic-occurrence form of a prefix of the backward reading of `rel` from `b`, as a
cyclic factor of the inverse relator word `invRev rel` (the relator of the face in its induced
boundary orientation). -/
theorem cyclicOccurrence_of_prefix_mirrorFrom (rel : Word α) (b : Nat) {u t : Word α}
    (h : mirrorFrom rel b = u ++ t) :
    ∃ arcPre arcSuf tail, FreeGroup.invRev rel = arcPre ++ arcSuf ∧
      arcSuf ++ arcPre = u ++ tail := by
  refine ⟨FreeGroup.invRev (rel.drop (b + 1)), FreeGroup.invRev (rel.take (b + 1)), t, ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (b + 1) rel]
    rw [FreeGroup.invRev_append]
  · rw [← mirrorFrom_eq_append]
    exact h

end WordLevel

section Pieces

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rotation of a relator starting at position `a` is a relator. -/
theorem exists_relator_rotFrom (P : SymmetrizedPresentation α) {r : FreeGroup α}
    (hr : r ∈ P.relators) (a : Nat) :
    ∃ s ∈ P.relators, s.toWord = rotFrom r.toWord a :=
  P.rotateRelator hr (pre := r.toWord.take a) (suf := r.toWord.drop a)
    (List.take_append_drop a _).symm

/-- Reading a relator backwards from position `b` spells a relator (a rotation of the
inverse relator). -/
theorem exists_relator_mirrorFrom (P : SymmetrizedPresentation α) {r : FreeGroup α}
    (hr : r ∈ P.relators) (b : Nat) :
    ∃ s ∈ P.relators, s.toWord = mirrorFrom r.toWord b := by
  have hinv : r⁻¹ ∈ P.relators := P.inverseClosed r hr
  have hword : (r⁻¹).toWord =
      FreeGroup.invRev (r.toWord.drop (b + 1)) ++ FreeGroup.invRev (r.toWord.take (b + 1)) := by
    rw [FreeGroup.toWord_inv]
    conv_lhs => rw [← List.take_append_drop (b + 1) r.toWord]
    rw [FreeGroup.invRev_append]
  obtain ⟨s, hs, hsw⟩ := P.rotateRelator hinv
    (pre := FreeGroup.invRev (r.toWord.drop (b + 1)))
    (suf := FreeGroup.invRev (r.toWord.take (b + 1))) hword
  refine ⟨s, hs, ?_⟩
  rw [hsw, mirrorFrom_eq_append]

/-- **Pieces from non-mirror sides.** If the two relator sides are not mirror images, every
nonempty common prefix of the rotation of `rA` from `a` and of the backward reading of `rB`
from `b` is a piece: it is a prefix of two distinct relators (a rotation of `rA` and a rotation
of `rB⁻¹`). -/
theorem isPiece_of_common_prefix_of_not_mirror (P : SymmetrizedPresentation α)
    {rA rB : FreeGroup α} (hA : rA ∈ P.relators) (hB : rB ∈ P.relators) (a b : Nat)
    (hne : rotFrom rA.toWord a ≠ mirrorFrom rB.toWord b)
    {u tA tB : Word α} (hu : u ≠ [])
    (hprefA : rotFrom rA.toWord a = u ++ tA)
    (hprefB : mirrorFrom rB.toWord b = u ++ tB) :
    IsPiece P.relators u := by
  obtain ⟨r, hr, hrw⟩ := exists_relator_rotFrom P hA a
  obtain ⟨s, hs, hsw⟩ := exists_relator_mirrorFrom P hB b
  refine ⟨hu, Or.inl ⟨r, hr, s, hs, ?_, tA, tB, hrw.trans hprefA, hsw.trans hprefB⟩⟩
  intro hrs
  apply hne
  rw [← hrw, ← hsw, hrs]

end Pieces


section Lists

theorem take_eq_take_append_getElem_cons {β : Type*} (l : List β) {i j : Nat}
    (hij : i < j) (hj : j ≤ l.length) :
    l.take j = l.take i ++ l[i]'(by omega) :: (l.drop (i + 1)).take (j - i - 1) := by
  have hj' : j = (i + 1) + (j - i - 1) := by omega
  have hi : i < l.length := by omega
  conv_lhs => rw [hj', List.take_add, List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.append_assoc, List.singleton_append]

theorem list_split_two {β : Type*} (l : List β) {i j : Nat} (hij : i < j)
    (hj : j < l.length) :
    l = l.take i ++ l[i]'(by omega) ::
      ((l.drop (i + 1)).take (j - i - 1) ++ l[j] :: l.drop (j + 1)) := by
  have h1 := take_eq_take_append_getElem_cons l hij hj.le
  have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  conv_lhs => rw [← List.take_append_drop j l, h1, h2]
  simp

theorem decomp_unique {γ : Type*} {W pre₁ pre₂ inner₁ inner₂ post₁ post₂ : List γ}
    {a b c d : γ}
    (h₁ : W = pre₁ ++ [a] ++ inner₁ ++ [c] ++ post₁)
    (h₂ : W = pre₂ ++ [b] ++ inner₂ ++ [d] ++ post₂)
    (hpre : pre₁.length = pre₂.length) (hinner : inner₁.length = inner₂.length) :
    inner₁ = inner₂ := by
  have h : pre₁ ++ (a :: (inner₁ ++ c :: post₁)) = pre₂ ++ (b :: (inner₂ ++ d :: post₂)) := by
    have := h₁.symm.trans h₂
    simpa [List.append_assoc] using this
  obtain ⟨-, h'⟩ := List.append_inj h hpre
  have h'' : inner₁ ++ c :: post₁ = inner₂ ++ d :: post₂ := (List.cons.inj h').2
  exact (List.append_inj h'' hinner).1

/-- Length of a flattened prefix of balloon words, split at an earlier index. -/
theorem flatten_take_length_split {β γ : Type*} (l : List β) (f : β → List γ) {i j : Nat}
    (hij : i < j) (hj : j ≤ l.length) :
    ((l.take j).map f).flatten.length =
      ((l.take i).map f).flatten.length + (f (l[i]'(by omega))).length +
        (((l.drop (i + 1)).take (j - i - 1)).map f).flatten.length := by
  rw [take_eq_take_append_getElem_cons l hij hj]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    List.length_append]
  omega

end Lists



section Decomp

variable {α : Type*}

theorem rotFrom_decomp (A ρA : Word α) (xl : Letter α) :
    rotFrom (A ++ xl :: ρA) A.length = xl :: (ρA ++ A) := by
  simp [rotFrom]

theorem mirrorFrom_decomp (B1 B2 : Word α) (yl : Letter α) :
    mirrorFrom (B1 ++ yl :: B2) B1.length =
      inverseLetter yl :: (FreeGroup.invRev B1 ++ FreeGroup.invRev B2) := by
  have e : B1 ++ yl :: B2 = (B1 ++ [yl]) ++ B2 := by simp
  have ht : (B1 ++ yl :: B2).take (B1.length + 1) = B1 ++ [yl] := by
    rw [e]
    exact List.take_left' (by simp)
  have hd : (B1 ++ yl :: B2).drop (B1.length + 1) = B2 := by
    rw [e]
    exact List.drop_left' (by simp)
  have hinvl : FreeGroup.invRev [yl] = [inverseLetter yl] := by
    simp [FreeGroup.invRev, inverseLetter]
  rw [mirrorFrom_eq_append, ht, hd, FreeGroup.invRev_append, hinvl]
  rfl

end Decomp

section Algebra

variable {α : Type*}

theorem split_at_index {β : Type*} {l : List β} {a : Nat} (ha : a < l.length) :
    ∃ (A : List β) (x : β) (ρ : List β), l = A ++ x :: ρ ∧ A.length = a := by
  refine ⟨l.take a, l[a], l.drop (a + 1), ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop a l]
    rw [List.drop_eq_getElem_cons ha]
  · simp only [List.length_take]
    omega

/-- **The algebraic core of the mirror lemma.** Let `ri`, `rj` be relator words with cut
positions `a`, `b` that read as mirror images from the cuts, and let `gi`, `gj` be conjugators.
If the literal word strictly between the two cut letters,
`ρ_A gi⁻¹ M gj B₁` (where `ρ_A` is what follows the cut letter in `ri` and `B₁` what precedes
the cut letter in `rj`), is trivial, then the two conjugate factors can be removed:
`(gi ri gi⁻¹) M (gj rj gj⁻¹) = M`. -/
theorem stabilizes_of_mirror_null {gi gj M : FreeGroup α} {ri rj : Word α} {a b : Nat}
    (ha : a < ri.length) (hb : b < rj.length)
    (hmirror : rotFrom ri a = mirrorFrom rj b)
    (hnull : FreeGroup.mk (ri.drop (a + 1)) * gi⁻¹ * M * gj *
      FreeGroup.mk (rj.take b) = 1) :
    (gi * FreeGroup.mk ri * gi⁻¹) * M * (gj * FreeGroup.mk rj * gj⁻¹) = M := by
  obtain ⟨A, xl, ρA, hri, hA⟩ := split_at_index ha
  obtain ⟨B1, yl, B2, hrj, hB⟩ := split_at_index hb
  subst hA hB hri hrj
  have h1 := rotFrom_decomp A ρA xl
  have h2 := mirrorFrom_decomp B1 B2 yl
  have h3 : (A ++ xl :: ρA).drop (A.length + 1) = ρA := by simp
  have h4 : (B1 ++ yl :: B2).take B1.length = B1 := by simp
  rw [h1, h2] at hmirror
  obtain ⟨hxy, hword⟩ := List.cons.inj hmirror
  rw [h3, h4] at hnull
  have hyl : yl = inverseLetter xl := by
    rw [hxy]
    simp
  -- group elements
  have hy : FreeGroup.mk [yl] = (FreeGroup.mk [xl])⁻¹ := by
    rw [hyl]
    exact mk_singleton_inverseLetter xl
  have hρ : FreeGroup.mk ρA * FreeGroup.mk A =
      (FreeGroup.mk B1)⁻¹ * (FreeGroup.mk B2)⁻¹ := by
    rw [FreeGroup.mul_mk, hword, FreeGroup.inv_mk, FreeGroup.inv_mk, FreeGroup.mul_mk]
  have hri : FreeGroup.mk (A ++ xl :: ρA) =
      FreeGroup.mk A * FreeGroup.mk [xl] * FreeGroup.mk ρA := by
    rw [FreeGroup.mul_mk, FreeGroup.mul_mk]
    simp
  have hrj : FreeGroup.mk (B1 ++ yl :: B2) =
      FreeGroup.mk B1 * FreeGroup.mk [yl] * FreeGroup.mk B2 := by
    rw [FreeGroup.mul_mk, FreeGroup.mul_mk]
    simp
  rw [hri, hrj, hy]
  generalize FreeGroup.mk A = u at *
  generalize FreeGroup.mk ρA = v at *
  generalize FreeGroup.mk B1 = p at *
  generalize FreeGroup.mk B2 = q at *
  generalize FreeGroup.mk [xl] = x at *
  have hnull' : (v * u) * (gi * u)⁻¹ * M * (gj * p) = 1 := by
    have e : (v * u) * (gi * u)⁻¹ * M * (gj * p) = v * gi⁻¹ * M * gj * p := by group
    rw [e]
    exact hnull
  have hdip := dipole_cancel (gi * u) (gj * p) x (v * u) M hnull'
  have e1 : gi * (u * x * v) * gi⁻¹ = (gi * u) * (x * (v * u)) * (gi * u)⁻¹ := by group
  have e2 : gj * (p * x⁻¹ * q) * gj⁻¹ =
      (gj * p) * (x⁻¹ * (v * u)⁻¹) * (gj * p)⁻¹ := by
    rw [hρ]
    group
  rw [e1, e2]
  exact hdip

/-- The mirror relation is symmetric. -/
theorem mirror_symm {ri rj : Word α} {a b : Nat} (ha : a < ri.length) (hb : b < rj.length)
    (h : rotFrom ri a = mirrorFrom rj b) : rotFrom rj b = mirrorFrom ri a := by
  obtain ⟨A, xl, ρA, hri, hA⟩ := split_at_index ha
  obtain ⟨B1, yl, B2, hrj, hB⟩ := split_at_index hb
  subst hA hB hri hrj
  rw [rotFrom_decomp, mirrorFrom_decomp] at h
  rw [rotFrom_decomp, mirrorFrom_decomp]
  obtain ⟨hxy, hword⟩ := List.cons.inj h
  have hword' := congrArg FreeGroup.invRev hword
  rw [FreeGroup.invRev_append, FreeGroup.invRev_append, FreeGroup.invRev_invRev,
    FreeGroup.invRev_invRev] at hword'
  rw [hxy, inverseLetter_inverseLetter, hword']

end Algebra


section Hairs

variable {α : Type*}

theorem IsRelatorConjugate.conj {R : List (FreeGroup α)} {a : FreeGroup α}
    (c : FreeGroup α) (h : IsRelatorConjugate R a) :
    IsRelatorConjugate R (c * a * c⁻¹) := by
  obtain ⟨g, r, hr, rfl⟩ := h
  exact ⟨c * g, r, hr, by group⟩

/-- Deleting a sublist of factors from a product of relator conjugates leaves a product of the
kept factors times as many relator conjugates as were deleted. -/
theorem exists_prod_of_sublist {R : List (FreeGroup α)} {u v : List (FreeGroup α)}
    (hs : v.Sublist u) (hu : ∀ x ∈ u, IsRelatorConjugate R x) :
    ∃ y : List (FreeGroup α), (∀ z ∈ y, IsRelatorConjugate R z) ∧
      y.length + v.length = u.length ∧ u.prod = v.prod * y.prod := by
  induction hs with
  | slnil => exact ⟨[], by simp, by simp, by simp⟩
  | @cons l₁ l₂ a hs ih =>
    obtain ⟨y, hy, hlen, hprod⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    refine ⟨(l₁.prod)⁻¹ * a * (l₁.prod)⁻¹⁻¹ :: y, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact IsRelatorConjugate.conj _ (hu a (by simp))
      · exact hy z hz
    · simp only [List.length_cons]
      omega
    · simp only [List.prod_cons, hprod]
      group
  | @cons_cons l₁ l₂ a hs ih =>
    obtain ⟨y, hy, hlen, hprod⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    refine ⟨y, hy, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.prod_cons, hprod]
      group

theorem prod_map_conj (x : FreeGroup α) (xs : List (FreeGroup α)) :
    (xs.map fun y => x * y * x⁻¹).prod = x * xs.prod * x⁻¹ := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih]
    group

end Hairs

section Seed

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : SymmetrizedPresentation α} {w : FreeGroup α}

/-- The relator word of the `k`-th reduced balloon. -/
noncomputable abbrev MinimalAreaRelatorBoundarySeed.sideRel
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) : Word α :=
  (seed.boundary.reducedBalloons.get k).label.relator.toWord

/-- The conjugator (stem) word of the `k`-th reduced balloon. -/
noncomputable abbrev MinimalAreaRelatorBoundarySeed.sideStem
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (k : Fin seed.boundary.reducedBalloons.length) : Word α :=
  (seed.boundary.reducedBalloons.get k).label.conjugator.toWord

/-- The concatenated literal words of the balloons strictly between `i` and `j`. -/
noncomputable def MinimalAreaRelatorBoundarySeed.betweenWord
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (i j : Nat) : Word α :=
  ((((seed.boundary.reducedBalloons.drop (i + 1)).take (j - i - 1)).map
    fun b => b.label.rawWord)).flatten

/-- The balloons strictly between `i` and `j`. -/
noncomputable abbrev MinimalAreaRelatorBoundarySeed.betweenBalloons
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (i j : Nat) :
    List (ReducedRelatorBalloonData P) :=
  (seed.boundary.reducedBalloons.drop (i + 1)).take (j - i - 1)

/-- The literal word of the balloons strictly between `i` and `j` multiplies to the product of
their factors. -/
theorem MinimalAreaRelatorBoundarySeed.mk_betweenWord
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (i j : Nat) :
    FreeGroup.mk (seed.betweenWord i j) =
      ((seed.betweenBalloons i j).map ReducedRelatorBalloonData.factor).prod := by
  have h : (seed.betweenBalloons i j).map (fun b => b.label.rawWord) =
      ((seed.betweenBalloons i j).map ReducedRelatorBalloonData.factor).map
        FreeGroup.toWord := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    exact b.boundary_eq_factorWord
  have h2 : seed.betweenWord i j =
      rawProductWord ((seed.betweenBalloons i j).map ReducedRelatorBalloonData.factor) := by
    unfold MinimalAreaRelatorBoundarySeed.betweenWord rawProductWord
    rw [h]
  rw [h2, mk_rawProductWord_eq_prod]

/-- The position of the `a`-th relator letter of balloon `i` in the literal boundary. -/
theorem MinimalAreaRelatorBoundarySeed.relatorSideOccurrencePosition_val
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (i : Fin seed.boundary.reducedBalloons.length)
    (a : Fin (seed.sideRel i).length) :
    (seed.relatorSideOccurrencePosition ⟨i, a⟩).val =
      ((seed.boundary.reducedBalloons.take i.val).map
        (fun b => b.label.rawWord)).flatten.length +
        (seed.sideStem i).length + a.val := by
  set b := seed.boundary.reducedBalloons.get i with hb
  have h := reducedBalloonOccurrencePathEmbedding_position_formula
    seed.boundary.reducedBalloons i (b.relatorSideDart a).1
  have h2 : b.relatorSideDart a = ((b.relatorSideDart a).1, false) := Prod.ext rfl rfl
  change (((reducedBalloonOccurrencePathEmbedding seed.boundary.reducedBalloons i).mapDart
    (b.relatorSideDart a)).1).val = _
  rw [h2, h, ReducedRelatorBalloonData.relatorSideDart_index]
  change _ + (b.label.conjugator.toWord.length + a.val) = _ + b.label.conjugator.toWord.length + a.val
  omega


/-- **No mirror pair, group-level form.** Let `i < j` be two balloons and `a`, `b` positions in
their relator words which read as mirror images (`rotFrom ri a = mirrorFrom rj b`). If the literal
boundary word strictly between the two cut letters (the rest of balloon `i` after the letter, the
whole balloons in between, the part of balloon `j` before the letter) freely reduces to `1`, then
the minimum-area certificate could drop the factors `i` and `j`: contradiction. -/
theorem MinimalAreaRelatorBoundarySeed.false_of_mirror_null_between
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (i j : Fin seed.boundary.reducedBalloons.length) (hij : i.val < j.val)
    {a b : Nat} (ha : a < (seed.sideRel i).length) (hb : b < (seed.sideRel j).length)
    (hmirror : rotFrom (seed.sideRel i) a = mirrorFrom (seed.sideRel j) b)
    (hnull : FreeGroup.mk ((seed.sideRel i).drop (a + 1) ++
      FreeGroup.invRev (seed.sideStem i) ++ seed.betweenWord i.val j.val ++
      seed.sideStem j ++ (seed.sideRel j).take b) = 1) :
    False := by
  set bi := seed.boundary.reducedBalloons.get i with hbi
  set bj := seed.boundary.reducedBalloons.get j with hbj
  set M : FreeGroup α :=
    ((seed.betweenBalloons i.val j.val).map ReducedRelatorBalloonData.factor).prod with hM
  have hmkS : ∀ k : Fin seed.boundary.reducedBalloons.length,
      FreeGroup.mk (seed.sideStem k) = (seed.boundary.reducedBalloons.get k).label.conjugator :=
    fun k => FreeGroup.mk_toWord
  have hmkR : ∀ k : Fin seed.boundary.reducedBalloons.length,
      FreeGroup.mk (seed.sideRel k) = (seed.boundary.reducedBalloons.get k).label.relator :=
    fun k => FreeGroup.mk_toWord
  have hnull' : FreeGroup.mk ((seed.sideRel i).drop (a + 1)) * bi.label.conjugator⁻¹ * M *
      bj.label.conjugator * FreeGroup.mk ((seed.sideRel j).take b) = 1 := by
    have e : FreeGroup.mk ((seed.sideRel i).drop (a + 1) ++
        FreeGroup.invRev (seed.sideStem i) ++ seed.betweenWord i.val j.val ++
        seed.sideStem j ++ (seed.sideRel j).take b) =
        FreeGroup.mk ((seed.sideRel i).drop (a + 1)) * (FreeGroup.mk (seed.sideStem i))⁻¹ *
          FreeGroup.mk (seed.betweenWord i.val j.val) * FreeGroup.mk (seed.sideStem j) *
          FreeGroup.mk ((seed.sideRel j).take b) := by
      rw [FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        ← FreeGroup.mul_mk]
    rw [e, seed.mk_betweenWord, hmkS i, hmkS j] at hnull
    exact hnull
  have hcore := stabilizes_of_mirror_null (gi := bi.label.conjugator)
    (gj := bj.label.conjugator) (M := M) ha hb hmirror hnull'
  rw [hmkR i, hmkR j] at hcore
  have hstab : bi.factor * M * bj.factor = M := by
    have e1 : bi.factor = bi.label.conjugator * bi.label.relator * bi.label.conjugator⁻¹ :=
      bi.label.factor_eq
    have e2 : bj.factor = bj.label.conjugator * bj.label.relator * bj.label.conjugator⁻¹ :=
      bj.label.factor_eq
    rw [e1, e2]
    exact hcore
  have hsplit := list_split_two seed.boundary.reducedBalloons hij j.isLt
  have hfac : seed.boundary.factors =
      ((seed.boundary.reducedBalloons.take i.val).map ReducedRelatorBalloonData.factor) ++
        [bi.factor] ++ ((seed.betweenBalloons i.val j.val).map
          ReducedRelatorBalloonData.factor) ++ [bj.factor] ++
        ((seed.boundary.reducedBalloons.drop (j.val + 1)).map
          ReducedRelatorBalloonData.factor) := by
    have h := congrArg (List.map ReducedRelatorBalloonData.factor) hsplit
    rw [seed.boundary.reducedBalloonFactors] at h
    rw [h, List.map_append, List.map_cons, List.map_append, List.map_cons]
    simp [List.append_assoc, hbi, hbj]
  exact seed.no_two_factors_stabilizing_middle _ _ _ bi.factor bj.factor hfac hstab

omit [Fintype α] in
theorem RelatorConjugateWitness.rawWord_eq_append' {R : List (FreeGroup α)}
    {factor : FreeGroup α} (d : RelatorConjugateWitness R factor) :
    d.rawWord = d.conjugator.toWord ++ d.relator.toWord ++
      FreeGroup.invRev d.conjugator.toWord := by
  simp [RelatorConjugateWitness.rawWord, FreeGroup.toWord_inv]

/-- Two relator sides joined by a cancellation pair lie in balloons `i < j`, and the literal word
strictly between them freely reduces to `1`.  This is the bridge from the cancellation trace to
the hypothesis of `false_of_mirror_null_between`. -/
theorem MinimalAreaRelatorBoundarySeed.cancellationPair_relatorSides_null_between
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (sideA sideB : seed.RelatorSideOccurrence)
    (hp : (((seed.relatorSideOccurrencePosition sideA).val : Nat),
      ((seed.relatorSideOccurrencePosition sideB).val : Nat)) ∈
        seed.boundary.reducedLiteralBoundaryShape.cancellationPairs) :
    sideA.1.val < sideB.1.val ∧
      FreeGroup.mk ((seed.sideRel sideA.1).drop (sideA.2.val + 1) ++
        FreeGroup.invRev (seed.sideStem sideA.1) ++
        seed.betweenWord sideA.1.val sideB.1.val ++
        seed.sideStem sideB.1 ++ (seed.sideRel sideB.1).take sideB.2.val) = 1 := by
  obtain ⟨pre, inner, post, al, hW, hpos, hnullInner⟩ :=
    seed.cancellationPair_has_null_interior _ hp
  obtain ⟨i, a⟩ := sideA
  obtain ⟨j, b⟩ := sideB
  have hposA := seed.relatorSideOccurrencePosition_val i a
  have hposB := seed.relatorSideOccurrencePosition_val j b
  have hpre : (seed.relatorSideOccurrencePosition ⟨i, a⟩).val = pre.length :=
    congrArg Prod.fst hpos
  have hpost : (seed.relatorSideOccurrencePosition ⟨j, b⟩).val =
      pre.length + inner.length + 1 := congrArg Prod.snd hpos
  have hrawlen : ∀ k : Fin seed.boundary.reducedBalloons.length,
      (seed.boundary.reducedBalloons.get k).label.rawWord.length =
        2 * (seed.sideStem k).length + (seed.sideRel k).length :=
    fun k => (seed.boundary.reducedBalloons.get k).label.rawWord_length_eq
  have haLt := a.isLt
  have hbLt := b.isLt
  -- the index order
  have hlt : i.val < j.val := by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hlt
    · exfalso
      obtain rfl : i = j := Fin.ext heq
      have hs : (seed.sideStem i).length + a.val <
          (seed.boundary.reducedBalloons.get i).label.rawWord.length := by
        rw [hrawlen i]; omega
      have ht : (seed.sideStem i).length + b.val <
          (seed.boundary.reducedBalloons.get i).label.rawWord.length := by
        rw [hrawlen i]; omega
      refine seed.cancellationPair_not_within_one_balloon _ hp i
        ⟨(seed.sideStem i).length + a.val, hs⟩ ⟨(seed.sideStem i).length + b.val, ht⟩ ?_ ?_
      · rw [reducedBalloonOccurrencePathEmbedding_position_formula]
        simp only
        omega
      · rw [reducedBalloonOccurrencePathEmbedding_position_formula]
        simp only
        omega
    · exfalso
      have hsplit := flatten_take_length_split seed.boundary.reducedBalloons
        (fun b => b.label.rawWord) hgt i.isLt.le
      have hjlen := hrawlen j
      simp only [List.get_eq_getElem] at hjlen
      simp only [List.get_eq_getElem] at hposA hposB
      omega
  refine ⟨hlt, ?_⟩
  -- decompositions of the two relator words
  obtain ⟨A, xl, ρA, hri, hA⟩ := split_at_index a.isLt
  obtain ⟨B1, yl, B2, hrj, hB⟩ := split_at_index b.isLt
  have hsplit := list_split_two seed.boundary.reducedBalloons hlt j.isLt
  have hW2 : seed.boundary.reducedLiteralBoundary =
      ((seed.boundary.reducedBalloons.take i.val).map (fun b => b.label.rawWord)).flatten ++
        (seed.boundary.reducedBalloons.get i).label.rawWord ++
        seed.betweenWord i.val j.val ++
        (seed.boundary.reducedBalloons.get j).label.rawWord ++
        ((seed.boundary.reducedBalloons.drop (j.val + 1)).map
          (fun b => b.label.rawWord)).flatten := by
    unfold RelatorFactorBoundarySeed.reducedLiteralBoundary
      MinimalAreaRelatorBoundarySeed.betweenWord
    have hmap := congrArg (fun l => (l.map (fun b => b.label.rawWord)).flatten) hsplit
    refine hmap.trans ?_
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc, List.get_eq_getElem]
  have hrawI : (seed.boundary.reducedBalloons.get i).label.rawWord =
      seed.sideStem i ++ (A ++ xl :: ρA) ++ FreeGroup.invRev (seed.sideStem i) := by
    rw [(seed.boundary.reducedBalloons.get i).label.rawWord_eq_append', hri]
  have hrawJ : (seed.boundary.reducedBalloons.get j).label.rawWord =
      seed.sideStem j ++ (B1 ++ yl :: B2) ++ FreeGroup.invRev (seed.sideStem j) := by
    rw [(seed.boundary.reducedBalloons.get j).label.rawWord_eq_append', hrj]
  have hW3 : seed.boundary.reducedLiteralBoundary =
      (((seed.boundary.reducedBalloons.take i.val).map (fun b => b.label.rawWord)).flatten ++
        seed.sideStem i ++ A) ++ [xl] ++
      (ρA ++ FreeGroup.invRev (seed.sideStem i) ++ seed.betweenWord i.val j.val ++
        seed.sideStem j ++ B1) ++ [yl] ++
      (B2 ++ FreeGroup.invRev (seed.sideStem j) ++
        ((seed.boundary.reducedBalloons.drop (j.val + 1)).map
          (fun b => b.label.rawWord)).flatten) := by
    rw [hW2, hrawI, hrawJ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hlRi : (seed.sideRel i).length = A.length + 1 + ρA.length := by
    show (seed.boundary.reducedBalloons.get i).label.relator.toWord.length = _
    rw [hri]
    simp only [List.length_append, List.length_cons]
    omega
  have hlen := flatten_take_length_split seed.boundary.reducedBalloons
    (fun b => b.label.rawWord) hlt j.isLt.le
  have hrawi := hrawlen i
  simp only [List.get_eq_getElem] at hlen hposA hposB hrawi
  have hlenPre : (((seed.boundary.reducedBalloons.take i.val).map
      (fun b => b.label.rawWord)).flatten ++ seed.sideStem i ++ A).length = pre.length := by
    simp only [List.length_append]
    omega
  have hlenInner : (ρA ++ FreeGroup.invRev (seed.sideStem i) ++ seed.betweenWord i.val j.val ++
      seed.sideStem j ++ B1).length = inner.length := by
    simp only [List.length_append, FreeGroup.invRev_length]
    unfold MinimalAreaRelatorBoundarySeed.betweenWord
    omega
  have hinnerEq : inner = ρA ++ FreeGroup.invRev (seed.sideStem i) ++
      seed.betweenWord i.val j.val ++ seed.sideStem j ++ B1 :=
    decomp_unique hW hW3 hlenPre.symm hlenInner.symm
  have hdrop : (seed.sideRel i).drop (a.val + 1) = ρA := by
    show (seed.boundary.reducedBalloons.get i).label.relator.toWord.drop (a.val + 1) = ρA
    rw [← hA, hri]
    simp
  have htake : (seed.sideRel j).take b.val = B1 := by
    show (seed.boundary.reducedBalloons.get j).label.relator.toWord.take b.val = B1
    rw [← hB, hrj]
    simp
  rw [hdrop, htake, ← hinnerEq]
  exact hnullInner

/-- Two relator-side occurrences are joined by a cancellation pair of the literal boundary
(in either order). -/
def MinimalAreaRelatorBoundarySeed.SidesCancelled
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (sideA sideB : seed.RelatorSideOccurrence) : Prop :=
  (((seed.relatorSideOccurrencePosition sideA).val : Nat),
      ((seed.relatorSideOccurrencePosition sideB).val : Nat)) ∈
        seed.boundary.reducedLiteralBoundaryShape.cancellationPairs ∨
    (((seed.relatorSideOccurrencePosition sideB).val : Nat),
      ((seed.relatorSideOccurrencePosition sideA).val : Nat)) ∈
        seed.boundary.reducedLiteralBoundaryShape.cancellationPairs

theorem MinimalAreaRelatorBoundarySeed.SidesCancelled.symm
    {seed : MinimalAreaRelatorBoundarySeed P.relators w}
    {sideA sideB : seed.RelatorSideOccurrence} (h : seed.SidesCancelled sideA sideB) :
    seed.SidesCancelled sideB sideA :=
  Or.symm h

/-- **No mirror pair across an ordered cancellation pair.** If the relator letter at `sideA`
is cancelled in the literal boundary against the relator letter at `sideB` (with `sideA` first),
the two faces do not read as mirror images from the shared edge: otherwise the dipole
identity gives a relator certificate of area `n - 2`. -/
theorem MinimalAreaRelatorBoundarySeed.false_of_mirror_cancellationPair
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (sideA sideB : seed.RelatorSideOccurrence)
    (hp : (((seed.relatorSideOccurrencePosition sideA).val : Nat),
      ((seed.relatorSideOccurrencePosition sideB).val : Nat)) ∈
        seed.boundary.reducedLiteralBoundaryShape.cancellationPairs)
    (hmirror : rotFrom (seed.sideRel sideA.1) sideA.2.val =
      mirrorFrom (seed.sideRel sideB.1) sideB.2.val) :
    False := by
  obtain ⟨hlt, hnull⟩ := seed.cancellationPair_relatorSides_null_between sideA sideB hp
  exact seed.false_of_mirror_null_between sideA.1 sideB.1 hlt sideA.2.isLt sideB.2.isLt
    hmirror hnull

/-- **The "no mirror pair" lemma**, order-free form: two relator sides matched by a
cancellation pair are not mirror images from the shared edge (relator word of `A` rotated to
start at its side equals the inverse of the relator word of `B` rotated to end at its side). -/
theorem MinimalAreaRelatorBoundarySeed.not_mirror_of_sidesCancelled
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {sideA sideB : seed.RelatorSideOccurrence} (h : seed.SidesCancelled sideA sideB) :
    rotFrom (seed.sideRel sideA.1) sideA.2.val ≠
      mirrorFrom (seed.sideRel sideB.1) sideB.2.val := by
  intro hmirror
  rcases h with hp | hp
  · exact seed.false_of_mirror_cancellationPair sideA sideB hp hmirror
  · exact seed.false_of_mirror_cancellationPair sideB sideA hp
      (mirror_symm sideA.2.isLt sideB.2.isLt hmirror)

/-- Relator sides matched by a cancellation pair lie in distinct balloons: a reduced relator
word never contains two letters matched by the cancellation. -/
theorem MinimalAreaRelatorBoundarySeed.sidesCancelled_balloons_ne
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {sideA sideB : seed.RelatorSideOccurrence} (h : seed.SidesCancelled sideA sideB) :
    sideA.1 ≠ sideB.1 := by
  rcases h with hp | hp
  · have := (seed.cancellationPair_relatorSides_null_between sideA sideB hp).1
    intro heq
    rw [heq] at this
    exact lt_irrefl _ this
  · have := (seed.cancellationPair_relatorSides_null_between sideB sideA hp).1
    intro heq
    rw [heq] at this
    exact lt_irrefl _ this

/-- **Pieces from minimality.** For two relator sides matched by a cancellation pair, every
nonempty common prefix `u` of the relator word of `A` read forwards from its side and of the
mirror word of `B` (the inverse of the relator word of `B` rotated to end at its side) is a
piece, and it has the cyclic-occurrence form of `InternalFacePieceData.cyclicPieces`: in the
relator of `A` and in the inverse relator `rB⁻¹` of `B`. -/
theorem MinimalAreaRelatorBoundarySeed.pieceData_of_sidesCancelled
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {sideA sideB : seed.RelatorSideOccurrence} (h : seed.SidesCancelled sideA sideB)
    {u tA tB : Word α} (hu : u ≠ [])
    (hprefA : rotFrom (seed.sideRel sideA.1) sideA.2.val = u ++ tA)
    (hprefB : mirrorFrom (seed.sideRel sideB.1) sideB.2.val = u ++ tB) :
    IsPiece P.relators u ∧
      (∃ arcPre arcSuf tail,
        (seed.boundary.reducedBalloons.get sideA.1).label.relator.toWord = arcPre ++ arcSuf ∧
          arcSuf ++ arcPre = u ++ tail) ∧
      (∃ arcPre arcSuf tail,
        ((seed.boundary.reducedBalloons.get sideB.1).label.relator⁻¹).toWord =
          arcPre ++ arcSuf ∧ arcSuf ++ arcPre = u ++ tail) := by
  refine ⟨?_, cyclicOccurrence_of_prefix_rotFrom _ _ hprefA, ?_⟩
  · exact isPiece_of_common_prefix_of_not_mirror P
      (seed.boundary.reducedBalloons.get sideA.1).label.relator_mem
      (seed.boundary.reducedBalloons.get sideB.1).label.relator_mem
      sideA.2.val sideB.2.val (seed.not_mirror_of_sidesCancelled h) hu hprefA hprefB
  · rw [FreeGroup.toWord_inv]
    exact cyclicOccurrence_of_prefix_mirrorFrom _ _ hprefB

/-- A `Fin`-indexed cancellation relation comes from a recorded cancellation pair. -/
theorem mem_cancellationPairs_of_occurrenceRel {γ : Type*} {raw reduced : Word γ}
    (trace : IndexedBoundaryTrace raw reduced) {v x : Fin raw.length}
    (h : occurrencePairRel trace.cancellationOccurrencePairs v x) :
    (v.val, x.val) ∈ trace.cancellationPairs ∨ (x.val, v.val) ∈ trace.cancellationPairs := by
  obtain ⟨p, hp, hcases⟩ := h
  unfold IndexedBoundaryTrace.cancellationOccurrencePairs at hp
  obtain ⟨entry, -, rfl⟩ := List.mem_map.1 hp
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have e : (v.val, x.val) = entry.1 :=
      Prod.ext (congrArg Fin.val h1).symm (congrArg Fin.val h2).symm
    rw [e]
    exact entry.2
  · right
    have e : (x.val, v.val) = entry.1 :=
      Prod.ext (congrArg Fin.val h1).symm (congrArg Fin.val h2).symm
    rw [e]
    exact entry.2

/-- A simple path in the union graph of two partial pairings, starting at a vertex that is
unpaired by `S`, is either a single `C`-edge or starts with a `C`-edge followed by an
`S`-edge. -/
theorem pairing_path_dichotomy {V : Type*} (S C : PartialOccurrencePairing V) {v x : V}
    (hv : S.partner v = none) (path : (twoPairingGraph S C).Walk v x)
    (hpath : path.IsPath) (hne : v ≠ x) :
    C.partner v = some x ∨
      ∃ q, C.partner v = some q ∧ q ≠ x ∧ S.partner q ≠ none := by
  cases path with
  | nil => exact absurd rfl hne
  | @cons _ q _ hadj p' =>
    have hadj' : S.partner v = some q ∨ C.partner v = some q := hadj
    have hC : C.partner v = some q := by
      rcases hadj' with h | h
      · rw [hv] at h
        exact absurd h (by simp)
      · exact h
    obtain ⟨hp', hvnot⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hpath
    cases p' with
    | nil => exact Or.inl hC
    | @cons _ q₂ _ hadj2 p'' =>
      right
      refine ⟨q, hC, ?_, ?_⟩
      · intro hqx
        subst hqx
        have := SimpleGraph.Walk.isPath_iff_nil.1 hp'
        cases this
      · intro hSq
        have hadj2' : S.partner q = some q₂ ∨ C.partner q = some q₂ := hadj2
        rcases hadj2' with h | h
        · rw [hSq] at h
          exact absurd h (by simp)
        · have hCq : C.partner q = some v := C.partner_symm hC
          rw [hCq] at h
          have hv2 : v = q₂ := Option.some.inj h
          apply hvnot
          rw [hv2, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'')

/-- Relator sides are never matched by the stem pairing. -/
theorem MinimalAreaRelatorBoundarySeed.sidePosition_stem_unpaired
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (side : seed.RelatorSideOccurrence) :
    seed.balloonStemOccurrencePairing.partner (seed.relatorSideOccurrencePosition side) =
      none :=
  (seed.balloonStemOccurrencePairing_unpaired_iff_not_endpoint _).2
    (seed.relatorSidePosition_unmatched_by_stem side.1 side.2)

/-- Two relator sides matched by a cancellation pair share a folded edge. -/
theorem MinimalAreaRelatorBoundarySeed.pairFoldFaceSidesShareEdge_of_sidesCancelled
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {sideA sideB : seed.RelatorSideOccurrence} (h : seed.SidesCancelled sideA sideB) :
    seed.PairFoldFaceSidesShareEdge sideA sideB := by
  refine ⟨fun heq => seed.sidesCancelled_balloons_ne h (by rw [heq]), ?_⟩
  have hrel : occurrencePairRel seed.reducedLollipopBoundaryTrace.cancellationOccurrencePairs
      (seed.relatorSideOccurrencePosition sideA) (seed.relatorSideOccurrencePosition sideB) := by
    rcases h with hp | hp
    · exact ⟨_, seed.reducedLollipopBoundaryTrace.mem_cancellationOccurrencePairs
        (p := (((seed.relatorSideOccurrencePosition sideA).val : Nat),
          ((seed.relatorSideOccurrencePosition sideB).val : Nat))) hp, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, seed.reducedLollipopBoundaryTrace.mem_cancellationOccurrencePairs
        (p := (((seed.relatorSideOccurrencePosition sideB).val : Nat),
          ((seed.relatorSideOccurrencePosition sideA).val : Nat))) hp, Or.inr ⟨rfl, rfl⟩⟩
  have hadj : (twoPairingGraph seed.balloonStemOccurrencePairing
      seed.boundaryCancellationPairing).Adj (seed.relatorSideOccurrencePosition sideA)
        (seed.relatorSideOccurrencePosition sideB) :=
    Or.inr ((seed.reducedLollipopBoundaryTrace.cancellationOccurrencePairing_spec _ _).2 hrel)
  exact seed.edgeClass_eq_of_pairingGraph_adj _ _ hadj

/-- **Edge sharing is a direct cancellation or a stem hair.** Two relator sides sharing a
folded edge are either matched directly by a cancellation pair (so the no-mirror lemma and the
piece corollary apply), or the cancellation partner of the first side is a *stem* letter that
is itself stem-paired (the shared edge then carries a hair of another balloon's stem, and the
word between the two sides is not freely trivial). -/
theorem MinimalAreaRelatorBoundarySeed.shareEdge_direct_or_stemHair
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    {sideA sideB : seed.RelatorSideOccurrence}
    (h : seed.PairFoldFaceSidesShareEdge sideA sideB) :
    seed.SidesCancelled sideA sideB ∨
      ∃ q : Fin seed.boundary.reducedLiteralBoundary.length,
        seed.boundaryCancellationPairing.partner
            (seed.relatorSideOccurrencePosition sideA) = some q ∧
          q ≠ seed.relatorSideOccurrencePosition sideB ∧
          seed.balloonStemOccurrencePairing.partner q ≠ none := by
  have hne : seed.relatorSideOccurrencePosition sideA ≠
      seed.relatorSideOccurrencePosition sideB := fun heq =>
    h.1 (seed.relatorSideOccurrencePosition_injective heq)
  obtain ⟨path, hpath, -⟩ := seed.exists_odd_stemEndpointPath_of_edgeClass_eq
    (seed.relatorSideOccurrencePosition sideA) (seed.relatorSideOccurrencePosition sideB)
    h.2 hne (seed.sidePosition_stem_unpaired sideA) (seed.sidePosition_stem_unpaired sideB)
  rcases pairing_path_dichotomy _ _ (seed.sidePosition_stem_unpaired sideA) path hpath hne with
    hdirect | hhair
  · left
    have hrel := (seed.reducedLollipopBoundaryTrace.cancellationOccurrencePairing_spec _ _).1
      hdirect
    exact mem_cancellationPairs_of_occurrenceRel seed.reducedLollipopBoundaryTrace hrel
  · right
    exact hhair

/-- Minimum area forbids deleting two factors around a middle block **even when some middle
factors are rerouted**: if a sublist `sub` of the middle factors satisfies
`x * sub.prod * y = sub.prod`, then the omitted middle factors can be conjugated out of the way
(past `y`) and the certificate has area at most `n - 2`. -/
theorem MinimalAreaRelatorBoundarySeed.no_two_factors_stabilizing_sublist
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (pre middle sub post : List (FreeGroup α)) (x y : FreeGroup α)
    (hshape : seed.boundary.factors = pre ++ [x] ++ middle ++ [y] ++ post)
    (hsub : sub.Sublist middle) (hstabilizes : x * sub.prod * y = sub.prod) :
    False := by
  have hlabelsAll : ∀ z ∈ pre ++ [x] ++ middle ++ [y] ++ post,
      IsRelatorConjugate P.relators z := by
    intro z hz
    rw [← hshape] at hz
    exact seed.boundary.factor_labels z hz
  have hmiddleLabels : ∀ z ∈ middle, IsRelatorConjugate P.relators z := by
    intro z hz
    exact hlabelsAll z (by simp [hz])
  obtain ⟨ys, hys, hlen, hprod⟩ := exists_prod_of_sublist hsub hmiddleLabels
  let ys' : List (FreeGroup α) := ys.map fun z => y⁻¹ * z * y⁻¹⁻¹
  have hys' : ∀ z ∈ ys', IsRelatorConjugate P.relators z := by
    intro z hz
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
    exact IsRelatorConjugate.conj _ (hys z₀ hz₀)
  have hshortLabels : ∀ z ∈ pre ++ sub ++ ys' ++ post, IsRelatorConjugate P.relators z := by
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact hlabelsAll z (by simp [hz])
    · exact hmiddleLabels z (hsub.subset hz)
    · exact hys' z hz
    · exact hlabelsAll z (by simp [hz])
  obtain ⟨shortCert, hshortArea⟩ :=
    exists_certificate_of_conjugate_factor_labels (R := P.relators)
      (pre ++ sub ++ ys' ++ post) hshortLabels
  have hys'prod : ys'.prod = y⁻¹ * ys.prod * y := by
    have := prod_map_conj y⁻¹ ys
    simpa [ys'] using this
  have hshortProduct : (pre ++ sub ++ ys' ++ post).prod = w := by
    calc
      (pre ++ sub ++ ys' ++ post).prod =
          pre.prod * sub.prod * (y⁻¹ * ys.prod * y) * post.prod := by
        simp [List.prod_append, hys'prod, mul_assoc]
      _ = pre.prod * (x * sub.prod * y) * (y⁻¹ * ys.prod * y) * post.prod := by
        rw [hstabilizes]
      _ = pre.prod * x * (sub.prod * ys.prod) * y * post.prod := by group
      _ = seed.boundary.factors.prod := by
        rw [hshape]
        simp [List.prod_append, hprod, mul_assoc]
      _ = w := seed.boundary.product_eq
  let shortCertAtW : RelatorCertificate P.relators w := hshortProduct ▸ shortCert
  have hshortAreaAtW : shortCertAtW.area = (pre ++ sub ++ ys' ++ post).length := by
    dsimp [shortCertAtW]
    cases hshortProduct
    exact hshortArea
  have holdArea : seed.certificate.area = seed.boundary.factors.length := by
    calc
      seed.certificate.area = seed.certificate.factors.length :=
        (RelatorCertificate.factors_length seed.certificate).symm
      _ = seed.boundary.factors.length := by rw [seed.boundary_factors]
  have hshortLength : (pre ++ sub ++ ys' ++ post).length < seed.boundary.factors.length := by
    rw [hshape]
    have hys'len : ys'.length = ys.length := by simp [ys']
    simp only [List.length_append, List.length_cons, hys'len]
    omega
  have hstrict : shortCertAtW.area < seed.certificate.area := by
    rw [hshortAreaAtW, holdArea]
    exact hshortLength
  exact (Nat.not_le_of_gt hstrict) (seed.area_minimal shortCertAtW)

/-- **Hair-tolerant no-mirror lemma.** As `false_of_mirror_null_between`, but only a *sublist*
`sub` of the factors strictly between the two balloons has to make the word between the cut
letters trivial; the omitted (hair) factors are rerouted by conjugation. This is the algebraic
shape of the case where the shared edge also carries stems of other balloons lying between. -/
theorem MinimalAreaRelatorBoundarySeed.false_of_mirror_null_between_sublist
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (i j : Fin seed.boundary.reducedBalloons.length) (hij : i.val < j.val)
    {a b : Nat} (ha : a < (seed.sideRel i).length) (hb : b < (seed.sideRel j).length)
    (hmirror : rotFrom (seed.sideRel i) a = mirrorFrom (seed.sideRel j) b)
    (sub : List (FreeGroup α))
    (hsub : sub.Sublist ((seed.betweenBalloons i.val j.val).map
      ReducedRelatorBalloonData.factor))
    (hnull : FreeGroup.mk ((seed.sideRel i).drop (a + 1)) *
      (seed.boundary.reducedBalloons.get i).label.conjugator⁻¹ * sub.prod *
      (seed.boundary.reducedBalloons.get j).label.conjugator *
      FreeGroup.mk ((seed.sideRel j).take b) = 1) :
    False := by
  set bi := seed.boundary.reducedBalloons.get i with hbi
  set bj := seed.boundary.reducedBalloons.get j with hbj
  have hmkR : ∀ k : Fin seed.boundary.reducedBalloons.length,
      FreeGroup.mk (seed.sideRel k) = (seed.boundary.reducedBalloons.get k).label.relator :=
    fun k => FreeGroup.mk_toWord
  have hcore := stabilizes_of_mirror_null (gi := bi.label.conjugator)
    (gj := bj.label.conjugator) (M := sub.prod) ha hb hmirror hnull
  rw [hmkR i, hmkR j] at hcore
  have hstab : bi.factor * sub.prod * bj.factor = sub.prod := by
    have e1 : bi.factor = bi.label.conjugator * bi.label.relator * bi.label.conjugator⁻¹ :=
      bi.label.factor_eq
    have e2 : bj.factor = bj.label.conjugator * bj.label.relator * bj.label.conjugator⁻¹ :=
      bj.label.factor_eq
    rw [e1, e2]
    exact hcore
  have hsplit := list_split_two seed.boundary.reducedBalloons hij j.isLt
  have hfac : seed.boundary.factors =
      ((seed.boundary.reducedBalloons.take i.val).map ReducedRelatorBalloonData.factor) ++
        [bi.factor] ++ ((seed.betweenBalloons i.val j.val).map
          ReducedRelatorBalloonData.factor) ++ [bj.factor] ++
        ((seed.boundary.reducedBalloons.drop (j.val + 1)).map
          ReducedRelatorBalloonData.factor) := by
    have h := congrArg (List.map ReducedRelatorBalloonData.factor) hsplit
    rw [seed.boundary.reducedBalloonFactors] at h
    rw [h, List.map_append, List.map_cons, List.map_append, List.map_cons]
    simp [List.append_assoc, hbi, hbj]
  exact seed.no_two_factors_stabilizing_sublist _ _ sub _ bi.factor bj.factor hfac hsub hstab

end Seed

/-- **The full no-mirror condition.** No two relator sides that share a folded edge read as mirror
images from that edge. It is proved for directly matched sides (`not_mirror_of_sidesCancelled`); the
remaining case is sides that share an edge only through stem letters of other balloons ("hairs"). Face
classification takes this proposition as a hypothesis, and the hair case proves it. -/
def MinimalAreaRelatorBoundarySeed.NoMirrorSharedEdges
    {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} {w : FreeGroup α}
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) : Prop :=
  ∀ sideA sideB : seed.RelatorSideOccurrence, seed.PairFoldFaceSidesShareEdge sideA sideB →
    rotFrom (seed.sideRel sideA.fst) sideA.snd ≠ mirrorFrom (seed.sideRel sideB.fst) sideB.snd

/-- If every pair of sides sharing a folded edge is directly matched by a cancellation pair, the
no-mirror condition holds. -/
theorem MinimalAreaRelatorBoundarySeed.noMirrorSharedEdges_of_direct
    {α : Type*} [Fintype α] [DecidableEq α]
    {P : SymmetrizedPresentation α} {w : FreeGroup α}
    (seed : MinimalAreaRelatorBoundarySeed P.relators w)
    (h : ∀ sideA sideB : seed.RelatorSideOccurrence,
      seed.PairFoldFaceSidesShareEdge sideA sideB → seed.SidesCancelled sideA sideB) :
    seed.NoMirrorSharedEdges :=
  fun sideA sideB hshare => seed.not_mirror_of_sidesCancelled (h sideA sideB hshare)

end GreendlingerDehn
