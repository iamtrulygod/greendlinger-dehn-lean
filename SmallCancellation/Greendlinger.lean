import SmallCancellation.PairFoldShellData
import SmallCancellation.GreendlingerParts

/-!
# Greendlinger's lemma and Dehn's algorithm, unconditionally

The finite pair-fold complex of a minimum-area certificate (`PairFoldProfile.lean`), the face
classification (`PairFoldClassify.lean`) and the shell data (`PairFoldShellData.lean`) give:

* `greendlinger_two_parts`: for `C'(1/6)` with pieces in the sense of Lyndon and Schupp (relators
  may be proper powers), a nontrivial cyclically reduced word that is `1` in the group is a relator,
  or a cyclic rotation of it is `s₁ ++ m₁ ++ s₂ ++ m₂`, where each `sⱼ` is a relator with at most
  three pieces removed (Lyndon and Schupp, Theorem V.4.5);
* `greendlinger_two_parts_frac`: the same for `C'(c/n)`, with `sⱼ` longer than `(1 - 3c/n)` of its
  relator;
* `cyclicGreendlinger_of_cPrimeSix`, `cyclicDehnWordProblem_correct_of_cPrimeSix`: the
  repository's Greendlinger property and the correctness of the cyclic Dehn algorithm, with no
  hypothesis beyond `C'(1/6)`. They replace the conditional
  `cyclicDehnWordProblem_correct_of_CPrimeSix_and_curvatureShellProfiles`.
-/

namespace GreendlingerDehn

section Main

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The exterior data of a shell (`shell_exterior`) is a small-shell part once it has at most
three arcs: each arc begins a rotation of the relator, which is again a relator. -/
theorem isShellPart_of_arcs (P : SymmetrizedPresentation α) {r : FreeGroup α}
    (hr : r ∈ P.relators) {s : Word α} {arcs : List (Word α)}
    (hrw : r.toWord = s ++ arcs.flatten) (hlen : arcs.length ≤ 3)
    (hp : ∀ v ∈ arcs, IsElemPiece P.relators v)
    (hcp : ∀ v ∈ arcs, ∃ arcPre arcSuf tail,
      r.toWord = arcPre ++ arcSuf ∧ arcSuf ++ arcPre = v ++ tail) :
    IsShellPart P.relators s := by
  refine ⟨r, hr, arcs, hrw, hlen, fun v hv => ⟨hp v hv, ?_⟩⟩
  obtain ⟨arcPre, arcSuf, tail, hcut, hocc⟩ := hcp v hv
  obtain ⟨r', hr', hrot⟩ := P.rotateRelator hr hcut
  refine ⟨r', hr', ?_, tail, hrot.trans hocc⟩
  rw [hrot, hcut]
  simp only [List.length_append]
  omega

/-- **Greendlinger's lemma, form with two parts.** -/
theorem greendlinger_two_parts (P : SymmetrizedPresentation α) (hc : CPrimeSixElem P.relators)
    (w : FreeGroup α) (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hnull : PresentedGroup.mk (relationSet P.relators) w = 1) (hne : w ≠ 1) :
    w ∈ P.relators ∨ ∃ k s₁ m₁ s₂ m₂, k < w.toWord.length ∧
      rotFrom w.toWord k = s₁ ++ m₁ ++ s₂ ++ m₂ ∧
      IsShellPart P.relators s₁ ∧ IsShellPart P.relators s₂ := by
  classical
  have seed : MinimalAreaRelatorBoundarySeed P.relators w :=
    MinimalAreaRelatorBoundarySeed.of_quotient_eq_one P.inverseClosed hnull
  by_cases h1 : seed.boundary.reducedBalloons.length ≤ 1
  · exact Or.inl (seed.mem_relators_of_area_le_one hne hcyc h1)
  right
  have h2 : 2 ≤ seed.boundary.reducedBalloons.length := by omega
  have hMw : seed.survPos.length = w.toWord.length := seed.survPos_length
  have hM : 0 < seed.survPos.length := by
    rw [hMw]
    exact List.length_pos_of_ne_nil (fun h => hne (FreeGroup.toWord_eq_nil_iff.mp h))
  let D := seed.pairFoldLinkCornerMapData hne hcyc (seed.pairFoldFaceKindData hne hcyc hc h2)
  obtain ⟨f, g, hfg, ⟨i, hfi, hi3⟩, ⟨j, hgj, hj3⟩⟩ :=
    two_small_shells_of_linkAccounting D.faces D.toLinkCurvatureAccounting
  have hfi' : seed.faceKind hne hcyc f = .shell i := hfi
  have hgj' : seed.faceKind hne hcyc g = .shell j := hgj
  obtain ⟨k₁, L₁, r₁, arcs₁, hk₁, hL₁, -, hr₁, hr₁w, harcs₁, hp₁, hcp₁, hrun₁⟩ :=
    seed.shell_exterior hne hcyc hM f i hfi'
  obtain ⟨k₂, L₂, r₂, arcs₂, hk₂, -, -, hr₂, hr₂w, harcs₂, hp₂, hcp₂, hrun₂⟩ :=
    seed.shell_exterior hne hcyc hM g j hgj'
  have hdisj : ∀ t₁ < L₁, ∀ t₂ < L₂,
      (k₁ + t₁) % w.toWord.length ≠ (k₂ + t₂) % w.toWord.length := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨a, ha⟩ := hrun₁ t₁ ht₁
    obtain ⟨b, hb⟩ := hrun₂ t₂ ht₂
    exact hfg (seed.face_eq_of_cdart hne hM ha hb (by rw [hMw]; exact heq))
  rw [hMw] at hk₁ hk₂
  obtain ⟨m₁, m₂, hsplit⟩ := rotFrom_split_two w.toWord hk₁ hk₂ hL₁ hdisj
  exact ⟨k₁, _, m₁, _, m₂, hk₁, hsplit,
    isShellPart_of_arcs P hr₁ hr₁w (harcs₁ ▸ hi3) hp₁ hcp₁,
    isShellPart_of_arcs P hr₂ hr₂w (harcs₂ ▸ hj3) hp₂ hcp₂⟩

/-- **Greendlinger's lemma for `C'(c/n)`, form with two parts.** -/
theorem greendlinger_two_parts_frac {c n : Nat} (P : SymmetrizedPresentation α)
    (hfrac : CPrimeFrac c n P.relators) (hc : 0 < c) (hcn : 6 * c ≤ n)
    (w : FreeGroup α) (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (hnull : PresentedGroup.mk (relationSet P.relators) w = 1) (hne : w ≠ 1) :
    w ∈ P.relators ∨ ∃ k s₁ m₁ s₂ m₂, k < w.toWord.length ∧
      rotFrom w.toWord k = s₁ ++ m₁ ++ s₂ ++ m₂ ∧
      IsLongPart c n P.relators s₁ ∧ IsLongPart c n P.relators s₂ := by
  rcases greendlinger_two_parts P (hfrac.cPrimeSixElem hcn) w hcyc hnull hne with
    hw | ⟨k, s₁, m₁, s₂, m₂, hk, hrot, h₁, h₂⟩
  · exact Or.inl hw
  · exact Or.inr ⟨k, s₁, m₁, s₂, m₂, hk, hrot, h₁.isLongPart hfrac hc P.nontrivial,
      h₂.isLongPart hfrac hc P.nontrivial⟩

/-- `greendlinger_two_parts_frac` as a property of the relator list. -/
theorem greendlingerTwoPartsFrac_of_cPrimeFrac {c n : Nat} (P : SymmetrizedPresentation α)
    (hfrac : CPrimeFrac c n P.relators) (hc : 0 < c) (hcn : 6 * c ≤ n) :
    GreendlingerTwoPartsFrac c n P.relators :=
  fun w hcyc hnull hne => greendlinger_two_parts_frac P hfrac hc hcn w hcyc hnull hne

/-- **Greendlinger's lemma** (cyclically reduced words), for `C'(1/6)` in the sense of Lyndon
and Schupp. -/
theorem cyclicallyReducedGreendlinger_of_cPrimeSixElem (P : SymmetrizedPresentation α)
    (hc : CPrimeSixElem P.relators) : CyclicallyReducedGreendlingerProperty P.relators := by
  intro w hcyc hnull hne
  rcases greendlinger_two_parts P hc w hcyc hnull hne with
    hw | ⟨k, s₁, m₁, s₂, m₂, -, hrot, h₁, -⟩
  · refine ⟨⟨[], w.toWord, ⟨[], w.toWord, [], w, []⟩⟩, by simp, ?_⟩
    refine ⟨by simp, hw, by simp, ?_⟩
    simp only [List.length_nil, gt_iff_lt]
    exact List.length_pos_of_ne_nil (fun h => hne (FreeGroup.toWord_eq_nil_iff.mp h))
  · obtain ⟨r, hr, short, hrs, hlt⟩ := h₁.more_than_half hc P.nontrivial
    refine ⟨⟨w.toWord.take k, w.toWord.drop k, ⟨[], s₁, m₁ ++ s₂ ++ m₂, r, short⟩⟩,
      (List.take_append_drop k w.toWord).symm, ?_⟩
    have hmk : (FreeGroup.mk (w.toWord.drop k ++ w.toWord.take k)).toWord =
        s₁ ++ m₁ ++ s₂ ++ m₂ := by
      rw [← hrot]
      exact toWord_mk_rotFrom w hcyc k
    refine ⟨?_, hr, hrs, hlt⟩
    rw [hmk]
    simp only [List.nil_append, List.append_assoc]

theorem cyclicGreendlinger_of_cPrimeSixElem (P : SymmetrizedPresentation α)
    (hc : CPrimeSixElem P.relators) : CyclicGreendlingerProperty P.relators :=
  cyclicGreendlinger_of_cyclicallyReducedGreendlingerProperty
    (cyclicallyReducedGreendlinger_of_cPrimeSixElem P hc)

/-- **Greendlinger's lemma** for the repository's `C'(1/6)`. -/
theorem cyclicGreendlinger_of_cPrimeSix (P : SymmetrizedPresentation α)
    (hc : CPrimeSix P.relators) : CyclicGreendlingerProperty P.relators :=
  cyclicGreendlinger_of_cPrimeSixElem P hc.elem

/-- **Dehn's algorithm solves the word problem** of a `C'(1/6)` presentation (pieces in the sense
of Lyndon and Schupp; relators may be proper powers). -/
theorem cyclicDehnWordProblem_correct_of_cPrimeSixElem (P : SymmetrizedPresentation α)
    (hc : CPrimeSixElem P.relators) (w : FreeGroup α) :
    cyclicDehnWordProblem P.relators w = true ↔
      PresentedGroup.mk (relationSet P.relators) w = 1 :=
  cyclicDehnWordProblem_correct_of_greendlinger (cyclicGreendlinger_of_cPrimeSixElem P hc) w

/-- **Dehn's algorithm solves the word problem** of a `C'(1/6)` presentation. -/
theorem cyclicDehnWordProblem_correct_of_cPrimeSix (P : SymmetrizedPresentation α)
    (hc : CPrimeSix P.relators) (w : FreeGroup α) :
    cyclicDehnWordProblem P.relators w = true ↔
      PresentedGroup.mk (relationSet P.relators) w = 1 :=
  cyclicDehnWordProblem_correct_of_cPrimeSixElem P hc.elem w

end Main

end GreendlingerDehn
