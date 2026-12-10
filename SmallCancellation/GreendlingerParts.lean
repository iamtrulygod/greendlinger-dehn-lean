import SmallCancellation.PairFoldPieces
import SmallCancellation.ElemPiece

/-!
# Parts of the final assembly that do not need the shell data

Definitions of a small-shell part (`IsShellPart`) and of a long part of a relator for `C'(c/n)`
(`IsLongPart`), the statement `GreendlingerTwoPartsFrac`, the word lemma that cuts a rotation at
two disjoint runs, the curvature count that gives two small shells, and the case of area one.
-/

namespace GreendlingerDehn

section Parts

variable {α : Type*} [DecidableEq α]

/-- `s` is the exterior arc of a small shell: some relator `r` is `s` followed by at most three
pieces, each of which begins a relator as long as `r`. -/
def IsShellPart (R : List (FreeGroup α)) (s : Word α) : Prop :=
  ∃ r ∈ R, ∃ arcs : List (Word α), r.toWord = s ++ arcs.flatten ∧ arcs.length ≤ 3 ∧
    ∀ v ∈ arcs, IsElemPiece R v ∧
      ∃ r' ∈ R, r'.toWord.length = r.toWord.length ∧ ∃ tail, r'.toWord = v ++ tail

/-- `s` begins a relator `r` and is longer than `(1 - 3c/n)·|r|`. -/
def IsLongPart (c n : Nat) (R : List (FreeGroup α)) (s : Word α) : Prop :=
  ∃ r ∈ R, s <+: r.toWord ∧ n * r.toWord.length < n * s.length + 3 * c * r.toWord.length

/-- Summing strict bounds `n * p < M` over a list. -/
private theorem gparts_sum_bound {ps : List Nat} {n M : Nat} (h : ∀ p ∈ ps, n * p < M) :
    n * ps.sum + ps.length ≤ ps.length * M := by
  induction ps with
  | nil => simp
  | cons a rest ih =>
      have ha := h a (by simp)
      have hr := ih (fun p hp => h p (by simp [hp]))
      simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

/-- A nontrivial element has a nonempty reduced word. -/
private theorem gparts_toWord_length_pos {x : FreeGroup α} (hx : x ≠ 1) :
    0 < x.toWord.length := by
  rcases Nat.eq_zero_or_pos x.toWord.length with h0 | h0
  · exact absurd (FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp h0)) hx
  · exact h0

/-- Under `C'(c/n)` the exterior arc of a small shell is longer than `(1 - 3c/n)` of its relator. -/
theorem IsShellPart.isLongPart {c n : Nat} {R : List (FreeGroup α)} {s : Word α}
    (h : IsShellPart R s) (hfrac : CPrimeFrac c n R) (hc : 0 < c)
    (hR : ∀ r ∈ R, r ≠ 1) : IsLongPart c n R s := by
  obtain ⟨r, hr, arcs, hword, hlen, harcs⟩ := h
  refine ⟨r, hr, ⟨arcs.flatten, hword.symm⟩, ?_⟩
  have hL : r.toWord.length = s.length + (arcs.map List.length).sum := by
    rw [hword, List.length_append, List.length_flatten]
  have hbound : ∀ p ∈ arcs.map List.length, n * p < c * r.toWord.length := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hpiece, r', hr', hlen', tail, htail⟩ := harcs v hv
    have hv' := hfrac hpiece hr' ⟨tail, htail⟩
    rwa [hlen'] at hv'
  have hsum := gparts_sum_bound hbound
  rw [List.length_map] at hsum
  have hcr : 0 < c * r.toWord.length := Nat.mul_pos hc (gparts_toWord_length_pos (hR r hr))
  have h3 : arcs.length * (c * r.toWord.length) ≤ 3 * (c * r.toWord.length) :=
    Nat.mul_le_mul_right _ hlen
  have key : n * (arcs.map List.length).sum < 3 * (c * r.toWord.length) := by
    rcases Nat.eq_zero_or_pos arcs.length with h0 | h0
    · rw [h0, Nat.zero_mul] at hsum
      omega
    · omega
  calc n * r.toWord.length = n * s.length + n * (arcs.map List.length).sum := by
        rw [hL, Nat.mul_add]
    _ < n * s.length + 3 * c * r.toWord.length := by
        rw [Nat.mul_assoc 3 c]
        omega

/-- Under `C'(1/6)` the exterior arc of a small shell is longer than the rest of its relator. -/
theorem IsShellPart.more_than_half {R : List (FreeGroup α)} {s : Word α}
    (h : IsShellPart R s) (hc : CPrimeSixElem R) (hR : ∀ r ∈ R, r ≠ 1) :
    ∃ r ∈ R, ∃ short, r.toWord = s ++ short ∧ short.length < s.length := by
  obtain ⟨r, hr, arcs, hword, hlen, harcs⟩ := h
  refine ⟨r, hr, arcs.flatten, hword, ?_⟩
  have hL : r.toWord.length = s.length + (arcs.map List.length).sum := by
    rw [hword, List.length_append, List.length_flatten]
  have hbound : ∀ p ∈ arcs.map List.length, 6 * p < r.toWord.length := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hpiece, r', hr', hlen', tail, htail⟩ := harcs v hv
    have hv' := hc hpiece hr' ⟨tail, htail⟩
    rwa [hlen'] at hv'
  have hlt := shell_exterior_longer_than_interior hL (gparts_toWord_length_pos (hR r hr))
    (by rw [List.length_map]; exact hlen) hbound
  rw [List.length_flatten]
  exact hlt

/-- `rotFrom` is a rotation. -/
private theorem gparts_rotFrom_eq_rotate {β : Type*} (rel : Word β) (a : Nat)
    (ha : a < rel.length) : rotFrom rel a = rel.rotate a :=
  (List.rotate_eq_drop_append_take ha.le).symm

/-- Cutting a list at `L₁ ≤ d ≤ d + L₂`, where the run at `d` is read from the rotation by `d`. -/
private theorem gparts_split_aux {β : Type*} (R : List β) {L₁ d L₂ : Nat} (h1 : L₁ ≤ d)
    (h2 : d + L₂ ≤ R.length) :
    R = R.take L₁ ++ (R.drop L₁).take (d - L₁) ++ (R.rotate d).take L₂ ++
      R.drop (d + L₂) := by
  rw [List.rotate_eq_drop_append_take (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have e1 : R.take L₁ ++ (R.drop L₁).take (d - L₁) = R.take d := by
    rw [← List.take_add]
    congr 1
    omega
  rw [e1, ← List.take_add, List.take_append_drop]

/-- Two runs at disjoint places of a cyclic word: the rotation that starts at the first run is the
first run, a middle part, the second run and a last part. -/
theorem rotFrom_split_two (W : Word α) {k₁ k₂ L₁ L₂ : Nat} (hk₁ : k₁ < W.length)
    (hk₂ : k₂ < W.length) (hL₁ : 0 < L₁)
    (hdisj : ∀ t₁ < L₁, ∀ t₂ < L₂, (k₁ + t₁) % W.length ≠ (k₂ + t₂) % W.length) :
    ∃ m₁ m₂, rotFrom W k₁ = (rotFrom W k₁).take L₁ ++ m₁ ++ (rotFrom W k₂).take L₂ ++ m₂ := by
  rcases Nat.eq_zero_or_pos L₂ with hL₂ | hL₂
  · subst hL₂
    refine ⟨(rotFrom W k₁).drop L₁, [], ?_⟩
    simp
  obtain ⟨d, hdM, hd1, hd2⟩ : ∃ d, d < W.length ∧ (k₁ + d) % W.length = k₂ % W.length ∧
      (k₂ + (W.length - d)) % W.length = k₁ % W.length := by
    by_cases hk : k₁ ≤ k₂
    · refine ⟨k₂ - k₁, by omega, ?_, ?_⟩
      · rw [show k₁ + (k₂ - k₁) = k₂ by omega]
      · rw [show k₂ + (W.length - (k₂ - k₁)) = k₁ + W.length by omega, Nat.add_mod_right]
    · refine ⟨k₂ + W.length - k₁, by omega, ?_, ?_⟩
      · rw [show k₁ + (k₂ + W.length - k₁) = k₂ + W.length by omega, Nat.add_mod_right]
      · rw [show k₂ + (W.length - (k₂ + W.length - k₁)) = k₁ by omega]
  have hL₁d : L₁ ≤ d := by
    by_contra hcon
    exact hdisj d (by omega) 0 hL₂ (by rw [Nat.add_zero]; exact hd1)
  have hdL₂ : d + L₂ ≤ W.length := by
    by_contra hcon
    exact hdisj 0 hL₁ (W.length - d) (by omega) (by rw [Nat.add_zero]; exact hd2.symm)
  have hrot₂ : W.rotate k₂ = (W.rotate k₁).rotate d := by
    rw [List.rotate_rotate, ← List.rotate_mod W (k₁ + d), hd1, Nat.mod_eq_of_lt hk₂]
  rw [gparts_rotFrom_eq_rotate W k₁ hk₁, gparts_rotFrom_eq_rotate W k₂ hk₂, hrot₂]
  exact ⟨_, _, gparts_split_aux (W.rotate k₁) hL₁d (by rw [List.length_rotate]; exact hdL₂)⟩

end Parts

section Curvature

/-- A small shell has curvature at most `5/3`. -/
private theorem gparts_smallShell_curvature_le (f : CurvatureFace) (h : f.IsSmallShell) :
    f.curvature ≤ 5 / 3 := by
  obtain ⟨i, hk, -⟩ := h
  have hb := f.curvature_le_local_bound
  have harcs : f.arcs = i + 1 := f.shell_sides i hk
  have hext : (0 : ℚ) ≤ (f.exteriorCorners : ℚ) := by positivity
  have hi : (0 : ℚ) ≤ (i : ℚ) := by positivity
  rw [harcs] at hb
  push_cast at hb
  linarith

/-- Total curvature at least 2, nonpositive curvature off the small shells, and curvature at most
`5/3` on a small shell give two different small shells. -/
theorem two_small_shells_of_linkAccounting {F : Type*} [Fintype F]
    (faces : F → CurvatureFace) (a : LinkCurvatureAccounting faces) :
    ∃ f g : F, f ≠ g ∧ (faces f).IsSmallShell ∧ (faces g).IsSmallShell := by
  classical
  have htot := a.total_curvature_ge_two
  by_contra hno
  push Not at hno
  by_cases hex : ∃ f₀, (faces f₀).IsSmallShell
  · obtain ⟨f₀, hf₀⟩ := hex
    have hrest : ∑ g ∈ Finset.univ.erase f₀, (faces g).curvature ≤ 0 := by
      apply Finset.sum_nonpos
      intro g hg
      exact (faces g).curvature_nonpos_of_not_smallShell
        (hno f₀ g (Finset.ne_of_mem_erase hg).symm hf₀)
    have hsplit : (faces f₀).curvature + ∑ g ∈ Finset.univ.erase f₀, (faces g).curvature =
        ∑ g : F, (faces g).curvature :=
      Finset.add_sum_erase Finset.univ (fun g => (faces g).curvature) (Finset.mem_univ f₀)
    have hf₀le := gparts_smallShell_curvature_le _ hf₀
    linarith
  · push Not at hex
    have hall : ∑ g : F, (faces g).curvature ≤ 0 :=
      Finset.sum_nonpos (fun g _ => (faces g).curvature_nonpos_of_not_smallShell (hex g))
    linarith

end Curvature


section Statement

variable {α : Type*} [DecidableEq α]

/-- The conclusion of Greendlinger's lemma with two parts for `C'(c/n)`, as a property of a
relator list: every nontrivial cyclically reduced word that is `1` in the group is a relator, or a
rotation of it is `s₁ ++ m₁ ++ s₂ ++ m₂` with `s₁`, `s₂` long parts of relators. -/
def GreendlingerTwoPartsFrac (c n : Nat) (R : List (FreeGroup α)) : Prop :=
  ∀ w : FreeGroup α, FreeGroup.IsCyclicallyReduced w.toWord →
    PresentedGroup.mk (relationSet R) w = 1 → w ≠ 1 →
      w ∈ R ∨ ∃ k s₁ m₁ s₂ m₂, k < w.toWord.length ∧
        rotFrom w.toWord k = s₁ ++ m₁ ++ s₂ ++ m₂ ∧
        IsLongPart c n R s₁ ∧ IsLongPart c n R s₂

end Statement

section Area

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A certificate of area at most one for a cyclically reduced word: the word is a relator. -/
theorem MinimalAreaRelatorBoundarySeed.mem_relators_of_area_le_one
    {P : SymmetrizedPresentation α} {w : FreeGroup α}
    (seed : MinimalAreaRelatorBoundarySeed P.relators w) (hne : w ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced w.toWord)
    (h1 : seed.boundary.reducedBalloons.length ≤ 1) : w ∈ P.relators := by
  have hprod := seed.boundary.product_eq
  have hmap := seed.boundary.reducedBalloonFactors
  rcases hb : seed.boundary.reducedBalloons with _ | ⟨b, _ | ⟨b', rest⟩⟩
  · rw [hb, List.map_nil] at hmap
    rw [← hmap, List.prod_nil] at hprod
    exact absurd hprod.symm hne
  · rw [hb, List.map_cons, List.map_nil] at hmap
    rw [← hmap, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hraw : b.label.rawWord = w.toWord :=
      b.boundary_eq_factorWord.trans (congrArg FreeGroup.toWord hprod)
    rw [RelatorConjugateWitness.rawWord, FreeGroup.toWord_inv] at hraw
    -- `hraw : g ++ r ++ invRev g = w.toWord` for the conjugator word `g`
    have hg : b.label.conjugator.toWord = [] := by
      rcases hgw : b.label.conjugator.toWord with _ | ⟨x, xs⟩
      · rfl
      · exfalso
        rw [hgw] at hraw
        have hshape : w.toWord = x :: (xs ++ b.label.relator.toWord ++
            FreeGroup.invRev xs) ++ [(x.1, !x.2)] := by
          rw [← hraw]
          simp [FreeGroup.invRev]
        rw [hshape, FreeGroup.isCyclicallyReduced_cons_append_iff] at hcyc
        have hx := hcyc.2 rfl
        cases hx2 : x.2 <;> simp [hx2] at hx
    rw [hg, FreeGroup.invRev_empty, List.nil_append, List.append_nil] at hraw
    have hw : w = b.label.relator := FreeGroup.toWord_injective hraw.symm
    rw [hw]
    exact b.label.relator_mem
  · rw [hb] at h1
    simp at h1

end Area

end GreendlingerDehn
