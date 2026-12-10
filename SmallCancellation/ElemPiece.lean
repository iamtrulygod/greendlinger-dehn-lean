import SmallCancellation.Words
import SmallCancellation.Curvature

/-!
# Pieces in the sense of Lyndon and Schupp

`IsPiece` (in `Words.lean`) has two disjuncts. The first is a common prefix of two different
relators of the list. The second is a common prefix of two cyclic shifts of one relator with
different shift indices, even when the two shifts are equal as words. For a relator that is a
proper power `u ^ n` the shifts by `0` and `|u|` are equal words, so `u ^ (n - 1)` is a piece in
that sense and `CPrimeSix` fails. Lyndon and Schupp (Chapter V) count only common prefixes of two
*different* elements of the symmetrized set, which allows proper powers.

`IsElemPiece` is that notion and `CPrimeSixElem` the matching `C'(1/6)` condition. `CPrimeSix`
implies `CPrimeSixElem`, so every result stated with `CPrimeSixElem` also holds under `CPrimeSix`.
`CPrimeFrac c n` is the condition `C'(c/n)`.
-/

namespace GreendlingerDehn

universe u

variable {α : Type u} [DecidableEq α]

/-- A piece in the sense of Lyndon and Schupp: a nonempty common prefix of two different relators
of the list. -/
def IsElemPiece (R : List (FreeGroup α)) (v : Word α) : Prop :=
  v ≠ [] ∧ ∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧
    ∃ rTail sTail, r.toWord = v ++ rTail ∧ s.toWord = v ++ sTail

theorem IsElemPiece.isPiece {R : List (FreeGroup α)} {v : Word α} (h : IsElemPiece R v) :
    IsPiece R v :=
  ⟨h.1, Or.inl h.2⟩

/-- `C'(1/6)` for pieces in the sense of Lyndon and Schupp. Relators may be proper powers. -/
def CPrimeSixElem (R : List (FreeGroup α)) : Prop :=
  ∀ {v r}, IsElemPiece R v → r ∈ R →
    (∃ tail, r.toWord = v ++ tail) → 6 * v.length < r.toWord.length

theorem CPrimeSix.elem {R : List (FreeGroup α)} (h : CPrimeSix R) : CPrimeSixElem R :=
  fun hv hr hpre => h hv.isPiece hr hpre

/-- `C'(c/n)`: a piece that begins a relator `r` is shorter than `c/n` of `r`. -/
def CPrimeFrac (c n : Nat) (R : List (FreeGroup α)) : Prop :=
  ∀ {v r}, IsElemPiece R v → r ∈ R →
    (∃ tail, r.toWord = v ++ tail) → n * v.length < c * r.toWord.length

/-- `C'(c/n)` with `c/n ≤ 1/6` is `C'(1/6)`. -/
theorem CPrimeFrac.cPrimeSixElem {c n : Nat} {R : List (FreeGroup α)} (h : CPrimeFrac c n R)
    (hcn : 6 * c ≤ n) : CPrimeSixElem R := by
  intro v r hv hr hpre
  have h1 := h hv hr hpre
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    omega
  · have h2 : 6 * c * v.length ≤ n * v.length := Nat.mul_le_mul_right _ hcn
    have h3 : c * (6 * v.length) < c * r.toWord.length := by
      calc c * (6 * v.length) = 6 * c * v.length := by ring
        _ ≤ n * v.length := h2
        _ < c * r.toWord.length := h1
    exact Nat.lt_of_mul_lt_mul_left h3

/-- A piece that begins a relator of a `CPrimeSixElem` list is shorter than a sixth of it. -/
theorem cPrimeSixElem_piece_lt_perimeter {R : List (FreeGroup α)}
    (hc : CPrimeSixElem R) {v : Word α} (hpiece : IsElemPiece R v)
    {perimeter : Nat}
    (hprefix : ∃ r ∈ R, ∃ tail, r.toWord = v ++ tail ∧
      r.toWord.length = perimeter) :
    6 * v.length < perimeter := by
  obtain ⟨r, hr, tail, hword, hlength⟩ := hprefix
  have h := hc hpiece hr ⟨tail, hword⟩
  rw [hlength] at h
  exact h

/-- A complete partition of a nonempty relator boundary into pieces of a `CPrimeSixElem` list has
at least seven arcs. -/
theorem cPrimeSixElem_fullBoundary_has_seven_arcs
    {R : List (FreeGroup α)} (hc : CPrimeSixElem R)
    {arcs : List (Word α)} {perimeter : Nat}
    (hperimeter : perimeter = (arcs.map List.length).sum)
    (hperimeter_pos : 0 < perimeter)
    (hpieces : ∀ v ∈ arcs, IsElemPiece R v)
    (hprefix : ∀ v ∈ arcs, ∃ r ∈ R, ∃ tail,
      r.toWord = v ++ tail ∧ r.toWord.length = perimeter) :
    7 ≤ arcs.length := by
  have hnonempty : (arcs.map List.length) ≠ [] := by
    intro hnil
    simp [hnil] at hperimeter
    omega
  have hpiecebounds : ∀ p ∈ arcs.map List.length, 6 * p < perimeter := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
    exact cPrimeSixElem_piece_lt_perimeter hc (hpieces v hv) (hprefix v hv)
  have hsum := six_mul_sum_lt_length_mul hnonempty hpiecebounds
  rw [← hperimeter] at hsum
  simp only [List.length_map] at hsum
  have hlength : 6 < arcs.length := by
    by_contra hnot
    have hle : arcs.length ≤ 6 := Nat.le_of_not_gt hnot
    have hmul : arcs.length * perimeter ≤ 6 * perimeter :=
      Nat.mul_le_mul_right perimeter hle
    omega
  exact Nat.succ_le_of_lt hlength

end GreendlingerDehn
