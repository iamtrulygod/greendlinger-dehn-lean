import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GreendlingerDehn

/-- The local type of a face in the angle proof of the shell lemma. -/
inductive CurvatureFaceKind where
  | internal
  | external
  | shell (internalArcs : Nat)
  deriving DecidableEq

/-- A corner carries its actual angle (normalized by π) together with the
local angle bound supplied by the diagram geometry. -/
inductive FaceCorner where
  | exterior (angle : ℚ) (angle_le : angle ≤ 1 / 2)
  | interior (angle : ℚ) (angle_le : angle ≤ 2 / 3)
  /-- A straight corner of angle 1 at a vertex of degree two (an interior vertex
  with two corners, or a boundary vertex with one). It lies inside an arc, so it
  counts as a side but not as an arc end: it adds 1 to both the angle sum and the
  side count and leaves the curvature of the face unchanged. -/
  | flat
  deriving DecidableEq

/-- Angle value carried by one diagram corner. -/
def FaceCorner.angle : FaceCorner → ℚ
  | .exterior a _ => a
  | .interior a _ => a
  | .flat => 1

/-- Number of exterior corners in a finite cyclic list of corners. -/
def FaceCorner.exteriorCount : List FaceCorner → Nat
  | [] => 0
  | .exterior _ _ :: cs => FaceCorner.exteriorCount cs + 1
  | .interior _ _ :: cs => FaceCorner.exteriorCount cs
  | .flat :: cs => FaceCorner.exteriorCount cs

/-- Number of interior corners in a finite cyclic list of corners. -/
def FaceCorner.interiorCount : List FaceCorner → Nat
  | [] => 0
  | .exterior _ _ :: cs => FaceCorner.interiorCount cs
  | .interior _ _ :: cs => FaceCorner.interiorCount cs + 1
  | .flat :: cs => FaceCorner.interiorCount cs

/-- Number of flat (straight) corners in a finite cyclic list of corners. -/
def FaceCorner.flatCount : List FaceCorner → Nat
  | [] => 0
  | .exterior _ _ :: cs => FaceCorner.flatCount cs
  | .interior _ _ :: cs => FaceCorner.flatCount cs
  | .flat :: cs => FaceCorner.flatCount cs + 1

/-- Number of arc ends: the corners that are not flat. -/
def FaceCorner.arcCount (cs : List FaceCorner) : Nat :=
  FaceCorner.exteriorCount cs + FaceCorner.interiorCount cs

/-- Sum of the actual normalized corner angles around one face. -/
def FaceCorner.angleSum : List FaceCorner → ℚ
  | [] => 0
  | c :: cs => FaceCorner.angle c + FaceCorner.angleSum cs

/-- Sum of the local angle caps around one face. -/
def FaceCorner.capSum : List FaceCorner → ℚ
  | [] => 0
  | .exterior _ _ :: cs => 1 / 2 + FaceCorner.capSum cs
  | .interior _ _ :: cs => 2 / 3 + FaceCorner.capSum cs
  | .flat :: cs => 1 + FaceCorner.capSum cs

/-- The curvature weight of a list of corners: the sum of `1 - angle`. A flat corner
weighs 0, an interior corner at least `1/3`, an exterior corner at least `1/2`, and a corner
at a cut vertex (angle 0) weighs 1. The curvature of a face is `2` minus its weight. -/
def FaceCorner.weight : List FaceCorner → ℚ
  | [] => 0
  | c :: cs => (1 - FaceCorner.angle c) + FaceCorner.weight cs

theorem FaceCorner.weight_eq (cs : List FaceCorner) :
    FaceCorner.weight cs = (cs.length : ℚ) - FaceCorner.angleSum cs := by
  induction cs with
  | nil => simp [FaceCorner.weight, FaceCorner.angleSum]
  | cons c cs ih =>
      simp only [FaceCorner.weight, FaceCorner.angleSum, List.length_cons, ih]
      push_cast
      ring

theorem FaceCorner.weight_ge (cs : List FaceCorner) :
    (FaceCorner.interiorCount cs : ℚ) / 3 + (FaceCorner.exteriorCount cs : ℚ) / 2 ≤
      FaceCorner.weight cs := by
  induction cs with
  | nil => simp [FaceCorner.weight, FaceCorner.interiorCount, FaceCorner.exteriorCount]
  | cons c cs ih =>
      cases c with
      | exterior a h =>
          simp only [FaceCorner.weight, FaceCorner.angle, FaceCorner.interiorCount,
            FaceCorner.exteriorCount]
          push_cast
          linarith
      | interior a h =>
          simp only [FaceCorner.weight, FaceCorner.angle, FaceCorner.interiorCount,
            FaceCorner.exteriorCount]
          push_cast
          linarith
      | flat =>
          simp only [FaceCorner.weight, FaceCorner.angle, FaceCorner.interiorCount,
            FaceCorner.exteriorCount]
          linarith

theorem FaceCorner.counts_eq_length (cs : List FaceCorner) :
    FaceCorner.exteriorCount cs + FaceCorner.interiorCount cs +
      FaceCorner.flatCount cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      cases c with
      | exterior a h =>
          simp [FaceCorner.exteriorCount, FaceCorner.interiorCount, FaceCorner.flatCount]; omega
      | interior a h =>
          simp [FaceCorner.exteriorCount, FaceCorner.interiorCount, FaceCorner.flatCount]; omega
      | flat =>
          simp [FaceCorner.exteriorCount, FaceCorner.interiorCount, FaceCorner.flatCount]; omega

theorem FaceCorner.angleSum_le_capSum (cs : List FaceCorner) :
    FaceCorner.angleSum cs ≤ FaceCorner.capSum cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      cases c with
      | exterior a h =>
          simp only [FaceCorner.angleSum, FaceCorner.angle, FaceCorner.capSum]
          exact add_le_add h ih
      | interior a h =>
          simp only [FaceCorner.angleSum, FaceCorner.angle, FaceCorner.capSum]
          exact add_le_add h ih
      | flat =>
          simp only [FaceCorner.angleSum, FaceCorner.angle, FaceCorner.capSum]
          exact add_le_add le_rfl ih

theorem FaceCorner.capSum_eq_counts (cs : List FaceCorner) :
    FaceCorner.capSum cs = (FaceCorner.exteriorCount cs : ℚ) * (1 / 2 : ℚ) +
      (FaceCorner.interiorCount cs : ℚ) * (2 / 3 : ℚ) +
      (FaceCorner.flatCount cs : ℚ) := by
  induction cs with
  | nil => norm_num [FaceCorner.capSum, FaceCorner.exteriorCount,
      FaceCorner.interiorCount, FaceCorner.flatCount]
  | cons c cs ih =>
      cases c with
      | exterior a h =>
          simp [FaceCorner.capSum, FaceCorner.exteriorCount,
            FaceCorner.interiorCount, FaceCorner.flatCount, ih]; ring
      | interior a h =>
          simp [FaceCorner.capSum, FaceCorner.exteriorCount,
            FaceCorner.interiorCount, FaceCorner.flatCount, ih]; ring
      | flat =>
          simp [FaceCorner.capSum, FaceCorner.exteriorCount,
            FaceCorner.interiorCount, FaceCorner.flatCount, ih]; ring
/-- Finite local data used in the standard C'(1/6) angle count. Angles are
measured in units of π. The actual corner angles and their local caps determine
the face angle sum; the remaining fields record incidence facts supplied by an
arc-reduced disk diagram. -/
structure CurvatureFace where
  kind : CurvatureFaceKind
  corners : List FaceCorner
  /-- An internal face (no exposed arc) has at least seven arcs. -/
  internal_sides : kind = .internal → 7 ≤ FaceCorner.arcCount corners
  /-- A face with two or more exposed arcs carries curvature weight at least two,
  i.e. has nonpositive curvature. -/
  external_weight : kind = .external → 2 ≤ FaceCorner.weight corners
  /-- A shell has one exposed arc and `i` internal arcs. -/
  shell_sides : ∀ i, kind = .shell i → FaceCorner.arcCount corners = i + 1
  /-- A large shell (`4 ≤ i`) has at least two exterior corners: the two ends of its exposed
  arc. (A shell with a single arc, such as a polygon attached at one vertex, has only one.) -/
  shell_exteriorCorners : ∀ i, 4 ≤ i → kind = .shell i → 2 ≤ FaceCorner.exteriorCount corners

/-- All corners of the face, flat ones included (the number of edge sides). -/
def CurvatureFace.sides (f : CurvatureFace) : Nat := f.corners.length

/-- The arcs of the face: its corners that are not flat. -/
def CurvatureFace.arcs (f : CurvatureFace) : Nat := FaceCorner.arcCount f.corners

def CurvatureFace.exteriorCorners (f : CurvatureFace) : Nat :=
  FaceCorner.exteriorCount f.corners

def CurvatureFace.flatCorners (f : CurvatureFace) : Nat :=
  FaceCorner.flatCount f.corners

def CurvatureFace.angleSum (f : CurvatureFace) : ℚ :=
  FaceCorner.angleSum f.corners

theorem CurvatureFace.exteriorCorners_le_sides (f : CurvatureFace) :
    f.exteriorCorners ≤ f.sides := by
  change FaceCorner.exteriorCount f.corners ≤ f.corners.length
  rw [← FaceCorner.counts_eq_length f.corners]
  omega

theorem CurvatureFace.sides_eq_arcs_add_flat (f : CurvatureFace) :
    f.sides = f.arcs + f.flatCorners := by
  have h := FaceCorner.counts_eq_length f.corners
  change f.corners.length = FaceCorner.arcCount f.corners + FaceCorner.flatCount f.corners
  unfold FaceCorner.arcCount
  omega

theorem CurvatureFace.angleCap (f : CurvatureFace) :
    f.angleSum ≤ (f.exteriorCorners : ℚ) * (1 / 2 : ℚ) +
      (FaceCorner.interiorCount f.corners : ℚ) * (2 / 3 : ℚ) +
      (f.flatCorners : ℚ) := by
  change FaceCorner.angleSum f.corners ≤
    (FaceCorner.exteriorCount f.corners : ℚ) * (1 / 2 : ℚ) +
      (FaceCorner.interiorCount f.corners : ℚ) * (2 / 3 : ℚ) +
        (FaceCorner.flatCount f.corners : ℚ)
  calc
    FaceCorner.angleSum f.corners ≤ FaceCorner.capSum f.corners :=
      FaceCorner.angleSum_le_capSum f.corners
    _ = _ := FaceCorner.capSum_eq_counts f.corners

/-- Combinatorial curvature of one face, in units of π. -/
def CurvatureFace.curvature (f : CurvatureFace) : ℚ :=
  f.angleSum - ((f.sides : ℚ) - 2)

/-- Finite accounting data for the combinatorial Gauss--Bonnet calculation on a
disk decomposition. `angle_count` says interior vertices contribute angle sum
2 and boundary vertices 1; `side_count` says interior edges have two incident
face sides and boundary edges one. The diagram development must establish these
identities and Euler's formula from its actual incidence structure. -/
structure DiskCurvatureAccounting {F : Type*} [Fintype F]
    (faces : F → CurvatureFace) where
  vertices : Nat
  edges : Nat
  boundary : Nat
  euler : vertices + Fintype.card F = edges + 1
  angle_count : (∑ f : F, (faces f).angleSum) + boundary =
    (2 : ℚ) * vertices
  side_count : (∑ f : F, ((faces f).sides : ℚ)) + boundary =
    (2 : ℚ) * edges

/-- The local vertex and edge counts together with disk Euler characteristic
give total face curvature 2. -/
theorem DiskCurvatureAccounting.total_curvature_eq_two
    {F : Type*} [Fintype F] {faces : F → CurvatureFace}
    (a : DiskCurvatureAccounting faces) :
    ∑ f : F, (faces f).curvature = 2 := by
  classical
  simp only [CurvatureFace.curvature, Finset.sum_sub_distrib]
  have hangle : (∑ f : F, (faces f).angleSum) =
      (2 : ℚ) * a.vertices - a.boundary := by
    linarith [a.angle_count]
  have hside : (∑ f : F, ((faces f).sides : ℚ)) =
      (2 : ℚ) * a.edges - a.boundary := by
    linarith [a.side_count]
  have hconst : (∑ _f : F, (2 : ℚ)) = (Fintype.card F : ℚ) * 2 := by
    simp
  have heuler : (a.vertices : ℚ) + (Fintype.card F : ℚ) =
      (a.edges : ℚ) + 1 := by
    exact_mod_cast a.euler
  rw [hangle, hside, hconst]
  nlinarith [heuler]

/-- Curvature accounting for a planar cell map with cut vertices and
semi-exterior vertices. `linkEuler` is the sum of the Euler characteristics
of the finite vertex links. For links that are disjoint unions of paths and
cycles it is nonnegative; a disconnected link contributes at least 2. The
two incidence equations below are the link-count identities
`Σ χ(link(v)) = 2E - Σ sides`. The angle inequality allows a semi-exterior
vertex to contribute angle sum 0, which is at least `2 - χ(link(v))`. -/
structure LinkCurvatureAccounting {F : Type*} [Fintype F]
    (faces : F → CurvatureFace) where
  vertices : Nat
  edges : Nat
  linkEuler : Nat
  /-- The finite complex has Euler characteristic at least one. Extra
  spherical components increase this lower bound and do not hurt curvature. -/
  euler : edges + 1 ≤ vertices + Fintype.card F
  angle_count_lower :
    (2 : ℚ) * vertices ≤ (∑ f : F, (faces f).angleSum) + linkEuler
  side_count :
    (∑ f : F, ((faces f).sides : ℚ)) + linkEuler = (2 : ℚ) * edges

/-- Ordinary disk accounting is the special case where every vertex link is
one circle or one interval, so the total link Euler characteristic is the
boundary vertex count. -/
def DiskCurvatureAccounting.toLinkCurvatureAccounting
    {F : Type*} [Fintype F] {faces : F → CurvatureFace}
    (a : DiskCurvatureAccounting faces) : LinkCurvatureAccounting faces where
  vertices := a.vertices
  edges := a.edges
  linkEuler := a.boundary
  euler := a.euler.symm.le
  angle_count_lower := by linarith [a.angle_count]
  side_count := a.side_count

/-- The generalized link accounting gives total face curvature at least 2;
semi-exterior vertices can only increase this lower bound. -/
theorem LinkCurvatureAccounting.total_curvature_ge_two
    {F : Type*} [Fintype F] {faces : F → CurvatureFace}
    (a : LinkCurvatureAccounting faces) :
    (2 : ℚ) ≤ ∑ f : F, (faces f).curvature := by
  classical
  simp only [CurvatureFace.curvature, Finset.sum_sub_distrib]
  have heuler : (a.edges : ℚ) + 1 ≤
      (a.vertices : ℚ) + (Fintype.card F : ℚ) := by
    exact_mod_cast a.euler
  have hangle : (2 : ℚ) * a.vertices ≤
      (∑ f : F, (faces f).angleSum) + a.linkEuler := a.angle_count_lower
  have hside : (∑ f : F, ((faces f).sides : ℚ)) + a.linkEuler =
      (2 : ℚ) * a.edges := a.side_count
  have hconst : (∑ _f : F, (2 : ℚ)) = (Fintype.card F : ℚ) * 2 := by simp
  rw [hconst]
  linarith [hangle, hside, heuler]

/-- A shell with at most three internal arcs is the desired Greendlinger face. -/
def CurvatureFace.IsSmallShell (f : CurvatureFace) : Prop :=
  ∃ i, f.kind = .shell i ∧ i ≤ 3

theorem CurvatureFace.curvature_le_local_bound (f : CurvatureFace) :
    f.curvature ≤ 2 - (f.arcs : ℚ) / 3 - (f.exteriorCorners : ℚ) / 6 := by
  have hcounts := FaceCorner.counts_eq_length f.corners
  have hcountsQ : (FaceCorner.exteriorCount f.corners : ℚ) +
      (FaceCorner.interiorCount f.corners : ℚ) + (FaceCorner.flatCount f.corners : ℚ) =
        (f.corners.length : ℚ) := by exact_mod_cast hcounts
  have hcap := f.angleCap
  have harcs : (f.arcs : ℚ) = (FaceCorner.exteriorCount f.corners : ℚ) +
      (FaceCorner.interiorCount f.corners : ℚ) := by
    unfold CurvatureFace.arcs FaceCorner.arcCount
    push_cast
    ring
  have hext : (f.exteriorCorners : ℚ) = (FaceCorner.exteriorCount f.corners : ℚ) := rfl
  have hflat : (f.flatCorners : ℚ) = (FaceCorner.flatCount f.corners : ℚ) := rfl
  have hsides : (f.sides : ℚ) = (f.corners.length : ℚ) := rfl
  dsimp [CurvatureFace.curvature]
  rw [harcs, hext, hsides]
  rw [hext, hflat] at hcap
  linarith

theorem CurvatureFace.curvature_eq_two_sub_weight (f : CurvatureFace) :
    f.curvature = 2 - FaceCorner.weight f.corners := by
  have h := FaceCorner.weight_eq f.corners
  dsimp [CurvatureFace.curvature, CurvatureFace.angleSum, CurvatureFace.sides]
  linarith

theorem CurvatureFace.curvature_nonpos_of_not_smallShell (f : CurvatureFace)
    (hsmall : ¬ f.IsSmallShell) : f.curvature ≤ 0 := by
  have hbound := f.curvature_le_local_bound
  cases hk : f.kind with
  | internal =>
      have hsides : 7 ≤ f.arcs := f.internal_sides hk
      have hsidesQ : (7 : ℚ) ≤ (f.arcs : ℚ) := by exact_mod_cast hsides
      have hext : (0 : ℚ) ≤ (f.exteriorCorners : ℚ) := by positivity
      nlinarith
  | external =>
      have hweight := f.external_weight hk
      rw [f.curvature_eq_two_sub_weight]
      linarith
  | shell i =>
      have hlarge : 4 ≤ i := by
        by_contra h
        apply hsmall
        have hiLt : i < 4 := not_le.mp h
        exact ⟨i, hk, Nat.le_of_lt_succ (by simpa using hiLt)⟩
      have hsides : f.arcs = i + 1 := f.shell_sides i hk
      have hcorners : 2 ≤ f.exteriorCorners := f.shell_exteriorCorners i hlarge hk
      have hiQ : (4 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hlarge
      have hcQ : (2 : ℚ) ≤ (f.exteriorCorners : ℚ) := by exact_mod_cast hcorners
      rw [hsides] at hbound
      push_cast at hbound
      nlinarith [hbound]

/-- If all faces outside the designated shell cases have nonpositive
curvature, positive total curvature forces a small shell. -/
theorem positive_curvature_forces_small_shell_of_nonpos {F : Type*} [Fintype F]
    (faces : F → CurvatureFace)
    (htotal : ∑ f : F, (faces f).curvature = 2)
    (hface_nonpos : ∀ f, ¬ (faces f).IsSmallShell → (faces f).curvature ≤ 0) :
    ∃ f : F, (faces f).IsSmallShell := by
  by_contra hnone
  have hnonpos_all : ∀ f : F, (faces f).curvature ≤ 0 := by
    intro f
    apply hface_nonpos
    intro hsmall
    exact hnone ⟨f, hsmall⟩
  have hsum : (∑ f : F, (faces f).curvature) ≤ 0 := by
    calc
      (∑ f : F, (faces f).curvature) ≤ ∑ _f : F, (0 : ℚ) :=
        Finset.sum_le_sum (fun f _ => hnonpos_all f)
      _ = 0 := by simp
  rw [htotal] at hsum
  norm_num at hsum

/-- The local curvature estimates force a small shell whenever the total
curvature is positive. For disk diagrams, the total-curvature identity is the
Euler characteristic calculation; the diagram-to-local-data construction is a
separate theorem. -/
theorem positive_curvature_forces_small_shell {F : Type*} [Fintype F]
    (faces : F → CurvatureFace)
    (htotal : ∑ f : F, (faces f).curvature = 2) :
    ∃ f : F, (faces f).IsSmallShell := by
  apply positive_curvature_forces_small_shell_of_nonpos faces htotal
  intro f hsmall
  exact (faces f).curvature_nonpos_of_not_smallShell hsmall

/-- Any total curvature at least 2 forces a small shell when every other face
has nonpositive curvature. -/
theorem positive_curvature_forces_small_shell_of_ge_two
    {F : Type*} [Fintype F] (faces : F → CurvatureFace)
    (htotal : (2 : ℚ) ≤ ∑ f : F, (faces f).curvature)
    (hface_nonpos : ∀ f, ¬ (faces f).IsSmallShell →
      (faces f).curvature ≤ 0) :
    ∃ f : F, (faces f).IsSmallShell := by
  by_contra hnone
  have hnonpos_all : ∀ f : F, (faces f).curvature ≤ 0 := by
    intro f
    apply hface_nonpos
    intro hsmall
    exact hnone ⟨f, hsmall⟩
  have hsum : (∑ f : F, (faces f).curvature) ≤ 0 := by
    calc
      (∑ f : F, (faces f).curvature) ≤ ∑ _f : F, (0 : ℚ) :=
        Finset.sum_le_sum (fun f _ => hnonpos_all f)
      _ = 0 := by simp
  linarith

/-- Combining the finite Gauss--Bonnet accounting with the local angle bounds
forces a face with at most three internal arcs. -/
theorem positive_curvature_forces_small_shell_of_accounting
    {F : Type*} [Fintype F] (faces : F → CurvatureFace)
    (a : DiskCurvatureAccounting faces) :
    ∃ f : F, (faces f).IsSmallShell :=
  positive_curvature_forces_small_shell faces a.total_curvature_eq_two

/-- Summing strict one-sixth bounds over a nonempty finite arc family gives a
strict total bound. -/
theorem six_mul_sum_lt_length_mul {pieces : List Nat} {perimeter : Nat}
    (hne : pieces ≠ []) (hpiece : ∀ p ∈ pieces, 6 * p < perimeter) :
    6 * pieces.sum < pieces.length * perimeter := by
  induction pieces with
  | nil => simp at hne
  | cons a rest ih =>
      have hhead : 6 * a < perimeter := hpiece a (by simp)
      have htail : ∀ p ∈ rest, 6 * p < perimeter := by
        intro p hp
        exact hpiece p (by simp [hp])
      by_cases hrest : rest = []
      · subst rest
        simpa using hhead
      · have htailBound := ih hrest htail
        simp only [List.sum_cons, List.length_cons]
        nlinarith [hhead, htailBound]

/-- In a shell with at most three internal arcs, strict C'(1/6) bounds make
the complementary exterior arc longer than all internal arcs combined. -/
theorem shell_exterior_longer_than_interior
    {perimeter exterior : Nat} {pieces : List Nat}
    (hperimeter : perimeter = exterior + pieces.sum)
    (hperimeter_pos : 0 < perimeter)
    (hcount : pieces.length ≤ 3)
    (hpieces : ∀ p ∈ pieces, 6 * p < perimeter) :
    pieces.sum < exterior := by
  by_cases hnil : pieces = []
  · subst pieces
    simp only [List.sum_nil, Nat.add_zero] at hperimeter
    rw [hperimeter] at hperimeter_pos
    simpa using hperimeter_pos
  · have hsum := six_mul_sum_lt_length_mul hnil hpieces
    have hlen : pieces.length * perimeter ≤ 3 * perimeter :=
      Nat.mul_le_mul_right perimeter hcount
    have hbound : 6 * pieces.sum < 3 * perimeter := lt_of_lt_of_le hsum hlen
    rw [hperimeter] at hbound
    omega

/-- Consequently, the exterior shell arc occupies more than half of the
relator boundary. -/
theorem shell_exterior_longer_than_half
    {perimeter exterior : Nat} {pieces : List Nat}
    (hperimeter : perimeter = exterior + pieces.sum)
    (hperimeter_pos : 0 < perimeter)
    (hcount : pieces.length ≤ 3)
    (hpieces : ∀ p ∈ pieces, 6 * p < perimeter) :
    perimeter < 2 * exterior := by
  have hlong := shell_exterior_longer_than_interior hperimeter hperimeter_pos
    hcount hpieces
  rw [hperimeter]
  omega

end GreendlingerDehn
