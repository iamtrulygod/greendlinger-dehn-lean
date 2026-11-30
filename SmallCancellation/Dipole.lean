import Mathlib.Tactic.Group
import Mathlib.GroupTheory.PresentedGroup

/-!
# The algebraic core of the dipole lemma

In a minimum-area certificate `w = b₁ ⋯ bₙ` with `bₖ = gₖ rₖ gₖ⁻¹`, suppose two factors `bᵢ`, `bⱼ`
(`i < j`) have a matched pair of letters: the letter `x` of `bᵢ` cancels with the letter `x⁻¹` of
`bⱼ` in the free reduction of the literal boundary. Then the word strictly between them freely
reduces to `1`. If moreover the two faces are mirror images from that edge
(`bᵢ = A (x ρ) A⁻¹` and `bⱼ = A' (x⁻¹ ρ⁻¹) A'⁻¹`), the pair can be removed: `bᵢ · M · bⱼ = M`
for the product `M` of the factors in between. So the certificate has area `n - 2`, contradicting
minimality, and a shared arc of two faces can never start a mirror image: it is a piece.
-/

namespace GreendlingerDehn

/-- **Dipole cancellation.** If the part of the boundary between the matched letters reduces to
`1` (`ρ A⁻¹ M A' = 1`), then the two mirror-image factors around `M` can be deleted. -/
theorem dipole_cancel {G : Type*} [Group G] (A A' x ρ M : G)
    (h : ρ * A⁻¹ * M * A' = 1) :
    (A * (x * ρ) * A⁻¹) * M * (A' * (x⁻¹ * ρ⁻¹) * A'⁻¹) = M := by
  have hM : M = A * ρ⁻¹ * A'⁻¹ := by
    calc M = (ρ * A⁻¹)⁻¹ * (ρ * A⁻¹ * M * A') * A'⁻¹ := by group
      _ = A * ρ⁻¹ * A'⁻¹ := by rw [h]; group
  rw [hM]
  group

/-- The same statement for a product with a prefix and a suffix: removing the two mirror
factors does not change the product. -/
theorem dipole_cancel_product {G : Type*} [Group G] (L R A A' x ρ M : G)
    (h : ρ * A⁻¹ * M * A' = 1) :
    L * ((A * (x * ρ) * A⁻¹) * M * (A' * (x⁻¹ * ρ⁻¹) * A'⁻¹)) * R = L * M * R := by
  rw [dipole_cancel A A' x ρ M h]

end GreendlingerDehn
