module

public import AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson.SpinSupport

/-!
# Frustration-free chains of projections

The definitions used in the statements of this package: chains with one projection per bond, a
unique ground state and a uniform gap, and the entanglement entropy of the ground state at a cut.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

open Core.InformationTheory.Quantum
open Core.OperatorTheory.ManyBody.LiebRobinson

variable {m : ℕ}

/-- The two sites of the bond between site `b` and site `b + 1`. -/
def bondSites (b : Fin (m - 1)) : Finset (Fin m) := {⟨b, by omega⟩, ⟨b + 1, by omega⟩}

/-- The first `k` sites of a chain. -/
def firstSites (m k : ℕ) : Finset (Fin m) := Finset.univ.filter fun t => t.val < k

/-- The entanglement entropy of a unit vector between the sites in `X` and the other sites. -/
noncomputable def entanglementEntropy {d : Fin m → ℕ} (X : Finset (Fin m))
    {Ω : SpinWord d → ℂ} (h : ∑ x, ‖Ω x‖ ^ 2 = 1) : ℝ :=
  (DensityMatrix.pureVec (ψ := fun p => Ω ((splitSpinSites d X).symm p))
    ((Equiv.sum_comp (splitSpinSites d X).symm fun x => ‖Ω x‖ ^ 2).trans h)).marginalLeft
    |>.vonNeumannEntropy

/-- A frustration-free nearest-neighbour chain of `m` sites with dimensions `d`.  The term on each
bond is an orthogonal projection acting on the two sites of the bond.  There is a unit vector
annihilated by every term, it is the only ground state up to scalars, and for every set of bonds
the nonzero eigenvalues of the sum of the terms on these bonds are at least `γ`. -/
structure ProjectionChain (d : Fin m → ℕ) (γ : ℝ) where
  /-- The term on the bond between site `b` and site `b + 1`. -/
  h : Fin (m - 1) → SpinOp d
  supported : ∀ b, SupportedOn (bondSites b) (h b)
  isHermitian : ∀ b, (h b).IsHermitian
  idempotent : ∀ b, h b * h b = h b
  /-- The ground state. -/
  ground : SpinWord d → ℂ
  norm_ground : ∑ x, ‖ground x‖ ^ 2 = 1
  h_ground : ∀ b, h b *ᵥ ground = 0
  unique : ∀ ψ : SpinWord d → ℂ, (∑ b, h b) *ᵥ ψ = 0 → ∃ z : ℂ, ψ = z • ground
  gap : ∀ (S : Finset (Fin (m - 1))) (μ : ℝ) (ψ : SpinWord d → ℂ), ψ ≠ 0 →
    (∑ b ∈ S, h b) *ᵥ ψ = (μ : ℂ) • ψ → μ = 0 ∨ γ ≤ μ

/-- The entanglement entropy of the ground state between the first `k` sites and the rest. -/
noncomputable def ProjectionChain.entropy {d : Fin m → ℕ} {γ : ℝ} (C : ProjectionChain d γ)
    (k : ℕ) : ℝ := entanglementEntropy (firstSites m k) C.norm_ground

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
