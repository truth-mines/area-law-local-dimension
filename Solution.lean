module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Main

/-!
# Solution module matching `Challenge.lean`

Repeats the exact audited definitions from `Challenge.lean` and proves all three headline theorems
by bridging `AreaLawLocalDimensionImpl.AreaLawLocalDimension.{exists_chain, exists_entropy_eq_sq,
no_subquadratic_area_law}` to the self-contained Mathlib-only specification.
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker

namespace AreaLawLocalDimension

/-- Computational basis of a finite spin system with on-site dimensions `d`. -/
abbrev SpinWord {ι : Type*} (d : ι → ℕ) := (i : ι) → Fin (d i)

/-- Computational basis of the tensor factors in a subset `X` of sites. -/
abbrev WordOn {ι : Type*} (d : ι → ℕ) (X : Finset ι) :=
  (i : {i // i ∈ X}) → Fin (d i.1)

/-- Computational basis of the tensor factors outside a subset `X` of sites. -/
abbrev WordOff {ι : Type*} (d : ι → ℕ) (X : Finset ι) :=
  (i : {i // i ∉ X}) → Fin (d i.1)

/-- Canonical equivalence splitting a spin basis word into its factors on `X` and outside `X`. -/
def splitSpinSites {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (X : Finset ι) :
    SpinWord d ≃ WordOn d X × WordOff d X :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) (fun i => Fin (d i))

/-- Exact tensor-factor support: `A` acts as `B ⊗ I` under `splitSpinSites d X`. -/
def SupportedOn {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (X : Finset ι) (A : Matrix (SpinWord d) (SpinWord d) ℂ) : Prop :=
  ∃ B : Matrix (WordOn d X) (WordOn d X) ℂ,
    A = Matrix.reindex (splitSpinSites d X).symm (splitSpinSites d X).symm
      (B ⊗ₖ (1 : Matrix (WordOff d X) (WordOff d X) ℂ))

/-- Index bound for the left endpoint of bond `b`. -/
theorem bondLeft_lt {m : ℕ} (b : Fin (m - 1)) : b.val < m := by omega

/-- Index bound for the right endpoint of bond `b`. -/
theorem bondRight_lt {m : ℕ} (b : Fin (m - 1)) : b.val + 1 < m := by omega

/-- The two sites of the nearest-neighbour bond between site `b` and site `b + 1`. -/
def bondSites {m : ℕ} (b : Fin (m - 1)) : Finset (Fin m) :=
  {⟨b.val, bondLeft_lt b⟩, ⟨b.val + 1, bondRight_lt b⟩}

/-- The first `k` sites of an `m`-site chain. -/
def firstSites (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun t => t.val < k

/-- Reduced density matrix `Tr_{Xᶜ}(|Ω⟩⟨Ω|)` on the sites in `X`. -/
def reducedDensityMatrix {m : ℕ} {d : Fin m → ℕ} (X : Finset (Fin m)) (Ω : SpinWord d → ℂ) :
    Matrix (WordOn d X) (WordOn d X) ℂ :=
  Matrix.of fun a₁ a₂ =>
    ∑ b : WordOff d X,
      Ω ((splitSpinSites d X).symm (a₁, b)) * star (Ω ((splitSpinSites d X).symm (a₂, b)))

/-- The reduced density matrix `Tr_{Xᶜ}(|Ω⟩⟨Ω|)` is Hermitian. -/
theorem isHermitian_reducedDensityMatrix {m : ℕ} {d : Fin m → ℕ} (X : Finset (Fin m))
    (Ω : SpinWord d → ℂ) : (reducedDensityMatrix X Ω).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a₁ a₂
  simp only [Matrix.conjTranspose_apply, reducedDensityMatrix, Matrix.of_apply, star_sum,
    star_mul', star_star]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Von Neumann entanglement entropy (in nats) of `Ω` between the sites in `X` and their complement,
defined as `∑ i, -λ_i log λ_i` over the eigenvalues `λ_i` of `reducedDensityMatrix X Ω`. -/
noncomputable def entanglementEntropy {m : ℕ} {d : Fin m → ℕ} (X : Finset (Fin m))
    (Ω : SpinWord d → ℂ) : ℝ :=
  ∑ i : WordOn d X, Real.negMulLog ((isHermitian_reducedDensityMatrix X Ω).eigenvalues i)

/-- A frustration-free nearest-neighbour chain of `m` sites with local dimensions `d`.
Each bond carries an orthogonal projection supported on its two endpoints; there is a unit ground
state annihilated by every bond term and unique up to scalars in the global ground space; and for
every subset `S` of bonds, every nonzero eigenvalue of `∑ b ∈ S, h b` is at least `γ`. -/
structure ProjectionChain {m : ℕ} (d : Fin m → ℕ) (γ : ℝ) where
  /-- The orthogonal projection on the bond between site `b` and site `b + 1`. -/
  h : Fin (m - 1) → Matrix (SpinWord d) (SpinWord d) ℂ
  supported : ∀ b, SupportedOn (bondSites b) (h b)
  isHermitian : ∀ b, (h b).IsHermitian
  idempotent : ∀ b, h b * h b = h b
  /-- The unique normalized ground state. -/
  ground : SpinWord d → ℂ
  norm_ground : ∑ x, ‖ground x‖ ^ 2 = 1
  h_ground : ∀ b, h b *ᵥ ground = 0
  unique : ∀ ψ : SpinWord d → ℂ, (∑ b, h b) *ᵥ ψ = 0 → ∃ z : ℂ, ψ = z • ground
  gap : ∀ (S : Finset (Fin (m - 1))) (μ : ℝ) (ψ : SpinWord d → ℂ), ψ ≠ 0 →
    (∑ b ∈ S, h b) *ᵥ ψ = (μ : ℂ) • ψ → μ = 0 ∨ γ ≤ μ

namespace ProjectionChain

/-- Entanglement entropy (in nats) of the ground state across the cut after the first `k` sites. -/
noncomputable def entropy {m : ℕ} {d : Fin m → ℕ} {γ : ℝ}
    (C : ProjectionChain d γ) (k : ℕ) : ℝ :=
  entanglementEntropy (firstSites m k) C.ground

end ProjectionChain

end AreaLawLocalDimension

end

namespace AreaLawLocalDimension

private def toChallengeChain {m : ℕ} {d : Fin m → ℕ} {γ : ℝ}
    (C : AreaLawLocalDimensionImpl.AreaLawLocalDimension.ProjectionChain d γ) :
    ProjectionChain d γ where
  h := C.h
  supported := C.supported
  isHermitian := C.isHermitian
  idempotent := C.idempotent
  ground := C.ground
  norm_ground := C.norm_ground
  h_ground := C.h_ground
  unique := C.unique
  gap := C.gap

private theorem toChallengeChain_entropy {m : ℕ} {d : Fin m → ℕ} {γ : ℝ}
    (C : AreaLawLocalDimensionImpl.AreaLawLocalDimension.ProjectionChain d γ) (k : ℕ) :
    (toChallengeChain C).entropy k = C.entropy k := by
  let X := firstSites m k
  let ρ := (AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum.DensityMatrix.pureVec
    (ψ := fun p => C.ground ((splitSpinSites d X).symm p))
    ((Equiv.sum_comp (splitSpinSites d X).symm
      fun x => ‖C.ground x‖ ^ 2).trans C.norm_ground)).marginalLeft
  have hmat : ρ.mat = reducedDensityMatrix X C.ground := by
    ext a₁ a₂
    rfl
  change entanglementEntropy X C.ground = ρ.vonNeumannEntropy
  rw [AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum.DensityMatrix.vonNeumannEntropy_eq_sum_negMulLog]
  unfold entanglementEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  generalize isHermitian_reducedDensityMatrix X C.ground = hA
  generalize ρ.isHermitian = hB
  cases hmat
  rfl

public theorem exists_chain (q : ℕ) [Fact q.Prime] (hq : 16 < q) {n : ℕ} (hn : 0 < n) :
    ∃ C : ProjectionChain (fun _ : Fin (2 * n) => q ^ (4 * n)) ((1 - 4 / √q) / 3),
      C.entropy n = (n : ℝ) ^ 2 * Real.log q := by
  obtain ⟨C, hC⟩ := AreaLawLocalDimensionImpl.AreaLawLocalDimension.exists_chain q hq hn
  exact ⟨toChallengeChain C, (toChallengeChain_entropy C n).trans hC⟩

public theorem exists_entropy_eq_sq {n : ℕ} (hn : 0 < n) :
    ∃ C : ProjectionChain (fun _ : Fin (2 * n) => 257 ^ (4 * n)) (1 / 4),
      C.entropy n = Real.log ((257 ^ (4 * n) : ℕ) : ℝ) ^ 2 / (16 * Real.log 257) := by
  obtain ⟨C, hC⟩ := AreaLawLocalDimensionImpl.AreaLawLocalDimension.exists_entropy_eq_sq hn
  exact ⟨toChallengeChain C, (toChallengeChain_entropy C n).trans hC⟩

public theorem no_subquadratic_area_law {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ (m d k : ℕ) (C : ProjectionChain (fun _ : Fin m => d) (1 / 4)),
      K * Real.log d ^ (2 - δ) < C.entropy k := by
  obtain ⟨m, d, k, C, hC⟩ :=
    AreaLawLocalDimensionImpl.AreaLawLocalDimension.no_subquadratic_area_law hδ K
  exact ⟨m, d, k, toChallengeChain C, by rwa [toChallengeChain_entropy]⟩

end AreaLawLocalDimension
