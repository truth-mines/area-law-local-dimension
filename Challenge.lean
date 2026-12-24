module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The constant in the one-dimensional area law is at least quadratic in `log d`

Self-contained Mathlib-only problem statement for the Palomar submission.

We consider a one-dimensional chain of `m` quantum spin sites with local Hilbert space dimensions
`d : Fin m → ℕ`, so the total computational basis is `SpinWord d := (i : ι) → Fin (d i)`. On each
nearest-neighbour bond `b : Fin (m - 1)` connecting site `b` and site `b + 1`, the local Hamiltonian
term `h b` is a Hermitian idempotent matrix (an orthogonal projection) supported strictly on the
two sites `{b, b + 1}` in the exact tensor-factor sense (`SupportedOn`).

A `ProjectionChain d γ` is frustration-free with a unique ground state `ground` (unit vector
annihilated by every `h b`, unique up to scalar multiples in `ker (∑ b, h b)`) and uniform subset
spectral gap at least `γ`: for every subset `S` of bonds, every nonzero eigenvalue `μ` of
`∑ b ∈ S, h b` satisfies `γ ≤ μ`. The entanglement entropy across the cut after the first `k` sites
is the von Neumann entropy `∑ i, -λ_i log λ_i` (in nats, using `Real.negMulLog`) of the reduced
density matrix obtained by tracing out the complementary sites.

Headline theorems:
* `AreaLawLocalDimension.exists_chain`: for every prime `q > 16` and every `n > 0`, there is a
  `ProjectionChain` on `2 * n` sites of uniform local dimension `q ^ (4 * n)` with uniform subset
  spectral gap at least `(1 - 4 / √q) / 3` and middle-cut entanglement entropy exactly
  `n ^ 2 * Real.log q`.
* `AreaLawLocalDimension.exists_entropy_eq_sq`: taking `q = 257` gives uniform subset gap at least
  `1 / 4` and middle-cut entropy `(Real.log d) ^ 2 / (16 * Real.log 257)` for `d = 257 ^ (4 * n)`.
* `AreaLawLocalDimension.no_subquadratic_area_law`: for every `δ > 0` and every `K : ℝ`, there is a
  chain of sites of uniform dimension `d` with uniform subset gap at least `1 / 4` whose ground
  state has entanglement entropy strictly larger than `K * Real.log d ^ (2 - δ)` across some cut.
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
theorem bondLeft_lt {m : ℕ} (b : Fin (m - 1)) : b.val < m :=
  Nat.lt_of_lt_of_le b.isLt (Nat.sub_le m 1)

/-- Index bound for the right endpoint of bond `b`. -/
theorem bondRight_lt {m : ℕ} (b : Fin (m - 1)) : b.val + 1 < m :=
  Nat.add_lt_of_lt_sub b.isLt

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

/-- For every prime `q > 16` and every `n > 0`, there is a frustration-free nearest-neighbour
projection chain on `2 * n` sites of uniform local dimension `q ^ (4 * n)`, with uniform subset
spectral gap at least `(1 - 4 / √q) / 3` and middle-cut entanglement entropy `n ^ 2 * log q`. -/
theorem exists_chain (q : ℕ) [Fact q.Prime] (hq : 16 < q) {n : ℕ} (hn : 0 < n) :
    ∃ C : ProjectionChain (fun _ : Fin (2 * n) => q ^ (4 * n)) ((1 - 4 / √q) / 3),
      C.entropy n = (n : ℝ) ^ 2 * Real.log q := by
  sorry

/-- For `q = 257`, the uniform subset spectral gap is at least `1 / 4` and the middle-cut entropy
equals `(log d) ^ 2 / (16 * log 257)` for uniform local dimension `d = 257 ^ (4 * n)`. -/
theorem exists_entropy_eq_sq {n : ℕ} (hn : 0 < n) :
    ∃ C : ProjectionChain (fun _ : Fin (2 * n) => 257 ^ (4 * n)) (1 / 4),
      C.entropy n = Real.log ((257 ^ (4 * n) : ℕ) : ℝ) ^ 2 / (16 * Real.log 257) := by
  sorry

/-- No bound of order `(log d) ^ (2 - δ)` holds for gapped frustration-free nearest-neighbour
projection chains with uniform subset spectral gap at least `1 / 4`. -/
theorem no_subquadratic_area_law {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ (m d k : ℕ) (C : ProjectionChain (fun _ : Fin m => d) (1 / 4)),
      K * Real.log d ^ (2 - δ) < C.entropy k := by
  sorry

end AreaLawLocalDimension
