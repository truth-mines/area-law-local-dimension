module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import AreaLawLocalDimensionImpl.Core.InformationTheory.FiniteEntropy
public import AreaLawLocalDimensionImpl.Core.LinearAlgebra.Unitary

/-!
# Finite-Dimensional Density Operators, Partial Trace, and von Neumann Entropy

Shared foundational definitions and theorems for finite-dimensional quantum states under the
`quantum-many-body-info` Core track:
- Hilbert–Schmidt inner-product positivity `hsInner_posSemidef_nonneg` (building on Mathlib's
  `CStarAlgebra.nonneg_iff_eq_star_mul_self` and `Matrix.PosSemidef.kronecker`);
- Bipartite partial traces `partialTraceRight` ($\operatorname{Tr}_B$) and `partialTraceLeft`
  ($\operatorname{Tr}_A$), their Hilbert–Schmidt adjoint identities against `A ⊗ₖ 1` and `1 ⊗ₖ B`,
  trace preservation, Kronecker action, `Matrix.PosSemidef` preservation, and preservation of positive
  definiteness under the right partial trace over a nonempty factor;
- Finite-dimensional `DensityMatrix ι`, non-vacuity witnesses (`pureVec`, `pureBasis`, `uniform`),
  unitary conjugation, tensor products, and bipartite marginals;
- Direct spectral bridge `DensityMatrix.spectrumLaw : InformationTheory.Law (Fin (Fintype.card ι))`
  to `AreaLawLocalDimensionImpl.Core.InformationTheory.FiniteEntropy`, yielding von Neumann entropy
  `vonNeumannEntropy`, nonnegativity, unitary invariance, purity vanishing characterization, and the
  sharp Gibbs maximum-entropy bound `vonNeumannEntropy_le_log_card`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum

/-- The `(a₁, a₂)`-block of a bipartite matrix `M : Matrix (α × ι) (α × ι) ℂ`. -/
def blockSlice {ι : Type*} {α : Type*} (M : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) : Matrix ι ι ℂ :=
  Matrix.of fun i₁ i₂ => M (a₁, i₁) (a₂, i₂)

@[simp]
theorem blockSlice_apply {ι : Type*} {α : Type*} (M : Matrix (α × ι) (α × ι) ℂ)
    (a₁ a₂ : α) (i₁ i₂ : ι) :
    blockSlice M a₁ a₂ i₁ i₂ = M (a₁, i₁) (a₂, i₂) := rfl

/-! ## Hilbert–Schmidt pairing on the positive-semidefinite cone -/

section PosSemidefHelpers

variable {ι : Type*} [Fintype ι]

/-- The Hilbert–Schmidt inner product of two positive-semidefinite matrices is real and nonnegative. -/
theorem hsInner_posSemidef_nonneg
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (hsInner A B).re ∧ (hsInner A B).im = 0 := by
  classical
  obtain ⟨RA, hRA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨RB, hRB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hEq : hsInner A B = (hsNormSq (RA * RBᴴ) : ℂ) := by
    rw [hRA, hRB, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    unfold hsInner
    have htr : ((RAᴴ * RA)ᴴ * (RBᴴ * RB)).trace = ((RA * RBᴴ)ᴴ * (RA * RBᴴ)).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (RAᴴ * RA * (RBᴴ * RB)).trace
          = ((RAᴴ * RA * RBᴴ) * RB).trace := by simp only [Matrix.mul_assoc]
        _ = (RB * (RAᴴ * RA * RBᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((RB * RAᴴ) * (RA * RBᴴ)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, ← hsInner, hsInner_self_eq_hsNormSq]
  have hRe : 0 ≤ (hsInner A B).re := by
    rw [hEq]
    simpa using hsNormSq_nonneg (RA * RBᴴ)
  exact ⟨hRe, hsInner_hermitian_im_eq_zero hA.isHermitian hB.isHermitian⟩

end PosSemidefHelpers

/-! ## Bipartite partial trace and Hilbert–Schmidt adjoint duality -/

section PartialTrace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Partial trace over the right subsystem `κ` ($\operatorname{Tr}_B : M_{\iota \times \kappa} \to M_\iota$). -/
def partialTraceRight (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i₁ i₂ => ∑ k : κ, M (i₁, k) (i₂, k)

/-- Partial trace over the left subsystem `ι` ($\operatorname{Tr}_A : M_{\iota \times \kappa} \to M_\kappa$). -/
def partialTraceLeft (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun k₁ k₂ => ∑ i : ι, M (i, k₁) (i, k₂)

omit [Fintype ι] in
@[simp]
theorem partialTraceRight_apply (M : Matrix (ι × κ) (ι × κ) ℂ) (i₁ i₂ : ι) :
    partialTraceRight M i₁ i₂ = ∑ k : κ, M (i₁, k) (i₂, k) := rfl

omit [Fintype κ] in
@[simp]
theorem partialTraceLeft_apply (M : Matrix (ι × κ) (ι × κ) ℂ) (k₁ k₂ : κ) :
    partialTraceLeft M k₁ k₂ = ∑ i : ι, M (i, k₁) (i, k₂) := rfl

omit [Fintype ι] in
@[simp]
theorem partialTraceRight_zero :
    partialTraceRight (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
  ext i₁ i₂
  simp

omit [Fintype κ] in
@[simp]
theorem partialTraceLeft_zero :
    partialTraceLeft (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
  ext k₁ k₂
  simp

omit [Fintype ι] in
theorem partialTraceRight_add (M N : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (M + N) = partialTraceRight M + partialTraceRight N := by
  ext i₁ i₂
  simp [Finset.sum_add_distrib]

omit [Fintype κ] in
theorem partialTraceLeft_add (M N : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (M + N) = partialTraceLeft M + partialTraceLeft N := by
  ext k₁ k₂
  simp [Finset.sum_add_distrib]

omit [Fintype ι] in
theorem partialTraceRight_smul (c : ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRight (c • M) = c • partialTraceRight M := by
  ext i₁ i₂
  simp [Finset.mul_sum]

omit [Fintype κ] in
theorem partialTraceLeft_smul (c : ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (c • M) = c • partialTraceLeft M := by
  ext k₁ k₂
  simp [Finset.mul_sum]

/-- `partialTraceRight` packaged as a `ℂ`-linear map. -/
def partialTraceRightLin : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' := partialTraceRight_smul

/-- `partialTraceLeft` packaged as a `ℂ`-linear map. -/
def partialTraceLeftLin : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun := partialTraceLeft
  map_add' := partialTraceLeft_add
  map_smul' := partialTraceLeft_smul

omit [Fintype ι] in
@[simp]
theorem partialTraceRightLin_apply (M : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceRightLin M = partialTraceRight M := rfl

omit [Fintype κ] in
@[simp]
theorem partialTraceLeftLin_apply (M : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeftLin M = partialTraceLeft M := rfl

@[simp]
theorem trace_partialTraceRight (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply, Fintype.sum_prod_type]

@[simp]
theorem trace_partialTraceLeft (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype ι] in
@[simp]
theorem partialTraceRight_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    partialTraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i₁ i₂
  simp only [partialTraceRight_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

omit [Fintype κ] in
@[simp]
theorem partialTraceLeft_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext k₁ k₂
  simp only [partialTraceLeft_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul, ← Finset.sum_mul]

/-- Hilbert–Schmidt adjoint duality: `⟨A, Tr_B(M)⟩_{HS} = ⟨A ⊗ I_B, M⟩_{HS}`. -/
theorem hsInner_partialTraceRight [DecidableEq κ]
    (A : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    hsInner A (partialTraceRight M) = hsInner (A ⊗ₖ (1 : Matrix κ κ ℂ)) M := by
  rw [hsInner_eq_sum, hsInner_eq_sum]
  simp only [partialTraceRight_apply, Finset.mul_sum, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.sum_eq_single k₁]
  · simp
  · intro k₂ _ hk₂
    simp [Ne.symm hk₂]
  · intro h
    exact (h (Finset.mem_univ k₁)).elim

/-- Hilbert–Schmidt adjoint duality: `⟨B, Tr_A(M)⟩_{HS} = ⟨I_A ⊗ B, M⟩_{HS}`. -/
theorem hsInner_partialTraceLeft [DecidableEq ι]
    (B : Matrix κ κ ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    hsInner B (partialTraceLeft M) = hsInner ((1 : Matrix ι ι ℂ) ⊗ₖ B) M := by
  rw [hsInner_eq_sum, hsInner_eq_sum]
  simp only [partialTraceLeft_apply, Finset.mul_sum, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  have hR :
      (∑ i₁ : ι, ∑ k₁ : κ, ∑ i₂ : ι, ∑ k₂ : κ,
        star ((if i₁ = i₂ then (1 : ℂ) else 0) * B k₁ k₂) * M (i₁, k₁) (i₂, k₂)) =
      ∑ i₁ : ι, ∑ k₁ : κ, ∑ k₂ : κ, star (B k₁ k₂) * M (i₁, k₁) (i₁, k₂) := by
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₂ _ hi₂
      simp [Ne.symm hi₂]
    · intro h
      exact (h (Finset.mem_univ i₁)).elim
  rw [hR]
  symm
  calc ∑ i₁ : ι, ∑ k₁ : κ, ∑ k₂ : κ, star (B k₁ k₂) * M (i₁, k₁) (i₁, k₂)
      = ∑ k₁ : κ, ∑ i₁ : ι, ∑ k₂ : κ, star (B k₁ k₂) * M (i₁, k₁) (i₁, k₂) := Finset.sum_comm
    _ = ∑ k₁ : κ, ∑ k₂ : κ, ∑ i₁ : ι, star (B k₁ k₂) * M (i₁, k₁) (i₁, k₂) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm

omit [Fintype ι] in
theorem partialTraceRight_conjTranspose (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRight M)ᴴ = partialTraceRight Mᴴ := by
  ext i₁ i₂
  simp [Matrix.conjTranspose_apply]

omit [Fintype κ] in
theorem partialTraceLeft_conjTranspose (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeft M)ᴴ = partialTraceLeft Mᴴ := by
  ext k₁ k₂
  simp [Matrix.conjTranspose_apply]

omit [Fintype ι] in
theorem isHermitian_partialTraceRight {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.IsHermitian) :
    (partialTraceRight M).IsHermitian := by
  rw [Matrix.IsHermitian, partialTraceRight_conjTranspose, hM.eq]

omit [Fintype κ] in
theorem isHermitian_partialTraceLeft {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.IsHermitian) :
    (partialTraceLeft M).IsHermitian := by
  rw [Matrix.IsHermitian, partialTraceLeft_conjTranspose, hM.eq]

private noncomputable def partialTraceRightSliceVec (x : ι → ℂ) (k : κ) (p : ι × κ) : ℂ := by
  classical
  exact if p.2 = k then x p.1 else 0

private theorem partialTraceRight_quadraticForm (M : Matrix (ι × κ) (ι × κ) ℂ) (x : ι → ℂ) :
    let xk := partialTraceRightSliceVec (κ := κ) x
    star x ⬝ᵥ (partialTraceRight M *ᵥ x) = ∑ k : κ, star (xk k) ⬝ᵥ (M *ᵥ xk k) := by
  classical
  intro xk
  have hterm : ∀ k : κ,
      star (xk k) ⬝ᵥ (M *ᵥ xk k) =
        ∑ i₁ : ι, star (x i₁) * (∑ i₂ : ι, M (i₁, k) (i₂, k) * x i₂) := by
    intro k
    change (∑ p : ι × κ, star (xk k p) * (∑ q : ι × κ, M p q * xk k q)) = _
    simp only [Fintype.sum_prod_type, xk, partialTraceRightSliceVec]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk']
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro k' _ hk'; simp [hk']
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hsum : star x ⬝ᵥ (partialTraceRight M *ᵥ x) = ∑ k : κ, star (xk k) ⬝ᵥ (M *ᵥ xk k) := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    change (∑ i₁ : ι, star (x i₁) * (∑ i₂ : ι, partialTraceRight M i₁ i₂ * x i₂)) = _
    simp only [partialTraceRight_apply]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_mul]
  exact hsum

/-- Partial trace over the right subsystem preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceRight {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_partialTraceRight hM.isHermitian)
    fun x => ?_
  let xk := partialTraceRightSliceVec (κ := κ) x
  rw [partialTraceRight_quadraticForm M x]
  exact Finset.sum_nonneg fun k _ => hM.dotProduct_mulVec_nonneg (xk k)

/-- Partial trace over a nonempty right subsystem preserves positive definiteness. -/
theorem posDef_partialTraceRight [Nonempty κ] {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.PosDef) :
    (partialTraceRight M).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_partialTraceRight hM.isHermitian)
    fun {x} hx => ?_
  let k₀ : κ := Classical.choice ‹Nonempty κ›
  let xk := partialTraceRightSliceVec (κ := κ) x
  have hx0 : xk k₀ ≠ 0 := by
    intro h0
    apply hx
    ext i
    have hi := congrFun h0 (i, k₀)
    simpa [xk, partialTraceRightSliceVec] using hi
  rw [partialTraceRight_quadraticForm M x]
  exact Finset.sum_pos' (fun k _ => hM.posSemidef.dotProduct_mulVec_nonneg (xk k))
    ⟨k₀, Finset.mem_univ _, hM.dotProduct_mulVec_pos hx0⟩

/-- Partial trace over the left subsystem preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceLeft {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.PosSemidef) :
    (partialTraceLeft M).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_partialTraceLeft hM.isHermitian)
    fun y => ?_
  let yi : ι → (ι × κ → ℂ) := fun i p => if p.1 = i then y p.2 else 0
  have hterm : ∀ i : ι,
      star (yi i) ⬝ᵥ (M *ᵥ yi i) =
        ∑ k₁ : κ, star (y k₁) * (∑ k₂ : κ, M (i, k₁) (i, k₂) * y k₂) := by
    intro i
    change (∑ p : ι × κ, star (yi i p) * (∑ q : ι × κ, M p q * yi i q)) = _
    simp only [Fintype.sum_prod_type, yi]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro i' _ hi'; simp [hi']
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hsum : star y ⬝ᵥ (partialTraceLeft M *ᵥ y) = ∑ i : ι, star (yi i) ⬝ᵥ (M *ᵥ yi i) := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    change (∑ k₁ : κ, star (y k₁) * (∑ k₂ : κ, partialTraceLeft M k₁ k₂ * y k₂)) = _
    simp only [partialTraceLeft_apply]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.sum_mul]
  rw [hsum]
  exact Finset.sum_nonneg fun i _ => hM.dotProduct_mulVec_nonneg (yi i)

end PartialTrace

/-! ## Finite-dimensional density operators and von Neumann spectral entropy -/

section DensityAndEntropy

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A finite-dimensional quantum state (density operator): a positive-semidefinite complex matrix
of unit trace. -/
structure DensityMatrix (ι : Type*) [Fintype ι] where
  mat : Matrix ι ι ℂ
  posSemidef : mat.PosSemidef
  trace_one : mat.trace = 1

namespace DensityMatrix

@[ext]
theorem ext {ρ σ : DensityMatrix ι} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; cases h; rfl

theorem isHermitian (ρ : DensityMatrix ι) : ρ.mat.IsHermitian :=
  ρ.posSemidef.isHermitian

/-- Pure quantum state `|ψ⟩⟨ψ|` associated with a unit vector `ψ : ι → ℂ` (`∑ i, ‖ψ i‖^2 = 1`). -/
def pureVec {ψ : ι → ℂ} (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) : DensityMatrix ι where
  mat := Matrix.vecMulVec ψ (star ψ)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hsum : (∑ i : ι, ψ i * star (ψ i)) = ∑ i : ι, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ => complex_mul_star_eq_norm_sq (ψ i)
    rw [hsum, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

theorem pureVec_mul_self {ψ : ι → ℂ} (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    (pureVec hψ).mat * (pureVec hψ).mat = (pureVec hψ).mat := by
  ext i j
  simp only [pureVec, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hnorm : ∑ k : ι, star (ψ k) * ψ k = 1 := by
    have h1 : (∑ k : ι, star (ψ k) * ψ k) = ∑ k : ι, ((‖ψ k‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun k _ => complex_star_mul_eq_norm_sq (ψ k)
    rw [h1, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  calc ∑ k : ι, ψ i * star (ψ k) * (ψ k * star (ψ j))
      = ψ i * (∑ k : ι, star (ψ k) * ψ k) * star (ψ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ψ i * star (ψ j) := by rw [hnorm, mul_one]

/-- Computational-basis pure state `|i₀⟩⟨i₀|`. -/
def pureBasis [DecidableEq ι] (i₀ : ι) : DensityMatrix ι :=
  pureVec (ψ := fun i => if i = i₀ then 1 else 0) (by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ i₀)).elim)

/-- Maximally mixed quantum state `I / |ι|` on a nonempty finite index type `ι`. -/
noncomputable def uniform (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    DensityMatrix ι where
  mat := ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)
  posSemidef := by
    have hEq :
        ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) =
          Matrix.diagonal fun _ : ι => (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal, hij]
    rw [hEq, Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
  trace_one := by
    simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_ne_zero]

/-- Unitary evolution `U ρ Uᴴ` of a density matrix. -/
def conjUnitary [DecidableEq ι] (ρ : DensityMatrix ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) : DensityMatrix ι where
  mat := U * ρ.mat * Uᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same U
  trace_one := by
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul, ρ.trace_one]

/-- Tensor (Kronecker) product `ρ ⊗ₖ σ` of two density matrices. -/
def kronecker (ρ : DensityMatrix ι) (σ : DensityMatrix κ) : DensityMatrix (ι × κ) where
  mat := ρ.mat ⊗ₖ σ.mat
  posSemidef := ρ.posSemidef.kronecker σ.posSemidef
  trace_one := by rw [Matrix.trace_kronecker, ρ.trace_one, σ.trace_one, mul_one]

/-- Left marginal state `Tr_B(ρ_{AB})` on subsystem `ι`. -/
def marginalLeft (ρ : DensityMatrix (ι × κ)) : DensityMatrix ι where
  mat := partialTraceRight ρ.mat
  posSemidef := posSemidef_partialTraceRight ρ.posSemidef
  trace_one := by rw [trace_partialTraceRight, ρ.trace_one]

/-- Right marginal state `Tr_A(ρ_{AB})` on subsystem `κ`. -/
def marginalRight (ρ : DensityMatrix (ι × κ)) : DensityMatrix κ where
  mat := partialTraceLeft ρ.mat
  posSemidef := posSemidef_partialTraceLeft ρ.posSemidef
  trace_one := by rw [trace_partialTraceLeft, ρ.trace_one]

@[simp]
theorem marginalLeft_kronecker (ρ : DensityMatrix ι) (σ : DensityMatrix κ) :
    (ρ.kronecker σ).marginalLeft = ρ := by
  ext i₁ i₂
  change partialTraceRight (ρ.mat ⊗ₖ σ.mat) i₁ i₂ = ρ.mat i₁ i₂
  rw [partialTraceRight_kronecker, σ.trace_one, one_smul]

@[simp]
theorem marginalRight_kronecker (ρ : DensityMatrix ι) (σ : DensityMatrix κ) :
    (ρ.kronecker σ).marginalRight = σ := by
  ext k₁ k₂
  change partialTraceLeft (ρ.mat ⊗ₖ σ.mat) k₁ k₂ = σ.mat k₁ k₂
  rw [partialTraceLeft_kronecker, ρ.trace_one, one_smul]

/-! ### Spectral probability law and von Neumann entropy (Target 2 track interface) -/

theorem sum_eigenvalues_eq_one [DecidableEq ι] (ρ : DensityMatrix ι) :
    ∑ i : ι, ρ.isHermitian.eigenvalues i = 1 := by
  have htr : ρ.mat.trace = ∑ i : ι, (ρ.isHermitian.eigenvalues i : ℂ) :=
    ρ.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.trace_one, ← Complex.ofReal_sum] at htr
  exact Complex.ofReal_injective htr.symm

theorem eigenvalues_nonneg [DecidableEq ι] (ρ : DensityMatrix ι) (i : ι) :
    0 ≤ ρ.isHermitian.eigenvalues i :=
  ρ.posSemidef.eigenvalues_nonneg i

theorem eigenvalues_le_one [DecidableEq ι] (ρ : DensityMatrix ι) (i : ι) :
    ρ.isHermitian.eigenvalues i ≤ 1 := by
  rw [← ρ.sum_eigenvalues_eq_one]
  exact Finset.single_le_sum (fun j _ => ρ.eigenvalues_nonneg j) (Finset.mem_univ i)

private theorem law_ext {Ω : Type} [Fintype Ω] {p q : InformationTheory.Law Ω}
    (h : p.w = q.w) : p = q := by
  cases p; cases q; cases h; rfl

theorem eigenvalues₀_nonneg [DecidableEq ι] (ρ : DensityMatrix ι)
    (k : Fin (Fintype.card ι)) :
    0 ≤ ρ.isHermitian.eigenvalues₀ k := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hk : ρ.isHermitian.eigenvalues (e k) = ρ.isHermitian.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [← hk]
  exact ρ.eigenvalues_nonneg (e k)

theorem sum_eigenvalues₀_eq_one [DecidableEq ι] (ρ : DensityMatrix ι) :
    ∑ k : Fin (Fintype.card ι), ρ.isHermitian.eigenvalues₀ k = 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hcomp :
      (∑ k : Fin (Fintype.card ι), ρ.isHermitian.eigenvalues₀ k) =
        ∑ k : Fin (Fintype.card ι), ρ.isHermitian.eigenvalues (e k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hcomp, Equiv.sum_comp e ρ.isHermitian.eigenvalues, ρ.sum_eigenvalues_eq_one]

/-- Ordered spectral probability distribution `InformationTheory.Law (Fin (Fintype.card ι))`
of a density matrix `ρ`, connecting quantum states directly to
`AreaLawLocalDimensionImpl.Core.InformationTheory.FiniteEntropy`. -/
noncomputable def spectrumLaw [DecidableEq ι] (ρ : DensityMatrix ι) :
    InformationTheory.Law (Fin (Fintype.card ι)) where
  w := ρ.isHermitian.eigenvalues₀
  nonneg := ρ.eigenvalues₀_nonneg
  total := ρ.sum_eigenvalues₀_eq_one

/-- von Neumann entropy `S(ρ) = -Tr(ρ log ρ)` in nats, defined as the Shannon entropy of
`ρ.spectrumLaw`. -/
noncomputable def vonNeumannEntropy [DecidableEq ι] (ρ : DensityMatrix ι) : ℝ :=
  ρ.spectrumLaw.entropy

theorem vonNeumannEntropy_eq_sum_negMulLog [DecidableEq ι] (ρ : DensityMatrix ι) :
    ρ.vonNeumannEntropy = ∑ i : ι, Real.negMulLog (ρ.isHermitian.eigenvalues i) := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  unfold vonNeumannEntropy InformationTheory.Law.entropy InformationTheory.Law.mean spectrumLaw
  rw [← Equiv.sum_comp e (fun i => Real.negMulLog (ρ.isHermitian.eigenvalues i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ρ.isHermitian.eigenvalues (e k) = ρ.isHermitian.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hk]
  simp [Real.negMulLog_def]

theorem vonNeumannEntropy_nonneg [DecidableEq ι] (ρ : DensityMatrix ι) :
    0 ≤ ρ.vonNeumannEntropy := by
  rw [vonNeumannEntropy_eq_sum_negMulLog]
  exact Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_le_one i)

/-- Unitary conjugation preserves the ordered eigenvalue law `spectrumLaw` identically. -/
theorem spectrumLaw_conjUnitary [DecidableEq ι] (ρ : DensityMatrix ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (ρ.conjUnitary U hU).spectrumLaw = ρ.spectrumLaw := by
  apply law_ext
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hchar : (U * ρ.mat * Uᴴ).charpoly = ρ.mat.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, one_mul]
  change (ρ.conjUnitary U hU).isHermitian.eigenvalues₀ = ρ.isHermitian.eigenvalues₀
  rw [← List.ofFn_inj, ← (ρ.conjUnitary U hU).isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← ρ.isHermitian.sort_roots_charpoly_eq_eigenvalues₀]
  change ((U * ρ.mat * Uᴴ).charpoly.roots.map RCLike.re).sort (· ≥ ·) = _
  rw [hchar]

/-- Unitary invariance of von Neumann entropy: `S(U ρ Uᴴ) = S(ρ)`. -/
@[simp]
theorem vonNeumannEntropy_conjUnitary [DecidableEq ι] (ρ : DensityMatrix ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (ρ.conjUnitary U hU).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  unfold vonNeumannEntropy
  rw [spectrumLaw_conjUnitary]

/-- Maximum-entropy bound: `S(ρ) ≤ log |ι|`, proved directly from `InformationTheory.Law.gibbs`. -/
theorem vonNeumannEntropy_le_log_card [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) :
    ρ.vonNeumannEntropy ≤ Real.log (Fintype.card ι) := by
  have hne : Nonempty (Fin (Fintype.card ι)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  let uLaw := @InformationTheory.Law.uniform (Fin (Fintype.card ι)) _ hne
  unfold vonNeumannEntropy
  have hpos : (0 : ℝ) < (Fintype.card (Fin (Fintype.card ι)) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (by rw [Fintype.card_fin]; exact Fintype.card_pos))
  have hgibbs : ρ.spectrumLaw.entropy ≤ ρ.spectrumLaw.mean (fun k => -Real.log (uLaw.w k)) :=
    ρ.spectrumLaw.gibbs uLaw.w uLaw.nonneg uLaw.total.le (fun _ _ => hpos)
  refine hgibbs.trans_eq ?_
  change ρ.spectrumLaw.mean
    (fun _ => -Real.log ((Fintype.card (Fin (Fintype.card ι)) : ℝ)⁻¹)) = _
  rw [InformationTheory.Law.const, Fintype.card_fin, Real.log_inv, neg_neg]

/-- The maximally mixed state `uniform ι` attains the maximum von Neumann entropy `log |ι|`. -/
@[simp]
theorem vonNeumannEntropy_uniform [DecidableEq ι] [Nonempty ι] :
    (uniform ι).vonNeumannEntropy = Real.log (Fintype.card ι) := by
  have hne : Nonempty (Fin (Fintype.card ι)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  have hchar : (uniform ι).mat.charpoly =
      (Matrix.diagonal fun _ : ι => (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ)).charpoly := by
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      change (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) i i = _
      simp
    · change (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) i j = _
      simp [Matrix.diagonal, hij]
  have hroots :
      (uniform ι).mat.charpoly.roots =
        Multiset.map (fun _ : ι => (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Polynomial.X_sub_C_ne_zero]
  have heig₀ : ∀ k : Fin (Fintype.card ι),
      (uniform ι).isHermitian.eigenvalues₀ k = (Fintype.card (Fin (Fintype.card ι)) : ℝ)⁻¹ := by
    intro k
    have hmem :
        ((uniform ι).isHermitian.eigenvalues₀ k : ℂ) ∈ (uniform ι).mat.charpoly.roots := by
      rw [(uniform ι).isHermitian.roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [hroots, Multiset.mem_map] at hmem
    rcases hmem with ⟨_, _, hEq⟩
    rw [Fintype.card_fin]
    exact Complex.ofReal_injective hEq.symm
  have hlaw : (uniform ι).spectrumLaw =
      @InformationTheory.Law.uniform (Fin (Fintype.card ι)) _ hne :=
    law_ext (funext heig₀)
  unfold vonNeumannEntropy
  rw [hlaw, @InformationTheory.Law.entropy_uniform (Fin (Fintype.card ι)) _ hne, Fintype.card_fin]

/-- Exact purity characterization of zero von Neumann entropy: `S(ρ) = 0 ↔ ρ² = ρ`. -/
theorem vonNeumannEntropy_eq_zero_iff_mul_self_eq [DecidableEq ι] (ρ : DensityMatrix ι) :
    ρ.vonNeumannEntropy = 0 ↔ ρ.mat * ρ.mat = ρ.mat := by
  rw [vonNeumannEntropy_eq_sum_negMulLog]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ Real.negMulLog (ρ.isHermitian.eigenvalues i) :=
    fun i _ => Real.negMulLog_nonneg (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_le_one i)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  have hterm : ∀ i : ι,
      Real.negMulLog (ρ.isHermitian.eigenvalues i) = 0 ↔
        ρ.isHermitian.eigenvalues i ^ 2 = ρ.isHermitian.eigenvalues i := by
    intro i
    have hx0 : 0 ≤ ρ.isHermitian.eigenvalues i := ρ.eigenvalues_nonneg i
    have hx1 : ρ.isHermitian.eigenvalues i ≤ 1 := ρ.eigenvalues_le_one i
    constructor
    · intro h
      rw [Real.negMulLog_def, mul_eq_zero, neg_eq_zero] at h
      rcases h with hx_zero | hlog
      · rw [hx_zero]; norm_num
      · rcases eq_or_lt_of_le hx0 with hx_zero | hxpos
        · rw [← hx_zero]; norm_num
        · rcases eq_or_lt_of_le hx1 with hx_one | hxlt1
          · rw [hx_one]; norm_num
          · exfalso
            exact (Real.log_neg hxpos hxlt1).ne hlog
    · intro hsq
      have h01 : ρ.isHermitian.eigenvalues i = 0 ∨ ρ.isHermitian.eigenvalues i = 1 := by
        have : ρ.isHermitian.eigenvalues i * (ρ.isHermitian.eigenvalues i - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h01 with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
  constructor
  · intro hall
    have hdiag :
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues) =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
        change ((ρ.isHermitian.eigenvalues i : ℝ) : ℂ) * ((ρ.isHermitian.eigenvalues i : ℝ) : ℂ) =
          ((ρ.isHermitian.eigenvalues i : ℝ) : ℂ)
        rw [← Complex.ofReal_mul, ← sq, (hterm i).mp (hall i (Finset.mem_univ i))]
      · simp [Matrix.diagonal, hij]
    have hspec := ρ.isHermitian.spectral_theorem
    conv_lhs => rw [hspec]
    conv_rhs => rw [hspec]
    rw [← map_mul, hdiag]
  · intro hidem i _
    rw [hterm]
    let U : Matrix ι ι ℂ := (ρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    have hUU : Uᴴ * U = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp ρ.isHermitian.eigenvectorUnitary.2
    have hspec := ρ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hstarU : (star ρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
    rw [hstarU] at hspec
    let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues)
    have hsq : U * (D * D) * Uᴴ = U * D * Uᴴ := by
      calc U * (D * D) * Uᴴ
          = U * D * (Uᴴ * U) * D * Uᴴ := by rw [hUU, mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * D * Uᴴ) * (U * D * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = ρ.mat * ρ.mat := by rw [← hspec]
        _ = ρ.mat := hidem
        _ = U * D * Uᴴ := hspec
    have hDD : D * D = D := by
      calc D * D = (Uᴴ * U) * (D * D) * (Uᴴ * U) := by rw [hUU, one_mul, mul_one]
        _ = Uᴴ * (U * (D * D) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (U * D * Uᴴ) * U := by rw [hsq]
        _ = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hUU, one_mul, mul_one]
    have hi := congrFun (congrFun hDD i) i
    rw [Matrix.diagonal_mul_diagonal] at hi
    simp only [D, Matrix.diagonal_apply_eq, Function.comp_apply] at hi
    change ((ρ.isHermitian.eigenvalues i : ℝ) : ℂ) * ((ρ.isHermitian.eigenvalues i : ℝ) : ℂ) =
      ((ρ.isHermitian.eigenvalues i : ℝ) : ℂ) at hi
    rw [← Complex.ofReal_mul, ← sq] at hi
    exact Complex.ofReal_injective hi

@[simp]
theorem vonNeumannEntropy_pureVec [DecidableEq ι] {ψ : ι → ℂ} (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    (pureVec hψ).vonNeumannEntropy = 0 :=
  (vonNeumannEntropy_eq_zero_iff_mul_self_eq (pureVec hψ)).mpr (pureVec_mul_self hψ)

@[simp]
theorem vonNeumannEntropy_pureBasis [DecidableEq ι] (i₀ : ι) :
    (pureBasis i₀).vonNeumannEntropy = 0 :=
  vonNeumannEntropy_pureVec _

end DensityMatrix

end DensityAndEntropy

end AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum
