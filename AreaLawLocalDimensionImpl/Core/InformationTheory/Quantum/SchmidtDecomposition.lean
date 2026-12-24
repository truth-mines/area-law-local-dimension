module

public import Mathlib.Algebra.Polynomial.Roots
public import AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum.DensityAndPartialTrace

/-!
# Schmidt Decomposition and Entanglement Entropy of Pure Bipartite States

Shared formalization of the Schmidt decomposition under the `quantum-many-body-info`
Core track, building directly on `DensityAndPartialTrace.lean`:

- **Singular value decomposition** `Matrix.exists_svd`: every finite complex matrix
  `A : Matrix ι κ ℂ` factors as `A = W * diagonal s * Uᴴ` with `U` unitary,
  `s : κ → ℝ` nonnegative, `Wᴴ * W` the diagonal support projection of `s`, and
  `Aᴴ * A = U * diagonal (s ^ 2) * Uᴴ`. Mathlib's `LinearMap.singularValues` supplies
  singular values of a linear map between inner-product spaces, but no such matrix
  factorization and no bridge to the partial traces below; the factorization is proved
  here from Mathlib's Hermitian spectral theorem at the matrix interface used by
  `DensityMatrix`.
- **Schmidt decomposition** `exists_schmidt_decomposition` (Schmidt 1907;
  Nielsen–Chuang, *Quantum Computation and Quantum Information*, Theorem 2.5):
  every `ψ : ι × κ → ℂ` is `ψ (i, k) = ∑ j, s j * u j i * v j k` where the families
  `v j` are orthonormal and the families `u j` are orthonormal on the support of `s`
  (their Gram matrix is the diagonal support projection of `s`).
- The bipartite marginals of a pure state are the two Gram matrices of its
  coefficient matrix: `marginalLeft_pureVec` and `marginalRight_pureVec`.
- **Equal marginal spectra and entropies**: the two marginals of a pure bipartite
  state have the same nonzero eigenvalues with multiplicity
  (`filter_ne_zero_roots_marginalLeft_pureVec`, via Mathlib's rectangular
  characteristic-polynomial identity `Matrix.charpoly_mul_comm'`), and therefore
  the same von Neumann entropy (`vonNeumannEntropy_marginalLeft_pureVec`), so the
  entanglement entropy of a pure bipartite state is well defined.

## References

- Erhard Schmidt, *Zur Theorie der linearen und nichtlinearen Integralgleichungen*,
  Mathematische Annalen **63** (1907), 433–476.
- Michael A. Nielsen and Isaac L. Chuang, *Quantum Computation and Quantum
  Information*, Cambridge University Press (2010), Theorem 2.5 and §2.5.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum

/-! ## Singular value decomposition of a finite complex matrix -/

section SVD

open Matrix in
/-- **Singular value decomposition.** Every finite complex matrix `A` factors as
`A = W * diagonal s * Uᴴ`, where `U` is unitary, `s` is a nonnegative real family
(the singular values, indexed by the Gram eigenbasis), `Wᴴ * W` is the diagonal
support projection of `s` (so the columns of `W` indexed by `s j > 0` are
orthonormal and the remaining columns are zero in Gram norm), and the Gram matrix
satisfies `Aᴴ * A = U * diagonal (s ^ 2) * Uᴴ`, characterizing `s ^ 2` as the
eigenvalue family of `Aᴴ * A` in the `U` basis. -/
theorem Matrix.exists_svd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) :
    ∃ (W : Matrix ι κ ℂ) (U : Matrix κ κ ℂ) (s : κ → ℝ),
      U ∈ Matrix.unitaryGroup κ ℂ ∧ (∀ k, 0 ≤ s k) ∧
      Wᴴ * W = Matrix.diagonal (fun k => if s k = 0 then (0 : ℂ) else 1) ∧
      A = W * Matrix.diagonal (fun k => ((s k : ℝ) : ℂ)) * Uᴴ ∧
      Aᴴ * A = U * Matrix.diagonal (fun k => (((s k) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
  classical
  set H : Matrix κ κ ℂ := Aᴴ * A with hHdef
  have hH : H.IsHermitian := isHermitian_conjTranspose_mul_self A
  have hHpsd : H.PosSemidef := posSemidef_conjTranspose_mul_self A
  set U : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ) with hUdef
  have hU : U ∈ Matrix.unitaryGroup κ ℂ := hH.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  set d : κ → ℝ := hH.eigenvalues with hddef
  have hd : ∀ k, 0 ≤ d k := fun k => hHpsd.eigenvalues_nonneg k
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hstar : (star hH.eigenvectorUnitary : Matrix κ κ ℂ) = Uᴴ := rfl
    rw [hstar] at h
    exact h
  -- Singular values and the diagonal scaling matrices.
  set s : κ → ℝ := fun k => Real.sqrt (d k) with hsdef
  have hs : ∀ k, 0 ≤ s k := fun k => Real.sqrt_nonneg _
  have hs_sq : ∀ k, (s k) ^ 2 = d k := fun k => Real.sq_sqrt (hd k)
  have hs_eq_zero : ∀ k, s k = 0 ↔ d k = 0 := fun k =>
    ⟨fun h => by rw [← hs_sq k, h]; norm_num,
     fun h => by simp [s, h]⟩
  set S : Matrix κ κ ℂ := Matrix.diagonal (fun k => ((s k : ℝ) : ℂ)) with hSdef
  set Sinv : Matrix κ κ ℂ := Matrix.diagonal (fun k => (((s k)⁻¹ : ℝ) : ℂ)) with hSinvdef
  set P : Matrix κ κ ℂ := Matrix.diagonal (fun k => if s k = 0 then (0 : ℂ) else 1) with hPdef
  set Q : Matrix κ κ ℂ := Matrix.diagonal (fun k => if s k = 0 then (1 : ℂ) else 0) with hQdef
  have hSinvS : Sinv * S = P := by
    rw [hSinvdef, hSdef, Matrix.diagonal_mul_diagonal]
    ext k l
    by_cases hkl : k = l
    · subst hkl
      by_cases hk : s k = 0
      · simp [P, hk]
      · simp only [P, Matrix.diagonal_apply_eq, hk, ↓reduceIte]
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hk, Complex.ofReal_one]
    · simp [P, Matrix.diagonal, hkl]
  have hPQ : P + Q = 1 := by
    ext k l
    by_cases hkl : k = l
    · subst hkl
      by_cases hk : s k = 0 <;> simp [P, Q, hk]
    · simp [P, Q, Matrix.diagonal, hkl]
  have hstar_diag : ∀ v : κ → ℝ, (Matrix.diagonal (fun k => ((v k : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun k => ((v k : ℝ) : ℂ)) := by
    intro v
    ext k l
    by_cases hkl : k = l
    · subst hkl
      simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
    · have hlk : l ≠ k := Ne.symm hkl
      simp [Matrix.conjTranspose_apply, Matrix.diagonal, hkl, hlk]
  have hSinvH : Sinvᴴ = Sinv := hstar_diag _
  have hQH : Qᴴ = Q := by
    ext k l
    by_cases hkl : k = l
    · subst hkl
      by_cases hk : s k = 0 <;> simp [Q, Matrix.conjTranspose_apply, hk]
    · have hlk : l ≠ k := Ne.symm hkl
      simp [Q, Matrix.conjTranspose_apply, Matrix.diagonal, hkl, hlk]
  have hUHU : Uᴴ * H * U = Matrix.diagonal (RCLike.ofReal ∘ d) := by
    calc Uᴴ * H * U
        = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ d) * (Uᴴ * U) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ d) := by
          rw [hUU, one_mul, mul_one]
  -- The zero-support columns of `A * U` vanish.
  have hAUQ : A * U * Q = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    calc (A * U * Q)ᴴ * (A * U * Q)
        = Q * (Uᴴ * H * U) * Q := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQH, hHdef]
          simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (RCLike.ofReal ∘ d) * Q := by rw [hUHU]
      _ = 0 := by
          rw [hQdef, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext k l
          by_cases hkl : k = l
          · subst hkl
            simp only [Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.zero_apply]
            by_cases hk : s k = 0
            · simp [hk, (hs_eq_zero k).mp hk]
            · simp [hk]
          · simp [Matrix.diagonal, hkl]
  have hAUP : A * U * P = A * U := by
    calc A * U * P = A * U * P + A * U * Q := by rw [hAUQ, add_zero]
      _ = A * U * (P + Q) := by rw [Matrix.mul_add]
      _ = A * U := by rw [hPQ, Matrix.mul_one]
  -- Assemble the factorization with `W := A * U * Sinv`.
  refine ⟨A * U * Sinv, U, s, hU, hs, ?_, ?_, ?_⟩
  · calc (A * U * Sinv)ᴴ * (A * U * Sinv)
        = Sinv * (Uᴴ * H * U) * Sinv := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSinvH, hHdef]
          simp only [Matrix.mul_assoc]
      _ = Sinv * Matrix.diagonal (RCLike.ofReal ∘ d) * Sinv := by rw [hUHU]
      _ = P := by
          rw [hSinvdef, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext k l
          by_cases hkl : k = l
          · subst hkl
            by_cases hk : s k = 0
            · simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
              simp [P, hk, (hs_eq_zero k).mp hk]
            · have hreal : (s k)⁻¹ * d k * (s k)⁻¹ = 1 := by
                rw [← hs_sq k]
                field_simp
              simp only [P, Matrix.diagonal_apply_eq, hk, ↓reduceIte, Function.comp_apply]
              change (((s k)⁻¹ : ℝ) : ℂ) * (d k : ℂ) * (((s k)⁻¹ : ℝ) : ℂ) = 1
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal, Complex.ofReal_one]
          · simp [P, Matrix.diagonal, hkl]
  · calc A = A * U * P * Uᴴ := by
          rw [hAUP, Matrix.mul_assoc, hUU', Matrix.mul_one]
      _ = A * U * Sinv * S * Uᴴ := by
          rw [← hSinvS]
          simp only [Matrix.mul_assoc]
  · rw [hspec]
    congr 2
    ext k l
    by_cases hkl : k = l
    · subst hkl
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      change ((d k : ℝ) : ℂ) = (((s k) ^ 2 : ℝ) : ℂ)
      rw [hs_sq k]
    · simp [Matrix.diagonal, hkl]

end SVD

/-! ## Coefficient matrix and marginals of a pure bipartite state -/

section CoefficientMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coefficient matrix of a bipartite vector `ψ : ι × κ → ℂ`, with entries
`coeffMatrix ψ i k = ψ (i, k)`. -/
def coeffMatrix (ψ : ι × κ → ℂ) : Matrix ι κ ℂ :=
  Matrix.of fun i k => ψ (i, k)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem coeffMatrix_apply (ψ : ι × κ → ℂ) (i : ι) (k : κ) :
    coeffMatrix ψ i k = ψ (i, k) := rfl

/-- The left marginal of the pure bipartite state `|ψ⟩⟨ψ|` is the Gram matrix
`A Aᴴ` of its coefficient matrix. -/
theorem DensityMatrix.marginalLeft_pureVec {ψ : ι × κ → ℂ}
    (hψ : ∑ p : ι × κ, ‖ψ p‖ ^ 2 = 1) :
    (DensityMatrix.pureVec hψ).marginalLeft.mat =
      coeffMatrix ψ * (coeffMatrix ψ)ᴴ := by
  ext i₁ i₂
  simp only [DensityMatrix.marginalLeft, DensityMatrix.pureVec, partialTraceRight_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    coeffMatrix_apply]

/-- The right marginal of the pure bipartite state `|ψ⟩⟨ψ|` is the transpose of
the Gram matrix `Aᴴ A` of its coefficient matrix. -/
theorem DensityMatrix.marginalRight_pureVec {ψ : ι × κ → ℂ}
    (hψ : ∑ p : ι × κ, ‖ψ p‖ ^ 2 = 1) :
    (DensityMatrix.pureVec hψ).marginalRight.mat =
      ((coeffMatrix ψ)ᴴ * coeffMatrix ψ)ᵀ := by
  ext k₁ k₂
  simp only [DensityMatrix.marginalRight, DensityMatrix.pureVec, partialTraceLeft_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, coeffMatrix_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end CoefficientMatrix

/-! ## Schmidt decomposition of a bipartite vector -/

section Schmidt

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Schmidt decomposition** (Schmidt 1907; Nielsen–Chuang, Theorem 2.5).
Every bipartite vector `ψ : ι × κ → ℂ` admits a decomposition
`ψ (i, k) = ∑ j, s j * u j i * v j k` with nonnegative real Schmidt coefficients
`s j`, an orthonormal family `v : κ → κ → ℂ`, and a family `u : κ → ι → ℂ` whose
Gram matrix is the diagonal support projection of `s`: the `u j` with `s j > 0`
are orthonormal, and `u j` has Gram norm `0` when `s j = 0`. -/
theorem exists_schmidt_decomposition (ψ : ι × κ → ℂ) :
    ∃ (u : κ → ι → ℂ) (v : κ → κ → ℂ) (s : κ → ℝ),
      (∀ j, 0 ≤ s j) ∧
      (∀ j l, ∑ i, star (u j i) * u l i =
        if j = l then (if s j = 0 then (0 : ℂ) else 1) else 0) ∧
      (∀ j l, ∑ k, star (v j k) * v l k = if j = l then (1 : ℂ) else 0) ∧
      ∀ p : ι × κ, ψ p = ∑ j, ((s j : ℝ) : ℂ) * u j p.1 * v j p.2 := by
  obtain ⟨W, U, s, hU, hs, hW, hfac, -⟩ := Matrix.exists_svd (coeffMatrix ψ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  refine ⟨fun j i => W i j, fun j k => star (U k j), s, hs, ?_, ?_, ?_⟩
  · intro j l
    show (∑ i, star (W i j) * W i l) =
      if j = l then (if s j = 0 then (0 : ℂ) else 1) else 0
    have hsum : (∑ i, star (W i j) * W i l) = (Wᴴ * W) j l := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply]
    rw [hsum, hW]
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [Matrix.diagonal, hjl]
  · intro j l
    show (∑ k, star (star (U k j)) * star (U k l)) = if j = l then (1 : ℂ) else 0
    have h : (∑ k, star (star (U k j)) * star (U k l)) = (Uᴴ * U) l j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, star_star, mul_comm]
    rw [h, hUU]
    by_cases hjl : j = l
    · subst hjl; simp
    · have hlj : l ≠ j := Ne.symm hjl
      simp [hjl, hlj]
  · intro p
    obtain ⟨i, k⟩ := p
    show ψ (i, k) = ∑ j, ((s j : ℝ) : ℂ) * W i j * star (U k j)
    have h : coeffMatrix ψ i k =
        (W * Matrix.diagonal (fun k => ((s k : ℝ) : ℂ)) * Uᴴ) i k := by
      rw [hfac]
    rw [coeffMatrix_apply] at h
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    ring

end Schmidt

/-! ## Equal marginal spectra and entanglement entropy -/

section MarginalSpectra

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The von Neumann entropy of a density matrix is the sum of `Real.negMulLog`
over the roots (with multiplicity) of its characteristic polynomial. -/
theorem DensityMatrix.vonNeumannEntropy_eq_roots_sum (ρ : DensityMatrix ι) :
    ρ.vonNeumannEntropy =
      (ρ.mat.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
  rw [ρ.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    DensityMatrix.vonNeumannEntropy_eq_sum_negMulLog]
  exact Finset.sum_congr rfl fun i _ => by simp

private theorem roots_add_marginalLeft_pureVec {ψ : ι × κ → ℂ}
    (hψ : ∑ p : ι × κ, ‖ψ p‖ ^ 2 = 1) :
    (Fintype.card κ) • ({0} : Multiset ℂ) +
        (DensityMatrix.pureVec hψ).marginalLeft.mat.charpoly.roots =
      (Fintype.card ι) • ({0} : Multiset ℂ) +
        (DensityMatrix.pureVec hψ).marginalRight.mat.charpoly.roots := by
  have hchar := Matrix.charpoly_mul_comm' (coeffMatrix ψ) (coeffMatrix ψ)ᴴ
  have hne1 : (Polynomial.X ^ Fintype.card κ *
      (coeffMatrix ψ * (coeffMatrix ψ)ᴴ).charpoly) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hne2 : (Polynomial.X ^ Fintype.card ι *
      ((coeffMatrix ψ)ᴴ * coeffMatrix ψ).charpoly) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hroots := congrArg Polynomial.roots hchar
  rw [Polynomial.roots_mul hne1, Polynomial.roots_mul hne2, Polynomial.roots_X_pow,
    Polynomial.roots_X_pow] at hroots
  rw [DensityMatrix.marginalLeft_pureVec, DensityMatrix.marginalRight_pureVec,
    Matrix.charpoly_transpose]
  exact hroots

/-- The two marginals of a pure bipartite state have the same nonzero
eigenvalues with multiplicity: the nonzero roots of their characteristic
polynomials coincide as multisets. -/
theorem DensityMatrix.filter_ne_zero_roots_marginalLeft_pureVec {ψ : ι × κ → ℂ}
    (hψ : ∑ p : ι × κ, ‖ψ p‖ ^ 2 = 1) :
    ((DensityMatrix.pureVec hψ).marginalLeft.mat.charpoly.roots).filter (· ≠ 0) =
      ((DensityMatrix.pureVec hψ).marginalRight.mat.charpoly.roots).filter (· ≠ 0) := by
  have hf : ∀ n : ℕ, (Multiset.replicate n (0 : ℂ)).filter (· ≠ 0) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Multiset.replicate_succ, Multiset.filter_cons]; simp [ih]
  have h := congrArg (Multiset.filter (· ≠ 0)) (roots_add_marginalLeft_pureVec hψ)
  simp only [Multiset.filter_add, Multiset.nsmul_singleton] at h
  rw [hf, hf, zero_add, zero_add] at h
  exact h

/-- **Entanglement entropy of a pure bipartite state is well defined**: the two
marginals of the pure state `|ψ⟩⟨ψ|` have the same von Neumann entropy. -/
theorem DensityMatrix.vonNeumannEntropy_marginalLeft_pureVec {ψ : ι × κ → ℂ}
    (hψ : ∑ p : ι × κ, ‖ψ p‖ ^ 2 = 1) :
    (DensityMatrix.pureVec hψ).marginalLeft.vonNeumannEntropy =
      (DensityMatrix.pureVec hψ).marginalRight.vonNeumannEntropy := by
  have h := congrArg (fun t : Multiset ℂ => (t.map (fun z => Real.negMulLog z.re)).sum)
    (roots_add_marginalLeft_pureVec hψ)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.nsmul_singleton,
    Multiset.map_replicate, Multiset.sum_replicate] at h
  simpa [DensityMatrix.vonNeumannEntropy_eq_roots_sum] using h

end MarginalSpectra

end AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum
