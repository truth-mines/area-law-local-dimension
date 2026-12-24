module

public import AreaLawLocalDimensionImpl.Core.InformationTheory.Quantum.SchmidtDecomposition

/-!
# Entropy of a flat Schmidt spectrum

A bipartite vector that is a product of two weights on the pairs `(u, v)` with `A u = B v`, where
each weight has the same norm on all fibres of its label, has a flat Schmidt spectrum on as many
values as there are labels.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

open Core.InformationTheory.Quantum

/-- A state proportional to a projection has the entropy of its only nonzero eigenvalue. -/
theorem entropy_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) (κ : ℝ)
    (h : ρ.mat * ρ.mat = (κ : ℂ) • ρ.mat) : ρ.vonNeumannEntropy = -Real.log κ := by
  have hev : ∀ i, ρ.isHermitian.eigenvalues i = 0 ∨ ρ.isHermitian.eigenvalues i = κ := by
    intro i
    set l := ρ.isHermitian.eigenvalues i with hl
    set v := ρ.isHermitian.eigenvectorBasis i with hv
    have h1 : ρ.mat *ᵥ ⇑v = (l : ℂ) • ⇑v := by
      have := ρ.isHermitian.mulVec_eigenvectorBasis i
      rw [← hl, ← hv] at this
      rw [this]
      ext x
      simp
    have h2 : ((l : ℂ) * l) • ⇑v = ((κ : ℂ) * l) • ⇑v := by
      have h3 : (ρ.mat * ρ.mat) *ᵥ ⇑v = ((κ : ℂ) • ρ.mat) *ᵥ ⇑v := by rw [h]
      rwa [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, Matrix.smul_mulVec, h1,
        smul_smul] at h3
    have hne : ⇑v ≠ (0 : ι → ℂ) := by
      intro h0
      have h4 : v = 0 := by ext x; simpa using congrFun h0 x
      have h5 := ρ.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [← hv, h4, norm_zero] at h5
      exact zero_ne_one h5
    have h6 : (l : ℂ) * l = (κ : ℂ) * l := smul_left_injective ℂ hne h2
    have h7 : l * l = κ * l := by exact_mod_cast h6
    rcases eq_or_ne l 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_right_cancel₀ h0 h7)
  rw [ρ.vonNeumannEntropy_eq_sum_negMulLog]
  have h1 : ∀ i, Real.negMulLog (ρ.isHermitian.eigenvalues i) =
      -Real.log κ * ρ.isHermitian.eigenvalues i := by
    intro i
    rcases hev i with h0 | h0 <;> rw [h0, Real.negMulLog] <;> ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ρ.sum_eigenvalues_eq_one, mul_one]

variable {U V K : Type*} [Fintype U] [DecidableEq U] [Fintype V] [Fintype K] [DecidableEq K]

/-- **Entropy of a flat Schmidt spectrum.** -/
theorem entropy_flat {ψ : U × V → ℂ} (hψ : ∑ p, ‖ψ p‖ ^ 2 = 1) (A : U → K) (B : V → K)
    (α : U → ℂ) (β : V → ℂ) (c : ℂ)
    (h : ∀ u v, ψ (u, v) = if A u = B v then c * α u * β v else 0) (NL NR : ℝ)
    (hA : ∀ k, ∑ u with A u = k, ‖α u‖ ^ 2 = NL) (hB : ∀ k, ∑ v with B v = k, ‖β v‖ ^ 2 = NR) :
    (DensityMatrix.pureVec hψ).marginalLeft.vonNeumannEntropy = Real.log (Fintype.card K) := by
  set ρ := (DensityMatrix.pureVec hψ).marginalLeft with hρ
  have hsq : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set κ : ℝ := ‖c‖ ^ 2 * NR with hκ
  have hentry : ∀ u u', ρ.mat u u' = if A u = A u' then (κ : ℂ) * (α u * conj (α u')) else 0 := by
    intro u u'
    rw [hρ, DensityMatrix.marginalLeft_pureVec, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, coeffMatrix_apply, h]
    by_cases huu : A u = A u'
    · rw [ite_eq_left huu]
      have h1 : ∀ v, (if A u = B v then c * α u * β v else 0) *
          star (if A u' = B v then c * α u' * β v else 0) =
          if B v = A u then c * conj c * (α u * conj (α u')) * ((‖β v‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro v
        rw [← huu, ← hsq]
        by_cases hv : A u = B v
        · simp only [hv, ite_true, Complex.star_def, map_mul]
          ring
        · simp [hv, Ne.symm hv]
      rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.sum_filter, ← Finset.mul_sum,
        ← Complex.ofReal_sum, hB, hsq c, hκ]
      push_cast
      ring
    · rw [ite_eq_right huu]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : A u = B v
      · have : A u' ≠ B v := fun h' => huu (hv.trans h'.symm)
        simp [this]
      · simp [hv]
  have hsum : ∑ u, ‖α u‖ ^ 2 = Fintype.card K * NL := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := A), Finset.sum_congr rfl fun k _ => hA k,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htr : κ * (Fintype.card K * NL) = 1 := by
    have h1 := ρ.trace_one
    rw [Matrix.trace] at h1
    have h2 : ∀ u, Matrix.diag ρ.mat u = ((κ * ‖α u‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      rw [Matrix.diag_apply, hentry, ite_eq_left rfl, hsq]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun u _ => h2 u, ← Complex.ofReal_sum, ← Finset.mul_sum, hsum] at h1
    exact_mod_cast h1
  have hflat : κ * NL = (Fintype.card K : ℝ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← htr]; ring
  have hproj : ρ.mat * ρ.mat = (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) • ρ.mat := by
    ext u u'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hentry]
    by_cases huu : A u = A u'
    · rw [ite_eq_left huu]
      have h1 : ∀ x, (if A u = A x then (κ : ℂ) * (α u * conj (α x)) else 0) *
          (if A x = A u' then (κ : ℂ) * (α x * conj (α u')) else 0) =
          if A x = A u then (κ : ℂ) * κ * (α u * conj (α u')) * ((‖α x‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro x
        by_cases hx : A x = A u
        · rw [ite_eq_left hx.symm, ite_eq_left (hx.trans huu), ite_eq_left hx, ← hsq]
          ring
        · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx, zero_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_filter, ← Finset.mul_sum,
        ← Complex.ofReal_sum, hA, ← hflat]
      push_cast
      ring
    · rw [ite_eq_right huu, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : A u = A x
      · rw [ite_eq_right (fun h' => huu (hx.trans h')), mul_zero]
      · rw [ite_eq_right hx, zero_mul]
  rw [entropy_of_mul_self ρ _ hproj, Real.log_inv, neg_neg]

/-- An invariant weight has equal sums over the fibres of a map that intertwines invertible maps
with translations. -/
theorem sum_fiber_eq {X G : Type*} [Fintype X] [AddCommGroup G] [DecidableEq G] (F : X → G)
    (w : X → ℝ) (S : G → X → X) (hF : ∀ k x, F (S k x) = F x + k) (hw : ∀ k x, w (S k x) = w x)
    (hS : ∀ k x, S (-k) (S k x) = x) (k : G) : ∑ x with F x = k, w x = ∑ x with F x = 0, w x := by
  refine Finset.sum_nbij' (S (-k)) (S k) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_)
    (fun x _ => hS k x) fun x _ => (hw _ _).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hF, hx, add_neg_cancel]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hF, hx, zero_add]
  · have := hS (-k) x
    rwa [neg_neg] at this

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
