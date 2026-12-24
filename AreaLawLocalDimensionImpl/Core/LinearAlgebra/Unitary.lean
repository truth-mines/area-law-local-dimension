module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

/-!
# Shared Unitary, Hermitian, and Matrix Exponential Helpers

Reusable lemmas for finite-dimensional complex unitary and Hermitian matrices:
- Frobenius (Hilbert–Schmidt) inner product `hsInner` and squared norm `hsNormSq`, with unitary
  invariance and Kronecker multiplicativity;
- Kronecker products preserve `Matrix.unitaryGroup` and `Matrix.IsHermitian`;
- the standard real-and-complex orthonormal basis `hermitianBasis n` of Hermitian `n × n`
  matrices, splitting into real symmetric (`i ≤ j`) and purely imaginary skew-symmetric (`i > j`)
  elements with completeness identity `∑ α, (E α)^2 = n • 1`;
- simultaneous real orthonormal diagonalization of two commuting real symmetric matrices;
- unitary spectral diagonalization `exp_smul_isHermitian_eq_conj_diagonal` of `exp (z • H)` for
  Hermitian `H` and smooth unitary curves `t ↦ W * exp (t • (I • B))`, with unitarity, continuity
  into `Matrix.unitaryGroup`, and exact entrywise first and second derivatives.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder

namespace AreaLawLocalDimensionImpl.Core

/-! ## Hilbert–Schmidt inner product and norm -/

section HilbertSchmidt

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Frobenius (Hilbert–Schmidt) inner product `tr(Aᴴ * B)` on `Matrix ι ι ℂ`. -/
def hsInner (A B : Matrix ι ι ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Squared Frobenius (Hilbert–Schmidt) norm `∑ i, ∑ j, ‖A i j‖ ^ 2` on `Matrix ι ι ℂ`. -/
noncomputable def hsNormSq (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Helper: `z * star z = (‖z‖ ^ 2 : ℂ)` for `z : ℂ`. -/
theorem complex_mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Helper: `star z * z = (‖z‖ ^ 2 : ℂ)` for `z : ℂ`. -/
theorem complex_star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_eq_norm_sq]

omit [DecidableEq ι] in
theorem hsInner_eq_sum (A B : Matrix ι ι ℂ) :
    hsInner A B = ∑ i, ∑ j, star (A i j) * B i j := by
  unfold hsInner
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem hsInner_self_eq_hsNormSq (A : Matrix ι ι ℂ) :
    hsInner A A = (hsNormSq A : ℂ) := by
  rw [hsInner_eq_sum, hsNormSq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [complex_star_mul_eq_norm_sq, Complex.ofReal_pow]

omit [DecidableEq ι] in
theorem hsNormSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem hsNormSq_eq_zero_iff (A : Matrix ι ι ℂ) : hsNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j', ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h i
        (Finset.mem_univ i)
    have hj : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl
    simp [hsNormSq]

omit [DecidableEq ι] in
theorem hsNormSq_pos_iff (A : Matrix ι ι ℂ) : 0 < hsNormSq A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h h0 => h.2 ((hsNormSq_eq_zero_iff A).mpr h0).symm,
    fun h => ⟨hsNormSq_nonneg A, fun h0 => h ((hsNormSq_eq_zero_iff A).mp h0.symm)⟩⟩

theorem hsInner_add_left (A₁ A₂ B : Matrix ι ι ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  simp [hsInner, Matrix.conjTranspose_add, add_mul, Matrix.trace_add]

theorem hsInner_add_right (A B₁ B₂ : Matrix ι ι ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp [hsInner, mul_add, Matrix.trace_add]

theorem hsInner_smul_left (c : ℂ) (A B : Matrix ι ι ℂ) :
    hsInner (c • A) B = star c * hsInner A B := by
  simp [hsInner, Matrix.conjTranspose_smul, Matrix.trace_smul, smul_eq_mul]

theorem hsInner_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp [hsInner, Matrix.trace_smul, smul_eq_mul]

theorem hsInner_sum_left {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    hsInner (∑ a ∈ s, f a) B = ∑ a ∈ s, hsInner (f a) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner]
  | insert a s ha ih => simp [Finset.sum_insert ha, hsInner_add_left, ih]

theorem hsInner_sum_right {α : Type*} (s : Finset α) (A : Matrix ι ι ℂ) (f : α → Matrix ι ι ℂ) :
    hsInner A (∑ a ∈ s, f a) = ∑ a ∈ s, hsInner A (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner]
  | insert a s ha ih => simp [Finset.sum_insert ha, hsInner_add_right, ih]

omit [DecidableEq ι] in
theorem hsInner_conj_symm (A B : Matrix ι ι ℂ) :
    star (hsInner A B) = hsInner B A := by
  simp only [hsInner_eq_sum, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq ι] in
theorem hsInner_hermitian_im_eq_zero {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hsInner A B).im = 0 := by
  have h1 : hsInner A B = hsInner B A := by
    unfold hsInner
    rw [hA.eq, hB.eq, Matrix.trace_mul_comm]
  have h2 : star (hsInner A B) = hsInner A B := by
    rw [hsInner_conj_symm, ← h1]
  have him : -(hsInner A B).im = (hsInner A B).im := by
    have := congrArg Complex.im h2
    simpa [Complex.star_def] using this
  linarith

theorem hsInner_mul_left_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A B : Matrix ι ι ℂ) :
    hsInner (U * A) (U * B) = hsInner A B := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  unfold hsInner
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U B, hUU, one_mul]

theorem hsNormSq_mul_left_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) :
    hsNormSq (U * A) = hsNormSq A := by
  have h := hsInner_mul_left_unitary hU A A
  rw [hsInner_self_eq_hsNormSq, hsInner_self_eq_hsNormSq] at h
  exact Complex.ofReal_injective h

theorem hsNormSq_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    hsNormSq U = Fintype.card ι := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have h1 : hsInner U U = (Fintype.card ι : ℂ) := by
    unfold hsInner
    rw [hUU, Matrix.trace_one]
  rw [hsInner_self_eq_hsNormSq] at h1
  exact Complex.ofReal_injective (by simpa using h1)

theorem unitary_row_normSq_sum {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hdiag := congrFun (congrFun hUU i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre : (∑ j, ((‖U i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    convert hdiag using 1
    refine Finset.sum_congr rfl fun j _ => (complex_mul_star_eq_norm_sq (U i j)).symm
  have : ((∑ j, ‖U i j‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by simpa using hre
  exact Complex.ofReal_injective (by simpa using this)

theorem unitary_col_normSq_sum {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hdiag := congrFun (congrFun hUU j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre : (∑ i, ((‖U i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    convert hdiag using 1
    refine Finset.sum_congr rfl fun i _ => (complex_star_mul_eq_norm_sq (U i j)).symm
  have : ((∑ i, ‖U i j‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by simpa using hre
  exact Complex.ofReal_injective (by simpa using this)

omit [DecidableEq ι] in
theorem hsNormSq_conjTranspose (A : Matrix ι ι ℂ) : hsNormSq Aᴴ = hsNormSq A := by
  unfold hsNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

omit [DecidableEq ι] in
theorem hsNormSq_smul (c : ℂ) (A : Matrix ι ι ℂ) : hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
  unfold hsNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply, mul_pow]

omit [DecidableEq ι] in
theorem hsNormSq_neg (A : Matrix ι ι ℂ) : hsNormSq (-A) = hsNormSq A := by
  rw [← neg_one_smul ℂ A, hsNormSq_smul]
  simp

theorem hsNormSq_mul_right_unitary (A : Matrix ι ι ℂ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    hsNormSq (A * U) = hsNormSq A := by
  have hUh : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [← hsNormSq_conjTranspose (A * U), Matrix.conjTranspose_mul,
    hsNormSq_mul_left_unitary hUh, hsNormSq_conjTranspose]

/-! ## Kronecker product lemmas -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem kronecker_conjTranspose (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.conjTranspose_apply, star_mul']

omit [DecidableEq ι] [DecidableEq κ] in
theorem kronecker_mul_kronecker (A C : Matrix ι ι ℂ) (B D : Matrix κ κ ℂ) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  ring

theorem kronecker_mem_unitaryGroup {U : Matrix ι ι ℂ} {H : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hH : H ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ H ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change (U ⊗ₖ H) * (U ⊗ₖ H)ᴴ = 1
  have hU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hH' : H * Hᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH
  rw [kronecker_conjTranspose, kronecker_mul_kronecker, hU', hH', Matrix.one_kronecker_one]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem isHermitian_kronecker {C : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (hC : C.IsHermitian) (hD : D.IsHermitian) :
    (C ⊗ₖ D).IsHermitian := by
  rw [Matrix.IsHermitian, kronecker_conjTranspose, hC.eq, hD.eq]

omit [DecidableEq ι] [DecidableEq κ] in
theorem hsInner_kronecker (A C : Matrix ι ι ℂ) (B D : Matrix κ κ ℂ) :
    hsInner (A ⊗ₖ B) (C ⊗ₖ D) = hsInner A C * hsInner B D := by
  simp only [hsInner_eq_sum, Fintype.sum_prod_type, Matrix.kronecker_apply, star_mul']
  calc ∑ i₁ : ι, ∑ i₂ : κ, ∑ j₁ : ι, ∑ j₂ : κ,
          star (A i₁ j₁) * star (B i₂ j₂) * (C i₁ j₁ * D i₂ j₂)
      = ∑ i₁ : ι, ∑ j₁ : ι, ∑ i₂ : κ, ∑ j₂ : κ,
          (star (A i₁ j₁) * C i₁ j₁) * (star (B i₂ j₂) * D i₂ j₂) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun j₂ _ => by ring
    _ = (∑ i₁ : ι, ∑ j₁ : ι, star (A i₁ j₁) * C i₁ j₁) *
          (∑ i₂ : κ, ∑ j₂ : κ, star (B i₂ j₂) * D i₂ j₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.mul_sum]

omit [DecidableEq ι] [DecidableEq κ] in
theorem hsNormSq_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    hsNormSq (A ⊗ₖ B) = hsNormSq A * hsNormSq B := by
  have h := hsInner_kronecker A A B B
  rw [hsInner_self_eq_hsNormSq, hsInner_self_eq_hsNormSq, hsInner_self_eq_hsNormSq,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

end HilbertSchmidt

/-! ## Unitary Hilbert–Schmidt defect and multi-link holonomy bounds -/

section UnitaryDefect

/-- For every unitary matrix `W ∈ U(N)`, `hsNormSq (W - 1) = 2 * ((N : ℝ) - W.trace.re)`. -/
theorem unitary_hsNormSq_sub_one_eq_two_mul_defect {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    hsNormSq (W - (1 : Matrix (Fin N) (Fin N) ℂ)) =
      2 * ((N : ℝ) - W.trace.re) := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hre : hsNormSq (W - 1) = (hsInner (W - 1) (W - 1)).re :=
    (congrArg Complex.re (hsInner_self_eq_hsNormSq (W - 1))).symm
  rw [hre]; unfold hsInner
  have hexp : (W - (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ * (W - 1) =
      (1 : Matrix (Fin N) (Fin N) ℂ) - W - Wᴴ + 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hWW]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_conjTranspose]
  simp [Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

/-- Unitary list-product defect Cauchy–Schwarz bound:
`hsNormSq (1 - W.prod) ≤ W.length * (W.map fun M => hsNormSq (1 - M)).sum`. -/
theorem unitary_hsNormSq_one_sub_listProd_le {N : ℕ} :
    ∀ (W : List (Matrix (Fin N) (Fin N) ℂ)),
      (∀ M ∈ W, M ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - W.prod) ≤
        (W.length : ℝ) * (W.map fun M =>
          hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - M)).sum
  | [], _ => by simp [hsNormSq]
  | M :: rest, hU => by
      have hrest : ∀ K ∈ rest, K ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun K hK => hU K (List.mem_cons_of_mem M hK)
      have hrest_prod : rest.prod ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        clear hU
        induction rest with
        | nil => simp
        | cons K tl ih =>
            rw [List.prod_cons]
            exact Submonoid.mul_mem _ (hrest K List.mem_cons_self)
              (ih fun J hJ => hrest J (List.mem_cons_of_mem K hJ))
      by_cases hlen0 : rest.length = 0
      · have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil; simp
      · have hlen_pos : (0 : ℝ) < (rest.length : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen0)
        have ih := unitary_hsNormSq_one_sub_listProd_le rest hrest
        rw [List.prod_cons, List.length_cons, List.map_cons, List.sum_cons]
        let A : Matrix (Fin N) (Fin N) ℂ := (1 - M) * rest.prod
        let B : Matrix (Fin N) (Fin N) ℂ := 1 - rest.prod
        have hsplit : (1 : Matrix (Fin N) (Fin N) ℂ) - M * rest.prod = A + B := by
          dsimp only [A, B]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
        have hA_norm : hsNormSq A = hsNormSq (1 - M) :=
          hsNormSq_mul_right_unitary (1 - M) hrest_prod
        have hw : hsNormSq (A + B) ≤
            (1 + (rest.length : ℝ)) * hsNormSq A +
              (1 + ((rest.length : ℝ))⁻¹) * hsNormSq B := by
          let c : ℝ := (rest.length : ℝ)
          have hc_pos : 0 < c := hlen_pos
          have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
          have hsc_ne : Real.sqrt c ≠ 0 := ne_of_gt hsc
          have hdiff_nn : 0 ≤ hsNormSq
              (((Real.sqrt c : ℝ) : ℂ) • A - (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • B) :=
            hsNormSq_nonneg _
          have hre : ∀ X : Matrix (Fin N) (Fin N) ℂ,
              hsNormSq X = (hsInner X X).re := fun X =>
            (congrArg Complex.re (hsInner_self_eq_hsNormSq X)).symm
          rw [hre] at hdiff_nn
          rw [hre (A + B), hre A, hre B]
          unfold hsInner at hdiff_nn ⊢
          rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
            Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
            Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_smul, smul_smul, smul_smul,
            Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
            Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul] at hdiff_nn
          simp only [← Complex.ofReal_mul, Complex.add_re, Complex.sub_re, smul_eq_mul,
            Complex.re_ofReal_mul] at hdiff_nn ⊢
          have hp1 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
          have hp2 : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 := mul_inv_cancel₀ hsc_ne
          have hp3 : (Real.sqrt c)⁻¹ * Real.sqrt c = 1 := inv_mul_cancel₀ hsc_ne
          have hp4 : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
            rw [← mul_inv, hp1]
          rw [hp1, hp2, hp3, hp4] at hdiff_nn
          dsimp only [c] at hdiff_nn
          linarith
        rw [← hsplit, hA_norm] at hw
        have hcoeff : (1 + ((rest.length : ℝ))⁻¹) * (rest.length : ℝ) =
            (rest.length : ℝ) + 1 := by
          field_simp [ne_of_gt hlen_pos]
        have h1 : (1 + ((rest.length : ℝ))⁻¹) * hsNormSq B ≤
            ((rest.length : ℝ) + 1) *
              (rest.map fun K => hsNormSq (1 - K)).sum := by
          calc
            (1 + ((rest.length : ℝ))⁻¹) * hsNormSq B
                ≤ (1 + ((rest.length : ℝ))⁻¹) *
                    ((rest.length : ℝ) *
                      (rest.map fun K => hsNormSq (1 - K)).sum) :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
            _ = ((1 + ((rest.length : ℝ))⁻¹) * (rest.length : ℝ)) *
                  (rest.map fun K => hsNormSq (1 - K)).sum := by ring
            _ = ((rest.length : ℝ) + 1) *
                  (rest.map fun K => hsNormSq (1 - K)).sum := by rw [hcoeff]
        dsimp only [B] at h1 hw
        have hcast : (((rest.length + 1 : ℕ) : ℝ)) = (rest.length : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith

/-- Four-link `SU(N)` holonomy defect bound when each of the 4 constituent links lies within
Hilbert–Schmidt squared distance `ρ_sq` of `1`:
`hsNormSq (U₁ * U₂ * U₃⁻¹ * U₄⁻¹ - 1) ≤ 16 * ρ_sq`. -/
theorem hsNormSq_fourLink_holonomy_sub_one_le {N : ℕ}
    {U₁ U₂ U₃ U₄ : Matrix.specialUnitaryGroup (Fin N) ℂ} {ρ_sq : ℝ}
    (h1 : hsNormSq (((U₁ : Matrix.specialUnitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq)
    (h2 : hsNormSq (((U₂ : Matrix.specialUnitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq)
    (h3 : hsNormSq (((U₃ : Matrix.specialUnitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq)
    (h4 : hsNormSq (((U₄ : Matrix.specialUnitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq) :
    hsNormSq ((((U₁ * U₂ * U₃⁻¹ * U₄⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ)) - 1) ≤ 16 * ρ_sq := by
  have hU_mem : ∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
      (U : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun U => (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have h_inv_dist : ∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
      hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) -
        (((U⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))) =
        hsNormSq ((U : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    intro U
    have hmul : (1 : Matrix (Fin N) (Fin N) ℂ) -
        (((U⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) =
        ((U : Matrix (Fin N) (Fin N) ℂ) - 1) *
          (((U⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      have hUU : (U : Matrix (Fin N) (Fin N) ℂ) *
          (((U⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) = 1 :=
        congrArg Subtype.val (mul_inv_cancel U)
      rw [hUU]
    rw [hmul]
    exact hsNormSq_mul_right_unitary _ (hU_mem U⁻¹)
  have h_rev : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      hsNormSq (1 - A) = hsNormSq (A - 1) := fun A => by
    have : (1 : Matrix (Fin N) (Fin N) ℂ) - A = -(A - 1) := by abel
    rw [this, hsNormSq_neg]
  let L : List (Matrix (Fin N) (Fin N) ℂ) :=
    [(U₁ : Matrix (Fin N) (Fin N) ℂ),
     (U₂ : Matrix (Fin N) (Fin N) ℂ),
     ((U₃⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ),
     ((U₄⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)]
  have hL_U : ∀ M ∈ L, M ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    intro M hM
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · exact hU_mem U₁
    · exact hU_mem U₂
    · exact hU_mem U₃⁻¹
    · exact hU_mem U₄⁻¹
  have hprod_eq : L.prod = (((U₁ * U₂ * U₃⁻¹ * U₄⁻¹ :
      Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) := by
    simp only [L, List.prod_cons, List.prod_nil, mul_one]
    push_cast
    simp [mul_assoc]
  have hlist := unitary_hsNormSq_one_sub_listProd_le L hL_U
  rw [hprod_eq, h_rev] at hlist
  simp only [L, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hlist
  rw [h_rev (U₁ : Matrix (Fin N) (Fin N) ℂ),
      h_rev (U₂ : Matrix (Fin N) (Fin N) ℂ),
      h_inv_dist U₃, h_inv_dist U₄] at hlist
  linarith

end UnitaryDefect

/-! ## Standard orthonormal Hermitian basis -/

section HermitianBasis

/-- Standard Hilbert–Schmidt orthonormal basis of Hermitian `n × n` matrices:
- `p = q`: diagonal matrix unit `e_{pp}`;
- `p < q`: real symmetric `(e_{pq} + e_{qp}) / √2`;
- `p > q`: purely imaginary skew-symmetric `i (e_{qp} - e_{pq}) / √2`. -/
noncomputable def hermitianBasis (n : ℕ) (α : Fin n × Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s =>
    if α.1 = α.2 then
      if r = α.1 ∧ s = α.1 then 1 else 0
    else if α.1 < α.2 then
      if (r = α.1 ∧ s = α.2) ∨ (r = α.2 ∧ s = α.1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    else
      if r = α.2 ∧ s = α.1 then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else if r = α.1 ∧ s = α.2 then -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      else 0

private lemma inv_sqrt_two_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma star_inv_sqrt_two : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

theorem hermitianBasis_isHermitian (n : ℕ) (α : Fin n × Fin n) :
    (hermitianBasis n α).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, hermitianBasis, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
    simp_all
  all_goals omega

theorem hermitianBasis_im_eq_zero_of_le (n : ℕ) {α : Fin n × Fin n} (h : α.1 ≤ α.2)
    (r s : Fin n) :
    (hermitianBasis n α r s).im = 0 := by
  simp only [hermitianBasis, Matrix.of_apply]
  by_cases heq : α.1 = α.2
  · simp only [heq, ↓reduceIte]
    split_ifs <;> simp
  · have hlt : α.1 < α.2 := lt_of_le_of_ne h heq
    simp only [heq, ↓reduceIte, hlt]
    split_ifs <;> simp [← Complex.ofReal_inv]

theorem hermitianBasis_re_eq_zero_of_gt (n : ℕ) {α : Fin n × Fin n} (h : α.2 < α.1)
    (r s : Fin n) :
    (hermitianBasis n α r s).re = 0 := by
  have hne : α.1 ≠ α.2 := ne_of_gt h
  have hnotlt : ¬ α.1 < α.2 := not_lt_of_gt h
  simp only [hermitianBasis, Matrix.of_apply, hne, ↓reduceIte, hnotlt]
  split_ifs <;> simp [← Complex.ofReal_inv]

theorem hsInner_hermitianBasis_eq (n : ℕ) (α : Fin n × Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    hsInner (hermitianBasis n α) M =
      if α.1 = α.2 then M α.1 α.1
      else if α.1 < α.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (M α.1 α.2 + M α.2 α.1)
      else -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (M α.2 α.1 - M α.1 α.2) := by
  rw [hsInner_eq_sum]
  rcases lt_trichotomy α.1 α.2 with hlt | heq | hgt
  · have hne : α.1 ≠ α.2 := ne_of_lt hlt
    simp only [hermitianBasis, Matrix.of_apply, hne, ↓reduceIte, hlt]
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n,
          star (if (i = α.1 ∧ j = α.2) ∨ (i = α.2 ∧ j = α.1)
            then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) * M i j) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M α.1 α.2 + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M α.2 α.1 := by
      have hrow : ∀ i : Fin n,
          (∑ j : Fin n,
            star (if (i = α.1 ∧ j = α.2) ∨ (i = α.2 ∧ j = α.1)
              then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) * M i j) =
          (if i = α.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M α.1 α.2 else 0) +
          (if i = α.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * M α.2 α.1 else 0) := by
        intro i
        by_cases hi1 : i = α.1
        · subst hi1
          simp only [hne, false_and, or_false, true_and, ↓reduceIte, add_zero]
          rw [Finset.sum_eq_single α.2]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · by_cases hi2 : i = α.2
          · subst hi2
            simp only [hi1, false_and, true_and, ↓reduceIte, zero_add, false_or]
            rw [Finset.sum_eq_single α.1]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [hi1, hi2]
      simp_rw [hrow]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]; ring
  · simp only [hermitianBasis, Matrix.of_apply, heq, ↓reduceIte]
    rw [Finset.sum_eq_single α.2]
    · rw [Finset.sum_eq_single α.2]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hne : α.1 ≠ α.2 := ne_of_gt hgt
    have hnotlt : ¬ α.1 < α.2 := not_lt_of_gt hgt
    simp only [hermitianBasis, Matrix.of_apply, hne, ↓reduceIte, hnotlt]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n,
          star (if i = α.2 ∧ j = α.1 then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            else if i = α.1 ∧ j = α.2 then -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
            else 0) * M i j) =
        (if i = α.2 then -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M α.2 α.1 else 0) +
        (if i = α.1 then (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * M α.1 α.2 else 0) := by
      intro i
      by_cases hi2 : i = α.2
      · subst hi2
        have hne' : α.2 ≠ α.1 := hne.symm
        simp only [hne', false_and, ↓reduceIte, true_and, add_zero]
        rw [Finset.sum_eq_single α.1]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hi1 : i = α.1
        · subst hi1
          simp only [hi2, false_and, ↓reduceIte, true_and, zero_add]
          rw [Finset.sum_eq_single α.2]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp [hi1, hi2]
    simp_rw [hrow]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

theorem hsInner_hermitianBasis (n : ℕ) (α β : Fin n × Fin n) :
    hsInner (hermitianBasis n α) (hermitianBasis n β) = if α = β then 1 else 0 := by
  rw [hsInner_hermitianBasis_eq]
  rcases α with ⟨a₁, a₂⟩
  rcases β with ⟨b₁, b₂⟩
  simp only [hermitianBasis, Matrix.of_apply, Prod.mk.injEq]
  rcases lt_trichotomy a₁ a₂ with ha_lt | rfl | ha_gt <;>
    rcases lt_trichotomy b₁ b₂ with hb_lt | rfl | hb_gt
  · have hne_a : a₁ ≠ a₂ := ne_of_lt ha_lt
    have hne_b : b₁ ≠ b₂ := ne_of_lt hb_lt
    simp only [hne_a, hne_b, ↓reduceIte, ha_lt, hb_lt]
    by_cases h1 : a₁ = b₁ ∧ a₂ = b₂
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, true_or, or_true, ↓reduceIte]
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
          = 2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [inv_sqrt_two_sq]; norm_num
    · have h2 : ¬ (a₁ = b₂ ∧ a₂ = b₁) := fun ⟨h12, h21⟩ => by omega
      have h3 : ¬ (a₂ = b₁ ∧ a₁ = b₂) := fun ⟨h12, h21⟩ => by omega
      have h4 : ¬ (a₂ = b₂ ∧ a₁ = b₁) := fun ⟨h12, h21⟩ => h1 ⟨h21, h12⟩
      simp [h1, h2, h3, h4]
  · have hne_a : a₁ ≠ a₂ := ne_of_lt ha_lt
    have hne_pair : ¬ (a₁ = b₁ ∧ a₂ = b₁) := fun ⟨h1, h2⟩ => hne_a (h1.trans h2.symm)
    have hne_pair2 : ¬ (a₂ = b₁ ∧ a₁ = b₁) := fun ⟨h1, h2⟩ => hne_a (h2.trans h1.symm)
    simp [hne_a, ha_lt, hne_pair, hne_pair2]
  · have hne_a : a₁ ≠ a₂ := ne_of_lt ha_lt
    have hne_b : b₁ ≠ b₂ := ne_of_gt hb_gt
    have hnot_b : ¬ b₁ < b₂ := not_lt_of_gt hb_gt
    have hne_pair : ¬ (a₁ = b₁ ∧ a₂ = b₂) := fun ⟨h1, h2⟩ => by omega
    simp only [hne_a, hne_b, hnot_b, ↓reduceIte, ha_lt, hne_pair]
    by_cases hswap : a₁ = b₂ ∧ a₂ = b₁
    · rcases hswap with ⟨rfl, rfl⟩
      simp [hne_a, hne_a.symm]
    · have hswap2 : ¬ (a₂ = b₂ ∧ a₁ = b₁) := fun ⟨h1, h2⟩ => by omega
      have hswap3 : ¬ (a₂ = b₁ ∧ a₁ = b₂) := fun ⟨h1, h2⟩ => hswap ⟨h2, h1⟩
      simp [hswap, hswap2, hswap3]
  · have hne_b : b₁ ≠ b₂ := ne_of_lt hb_lt
    have hne_pair : ¬ (a₁ = b₁ ∧ a₁ = b₂) := fun ⟨h1, h2⟩ => hne_b (h1.symm.trans h2)
    have hne_pair2 : ¬ (a₁ = b₂ ∧ a₁ = b₁) := fun ⟨h1, h2⟩ => hne_b (h2.symm.trans h1)
    simp [hne_b, hb_lt, hne_pair, hne_pair2]
  · simp only [↓reduceIte, and_self]
  · have hne_b : b₁ ≠ b₂ := ne_of_gt hb_gt
    have hnot_b : ¬ b₁ < b₂ := not_lt_of_gt hb_gt
    have hne_pair : ¬ (a₁ = b₁ ∧ a₁ = b₂) := fun ⟨h1, h2⟩ => hne_b (h1.symm.trans h2)
    have hne_pair2 : ¬ (a₁ = b₂ ∧ a₁ = b₁) := fun ⟨h1, h2⟩ => hne_b (h2.symm.trans h1)
    simp [hne_b, hnot_b, hne_pair, hne_pair2]
  · have hne_a : a₁ ≠ a₂ := ne_of_gt ha_gt
    have hnot_a : ¬ a₁ < a₂ := not_lt_of_gt ha_gt
    have hne_b : b₁ ≠ b₂ := ne_of_lt hb_lt
    have hne_pair : ¬ (a₁ = b₁ ∧ a₂ = b₂) := fun ⟨h1, h2⟩ => by omega
    simp only [hne_a, hnot_a, hne_b, ↓reduceIte, hb_lt, hne_pair]
    by_cases hswap : a₂ = b₁ ∧ a₁ = b₂
    · rcases hswap with ⟨rfl, rfl⟩
      simp [hne_a, hne_a.symm]
    · have hswap2 : ¬ (a₂ = b₂ ∧ a₁ = b₁) := fun ⟨h1, h2⟩ => by omega
      have hswap3 : ¬ (a₁ = b₂ ∧ a₂ = b₁) := fun ⟨h1, h2⟩ => hswap ⟨h2, h1⟩
      simp [hswap, hswap2, hswap3]
  · have hne_a : a₁ ≠ a₂ := ne_of_gt ha_gt
    have hnot_a : ¬ a₁ < a₂ := not_lt_of_gt ha_gt
    have hne_pair : ¬ (a₁ = b₁ ∧ a₂ = b₁) := fun ⟨h1, h2⟩ => hne_a (h1.trans h2.symm)
    have hne_pair2 : ¬ (a₂ = b₁ ∧ a₁ = b₁) := fun ⟨h1, h2⟩ => hne_a (h2.trans h1.symm)
    simp [hne_a, hnot_a, hne_pair, hne_pair2]
  · have hne_a : a₁ ≠ a₂ := ne_of_gt ha_gt
    have hnot_a : ¬ a₁ < a₂ := not_lt_of_gt ha_gt
    have hne_b : b₁ ≠ b₂ := ne_of_gt hb_gt
    have hnot_b : ¬ b₁ < b₂ := not_lt_of_gt hb_gt
    simp only [hne_a, hnot_a, hne_b, hnot_b, ↓reduceIte]
    by_cases h1 : a₁ = b₁ ∧ a₂ = b₂
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hne_a, hne_a.symm]
      calc -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ - -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
          = -(2 * Complex.I ^ 2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2) := by ring
        _ = 1 := by rw [Complex.I_sq, inv_sqrt_two_sq]; norm_num
    · have h2 : ¬ (a₂ = b₂ ∧ a₁ = b₁) := fun ⟨h12, h21⟩ => h1 ⟨h21, h12⟩
      have h3 : ¬ (a₂ = b₁ ∧ a₁ = b₂) := fun ⟨h12, h21⟩ => by omega
      have h4 : ¬ (a₁ = b₂ ∧ a₂ = b₁) := fun ⟨h12, h21⟩ => by omega
      simp [h1, h2, h3, h4]

private lemma hermitianBasis_apply_eq_zero_of_ne {n : ℕ} {a b r s : Fin n}
    (h1 : (a, b) ≠ (r, s)) (h2 : (a, b) ≠ (s, r)) :
    hermitianBasis n (a, b) r s = 0 := by
  simp only [hermitianBasis, Matrix.of_apply]
  split_ifs with heq hdiag hlt hsym hskew1 hskew2
  · exfalso; exact h1 (Prod.ext hdiag.1.symm (heq.symm.trans hdiag.2.symm))
  · rfl
  · exfalso
    rcases hsym with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · exact h1 (Prod.ext hr.symm hs.symm)
    · exact h2 (Prod.ext hs.symm hr.symm)
  · rfl
  · exfalso; exact h2 (Prod.ext hskew1.2.symm hskew1.1.symm)
  · exfalso; exact h1 (Prod.ext hskew2.1.symm hskew2.2.symm)
  · rfl

theorem hermitianBasis_expand (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    M = ∑ α : Fin n × Fin n, hsInner (hermitianBasis n α) M • hermitianBasis n α := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have hne : r ≠ s := ne_of_lt hlt
    have hterm : ∀ α : Fin n × Fin n,
        hsInner (hermitianBasis n α) M * hermitianBasis n α r s =
          (if α = (r, s) then (2 : ℂ)⁻¹ * (M r s + M s r) else 0) +
          (if α = (s, r) then (2 : ℂ)⁻¹ * (M r s - M s r) else 0) := by
      rintro ⟨a, b⟩
      by_cases h1 : (a, b) = (r, s)
      · have ha : a = r := (Prod.mk.inj h1).1
        have hb : b = s := (Prod.mk.inj h1).2
        subst ha hb
        have hsr : (a, b) ≠ (b, a) := fun h => hne (Prod.mk.inj h).1
        rw [hsInner_hermitianBasis_eq]
        simp only [↓reduceIte, hsr, add_zero, hne, hlt, hermitianBasis, Matrix.of_apply, and_self,
          true_or]
        calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (M a b + M b a) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * (M a b + M b a) := by ring
          _ = (2 : ℂ)⁻¹ * (M a b + M b a) := by rw [inv_sqrt_two_sq]
      · by_cases h2 : (a, b) = (s, r)
        · have ha : a = s := (Prod.mk.inj h2).1
          have hb : b = r := (Prod.mk.inj h2).2
          subst ha hb
          have hnotlt : ¬ a < b := not_lt_of_gt hlt
          rw [hsInner_hermitianBasis_eq]
          simp only [h1, ↓reduceIte, zero_add, hne.symm, hnotlt, hermitianBasis, Matrix.of_apply,
            and_self]
          calc -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (M b a - M a b) *
                (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
              = -(Complex.I ^ 2) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * (M b a - M a b) := by ring
            _ = (2 : ℂ)⁻¹ * (M b a - M a b) := by rw [Complex.I_sq, inv_sqrt_two_sq]; ring
        · simp only [h1, h2, ↓reduceIte, add_zero]
          rw [hermitianBasis_apply_eq_zero_of_ne h1 h2, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · rw [Finset.sum_eq_single (r, r)]
    · rw [hsInner_hermitianBasis_eq]
      simp [hermitianBasis]
    · rintro ⟨a, b⟩ _ hab
      rw [hermitianBasis_apply_eq_zero_of_ne hab hab, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hne : r ≠ s := ne_of_gt hgt
    have hterm : ∀ α : Fin n × Fin n,
        hsInner (hermitianBasis n α) M * hermitianBasis n α r s =
          (if α = (s, r) then (2 : ℂ)⁻¹ * (M s r + M r s) else 0) +
          (if α = (r, s) then (2 : ℂ)⁻¹ * (M r s - M s r) else 0) := by
      rintro ⟨a, b⟩
      by_cases h1 : (a, b) = (s, r)
      · have ha : a = s := (Prod.mk.inj h1).1
        have hb : b = r := (Prod.mk.inj h1).2
        subst ha hb
        have hsr : (a, b) ≠ (b, a) := fun h => hne (Prod.mk.inj h).1.symm
        rw [hsInner_hermitianBasis_eq]
        simp only [↓reduceIte, hsr, add_zero, hne.symm, hgt, hermitianBasis, Matrix.of_apply,
          and_self, or_true]
        calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (M a b + M b a) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * (M a b + M b a) := by ring
          _ = (2 : ℂ)⁻¹ * (M a b + M b a) := by rw [inv_sqrt_two_sq]
      · by_cases h2 : (a, b) = (r, s)
        · have ha : a = r := (Prod.mk.inj h2).1
          have hb : b = s := (Prod.mk.inj h2).2
          subst ha hb
          have hnotlt : ¬ a < b := not_lt_of_gt hgt
          rw [hsInner_hermitianBasis_eq]
          simp only [h1, ↓reduceIte, zero_add, hne, hnotlt, hermitianBasis, Matrix.of_apply,
            and_self, hne.symm]
          calc -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (M b a - M a b) *
                -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
              = Complex.I ^ 2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * (M b a - M a b) := by ring
            _ = (2 : ℂ)⁻¹ * (M a b - M b a) := by rw [Complex.I_sq, inv_sqrt_two_sq]; ring
        · simp only [h1, h2, ↓reduceIte, add_zero]
          rw [hermitianBasis_apply_eq_zero_of_ne h2 h1, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

theorem hermitianBasis_expand_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    M = ∑ α : Fin n × Fin n, ((hsInner (hermitianBasis n α) M).re : ℂ) • hermitianBasis n α := by
  conv_lhs => rw [hermitianBasis_expand n M]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  have him : (hsInner (hermitianBasis n α) M).im = 0 :=
    hsInner_hermitian_im_eq_zero (hermitianBasis_isHermitian n α) hM
  exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)).symm

theorem hermitianBasis_sq_apply (n : ℕ) (α : Fin n × Fin n) (r s : Fin n) :
    ((hermitianBasis n α) ^ 2) r s =
      if α.1 = α.2 then
        if r = α.1 ∧ s = α.1 then 1 else 0
      else
        if (r = α.1 ∧ s = α.1) ∨ (r = α.2 ∧ s = α.2) then (2 : ℂ)⁻¹ else 0 := by
  rw [sq, Matrix.mul_apply]
  rcases lt_trichotomy α.1 α.2 with hlt | heq | hgt
  · have hne : α.1 ≠ α.2 := ne_of_lt hlt
    simp only [hne, ↓reduceIte, hermitianBasis, Matrix.of_apply, hlt]
    by_cases hr1 : r = α.1
    · subst hr1
      by_cases hs1 : s = α.1
      · subst hs1
        simp only [and_self, true_or, ↓reduceIte]
        rw [Finset.sum_eq_single α.2]
        · simp only [hne, and_self, true_or, or_true, ↓reduceIte]
          rw [← sq, inv_sqrt_two_sq]
        · intro k _ hk; simp [hk, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hs1, and_false, hne, false_and, or_self, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = α.2
        · subst hk; simp [hne.symm]
        · simp [hk]
    · by_cases hr2 : r = α.2
      · subst hr2
        by_cases hs2 : s = α.2
        · subst hs2
          simp only [and_self, or_true, ↓reduceIte]
          rw [Finset.sum_eq_single α.1]
          · simp only [hne.symm, and_self, true_or, or_true, ↓reduceIte]
            rw [← sq, inv_sqrt_two_sq]
          · intro k _ hk; simp [hk, hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hs2, and_false, hne.symm, false_and, or_self, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = α.1
          · subst hk; simp [hne]
          · simp [hk]
      · simp only [hr1, hr2, false_and, or_self, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => by simp
  · simp only [heq, ↓reduceIte, hermitianBasis, Matrix.of_apply]
    by_cases hr : r = α.2
    · subst hr
      by_cases hs : s = α.2
      · subst hs
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single α.2]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hs, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => by simp
    · simp only [hr, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => by simp
  · have hne : α.1 ≠ α.2 := ne_of_gt hgt
    have hnotlt : ¬ α.1 < α.2 := not_lt_of_gt hgt
    simp only [hne, ↓reduceIte, hermitianBasis, Matrix.of_apply, hnotlt]
    by_cases hr1 : r = α.1
    · subst hr1
      by_cases hs1 : s = α.1
      · subst hs1
        simp only [and_self, true_or, ↓reduceIte]
        rw [Finset.sum_eq_single α.2]
        · simp only [hne, ↓reduceIte, and_self, hne.symm]
          calc -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
              = -(Complex.I ^ 2) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by ring
            _ = (2 : ℂ)⁻¹ := by rw [Complex.I_sq, inv_sqrt_two_sq]; ring
        · intro k _ hk; simp [hk, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hs1, and_false, hne, false_and, or_self, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = α.2
        · subst hk; simp [hne.symm]
        · simp [hk]
    · by_cases hr2 : r = α.2
      · subst hr2
        by_cases hs2 : s = α.2
        · subst hs2
          simp only [and_self, or_true, ↓reduceIte]
          rw [Finset.sum_eq_single α.1]
          · simp only [and_self, ↓reduceIte, hne, false_and]
            calc (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
                = -(Complex.I ^ 2) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by ring
              _ = (2 : ℂ)⁻¹ := by rw [Complex.I_sq, inv_sqrt_two_sq]; ring
          · intro k _ hk; simp [hk, hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hs2, and_false, hne.symm, false_and, or_self, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = α.1
          · subst hk; simp [hne]
          · simp [hk]
      · simp only [hr1, hr2, false_and, or_self, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => by simp

theorem sum_hermitianBasis_sq (n : ℕ) :
    ∑ α : Fin n × Fin n, (hermitianBasis n α) ^ 2 =
      (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hermitianBasis_sq_apply]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, mul_one, and_self, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin n,
        (∑ b : Fin n, if a = b then (if r = a then (1 : ℂ) else 0)
          else if r = a ∨ r = b then (2 : ℂ)⁻¹ else 0) =
        if a = r then 1 + ((n : ℂ) - 1) * (2 : ℂ)⁻¹ else (2 : ℂ)⁻¹ := by
      intro a
      by_cases har : a = r
      · subst har
        have hsplit :
            (∑ b : Fin n, if a = b then (1 : ℂ) else (2 : ℂ)⁻¹) =
            (∑ b : Fin n, ((2 : ℂ)⁻¹ + if b = a then (2 : ℂ)⁻¹ else 0)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hba : b = a
          · subst hba; simp; norm_num
          · have hab : a ≠ b := Ne.symm hba
            simp [hba, hab]
        simp only [↓reduceIte, true_or]
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · have hra : r ≠ a := Ne.symm har
        simp only [hra, ↓reduceIte, false_or, har]
        rw [Finset.sum_eq_single r]
        · simp [har]
        · intro b _ hbr
          by_cases hab : a = b <;> simp [hab, Ne.symm hbr]
        · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    have hsplit2 :
        (∑ a : Fin n, if a = r then (1 : ℂ) + ((n : ℂ) - 1) * (2 : ℂ)⁻¹ else (2 : ℂ)⁻¹) =
        (∑ a : Fin n, ((2 : ℂ)⁻¹ + if a = r then (2 : ℂ)⁻¹ + ((n : ℂ) - 1) * (2 : ℂ)⁻¹ else 0)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases har : a = r
      · subst har; simp; ring
      · simp [har]
    rw [hsplit2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [hrs, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun α _ => ?_
    split_ifs with h1 h2 h3
    · exfalso; exact hrs (h2.1.trans h2.2.symm)
    · rfl
    · exfalso; rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hrs rfl
    · rfl

theorem card_le_pairs_fin (m : ℕ) :
    2 * (Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2)).card = m * (m + 1) := by
  have hdisj :
      (Finset.univ.filter (fun α : Fin m × Fin m => α.1 < α.2)).card =
      (Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1)).card := by
    refine Finset.card_bij (fun α _ => (α.2, α.1)) ?_ ?_ ?_
    · intro α hα; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢; exact hα
    · intro α₁ _ α₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro β hβ; exact ⟨(β.2, β.1), by simpa using hβ, rfl⟩
  have hdiag :
      (Finset.univ.filter (fun α : Fin m × Fin m => α.1 = α.2)).card = m := by
    trans (Finset.univ : Finset (Fin m)).card
    · refine Finset.card_bij (fun α _ => α.1) ?_ ?_ ?_
      · intro α _; exact Finset.mem_univ _
      · intro α₁ h₁ α₂ h₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext h (h₁.symm.trans (h.trans h₂))
      · intro i _; exact ⟨(i, i), by simp, rfl⟩
    · simp
  have hle :
      (Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2)).card =
      (Finset.univ.filter (fun α : Fin m × Fin m => α.1 < α.2)).card +
      (Finset.univ.filter (fun α : Fin m × Fin m => α.1 = α.2)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext α; simp [le_iff_lt_or_eq]
    · rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact ne_of_lt h1 h2
  have hall :
      (Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2)).card +
      (Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1)).card = m * m := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2) ∪
          Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1) = Finset.univ := by
        ext α; simp [le_or_gt]
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact not_lt_of_ge h1 h2
  have hmul : m * (m + 1) = m * m + m := by ring
  omega

theorem card_gt_pairs_fin (m : ℕ) :
    2 * (Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1)).card = m * (m - 1) := by
  have hle := card_le_pairs_fin m
  have hall :
      (Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2)).card +
      (Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1)).card = m * m := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          Finset.univ.filter (fun α : Fin m × Fin m => α.1 ≤ α.2) ∪
          Finset.univ.filter (fun α : Fin m × Fin m => α.2 < α.1) = Finset.univ := by
        ext α; simp [le_or_gt]
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact not_lt_of_ge h1 h2
  cases m with
  | zero => simp
  | succ k =>
    have hmul1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have hmul2 : (k + 1) * (k + 1 + 1) = k * k + 3 * k + 2 := by ring
    have hmul3 : (k + 1) * k = k * k + k := by ring
    simp only [Nat.add_sub_cancel]
    omega

end HermitianBasis

/-! ## Simultaneous real orthonormal eigenbasis of commuting symmetric matrices -/

section SimultaneousDiagonalization

private lemma exists_common_eigenbasis_submodule
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (TA TB : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hTA : TA.IsSymmetric) (hTB : TB.IsSymmetric)
    (hcomm : ∀ x, TA (TB x) = TB (TA x)) :
    ∀ (k : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ ι)),
      Module.finrank ℝ W = k →
      (∀ x ∈ W, TA x ∈ W) →
      (∀ x ∈ W, TB x ∈ W) →
      ∃ (v : Fin k → EuclideanSpace ℝ ι) (α β : Fin k → ℝ),
        (∀ j, v j ∈ W) ∧
        Orthonormal ℝ v ∧
        (∀ j, TA (v j) = α j • v j) ∧
        (∀ j, TB (v j) = β j • v j) := by
  intro k
  induction k with
  | zero =>
    intro W _ _ _
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0,
      fun j => j.elim0,
      ⟨fun j => j.elim0, fun j => j.elim0⟩,
      fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    intro W hWdim hWA hWB
    let SA : W →ₗ[ℝ] W := TA.restrict hWA
    have hSA : SA.IsSymmetric := fun x y => hTA x.1 y.1
    let bA := hSA.eigenvectorBasis hWdim
    let lam : ℝ := hSA.eigenvalues hWdim ⟨0, Nat.succ_pos k⟩
    let E : Submodule ℝ (EuclideanSpace ℝ ι) :=
      W ⊓ LinearMap.ker (TA - lam • LinearMap.id)
    have hE_nontriv : ∃ w ∈ E, w ≠ 0 := by
      let u0 : W := bA ⟨0, Nat.succ_pos k⟩
      refine ⟨u0.1, ⟨u0.2, ?_⟩, ?_⟩
      · change u0.1 ∈ LinearMap.ker (TA - lam • LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        have h := hSA.apply_eigenvectorBasis hWdim ⟨0, Nat.succ_pos k⟩
        exact congrArg Subtype.val h
      · intro h0
        have hn : ‖u0‖ = 1 := bA.orthonormal.1 ⟨0, Nat.succ_pos k⟩
        have : u0 = 0 := Subtype.ext h0
        rw [this, norm_zero] at hn
        norm_num at hn
    have hEB : ∀ x ∈ E, TB x ∈ E := by
      intro x hx
      refine ⟨hWB x hx.1, ?_⟩
      change TB x ∈ LinearMap.ker (TA - lam • LinearMap.id)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      have hxA : TA x = lam • x := by
        have hker : x ∈ LinearMap.ker (TA - lam • LinearMap.id) := hx.2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at hker
        exact hker
      rw [hcomm, hxA, map_smul]
    let SB : E →ₗ[ℝ] E := TB.restrict hEB
    have hSB : SB.IsSymmetric := fun x y => hTB x.1 y.1
    have hEdim_pos : 0 < Module.finrank ℝ E := by
      rcases hE_nontriv with ⟨w, hwE, hwne⟩
      have : Nontrivial E := ⟨⟨⟨w, hwE⟩, 0, fun h => hwne (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    let bB := hSB.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
    let idx0 : Fin (Module.finrank ℝ E) := ⟨0, hEdim_pos⟩
    let uE : E := bB idx0
    let u : EuclideanSpace ℝ ι := uE.1
    let mu : ℝ := hSB.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) idx0
    have huW : u ∈ W := uE.2.1
    have hu_norm : ‖u‖ = 1 := bB.orthonormal.1 idx0
    have huA : TA u = lam • u := by
      have hker : u ∈ LinearMap.ker (TA - lam • LinearMap.id) := uE.2.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hker
      exact hker
    have huB : TB u = mu • u := by
      have h := hSB.apply_eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E) idx0
      exact congrArg Subtype.val h
    let Uspan : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ ι))
    let W' : Submodule ℝ (EuclideanSpace ℝ ι) := W ⊓ Uspanᗮ
    have hW'A : ∀ x ∈ W', TA x ∈ W' := by
      intro x hx
      refine ⟨hWA x hx.1, ?_⟩
      change TA x ∈ Uspanᗮ
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      have hux : inner ℝ u x = 0 := hx.2 u (Submodule.subset_span (Set.mem_singleton u))
      calc inner ℝ (c • u) (TA x)
          = c * inner ℝ u (TA x) := by rw [inner_smul_left]; simp
        _ = c * inner ℝ (TA u) x := by rw [← hTA u x]
        _ = c * inner ℝ (lam • u) x := by rw [huA]
        _ = c * (lam * inner ℝ u x) := by rw [inner_smul_left]; simp
        _ = 0 := by rw [hux]; ring
    have hW'B : ∀ x ∈ W', TB x ∈ W' := by
      intro x hx
      refine ⟨hWB x hx.1, ?_⟩
      change TB x ∈ Uspanᗮ
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      have hux : inner ℝ u x = 0 := hx.2 u (Submodule.subset_span (Set.mem_singleton u))
      calc inner ℝ (c • u) (TB x)
          = c * inner ℝ u (TB x) := by rw [inner_smul_left]; simp
        _ = c * inner ℝ (TB u) x := by rw [← hTB u x]
        _ = c * inner ℝ (mu • u) x := by rw [huB]
        _ = c * (mu * inner ℝ u x) := by rw [inner_smul_left]; simp
        _ = 0 := by rw [hux]; ring
    have hu_inner : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      norm_num at hu_norm
    have hUspan_le : Uspan ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)
    have hinf : W' ⊓ Uspan = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      have hxx : inner ℝ x x = 0 := hx.1.2 x hx.2
      exact inner_self_eq_zero.mp hxx
    have hsup : W' ⊔ Uspan = W := by
      apply le_antisymm
      · exact sup_le inf_le_left hUspan_le
      · intro w hw
        let p : EuclideanSpace ℝ ι := (inner ℝ u w) • u
        let q : EuclideanSpace ℝ ι := w - p
        have hpU : p ∈ Uspan := Submodule.smul_mem Uspan _ (Submodule.subset_span (Set.mem_singleton u))
        have hqW : q ∈ W := W.sub_mem hw (hUspan_le hpU)
        have hqOrt : q ∈ Uspanᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          rw [Submodule.mem_span_singleton] at hy
          rcases hy with ⟨c, rfl⟩
          calc inner ℝ (c • u) (w - (inner ℝ u w) • u)
              = c * inner ℝ u (w - (inner ℝ u w) • u) := by rw [inner_smul_left]; simp
            _ = c * (inner ℝ u w - (inner ℝ u w) * inner ℝ u u) := by
                rw [inner_sub_right, inner_smul_right]
            _ = 0 := by rw [hu_inner]; ring
        have hw_eq : w = q + p := (sub_add_cancel w p).symm
        rw [hw_eq]
        exact Submodule.add_mem_sup ⟨hqW, hqOrt⟩ hpU
    have hW'dim : Module.finrank ℝ W' = k := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W' Uspan
      rw [hsup, hinf, hWdim, finrank_bot, add_zero, finrank_span_singleton hu_ne] at hsum
      omega
    rcases ih W' hW'dim hW'A hW'B with ⟨v', α', β', hv'W', hv'orth, hv'A, hv'B⟩
    refine ⟨Fin.cons u v', Fin.cons lam α', Fin.cons mu β', ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases huW (fun i => (hv'W' i).1) j
    · refine ⟨?_, ?_⟩
      · intro j
        refine Fin.cases hu_norm (fun i => hv'orth.1 i) j
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j' => exact (hv'W' j').2 u (Submodule.subset_span (Set.mem_singleton u))
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            rw [real_inner_comm]
            exact (hv'W' i').2 u (Submodule.subset_span (Set.mem_singleton u))
          | succ j' =>
            exact hv'orth.2 (fun h => hij (congrArg Fin.succ h))
    · intro j
      refine Fin.cases huA (fun i => hv'A i) j
    · intro j
      refine Fin.cases huB (fun i => hv'B i) j

/-- Two commuting real symmetric matrices admit a common real orthonormal eigenbasis
(indexed by `ι`, forming a real orthogonal matrix `Q`). -/
theorem exists_common_real_orthonormal_eigenbasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hcomm : A * B = B * A) :
    ∃ (v : ι → ι → ℝ) (α β : ι → ℝ),
      (∀ γ δ, ∑ l, v γ l * v δ l = if γ = δ then 1 else 0) ∧
      (∀ γ, A.mulVec (v γ) = α γ • v γ) ∧
      (∀ γ, B.mulVec (v γ) = β γ • v γ) := by
  let toE : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv
  let mkLin : Matrix ι ι ℝ → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :=
    fun M => toE.toLinearMap ∘ₗ M.mulVecLin ∘ₗ toE.symm.toLinearMap
  have hmk_apply : ∀ (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : ι),
      (mkLin M x) i = ∑ j, M i j * x j := fun M x i => rfl
  have hsymm : ∀ {M : Matrix ι ι ℝ}, Mᵀ = M → (mkLin M).IsSymmetric := by
    intro M hM x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hmk_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hMji : M j i = M i j := congrFun (congrFun hM i) j
    rw [hMji]
    ring
  have hcommLin : ∀ x, mkLin A (mkLin B x) = mkLin B (mkLin A x) := by
    intro x
    ext i
    have h1 : (A * B).mulVec (fun j => x j) i = (B * A).mulVec (fun j => x j) i := by
      rw [hcomm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    simpa [hmk_apply, Matrix.mulVec, dotProduct] using h1
  have htopDim : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)) = Fintype.card ι := by
    rw [finrank_top, finrank_euclideanSpace]
  rcases exists_common_eigenbasis_submodule (mkLin A) (mkLin B) (hsymm hA) (hsymm hB) hcommLin
      (Fintype.card ι) ⊤ htopDim (fun _ _ => trivial) (fun _ _ => trivial) with
    ⟨vFin, αFin, βFin, _, hvOrth, hvA, hvB⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨fun γ l => (vFin (e γ)) l, fun γ => αFin (e γ), fun γ => βFin (e γ), ?_, ?_, ?_⟩
  · intro γ δ
    by_cases hγδ : γ = δ
    · subst hγδ
      simp only [↓reduceIte]
      have h1 : inner ℝ (vFin (e γ)) (vFin (e γ)) = 1 := by
        rw [real_inner_self_eq_norm_sq, hvOrth.1 (e γ), one_pow]
      rw [PiLp.inner_apply] at h1
      simpa [RCLike.inner_apply, conj_trivial, sq] using h1
    · simp only [hγδ, ↓reduceIte]
      have h0 : inner ℝ (vFin (e γ)) (vFin (e δ)) = 0 :=
        hvOrth.2 (fun h => hγδ (e.injective h))
      rw [PiLp.inner_apply] at h0
      simpa [RCLike.inner_apply, conj_trivial, mul_comm] using h0
  · intro γ
    ext i
    have hi := congrFun (congrArg (fun z : EuclideanSpace ℝ ι => (z : ι → ℝ)) (hvA (e γ))) i
    simpa [hmk_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hi
  · intro γ
    ext i
    have hi := congrFun (congrArg (fun z : EuclideanSpace ℝ ι => (z : ι → ℝ)) (hvB (e γ))) i
    simpa [hmk_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hi

end SimultaneousDiagonalization

/-! ## Smooth unitary exponential curves -/

section UnitaryExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary spectral diagonalization of `NormedSpace.exp (z • H)` for any finite-dimensional
complex Hermitian matrix `H`:
`exp (z • H) = U * diagonal (fun k => exp (z * H.eigenvalues k)) * star U`,
where `U = hH.eigenvectorUnitary`. -/
theorem exp_smul_isHermitian_eq_conj_diagonal {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (z : ℂ) :
    NormedSpace.exp (z • H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun k => Complex.exp (z * (hH.eigenvalues k : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let W : (Matrix ι ι ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  let eig : ι → ℂ := fun k => (hH.eigenvalues k : ℂ)
  have hU : IsUnit U := ⟨W, rfl⟩
  have hUinv : U⁻¹ = star U := (Matrix.coe_units_inv W).symm
  have hz : z • H = U * Matrix.diagonal (fun k => z * eig k) * star U := by
    calc
      z • H = z • (U * Matrix.diagonal eig * star U) := congrArg (z • ·) hH.spectral_theorem
      _ = U * Matrix.diagonal (fun k => z * eig k) * star U := by
        rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
  rw [hz, ← hUinv, Matrix.exp_conj _ _ hU, hUinv, Matrix.exp_diagonal]
  simp only [Complex.exp_eq_exp_ℂ, Pi.exp_def]; rfl

/-- Matrix exponential `exp (t • (I • B))` along the skew-Hermitian direction `I • B`. -/
noncomputable def unitaryExp (B : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (t • (Complex.I • B))

/-- Smooth one-parameter curve `t ↦ W * exp (t • (I • B))` starting at `W`. -/
noncomputable def unitaryExpCurve (W B : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  W * unitaryExp B t

theorem unitaryExp_zero (B : Matrix ι ι ℂ) : unitaryExp B 0 = 1 := by
  simp [unitaryExp, NormedSpace.exp_zero]

theorem unitaryExpCurve_zero (W B : Matrix ι ι ℂ) : unitaryExpCurve W B 0 = W := by
  simp [unitaryExpCurve, unitaryExp_zero]

theorem unitaryExp_conjTranspose {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (t : ℝ) :
    (unitaryExp B t)ᴴ = unitaryExp B (-t) := by
  unfold unitaryExp
  rw [← Matrix.exp_conjTranspose]
  congr 1
  ext i j
  have hBij : star (B j i) = B i j := congrFun (congrFun hB.eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  rw [← Complex.star_def, hBij]
  ring

theorem unitaryExp_add (B : Matrix ι ι ℂ) (s t : ℝ) :
    unitaryExp B (s + t) = unitaryExp B s * unitaryExp B t := by
  open scoped Matrix.Norms.Operator in
  have hcomm : Commute (s • (Complex.I • B)) (t • (Complex.I • B)) :=
    (Commute.refl (Complex.I • B)).smul_left s |>.smul_right t
  unfold unitaryExp
  rw [add_smul]
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_add_of_commute hcomm

theorem unitaryExp_mem_unitaryGroup {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (t : ℝ) :
    unitaryExp B t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change unitaryExp B t * (unitaryExp B t)ᴴ = 1
  rw [unitaryExp_conjTranspose hB, ← unitaryExp_add, add_neg_cancel, unitaryExp_zero]

theorem unitaryExpCurve_mem_unitaryGroup {W B : Matrix ι ι ℂ}
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (hB : B.IsHermitian) (t : ℝ) :
    unitaryExpCurve W B t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change unitaryExpCurve W B t * (unitaryExpCurve W B t)ᴴ = 1
  unfold unitaryExpCurve
  have hE : unitaryExp B t * (unitaryExp B t)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (unitaryExp_mem_unitaryGroup hB t)
  have hW' : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW
  calc W * unitaryExp B t * (W * unitaryExp B t)ᴴ
      = W * (unitaryExp B t * (unitaryExp B t)ᴴ) * Wᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hE, mul_one, hW']

private lemma hasDerivAt_unitaryExp_lin (B : Matrix ι ι ℂ) (t : ℝ)
    (L : Matrix ι ι ℂ →ₗ[ℝ] ℂ) :
    HasDerivAt (fun s : ℝ => L (unitaryExp B s))
      (L (unitaryExp B t * (Complex.I • B))) t := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (Complex.I • B)))
      (NormedSpace.exp (t • (Complex.I • B)) * (Complex.I • B)) t :=
    hasDerivAt_exp_smul_const (Complex.I • B) t
  open scoped Matrix.Norms.Operator in
  let Lc : Matrix ι ι ℂ →L[ℝ] ℂ := L.toContinuousLinearMap
  open scoped Matrix.Norms.Operator in
  exact Lc.hasFDerivAt.comp_hasDerivAt t h1

theorem hasDerivAt_unitaryExpCurve_entry (W B : Matrix ι ι ℂ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryExpCurve W B s i j)
      ((unitaryExpCurve W B t * (Complex.I • B)) i j) t := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => (W * M) i j
      map_add' := fun M N => by simp [mul_add]
      map_smul' := fun r M => by
        simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  simpa [L, unitaryExpCurve, Matrix.mul_assoc] using hasDerivAt_unitaryExp_lin B t L

theorem hasDerivAt_unitaryExpCurve_deriv_entry (W B : Matrix ι ι ℂ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (unitaryExpCurve W B s * (Complex.I • B)) i j)
      (-((unitaryExpCurve W B t * (B * B)) i j)) t := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => (W * M * (Complex.I • B)) i j
      map_add' := fun M N => by simp [mul_add, add_mul]
      map_smul' := fun r M => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.real_smul,
          RingHom.id_apply, smul_eq_mul]
        ring }
  have h := hasDerivAt_unitaryExp_lin B t L
  have hval : L (unitaryExp B t * (Complex.I • B)) = -((unitaryExpCurve W B t * (B * B)) i j) := by
    change (W * (unitaryExp B t * (Complex.I • B)) * (Complex.I • B)) i j = _
    have hmul : W * (unitaryExp B t * (Complex.I • B)) * (Complex.I • B) =
        -(unitaryExpCurve W B t * (B * B)) := by
      unfold unitaryExpCurve
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, Complex.I_mul_I,
        neg_one_smul]
    rw [hmul, Matrix.neg_apply]
  rw [hval] at h
  exact h

theorem unitaryExpCurve_deriv_zero (W B : Matrix ι ι ℂ) :
    unitaryExpCurve W B 0 * (Complex.I • B) = Complex.I • (W * B) := by
  rw [unitaryExpCurve_zero, Matrix.mul_smul]

theorem continuous_unitaryExpCurve (W B : Matrix ι ι ℂ) :
    Continuous (unitaryExpCurve W B) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rw [continuous_iff_continuousAt]
  intro t
  exact (hasDerivAt_unitaryExpCurve_entry W B i j t).continuousAt

theorem continuous_unitaryExpCurve_unitaryGroup {W B : Matrix ι ι ℂ}
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (hB : B.IsHermitian) :
    Continuous (fun t : ℝ =>
      (⟨unitaryExpCurve W B t, unitaryExpCurve_mem_unitaryGroup hW hB t⟩ : Matrix.unitaryGroup ι ℂ)) :=
  (continuous_unitaryExpCurve W B).subtype_mk _

end UnitaryExp

end AreaLawLocalDimensionImpl.Core
