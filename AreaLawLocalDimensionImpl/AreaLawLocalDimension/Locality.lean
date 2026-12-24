module

public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Flows
public import AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson.SpinSupport

/-!
# Matrices of weighted permutations and their tensor support

If a weighted permutation changes a word only on a set of sites, and if the new values and the
scalar are computed from the values on this set, then its matrix acts on these tensor factors.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

open Core.OperatorTheory.ManyBody
open Core.OperatorTheory.ManyBody.LiebRobinson

section Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- An entrywise criterion for the exact tensor support. -/
theorem supportedOn_of_local (X : Finset ι) (A : SpinOp d)
    (h₁ : ∀ x y, (∃ i, i ∉ X ∧ x i ≠ y i) → A x y = 0)
    (h₂ : ∀ x y x' y', (∀ i ∈ X, x i = x' i) → (∀ i ∈ X, y i = y' i) →
      (∀ i, i ∉ X → x i = y i) → (∀ i, i ∉ X → x' i = y' i) → A x y = A x' y') :
    SupportedOn X A := by
  classical
  let e := splitSpinSites d X
  have he₁ : ∀ x (i : {i // i ∈ X}), (e x).1 i = x i.1 := fun _ _ => rfl
  have he₂ : ∀ x (i : {i // i ∉ X}), (e x).2 i = x i.1 := fun _ _ => rfl
  by_cases hne : Nonempty (WordOff d X)
  · obtain ⟨z⟩ := hne
    refine ⟨Matrix.of fun u v => A (e.symm (u, z)) (e.symm (v, z)), ?_⟩
    ext x y
    rw [spinLift, Kitaev.inflate_apply]
    split_ifs with h
    · have hj₁ : ∀ (u : WordOn d X) (i : ι) (hi : i ∈ X), e.symm (u, z) i = u ⟨i, hi⟩ := by
        intro u i hi
        rw [← he₁ (e.symm (u, z)) ⟨i, hi⟩, Equiv.apply_symm_apply]
      have hj₂ : ∀ (u : WordOn d X) (i : ι) (hi : i ∉ X), e.symm (u, z) i = z ⟨i, hi⟩ := by
        intro u i hi
        rw [← he₂ (e.symm (u, z)) ⟨i, hi⟩, Equiv.apply_symm_apply]
      refine h₂ _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
      · exact (hj₁ (e x).1 i hi).symm
      · exact (hj₁ (e y).1 i hi).symm
      · exact congrFun h ⟨i, hi⟩
      · rw [hj₂ _ i hi, hj₂ _ i hi]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact h₁ x y ⟨i.1, i.2, hi⟩
  · refine ⟨0, ?_⟩
    ext x y
    exact (hne ⟨(e x).2⟩).elim

/-- A supported operator does not connect words that differ off its support. -/
theorem supportedOn_apply_eq_zero {X : Finset ι} {A : SpinOp d} (hA : SupportedOn X A)
    {x y : SpinWord d} {i : ι} (hi : i ∉ X) (hxy : x i ≠ y i) : A x y = 0 := by
  obtain ⟨B, rfl⟩ := hA
  rw [spinLift, Kitaev.inflate_apply, ite_eq_right]
  exact fun h => hxy (congrFun h ⟨i, hi⟩)

/-- The entries of a supported operator are computed from the values on its support. -/
theorem supportedOn_apply_congr {X : Finset ι} {A : SpinOp d} (hA : SupportedOn X A)
    {x y x' y' : SpinWord d} (hx : ∀ i ∈ X, x i = x' i) (hy : ∀ i ∈ X, y i = y' i)
    (hxy : ∀ i, i ∉ X → x i = y i) (hxy' : ∀ i, i ∉ X → x' i = y' i) : A x y = A x' y' := by
  obtain ⟨B, rfl⟩ := hA
  rw [spinLift, Kitaev.inflate_apply, Kitaev.inflate_apply,
    ite_eq_left (funext fun i => hxy i.1 i.2), ite_eq_left (funext fun i => hxy' i.1 i.2)]
  congr 1
  · exact funext fun i => hx i.1 i.2
  · exact funext fun i => hy i.1 i.2

theorem supportedOn_one (X : Finset ι) : SupportedOn X (1 : SpinOp d) :=
  ⟨1, (spinLift_one X).symm⟩

theorem supportedOn_sub {X : Finset ι} {A B : SpinOp d} (hA : SupportedOn X A)
    (hB : SupportedOn X B) : SupportedOn X (A - B) := by
  have := supportedOn_add hA (supportedOn_smul hB (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

end Support

section Matrices

variable {C W : Type*} [DecidableEq C]

/-- The matrix of an operator in relabelled coordinates. -/
noncomputable def opMat (e : C ≃ W) (T : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C) :
    Matrix W W ℂ :=
  Matrix.of fun x y => T (EuclideanSpace.single (e.symm y) 1) (e.symm x)

/-- Relabel the coordinates of a vector. -/
noncomputable def pull (e : C ≃ W) : (W → ℂ) →ₗ[ℂ] EuclideanSpace ℂ C where
  toFun g := WithLp.toLp 2 fun c => g (e c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq C] in
theorem pull_apply (e : C ≃ W) (g : W → ℂ) (c : C) : pull e g c = g (e c) := rfl

theorem opMat_mulVec [Fintype W] (e : C ≃ W) (T : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C)
    (g : W → ℂ) (x : W) : (opMat e T *ᵥ g) x = T (pull e g) (e.symm x) := by
  have h : pull e g = ∑ y, g y • EuclideanSpace.single (e.symm y) (1 : ℂ) := by
    ext c
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_eq_single (e c)]
    · simp [pull_apply]
    · intro y hy
      have : c ≠ e.symm y := fun h => hy (by rw [h, Equiv.apply_symm_apply])
      simp [this]
  rw [h, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, opMat, Matrix.of_apply, map_smul]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem opMat_smul (e : C ≃ W) (z : ℂ) (T : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C) :
    opMat e (z • T) = z • opMat e T := rfl

theorem opMat_sum {κ : Type*} (e : C ≃ W) (s : Finset κ)
    (T : κ → EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C) :
    opMat e (∑ i ∈ s, T i) = ∑ i ∈ s, opMat e (T i) := by
  ext x y
  simp [opMat, LinearMap.sum_apply, Matrix.sum_apply]

end Matrices

section LocalFlows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {q : ℕ} [NeZero q]
  {C : Type*} [DecidableEq C]

/-- A weighted permutation with local data has a matrix with the same tensor support. -/
theorem supportedOn_gop (e : C ≃ SpinWord d) (X : Finset ι) (φ : C → ZMod q) (σ : C → C)
    (r : C → ZMod q) (h₁ : ∀ c, ∀ i, i ∉ X → e (σ c) i = e c i)
    (h₂ : ∀ c c', (∀ i ∈ X, e c i = e c' i) → ∀ i ∈ X, e (σ c) i = e (σ c') i)
    (h₃ : ∀ c c', (∀ i ∈ X, e c i = e c' i) → φ (σ c) - φ c + r c = φ (σ c') - φ c' + r c') :
    SupportedOn X (opMat e (gop φ σ r)) := by
  have hentry : ∀ x y, opMat e (gop φ σ r) x y = if e (σ (e.symm x)) = y then
      ZMod.stdAddChar (φ (σ (e.symm x)) - φ (e.symm x) + r (e.symm x)) else 0 := by
    intro x y
    rw [opMat, Matrix.of_apply, gop_apply]
    by_cases h : e (σ (e.symm x)) = y
    · have : σ (e.symm x) = e.symm y := by rw [← h, Equiv.symm_apply_apply]
      simp [this]
    · have : σ (e.symm x) ≠ e.symm y := fun h' => h (by rw [h', Equiv.apply_symm_apply])
      simp [h, this]
  refine supportedOn_of_local X _ (fun x y => ?_) fun x y x' y' hx hy hxy hxy' => ?_
  · rintro ⟨i, hi, hne⟩
    rw [hentry, ite_eq_right]
    rintro rfl
    exact hne (by rw [h₁ _ i hi, Equiv.apply_symm_apply])
  · have hx' : ∀ i ∈ X, e (e.symm x) i = e (e.symm x') i := by
      simpa only [Equiv.apply_symm_apply] using hx
    have key : e (σ (e.symm x)) = y ↔ e (σ (e.symm x')) = y' := by
      constructor <;> intro h <;> ext1 i <;> by_cases hi : i ∈ X
      · rw [← h₂ _ _ hx' i hi, h, hy i hi]
      · rw [h₁ _ i hi, Equiv.apply_symm_apply, hxy' i hi]
      · rw [h₂ _ _ hx' i hi, h, hy i hi]
      · rw [h₁ _ i hi, Equiv.apply_symm_apply, hxy i hi]
    rw [hentry, hentry, h₃ _ _ hx']
    simp only [key]

theorem supportedOn_avg [Fintype C] {A : Type*} [Fintype A] (e : C ≃ SpinWord d) (X : Finset ι)
    (T : A → EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C)
    (h : ∀ a, SupportedOn X (opMat e (T a))) : SupportedOn X (opMat e (avg T)) := by
  rw [avg, opMat_smul, opMat_sum]
  exact supportedOn_smul (supportedOn_sum X _ _ fun a _ => h a) _

end LocalFlows

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
