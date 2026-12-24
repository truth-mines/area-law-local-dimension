module

public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Averages
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Locality

/-!
# Orthogonal projections as matrices in relabelled coordinates
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix ComplexOrder

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {C W : Type*} (e : C ≃ W)

theorem pull_symm (f : EuclideanSpace ℂ C) : pull e (fun x => f (e.symm x)) = f := by
  ext c
  simp [pull_apply]

theorem pull_injective : Function.Injective (pull e) := by
  intro v w h
  funext x
  have := congrArg (fun f : EuclideanSpace ℂ C => f (e.symm x)) h
  simpa [pull_apply] using this

theorem inner_pull [Fintype C] [Fintype W] (v w : W → ℂ) :
    ⟪pull e v, pull e w⟫_ℂ = star v ⬝ᵥ w := by
  rw [PiLp.inner_apply, dotProduct, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem norm_sq_pull [Fintype C] [Fintype W] (v : W → ℂ) : ‖pull e v‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e]
  rfl

/-- The operator of a matrix in relabelled coordinates. -/
noncomputable def matOp [Fintype W] (A : Matrix W W ℂ) :
    EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C where
  toFun f := pull e (A *ᵥ fun x => f (e.symm x))
  map_add' f g := by
    rw [← map_add, ← Matrix.mulVec_add]
    rfl
  map_smul' z f := by
    rw [RingHom.id_apply, ← map_smul, ← Matrix.mulVec_smul]
    rfl

theorem matOp_pull [Fintype W] (A : Matrix W W ℂ) (v : W → ℂ) :
    matOp e A (pull e v) = pull e (A *ᵥ v) := by
  change pull e (A *ᵥ fun x => pull e v (e.symm x)) = pull e (A *ᵥ v)
  congr 2
  funext x
  simp [pull_apply]

theorem isProj_matOp [Fintype C] [Fintype W] {A : Matrix W W ℂ} (hA : A.IsHermitian)
    (hA' : A * A = A) : IsProj (matOp e A) where
  symm f g := by
    rw [← pull_symm e f, ← pull_symm e g, matOp_pull, matOp_pull, inner_pull, inner_pull,
      Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
  idem f := by
    rw [← pull_symm e f, matOp_pull, matOp_pull, Matrix.mulVec_mulVec, hA']

variable [DecidableEq C]

theorem pull_opMat [Fintype W] (T : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C) (v : W → ℂ) :
    pull e (opMat e T *ᵥ v) = T (pull e v) := by
  ext c
  change (opMat e T *ᵥ v) (e c) = _
  rw [opMat_mulVec, Equiv.symm_apply_apply]

variable {T : EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C}

theorem isHermitian_opMat [Fintype C] (hT : IsProj T) : (opMat e T).IsHermitian := by
  ext x y
  have h := hT.symm (EuclideanSpace.single (e.symm x) 1) (EuclideanSpace.single (e.symm y) 1)
  rw [EuclideanSpace.inner_single_left, ← inner_conj_symm, EuclideanSpace.inner_single_left,
    map_one, one_mul, one_mul] at h
  exact h

theorem opMat_mul_self [Fintype C] [Fintype W] [DecidableEq W] (hT : IsProj T) :
    opMat e T * opMat e T = opMat e T := by
  refine Matrix.ext_of_mulVec_single fun x => ?_
  apply pull_injective e
  rw [← Matrix.mulVec_mulVec, pull_opMat, pull_opMat, hT.idem]

theorem isHermitian_one_sub {A : Matrix W W ℂ} [DecidableEq W] (hA : A.IsHermitian) :
    (1 - A).IsHermitian := Matrix.isHermitian_one.sub hA

theorem one_sub_mul_self [Fintype W] {A : Matrix W W ℂ} [DecidableEq W] (hA : A * A = A) :
    (1 - A) * (1 - A) = 1 - A := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hA]
  simp

theorem posSemidef_of_proj [Fintype W] {A : Matrix W W ℂ} (hA : A.IsHermitian) (hA' : A * A = A) :
    A.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self A
  rwa [hA.eq, hA'] at this

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
