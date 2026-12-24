module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Matrix data of the clock and its elementary moves

A configuration consists of clock matrices `U V : n × 2n` and `Y : 2n × n` over the field with
`q` elements, and of terminal matrices `I J : n × n`.  Left translations change `U` and `V` and
compensate in `I`, right translations change `Y` and compensate in `J`, and shears act on the
common index of length `2n`.  All of them preserve the defect `I - J - U Y`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

/-- Clock matrices and terminal matrices. -/
@[ext] structure Arr (q n : ℕ) where
  U : Matrix (Fin n) (Fin (2 * n)) (ZMod q)
  V : Matrix (Fin n) (Fin (2 * n)) (ZMod q)
  Y : Matrix (Fin (2 * n)) (Fin n) (ZMod q)
  I : Matrix (Fin n) (Fin n) (ZMod q)
  J : Matrix (Fin n) (Fin n) (ZMod q)

namespace Arr

variable {q n : ℕ}

/-- The conserved mismatch between the two terminals. -/
def defect (r : Arr q n) : Matrix (Fin n) (Fin n) (ZMod q) := r.I - r.J - r.U * r.Y

/-- Left translation of the clock. -/
def left (X₁ X₂ : Matrix (Fin n) (Fin (2 * n)) (ZMod q)) (r : Arr q n) : Arr q n :=
  ⟨r.U + X₁, r.V + X₂, r.Y, r.I + X₁ * r.Y, r.J⟩

/-- Right translation of the clock. -/
def right (D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) : Arr q n :=
  ⟨r.U, r.V, r.Y + D, r.I, r.J - r.U * D⟩

/-- Refactorization of the matrix product by `M` and its inverse `M'`. -/
def shear (M M' : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod q)) (r : Arr q n) : Arr q n :=
  ⟨r.U * M, r.V * M, M' * r.Y, r.I, r.J⟩

/-- Exponent of the scalar attached to a right translation. -/
def res (D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) : ZMod q :=
  -∑ a, ∑ b, (r.V * D) a b * r.defect a b

private theorem single_neg_rect {l m : Type*} [DecidableEq l] [DecidableEq m] (i : l) (j : m)
    (c : ZMod q) : Matrix.single i j (-c) = -Matrix.single i j c :=
  (neg_eq_of_add_eq_zero_right (by rw [← Matrix.single_add, add_neg_cancel,
    Matrix.single_zero])).symm

theorem defect_left (X₁ X₂ : Matrix (Fin n) (Fin (2 * n)) (ZMod q)) (r : Arr q n) :
    (left X₁ X₂ r).defect = r.defect := by
  simp only [defect, left, Matrix.add_mul]; abel

theorem defect_right (D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) :
    (right D r).defect = r.defect := by
  simp only [defect, right, Matrix.mul_add]; abel

theorem defect_shear {M M' : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod q)} (h : M * M' = 1)
    (r : Arr q n) : (shear M M' r).defect = r.defect := by
  simp only [defect, shear]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h, Matrix.one_mul]

theorem left_left (X₁ X₂ X₁' X₂' : Matrix (Fin n) (Fin (2 * n)) (ZMod q)) (r : Arr q n) :
    left X₁ X₂ (left X₁' X₂' r) = left (X₁' + X₁) (X₂' + X₂) r := by
  ext1 <;> simp only [left, Matrix.add_mul, add_assoc]

theorem right_right (D D' : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) :
    right D (right D' r) = right (D' + D) r := by
  ext1 <;> simp only [right, Matrix.mul_add, add_assoc, sub_sub]

theorem shear_shear (M M' N N' : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod q)) (r : Arr q n) :
    shear M M' (shear N N' r) = shear (N * M) (M' * N') r := by
  ext1 <;> simp only [shear, Matrix.mul_assoc]

theorem left_shear {M M' : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod q)} (h : M' * M = 1)
    (X₁ X₂ : Matrix (Fin n) (Fin (2 * n)) (ZMod q)) (r : Arr q n) :
    left X₁ X₂ (shear M M' r) = shear M M' (left (X₁ * M') (X₂ * M') r) := by
  ext1 <;> simp only [shear, left, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_one]

theorem right_shear {M M' : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod q)} (h : M' * M = 1)
    (D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) :
    right D (shear M M' r) = shear M M' (right (M * D) r) := by
  ext1 <;> simp only [shear, right, Matrix.mul_add, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem left_right {X₁ X₂ : Matrix (Fin n) (Fin (2 * n)) (ZMod q)}
    {D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)} (h : X₁ * D = 0) (r : Arr q n) :
    left X₁ X₂ (right D r) = right D (left X₁ X₂ r) := by
  ext1 <;> simp only [left, right, Matrix.mul_add, Matrix.add_mul, h, add_zero]

theorem res_add (D D' : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) :
    res (D + D') r = res D r + res D' (right D r) := by
  simp only [res, defect_right]
  simp only [right, Matrix.mul_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib, neg_add]

theorem res_left {X₁ X₂ : Matrix (Fin n) (Fin (2 * n)) (ZMod q)}
    {D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)} (h : X₂ * D = 0) (r : Arr q n) :
    res D (left X₁ X₂ r) = res D r := by
  simp only [res, defect_left]
  simp only [left, Matrix.add_mul, h, add_zero]

theorem res_right (D D' : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) :
    res D (right D' r) = res D r := by
  simp only [res, defect_right]
  simp only [right]

theorem res_shear {M M' : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod q)} (h : M * M' = 1)
    (D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)) (r : Arr q n) :
    res D (shear M M' r) = res (M * D) r := by
  simp only [res, defect_shear h]
  simp only [shear, Matrix.mul_assoc]

/-- Left translation of one clock entry. -/
def lmv (a : Fin n) (t : Fin (2 * n)) (w : ZMod q × ZMod q) : Arr q n → Arr q n :=
  left (Matrix.single a t w.1) (Matrix.single a t w.2)

/-- Right translation of one clock entry. -/
def rmv (t : Fin (2 * n)) (b : Fin n) (w : ZMod q) : Arr q n → Arr q n :=
  right (Matrix.single t b w)

/-- Elementary shear between two values of the common index. -/
def smv (t t' : Fin (2 * n)) (s : ZMod q) : Arr q n → Arr q n :=
  shear (1 - Matrix.single t t' s) (1 + Matrix.single t t' s)

/-- Scalar exponent of a one-entry right translation. -/
def rres (t : Fin (2 * n)) (b : Fin n) (w : ZMod q) : Arr q n → ZMod q :=
  res (Matrix.single t b w)

theorem lmv_U (a : Fin n) (t : Fin (2 * n)) (w : ZMod q × ZMod q) (r : Arr q n) (a' : Fin n)
    (t' : Fin (2 * n)) :
    (lmv a t w r).U a' t' = r.U a' t' + if a = a' ∧ t = t' then w.1 else 0 := by
  simp [lmv, left, Matrix.single_apply]

theorem lmv_V (a : Fin n) (t : Fin (2 * n)) (w : ZMod q × ZMod q) (r : Arr q n) (a' : Fin n)
    (t' : Fin (2 * n)) :
    (lmv a t w r).V a' t' = r.V a' t' + if a = a' ∧ t = t' then w.2 else 0 := by
  simp [lmv, left, Matrix.single_apply]

theorem lmv_I (a : Fin n) (t : Fin (2 * n)) (w : ZMod q × ZMod q) (r : Arr q n) (a' b : Fin n) :
    (lmv a t w r).I a' b = r.I a' b + if a = a' then w.1 * r.Y t b else 0 := by
  by_cases h : a = a'
  · subst h; simp [lmv, left]
  · simp [lmv, left, Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h), h]

theorem rmv_Y (t : Fin (2 * n)) (b : Fin n) (w : ZMod q) (r : Arr q n) (t' : Fin (2 * n))
    (b' : Fin n) : (rmv t b w r).Y t' b' = r.Y t' b' + if t = t' ∧ b = b' then w else 0 := by
  simp [rmv, right, Matrix.single_apply]

theorem rmv_J (t : Fin (2 * n)) (b : Fin n) (w : ZMod q) (r : Arr q n) (a b' : Fin n) :
    (rmv t b w r).J a b' = r.J a b' - if b = b' then r.U a t * w else 0 := by
  by_cases h : b = b'
  · subst h; simp [rmv, right]
  · simp [rmv, right, Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h), h]

theorem smv_U (t t' : Fin (2 * n)) (s : ZMod q) (r : Arr q n) (a : Fin n) (u : Fin (2 * n)) :
    (smv t t' s r).U a u = r.U a u - if t' = u then r.U a t * s else 0 := by
  by_cases h : t' = u
  · subst h; simp [smv, shear, Matrix.mul_sub]
  · simp [smv, shear, Matrix.mul_sub, Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h), h]

theorem smv_V (t t' : Fin (2 * n)) (s : ZMod q) (r : Arr q n) (a : Fin n) (u : Fin (2 * n)) :
    (smv t t' s r).V a u = r.V a u - if t' = u then r.V a t * s else 0 := by
  by_cases h : t' = u
  · subst h; simp [smv, shear, Matrix.mul_sub]
  · simp [smv, shear, Matrix.mul_sub, Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h), h]

theorem smv_Y (t t' : Fin (2 * n)) (s : ZMod q) (r : Arr q n) (u : Fin (2 * n)) (b : Fin n) :
    (smv t t' s r).Y u b = r.Y u b + if t = u then s * r.Y t' b else 0 := by
  by_cases h : t = u
  · subst h; simp [smv, shear, Matrix.add_mul]
  · simp [smv, shear, Matrix.add_mul, Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h), h]

theorem elem_mul {t t' : Fin (2 * n)} (h : t ≠ t') (s : ZMod q) :
    (1 + Matrix.single t t' s) * (1 - Matrix.single t t' s) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  simp

theorem elem_mul' {t t' : Fin (2 * n)} (h : t ≠ t') (s : ZMod q) :
    (1 - Matrix.single t t' s) * (1 + Matrix.single t t' s) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  simp

theorem defect_lmv (a : Fin n) (t : Fin (2 * n)) (w : ZMod q × ZMod q) (r : Arr q n) :
    (lmv a t w r).defect = r.defect := defect_left _ _ _

theorem defect_rmv (t : Fin (2 * n)) (b : Fin n) (w : ZMod q) (r : Arr q n) :
    (rmv t b w r).defect = r.defect := defect_right _ _

theorem defect_smv {t t' : Fin (2 * n)} (h : t ≠ t') (s : ZMod q) (r : Arr q n) :
    (smv t t' s r).defect = r.defect := defect_shear (elem_mul' h s) _

theorem lmv_zero (a : Fin n) (t : Fin (2 * n)) (r : Arr q n) : lmv a t 0 r = r := by
  ext1 <;> simp [lmv, left]

theorem lmv_add (a : Fin n) (t : Fin (2 * n)) (w w' : ZMod q × ZMod q) (r : Arr q n) :
    lmv a t (w + w') r = lmv a t w' (lmv a t w r) := by
  simp only [lmv, left_left, ← Matrix.single_add, Prod.fst_add, Prod.snd_add]

theorem lmv_comm (a a' : Fin n) (t t' : Fin (2 * n)) (w w' : ZMod q × ZMod q) (r : Arr q n) :
    lmv a t w (lmv a' t' w' r) = lmv a' t' w' (lmv a t w r) := by
  simp only [lmv, left_left]
  rw [add_comm (Matrix.single a t w.1), add_comm (Matrix.single a t w.2)]

theorem rmv_zero (t : Fin (2 * n)) (b : Fin n) (r : Arr q n) : rmv t b 0 r = r := by
  ext1 <;> simp [rmv, right]

theorem rmv_add (t : Fin (2 * n)) (b : Fin n) (w w' : ZMod q) (r : Arr q n) :
    rmv t b (w + w') r = rmv t b w' (rmv t b w r) := by
  simp only [rmv, right_right, ← Matrix.single_add]

theorem rmv_comm (t t' : Fin (2 * n)) (b b' : Fin n) (w w' : ZMod q) (r : Arr q n) :
    rmv t b w (rmv t' b' w' r) = rmv t' b' w' (rmv t b w r) := by
  simp only [rmv, right_right]
  rw [add_comm]

theorem rres_add (t : Fin (2 * n)) (b : Fin n) (w w' : ZMod q) (r : Arr q n) :
    rres t b (w + w') r = rres t b w r + rres t b w' (rmv t b w r) := by
  simp only [rres, rmv, Matrix.single_add, res_add]

theorem rres_rmv (t t' : Fin (2 * n)) (b b' : Fin n) (w w' : ZMod q) (r : Arr q n) :
    rres t b w (rmv t' b' w' r) = rres t b w r := res_right _ _ _

theorem smv_zero (t t' : Fin (2 * n)) (r : Arr q n) : smv t t' 0 r = r := by
  ext1 <;> simp [smv, shear]

theorem smv_add {t t' : Fin (2 * n)} (h : t ≠ t') (s s' : ZMod q) (r : Arr q n) :
    smv t t' (s + s') r = smv t t' s' (smv t t' s r) := by
  simp only [smv, shear_shear]
  congr 1
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.single_mul_single_of_ne _ _ _ _ h.symm, Matrix.single_add]
    simp only [Matrix.one_mul, Matrix.mul_one]; abel
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.single_mul_single_of_ne _ _ _ _ h.symm, Matrix.single_add]
    simp only [Matrix.one_mul, Matrix.mul_one]; abel

theorem lmv_rmv {t t' : Fin (2 * n)} (h : t ≠ t') (a b : Fin n) (w : ZMod q × ZMod q)
    (w' : ZMod q) (r : Arr q n) : lmv a t w (rmv t' b w' r) = rmv t' b w' (lmv a t w r) :=
  left_right (Matrix.single_mul_single_of_ne _ _ _ _ h _) _

theorem rres_lmv {t t' : Fin (2 * n)} (h : t ≠ t') (a b : Fin n) (w : ZMod q × ZMod q)
    (w' : ZMod q) (r : Arr q n) : rres t' b w' (lmv a t w r) = rres t' b w' r :=
  res_left (Matrix.single_mul_single_of_ne _ _ _ _ h _) _

/-- A left translation commutes with a shear that does not start at its column. -/
theorem lmv_smv {t u u' : Fin (2 * n)} (h : u ≠ u') (ht : t ≠ u) (a : Fin n)
    (w : ZMod q × ZMod q) (s : ZMod q) (r : Arr q n) :
    lmv a t w (smv u u' s r) = smv u u' s (lmv a t w r) := by
  simp only [lmv, smv, left_shear (elem_mul h s), Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ ht, add_zero]

/-- The Heisenberg relation of a left translation and the shear that starts at its column. -/
theorem lmv_smv_same {u u' : Fin (2 * n)} (h : u ≠ u') (a : Fin n) (w : ZMod q × ZMod q)
    (s : ZMod q) (r : Arr q n) :
    lmv a u w (smv u u' s r) = smv u u' s (lmv a u w (lmv a u' (s • w) r)) := by
  simp only [lmv, smv, left_shear (elem_mul h s), Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_same, left_left, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_comm s]
  rw [add_comm (Matrix.single a u w.1), add_comm (Matrix.single a u w.2)]

/-- A right translation commutes with a shear that does not end at its row. -/
theorem rmv_smv {t u u' : Fin (2 * n)} (h : u ≠ u') (ht : u' ≠ t) (b : Fin n) (w s : ZMod q)
    (r : Arr q n) : rmv t b w (smv u u' s r) = smv u u' s (rmv t b w r) := by
  simp only [rmv, smv, right_shear (elem_mul h s), Matrix.sub_mul, Matrix.one_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ ht, sub_zero]

theorem rres_smv {t u u' : Fin (2 * n)} (h : u ≠ u') (ht : u' ≠ t) (b : Fin n) (w s : ZMod q)
    (r : Arr q n) : rres t b w (smv u u' s r) = rres t b w r := by
  simp only [rres, smv, res_shear (elem_mul' h s), Matrix.sub_mul, Matrix.one_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ ht, sub_zero]

/-- The Heisenberg relation of a right translation and the shear that ends at its row. -/
theorem rmv_smv_same {u u' : Fin (2 * n)} (h : u ≠ u') (b : Fin n) (w s : ZMod q)
    (r : Arr q n) :
    rmv u' b w (smv u u' s r) = smv u u' s (rmv u' b w (rmv u b (-(s * w)) r)) := by
  simp only [rmv, smv, right_shear (elem_mul h s), Matrix.sub_mul, Matrix.one_mul,
    Matrix.single_mul_single_same, right_right, single_neg_rect]
  congr 1
  rw [sub_eq_add_neg, add_comm]

theorem rres_smv_same {u u' : Fin (2 * n)} (h : u ≠ u') (b : Fin n) (w s : ZMod q)
    (r : Arr q n) :
    rres u' b w (smv u u' s r) = rres u b (-(s * w)) r + rres u' b w (rmv u b (-(s * w)) r) := by
  simp only [rres, rmv, smv, res_shear (elem_mul' h s), Matrix.sub_mul, Matrix.one_mul,
    Matrix.single_mul_single_same, ← res_add, single_neg_rect]
  congr 1
  rw [sub_eq_add_neg, add_comm]

/-- Shears without a common intermediate index commute. -/
theorem smv_comm {u u' v v' : Fin (2 * n)} (h : u' ≠ v) (h' : v' ≠ u) (s s' : ZMod q)
    (r : Arr q n) : smv u u' s (smv v v' s' r) = smv v v' s' (smv u u' s r) := by
  simp only [smv, shear_shear, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.single_mul_single_of_ne _ _ _ _ h',
    Matrix.one_mul, Matrix.mul_one]
  congr 1 <;> abel

/-- The Heisenberg relation of two consecutive shears. -/
theorem smv_smv_consecutive {v u u' : Fin (2 * n)} (hvu : v ≠ u) (huu' : u ≠ u') (hvu' : v ≠ u')
    (s s' : ZMod q) (r : Arr q n) :
    smv u u' s (smv v u s' r) = smv v u s' (smv u u' s (smv v u' (-(s' * s)) r)) := by
  simp only [smv, shear_shear, single_neg_rect, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hvu'.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hvu.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ huu'.symm, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero]
  congr 1 <;> abel

end Arr

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
