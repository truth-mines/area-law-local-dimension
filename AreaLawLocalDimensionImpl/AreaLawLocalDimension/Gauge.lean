module

public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Configurations

/-!
# A cubic phase that makes every move local

Without a phase, right translations carry the global scalar of the mismatch.  The coboundary of the
cubic function `∑ V Y (I - accumulated U Y)` replaces it by a scalar computed from the data at the
sites where the move acts.
-/

@[expose] public section

open scoped BigOperators

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

section Scalar

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Partial sums up to and including a position. -/
def psum (f : Fin m → R) (t : Fin m) : R := ∑ x, if x ≤ t then f x else 0

theorem psum_add (f g : Fin m → R) (t : Fin m) :
    psum (fun x => f x + g x) t = psum f t + psum g t := by
  rw [psum, psum, psum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

theorem psum_single (t₀ : Fin m) (c : R) (t : Fin m) :
    psum (fun x => if t₀ = x then c else 0) t = if t₀ ≤ t then c else 0 := by
  rw [psum, Fintype.sum_eq_single t₀]
  · simp
  · intro x hx
    simp [hx.symm]

theorem psum_succ (f : Fin m → R) {t t' : Fin m} (h : t.val + 1 = t'.val) :
    psum f t' = psum f t + f t' := by
  rw [psum, psum, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single t']
  · have h1 : ¬ t' ≤ t := by rw [Fin.le_def]; omega
    simp [h1]
  · intro x hx
    have h1 : x ≤ t' ↔ x ≤ t := by
      rw [Fin.le_def, Fin.le_def]
      have : x.val ≠ t'.val := fun h' => hx (Fin.ext h')
      omega
    simp [h1]

theorem psum_first (f : Fin m → R) {t : Fin m} (h : ∀ x, x < t → f x = 0) : psum f t = f t := by
  rw [psum, Fintype.sum_eq_single t]
  · simp
  · intro x hx
    split_ifs with h1
    · exact h x (lt_of_le_of_ne h1 hx)
    · rfl

theorem psum_last (f : Fin m → R) {t : Fin m} (h : ∀ x, t < x → f x = 0) :
    psum f t = ∑ x, f x := by
  rw [psum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h1
  · rfl
  · exact (h x (not_le.mp h1)).symm

/-- One entry of the cubic phase. -/
def cub (u v y : Fin m → R) (i : R) : R := ∑ t, v t * y t * (i - psum (fun x => u x * y x) t)

theorem cub_shear (u v y : Fin m → R) (i s : R) {t t' : Fin m} (h : t.val + 1 = t'.val) :
    cub (fun x => u x - if t' = x then u t * s else 0)
        (fun x => v x - if t' = x then v t * s else 0)
        (fun x => y x + if t = x then s * y t' else 0) i - cub u v y i
      = s * v t * y t' * (u t' * y t' - u t * y t - s * u t * y t') := by
  have hne : t ≠ t' := fun h' => by rw [h'] at h; omega
  have hp : ∀ x, psum (fun x => (u x - if t' = x then u t * s else 0) *
      (y x + if t = x then s * y t' else 0)) x = psum (fun x => u x * y x) x +
        ((if t ≤ x then s * u t * y t' else 0) + if t' ≤ x then -(s * u t * y t') else 0) := by
    intro x
    rw [← psum_single, ← psum_single, ← psum_add, ← psum_add]
    congr 1
    ext x
    by_cases h1 : t = x
    · subst h1; simp [hne.symm]; ring
    · by_cases h2 : t' = x
      · subst h2; simp [hne]; ring
      · simp [h1, h2]
  rw [cub, cub, ← Finset.sum_sub_distrib, Fintype.sum_eq_add t t' hne]
  · rw [hp, hp, psum_succ _ h]
    have h1 : ¬ t' ≤ t := by rw [Fin.le_def]; omega
    have h2 : t ≤ t' := by rw [Fin.le_def]; omega
    simp only [hne, hne.symm, h1, h2, le_refl, ite_true, ite_false]
    ring
  · rintro x ⟨hx, hx'⟩
    have h1 : t ≤ x ↔ t' ≤ x := by
      rw [Fin.le_def, Fin.le_def]
      have : x.val ≠ t.val := fun h' => hx (Fin.ext h')
      omega
    rw [hp]
    simp only [Ne.symm hx, Ne.symm hx', h1, ite_false, sub_zero, add_zero]
    split_ifs <;> ring

theorem cub_left (u v y : Fin m → R) (i w₁ w₂ : R) {t : Fin m} (hu : ∀ x, x < t → u x = 0)
    (hv : ∀ x, x < t → v x = 0) :
    cub (fun x => u x + if t = x then w₁ else 0) (fun x => v x + if t = x then w₂ else 0) y
        (i + w₁ * y t) - cub u v y i = w₂ * (y t * (i - u t * y t)) := by
  have hp : ∀ x, psum (fun x => (u x + if t = x then w₁ else 0) * y x) x =
      psum (fun x => u x * y x) x + if t ≤ x then w₁ * y t else 0 := by
    intro x
    rw [← psum_single, ← psum_add]
    congr 1
    ext x
    by_cases h1 : t = x
    · subst h1; simp; ring
    · simp [h1]
  rw [cub, cub, ← Finset.sum_sub_distrib, Fintype.sum_eq_single t]
  · rw [hp, psum_first _ fun x hx => by rw [hu x hx, zero_mul]]
    simp only [le_refl, ite_true]
    ring
  · intro x hx
    rw [hp]
    by_cases h1 : t ≤ x
    · simp only [Ne.symm hx, h1, ite_true, ite_false]
      ring
    · rw [hv x (not_le.mp h1)]
      simp [Ne.symm hx]

theorem cub_right (u v y : Fin m → R) (i w : R) {t : Fin m} (hy : ∀ x, t < x → y x = 0) :
    cub u v (fun x => y x + if t = x then w else 0) i - cub u v y i
      = v t * (w * (i - ∑ x, u x * y x) - w * y t * u t - w ^ 2 * u t) := by
  have hp : ∀ x, psum (fun x => u x * (y x + if t = x then w else 0)) x =
      psum (fun x => u x * y x) x + if t ≤ x then u t * w else 0 := by
    intro x
    rw [← psum_single, ← psum_add]
    congr 1
    ext x
    by_cases h1 : t = x
    · subst h1; simp; ring
    · simp [h1]
  rw [cub, cub, ← Finset.sum_sub_distrib, Fintype.sum_eq_single t]
  · rw [hp, psum_last _ fun x hx => by rw [hy x hx, mul_zero]]
    simp only [le_refl, ite_true]
    ring
  · intro x hx
    rw [hp]
    by_cases h1 : t ≤ x
    · rw [hy x (lt_of_le_of_ne h1 (Ne.symm hx))]
      simp [Ne.symm hx]
    · simp only [Ne.symm hx, h1, ite_false]
      ring

end Scalar

namespace Arr

variable {q n : ℕ}

/-- The cubic phase. -/
def gauge (r : Arr q n) : ZMod q :=
  ∑ a, ∑ b, cub (r.U a) (r.V a) (fun t => r.Y t b) (r.I a b)

/-- The phase of a shear is computed from its two sites. -/
theorem gauge_smv (r : Arr q n) (s : ZMod q) {t t' : Fin (2 * n)} (h : t.val + 1 = t'.val) :
    (smv t t' s r).gauge - r.gauge = ∑ a, ∑ b, s * r.V a t * r.Y t' b *
      (r.U a t' * r.Y t' b - r.U a t * r.Y t b - s * r.U a t * r.Y t' b) := by
  simp only [gauge, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← cub_shear (r.U a) (r.V a) (fun t => r.Y t b) (r.I a b) s h]
  congr 2
  · ext x; exact smv_U t t' s r a x
  · ext x; exact smv_V t t' s r a x
  · ext x; exact smv_Y t t' s r x b

/-- The phase of a left translation at the first site of its row is computed from this site. -/
theorem gauge_lmv {r : Arr q n} (hr : r.Supp) (a : Fin n) (w : ZMod q × ZMod q) :
    (lmv a (lft a) w r).gauge - r.gauge =
      ∑ b, w.2 * (r.Y (lft a) b * (r.I a b - r.U a (lft a) * r.Y (lft a) b)) := by
  simp only [gauge, ← Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← cub_left (r.U a) (r.V a) (fun t => r.Y t b) (r.I a b) w.1 w.2 (t := lft a)
      (fun x hx => hr.U a x hx) (fun x hx => hr.V a x hx)]
    congr 2
    · ext x; rw [lmv_U]; simp
    · ext x; rw [lmv_V]; simp
    · rw [lmv_I]; simp
  · intro a' ha'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [sub_eq_zero]
    congr 1
    · ext x; rw [lmv_U]; simp [Ne.symm ha']
    · ext x; rw [lmv_V]; simp [Ne.symm ha']
    · rw [lmv_I]; simp [Ne.symm ha']

/-- The phase of a right translation at the last site of its column is computed from this site. -/
theorem gauge_rmv {r : Arr q n} (hr : r.Supp) (b : Fin n) (w : ZMod q) :
    (rmv (rgt b) b w r).gauge - r.gauge + rres (rgt b) b w r =
      ∑ a, r.V a (rgt b) * (w * r.J a b - w * r.Y (rgt b) b * r.U a (rgt b)
        - w ^ 2 * r.U a (rgt b)) := by
  have h1 : rres (rgt b) b w r = -∑ a, r.V a (rgt b) * w * r.defect a b := by
    rw [rres, res]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_single b]
    · simp
    · intro b' hb'
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb', zero_mul]
  rw [h1, ← sub_eq_add_neg]
  simp only [gauge, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single b]
  · have h2 := cub_right (r.U a) (r.V a) (fun t => r.Y t b) (r.I a b) w (t := rgt b)
      (fun x hx => hr.Y x b hx)
    have h3 : cub ((rmv (rgt b) b w r).U a) ((rmv (rgt b) b w r).V a)
        (fun t => (rmv (rgt b) b w r).Y t b) ((rmv (rgt b) b w r).I a b) =
        cub (r.U a) (r.V a) (fun x => r.Y x b + if rgt b = x then w else 0) (r.I a b) := by
      congr 1
      ext x; rw [rmv_Y]; simp
    rw [h3, h2, defect, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    ring
  · intro b' hb'
    rw [sub_eq_zero]
    congr 1
    ext x; rw [rmv_Y]; simp [Ne.symm hb']

end Arr

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
