module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.Basic
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Projections

/-!
# Averages of finite unitary actions

The average of a finite abelian group of unitaries is an orthogonal projection.  If translations
`X a` and shears `S s` satisfy the Heisenberg relation `S s X a = Z (s • a) X a S s` with a central
action `Z`, their averages meet at angle `(card K)^(-1/2)` away from the invariants of `Z`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An action of an additive group by unitary operators. -/
structure IsUnitaryAction {A : Type*} [AddCommGroup A] (X : A → E →ₗ[ℂ] E) : Prop where
  zero : ∀ x, X 0 x = x
  add : ∀ a b x, X (a + b) x = X a (X b x)
  symm : ∀ a x y, ⟪X a x, y⟫_ℂ = ⟪x, X (-a) y⟫_ℂ

/-- The average of a finite family of operators. -/
noncomputable def avg {A : Type*} [Fintype A] (X : A → E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a, X a

theorem avg_apply {A : Type*} [Fintype A] (X : A → E →ₗ[ℂ] E) (x : E) :
    avg X x = (Fintype.card A : ℂ)⁻¹ • ∑ a, X a x := by
  simp [avg, LinearMap.sum_apply]

/-- An operator that intertwines termwise intertwines averages. -/
theorem map_avg {A : Type*} [Fintype A] (X : A → E →ₗ[ℂ] E) (T : E →ₗ[ℂ] E) (x : E) :
    T (avg X x) = (Fintype.card A : ℂ)⁻¹ • ∑ a, T (X a x) := by
  rw [avg_apply, map_smul, map_sum]

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (y : E) :
    (Fintype.card A : ℂ)⁻¹ • ∑ _a : A, y = y := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

namespace IsUnitaryAction

variable {A : Type*} [AddCommGroup A] [Fintype A] {X : A → E →ₗ[ℂ] E}

theorem apply_avg (hX : IsUnitaryAction X) (a : A) (x : E) : X a (avg X x) = avg X x := by
  rw [map_avg, avg_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft a) fun b => X b x]
  exact Finset.sum_congr rfl fun b _ => (hX.add a b x).symm

theorem avg_apply_act (hX : IsUnitaryAction X) (a : A) (x : E) : avg X (X a x) = avg X x := by
  rw [avg_apply, avg_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight a) fun b => X b x]
  exact Finset.sum_congr rfl fun b _ => (hX.add b a x).symm

theorem avg_eq_of_fixed (x : E) (h : ∀ a, X a x = x) : avg X x = x := by
  rw [avg_apply, Finset.sum_congr rfl fun a _ => h a, avg_const]

theorem fixed_of_avg_eq (hX : IsUnitaryAction X) {x : E} (h : avg X x = x) (a : A) : X a x = x := by
  rw [← h, hX.apply_avg]

theorem isProj_avg (hX : IsUnitaryAction X) : IsProj (avg X) where
  symm x y := by
    rw [avg_apply, avg_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
    congr 1
    · simp
    · rw [← Equiv.sum_comp (Equiv.neg A) fun b => ⟪x, X b y⟫_ℂ]
      exact Finset.sum_congr rfl fun a _ => hX.symm a x y
  idem x := avg_eq_of_fixed _ fun a => hX.apply_avg a x

end IsUnitaryAction

/-- Averages of commuting families commute. -/
theorem avg_comm {A B : Type*} [Fintype A] [Fintype B] {X : A → E →ₗ[ℂ] E} {Y : B → E →ₗ[ℂ] E}
    (h : ∀ a b x, X a (Y b x) = Y b (X a x)) (x : E) : avg X (avg Y x) = avg Y (avg X x) := by
  rw [map_avg Y (avg X), map_avg X (avg Y), Finset.sum_congr rfl fun b _ => avg_apply X (Y b x),
    Finset.sum_congr rfl fun a _ => avg_apply Y (X a x), ← Finset.smul_sum, ← Finset.smul_sum,
    smul_comm, Finset.sum_comm]
  simp only [h]

section Heisenberg

variable {K A : Type*} [Field K] [Fintype K] [AddCommGroup A] [Fintype A] [Module K A]
  {X Z : A → E →ₗ[ℂ] E} {S : K → E →ₗ[ℂ] E}

/-- **Angle between translations and shears.** -/
theorem heisenberg_angle (hX : IsUnitaryAction X) (hZ : IsUnitaryAction Z)
    (hS : IsUnitaryAction S) (hrel : ∀ s a x, S s (X a x) = Z (s • a) (X a (S s x)))
    (hZX : ∀ a b x, Z a (X b x) = X b (Z a x)) (hZS : ∀ a s x, Z a (S s x) = S s (Z a x))
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ^ 2 = (Fintype.card K : ℝ)⁻¹) (f : E) :
    -(ε * (‖f - avg X f‖ ^ 2 + ‖f - avg S f‖ ^ 2))
      ≤ 2 * (⟪f - avg X f, f - avg S f⟫_ℂ).re := by
  classical
  refine angle_bound hX.isProj_avg hS.isProj_avg hZ.isProj_avg (avg_comm hZX) (avg_comm hZS)
    ?_ hε ?_ f
  · intro x hx
    have hfix : ∀ a, Z a x = x := hZ.fixed_of_avg_eq hx
    have hc : ∀ a s, X a (S s x) = S s (X a x) := by
      intro a s
      rw [hrel, hZX, hZS, hfix]
    rw [map_avg S (avg X), map_avg X (avg S), Finset.sum_congr rfl fun b _ => avg_apply X (S b x),
      Finset.sum_congr rfl fun a _ => avg_apply S (X a x), ← Finset.smul_sum, ← Finset.smul_sum,
      smul_comm, Finset.sum_comm]
    simp only [hc]
  · intro x hx
    have hterm : ∀ s : K, avg X (S s (avg X x)) = if s = 0 then avg X x else 0 := by
      intro s
      split
      · next h => rw [h, hS.zero, hX.isProj_avg.idem]
      · next h =>
        have h1 : ∀ a, avg X (S s (X a x)) = Z (s • a) (avg X (S s x)) := by
          intro a
          have hz : ∀ y, avg X (Z (s • a) y) = Z (s • a) (avg X y) := by
            intro y
            rw [map_avg, avg_apply]
            simp only [hZX]
          rw [hrel, hz, hX.avg_apply_act]
        have h2 : avg X (S s (avg X x)) = avg Z (avg X (S s x)) := by
          rw [map_avg X (S s), map_smul, map_sum, Finset.sum_congr rfl fun a _ => h1 a,
            avg_apply Z]
          congr 1
          exact Equiv.sum_comp (Equiv.smulRight h) fun b => Z b (avg X (S s x))
        have h3 : avg Z (S s x) = S s (avg Z x) := by
          rw [map_avg Z (S s), avg_apply Z]
          simp only [hZS]
        rw [h2, avg_comm hZX, h3, hx, map_zero, map_zero]
    rw [map_avg S (avg X), Finset.sum_congr rfl fun s _ => hterm s,
      Finset.sum_ite_eq' Finset.univ (0 : K) fun _ => avg X x, hε2]
    simp

end Heisenberg

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
