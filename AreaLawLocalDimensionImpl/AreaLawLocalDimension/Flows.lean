module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Averages

/-!
# Weighted permutation actions

An action of a finite abelian group on a finite set, together with a cocycle with values in the
integers modulo `q`, acts unitarily on functions.  A coboundary may be added to the cocycle; it is
the exponent of a diagonal change of basis and drops out of every relation between such actions.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {q : ℕ} {C : Type*}

section

variable [NeZero q]

/-- Composition with `σ`, multiplied by the character of the cocycle `r` and of the coboundary
of `φ`. -/
noncomputable def gop (φ : C → ZMod q) (σ : C → C) (r : C → ZMod q) :
    EuclideanSpace ℂ C →ₗ[ℂ] EuclideanSpace ℂ C where
  toFun f := WithLp.toLp 2 fun c => ZMod.stdAddChar (φ (σ c) - φ c + r c) * f (σ c)
  map_add' f g := by ext c; simp [mul_add]
  map_smul' a f := by ext c; simp [mul_left_comm]

theorem gop_apply (φ : C → ZMod q) (σ : C → C) (r : C → ZMod q) (f : EuclideanSpace ℂ C) (c : C) :
    gop φ σ r f c = ZMod.stdAddChar (φ (σ c) - φ c + r c) * f (σ c) := rfl

theorem gop_gop (φ : C → ZMod q) (σ τ : C → C) (r s : C → ZMod q) (f : EuclideanSpace ℂ C) :
    gop φ σ r (gop φ τ s f) = gop φ (fun c => τ (σ c)) (fun c => r c + s (σ c)) f := by
  ext c
  rw [gop_apply, gop_apply, gop_apply, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem gop_congr {φ : C → ZMod q} {σ τ : C → C} {r s : C → ZMod q} (h : ∀ c, σ c = τ c)
    (h' : ∀ c, r c = s c) : gop φ σ r = gop φ τ s := by
  rw [funext h, funext h']

theorem gop_comm {φ : C → ZMod q} {σ τ : C → C} {r s : C → ZMod q}
    (h : ∀ c, σ (τ c) = τ (σ c)) (h' : ∀ c, r c + s (σ c) = s c + r (τ c))
    (f : EuclideanSpace ℂ C) :
    gop φ σ r (gop φ τ s f) = gop φ τ s (gop φ σ r f) := by
  rw [gop_gop, gop_gop, gop_congr (fun c => (h c).symm) h']

end

/-- An action together with a cocycle. -/
structure IsFlow {A : Type*} [AddCommGroup A] (σ : A → C → C) (r : A → C → ZMod q) : Prop where
  zero : ∀ c, σ 0 c = c
  add : ∀ a b c, σ (a + b) c = σ b (σ a c)
  phase : ∀ a b c, r (a + b) c = r a c + r b (σ a c)

theorem IsFlow.phase_zero {A : Type*} [AddCommGroup A] {σ : A → C → C} {r : A → C → ZMod q}
    (h : IsFlow σ r) (c : C) : r 0 c = 0 := by
  have := h.phase 0 0 c
  rw [add_zero, h.zero] at this
  simpa using this

theorem IsFlow.isUnitaryAction [NeZero q] [Fintype C] {A : Type*} [AddCommGroup A] {σ : A → C → C}
    {r : A → C → ZMod q} (h : IsFlow σ r) (φ : C → ZMod q) :
    IsUnitaryAction fun a => gop φ (σ a) (r a) where
  zero f := by
    ext c
    rw [gop_apply, h.zero, h.phase_zero]
    simp
  add a b f := by
    rw [gop_gop, gop_congr (h.add a b) (h.phase a b)]
  symm a f g := by
    have h1 : ∀ c, σ (-a) (σ a c) = c := fun c => by rw [← h.add, add_neg_cancel, h.zero]
    have h2 : ∀ c, σ a (σ (-a) c) = c := fun c => by rw [← h.add, neg_add_cancel, h.zero]
    let e : C ≃ C := ⟨σ (-a), σ a, h2, h1⟩
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ⟪gop φ (σ a) (r a) f (σ (-a) c), g (σ (-a) c)⟫_ℂ = ⟪f c, gop φ (σ (-a)) (r (-a)) g c⟫_ℂ
    rw [gop_apply, gop_apply, h2]
    have h3 : r (-a) c = -r a (σ (-a) c) := by
      have := h.phase (-a) a c
      rw [neg_add_cancel, h.phase_zero] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    have h4 : φ c - φ (σ (-a) c) + r a (σ (-a) c) = -(φ (σ (-a) c) - φ c + r (-a) c) := by
      rw [h3]; ring
    simp only [RCLike.inner_apply, map_mul, h4]
    rw [AddChar.map_neg_eq_conj, Complex.conj_conj]
    ring

theorem isFlow_zero_phase {A : Type*} [AddCommGroup A] {σ : A → C → C}
    (h0 : ∀ c, σ 0 c = c) (h1 : ∀ a b c, σ (a + b) c = σ b (σ a c)) :
    IsFlow (q := q) σ (fun _ _ => 0) :=
  ⟨h0, h1, fun _ _ _ => (add_zero _).symm⟩

theorem IsUnitaryAction.neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Type*} [AddCommGroup A] {X : A → E →ₗ[ℂ] E} (h : IsUnitaryAction X) :
    IsUnitaryAction fun a => X (-a) where
  zero x := by rw [neg_zero, h.zero]
  add a b x := by rw [neg_add, h.add]
  symm a x y := h.symm (-a) x y

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
