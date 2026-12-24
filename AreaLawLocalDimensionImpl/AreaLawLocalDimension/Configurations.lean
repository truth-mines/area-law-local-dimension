module

public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Arrays
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Flows

/-!
# The configuration space and the local actions on it

Column `t` of `U` and `V` and row `t` of `Y` sit at site `t`.  The entries are required to vanish
where `t < a` and where `n + b < t`; this makes the accumulated phase of every move local.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {q n : ℕ}

/-- The site of the left half with index `a`. -/
def lft (a : Fin n) : Fin (2 * n) := ⟨a, by omega⟩

/-- The site of the right half with index `b`. -/
def rgt (b : Fin n) : Fin (2 * n) := ⟨n + b, by omega⟩

/-- Vanishing conditions on the clock matrices. -/
structure Arr.Supp (r : Arr q n) : Prop where
  U : ∀ (a : Fin n) (t : Fin (2 * n)), t.val < a.val → r.U a t = 0
  V : ∀ (a : Fin n) (t : Fin (2 * n)), t.val < a.val → r.V a t = 0
  Y : ∀ (t : Fin (2 * n)) (b : Fin n), n + b.val < t.val → r.Y t b = 0

namespace Arr

theorem supp_lmv {a : Fin n} {t : Fin (2 * n)} (h : a.val ≤ t.val) (w : ZMod q × ZMod q)
    {r : Arr q n} (hr : r.Supp) : (lmv a t w r).Supp where
  U a' t' h' := by
    rw [lmv_U, hr.U a' t' h', zero_add, ite_eq_right]
    rintro ⟨rfl, rfl⟩; omega
  V a' t' h' := by
    rw [lmv_V, hr.V a' t' h', zero_add, ite_eq_right]
    rintro ⟨rfl, rfl⟩; omega
  Y := hr.Y

theorem supp_rmv {t : Fin (2 * n)} {b : Fin n} (h : t.val ≤ n + b.val) (w : ZMod q)
    {r : Arr q n} (hr : r.Supp) : (rmv t b w r).Supp where
  U := hr.U
  V := hr.V
  Y t' b' h' := by
    rw [rmv_Y, hr.Y t' b' h', zero_add, ite_eq_right]
    rintro ⟨rfl, rfl⟩; omega

theorem supp_smv {t t' : Fin (2 * n)} (h : t < t') (s : ZMod q) {r : Arr q n} (hr : r.Supp) :
    (smv t t' s r).Supp where
  U a u h' := by
    rw [smv_U, hr.U a u h', zero_sub, neg_eq_zero]
    split_ifs with hu
    · subst hu; rw [hr.U a t (lt_trans h h'), zero_mul]
    · rfl
  V a u h' := by
    rw [smv_V, hr.V a u h', zero_sub, neg_eq_zero]
    split_ifs with hu
    · subst hu; rw [hr.V a t (lt_trans h h'), zero_mul]
    · rfl
  Y u b h' := by
    rw [smv_Y, hr.Y u b h', zero_add]
    split_ifs with hu
    · subst hu; rw [hr.Y t' b (lt_trans h' h), mul_zero]
    · rfl

end Arr

/-- Configurations of the chain. -/
abbrev Conf (q n : ℕ) := {r : Arr q n // r.Supp}

noncomputable instance [NeZero q] : Fintype (Conf q n) :=
  Fintype.ofInjective (fun c => (c.1.U, c.1.V, c.1.Y, c.1.I, c.1.J)) fun c c' h => by
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Arr.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

/-- Left translation of an allowed clock entry. -/
def Lm (a : Fin n) (t : Fin (2 * n)) (h : a.val ≤ t.val) (w : ZMod q × ZMod q) (c : Conf q n) :
    Conf q n := ⟨c.1.lmv a t w, Arr.supp_lmv h w c.2⟩

/-- Right translation of an allowed clock entry. -/
def Rm (t : Fin (2 * n)) (b : Fin n) (h : t.val ≤ n + b.val) (w : ZMod q) (c : Conf q n) :
    Conf q n := ⟨c.1.rmv t b w, Arr.supp_rmv h w c.2⟩

/-- Shear between two sites. -/
def Sm (t t' : Fin (2 * n)) (h : t < t') (s : ZMod q) (c : Conf q n) :
    Conf q n := ⟨c.1.smv t t' s, Arr.supp_smv h s c.2⟩

theorem isFlow_Lm (a : Fin n) (t : Fin (2 * n)) (h : a.val ≤ t.val) :
    IsFlow (q := q) (Lm (q := q) a t h) (fun _ _ => 0) :=
  isFlow_zero_phase (fun c => Subtype.ext (Arr.lmv_zero a t c.1))
    fun w w' c => Subtype.ext (Arr.lmv_add a t w w' c.1)

theorem isFlow_Rm (t : Fin (2 * n)) (b : Fin n) (h : t.val ≤ n + b.val) :
    IsFlow (q := q) (Rm (q := q) t b h) (fun w c => c.1.rres t b w) :=
  ⟨fun c => Subtype.ext (Arr.rmv_zero t b c.1),
    fun w w' c => Subtype.ext (Arr.rmv_add t b w w' c.1), fun w w' c => Arr.rres_add t b w w' c.1⟩

theorem isFlow_Sm (t t' : Fin (2 * n)) (h : t < t') :
    IsFlow (q := q) (Sm (q := q) t t' h) (fun _ _ => 0) :=
  isFlow_zero_phase (fun c => Subtype.ext (Arr.smv_zero t t' c.1))
    fun s s' c => Subtype.ext (Arr.smv_add h.ne s s' c.1)

section Operators

variable [NeZero q] (φ : Conf q n → ZMod q)

/-- The operators of left translations. -/
noncomputable def LA (a : Fin n) (t : Fin (2 * n)) (h : a.val ≤ t.val) (w : ZMod q × ZMod q) :
    EuclideanSpace ℂ (Conf q n) →ₗ[ℂ] EuclideanSpace ℂ (Conf q n) :=
  gop φ (Lm a t h w) fun _ => 0

/-- The operators of right translations. -/
noncomputable def RA (t : Fin (2 * n)) (b : Fin n) (h : t.val ≤ n + b.val) (w : ZMod q) :
    EuclideanSpace ℂ (Conf q n) →ₗ[ℂ] EuclideanSpace ℂ (Conf q n) :=
  gop φ (Rm t b h w) fun c => c.1.rres t b w

/-- The operators of shears. -/
noncomputable def SA (t t' : Fin (2 * n)) (h : t < t') (s : ZMod q) :
    EuclideanSpace ℂ (Conf q n) →ₗ[ℂ] EuclideanSpace ℂ (Conf q n) :=
  gop φ (Sm t t' h s) fun _ => 0

theorem isUnitaryAction_LA (a : Fin n) (t : Fin (2 * n)) (h : a.val ≤ t.val) :
    IsUnitaryAction (LA φ a t h) := (isFlow_Lm a t h).isUnitaryAction φ

theorem isUnitaryAction_RA (t : Fin (2 * n)) (b : Fin n) (h : t.val ≤ n + b.val) :
    IsUnitaryAction (RA φ t b h) := (isFlow_Rm t b h).isUnitaryAction φ

theorem isUnitaryAction_SA (t t' : Fin (2 * n)) (h : t < t') :
    IsUnitaryAction (SA φ t t' h) := (isFlow_Sm t t' h).isUnitaryAction φ

variable (f : EuclideanSpace ℂ (Conf q n))

theorem LA_LA (a a' : Fin n) (t t' : Fin (2 * n)) (h : a.val ≤ t.val) (h' : a'.val ≤ t'.val)
    (w w' : ZMod q × ZMod q) :
    LA φ a t h w (LA φ a' t' h' w' f) = LA φ a' t' h' w' (LA φ a t h w f) :=
  gop_comm (σ := Lm a t h w) (τ := Lm a' t' h' w') (r := fun _ => 0) (s := fun _ => 0)
    (fun c => Subtype.ext (Arr.lmv_comm a a' t t' w w' c.1)) (fun _ => rfl) f

theorem RA_RA (t t' : Fin (2 * n)) (b b' : Fin n) (h : t.val ≤ n + b.val)
    (h' : t'.val ≤ n + b'.val) (w w' : ZMod q) :
    RA φ t b h w (RA φ t' b' h' w' f) = RA φ t' b' h' w' (RA φ t b h w f) :=
  gop_comm (σ := Rm t b h w) (τ := Rm t' b' h' w') (r := fun c => c.1.rres t b w)
    (s := fun c => c.1.rres t' b' w') (fun c => Subtype.ext (Arr.rmv_comm t t' b b' w w' c.1))
    (fun c => by
      change c.1.rres t b w + (c.1.rmv t b w).rres t' b' w' =
        c.1.rres t' b' w' + (c.1.rmv t' b' w').rres t b w
      rw [Arr.rres_rmv, Arr.rres_rmv, add_comm]) f

theorem LA_RA (a b : Fin n) (t t' : Fin (2 * n)) (h : a.val ≤ t.val) (h' : t'.val ≤ n + b.val)
    (htt' : t ≠ t') (w : ZMod q × ZMod q) (w' : ZMod q) :
    LA φ a t h w (RA φ t' b h' w' f) = RA φ t' b h' w' (LA φ a t h w f) :=
  gop_comm (σ := Lm a t h w) (τ := Rm t' b h' w') (r := fun _ => 0)
    (s := fun c => c.1.rres t' b w') (fun c => Subtype.ext (Arr.lmv_rmv htt' a b w w' c.1))
    (fun c => by
      change 0 + (c.1.lmv a t w).rres t' b w' = c.1.rres t' b w' + 0
      rw [Arr.rres_lmv htt', add_comm]) f

theorem LA_SA (a : Fin n) (t u u' : Fin (2 * n)) (h : a.val ≤ t.val) (h' : u < u') (ht : t ≠ u)
    (w : ZMod q × ZMod q) (s : ZMod q) :
    LA φ a t h w (SA φ u u' h' s f) = SA φ u u' h' s (LA φ a t h w f) :=
  gop_comm (σ := Lm a t h w) (τ := Sm u u' h' s) (r := fun _ => 0) (s := fun _ => 0)
    (fun c => Subtype.ext (Arr.lmv_smv h'.ne ht a w s c.1)) (fun _ => rfl) f

theorem RA_SA (b : Fin n) (t u u' : Fin (2 * n)) (h : t.val ≤ n + b.val) (h' : u < u')
    (ht : u' ≠ t) (w s : ZMod q) :
    RA φ t b h w (SA φ u u' h' s f) = SA φ u u' h' s (RA φ t b h w f) :=
  gop_comm (σ := Rm t b h w) (τ := Sm u u' h' s) (r := fun c => c.1.rres t b w)
    (s := fun _ => 0) (fun c => Subtype.ext (Arr.rmv_smv h'.ne ht b w s c.1))
    (fun c => by
      change c.1.rres t b w + 0 = 0 + (c.1.smv u u' s).rres t b w
      rw [Arr.rres_smv h'.ne ht, add_comm]) f

theorem SA_SA (u u' v v' : Fin (2 * n)) (h : u < u') (h' : v < v') (h₁ : u' ≠ v) (h₂ : v' ≠ u)
    (s s' : ZMod q) :
    SA φ u u' h s (SA φ v v' h' s' f) = SA φ v v' h' s' (SA φ u u' h s f) :=
  gop_comm (σ := Sm u u' h s) (τ := Sm v v' h' s') (r := fun _ => 0) (s := fun _ => 0)
    (fun c => Subtype.ext (Arr.smv_comm h₁ h₂ s s' c.1)) (fun _ => rfl) f

/-- Shears and left translations at their first site generate left translations at the second. -/
theorem SA_LA (a : Fin n) (u u' : Fin (2 * n)) (h : a.val ≤ u.val) (h' : u < u')
    (h'' : a.val ≤ u'.val) (w : ZMod q × ZMod q) (s : ZMod q) :
    SA φ u u' h' s (LA φ a u h w f) =
      LA φ a u' h'' (s • w) (LA φ a u h w (SA φ u u' h' s f)) := by
  simp only [SA, LA, gop_gop, add_zero]
  exact LinearMap.congr_fun (gop_congr (fun c => Subtype.ext (Arr.lmv_smv_same h'.ne a w s c.1))
    fun _ => rfl) f

/-- Shears and right translations at their second site generate right translations at the first. -/
theorem SA_RA (b : Fin n) (u u' : Fin (2 * n)) (h : u'.val ≤ n + b.val) (h' : u < u')
    (h'' : u.val ≤ n + b.val) (w s : ZMod q) :
    SA φ u u' h' s (RA φ u' b h w f) =
      RA φ u b h'' (-(s • w)) (RA φ u' b h w (SA φ u u' h' s f)) := by
  simp only [SA, RA, gop_gop, add_zero, zero_add]
  exact LinearMap.congr_fun (gop_congr (fun c => Subtype.ext (Arr.rmv_smv_same h'.ne b w s c.1))
    fun c => Arr.rres_smv_same h'.ne b w s c.1) f

/-- Consecutive shears generate the shear between the outer sites. -/
theorem SA_SA_consecutive (v u u' : Fin (2 * n)) (h : v < u) (h' : u < u') (s s' : ZMod q) :
    SA φ v u h s (SA φ u u' h' s' f) =
      SA φ v u' (h.trans h') (-(s • s')) (SA φ u u' h' s' (SA φ v u h s f)) := by
  simp only [SA, gop_gop, add_zero]
  exact LinearMap.congr_fun (gop_congr
    (fun c => Subtype.ext (Arr.smv_smv_consecutive h.ne h'.ne (h.trans h').ne s' s c.1))
    fun _ => rfl) f

end Operators

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
