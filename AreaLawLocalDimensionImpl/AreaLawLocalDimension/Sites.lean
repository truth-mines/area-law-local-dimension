module

public import Mathlib.GroupTheory.Coset.Card
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Chain
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Gap
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Gauge
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Locality

/-!
# Tensor factors of the configuration space

The data at a site consist of a column of `U` and `V`, a row of `Y`, and a row of `I` (left half)
or a column of `J` (right half).  The configuration space is the full product of the sets of
allowed site data, so it is the basis of a chain.  The allowed data at a site form a group, hence
the local dimensions divide `q ^ (4 n)`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

open Core.OperatorTheory.ManyBody.LiebRobinson

variable {q n : ℕ}

/-- The data of an array at a site. -/
def siteData (t : Fin (2 * n)) (r : Arr q n) :
    (Fin n → ZMod q) × (Fin n → ZMod q) × (Fin n → ZMod q) × (Fin n → ZMod q) :=
  (fun a => r.U a t, fun a => r.V a t, fun b => r.Y t b,
    if h : t.val < n then r.I ⟨t, h⟩ else fun a => r.J a ⟨t - n, by omega⟩)

theorem siteData_eq_iff {t : Fin (2 * n)} {r r' : Arr q n} :
    siteData t r = siteData t r' ↔ (∀ a, r.U a t = r'.U a t) ∧ (∀ a, r.V a t = r'.V a t) ∧
      (∀ b, r.Y t b = r'.Y t b) ∧ (∀ a, t = lft a → ∀ b, r.I a b = r'.I a b) ∧
      ∀ b, t = rgt b → ∀ a, r.J a b = r'.J a b := by
  simp only [siteData, Prod.mk.injEq, funext_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  by_cases h : t.val < n
  · simp only [h, dite_true]
    constructor
    · refine fun h' => ⟨?_, ?_⟩
      · rintro a rfl b
        exact h' b
      · rintro b rfl
        exact absurd h (by simp [rgt])
    · exact fun h' => h'.1 ⟨t, h⟩ rfl
  · simp only [h, dite_false]
    constructor
    · refine fun h' => ⟨?_, ?_⟩
      · rintro a rfl
        exact absurd a.2 h
      · rintro b rfl a
        have hb : (⟨(rgt b).val - n, by simp only [rgt]; omega⟩ : Fin n) = b :=
          Fin.ext (by simp [rgt])
        have := h' a
        rwa [hb] at this
    · exact fun h' => h'.2 ⟨t - n, by omega⟩ (Fin.ext (by simp only [rgt]; omega))

theorem siteData_add (t : Fin (2 * n)) (r r' : Arr q n) :
    siteData t ⟨r.U + r'.U, r.V + r'.V, r.Y + r'.Y, r.I + r'.I, r.J + r'.J⟩ =
      siteData t r + siteData t r' := by
  simp only [siteData, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨rfl, rfl, rfl, ?_⟩
  split_ifs <;> rfl

/-- Allowed data at a site. -/
def siteGroup (q n : ℕ) (t : Fin (2 * n)) : AddSubgroup
    ((Fin n → ZMod q) × (Fin n → ZMod q) × (Fin n → ZMod q) × (Fin n → ZMod q)) where
  carrier := {x | ∃ c : Conf q n, siteData t c.1 = x}
  zero_mem' := ⟨⟨⟨0, 0, 0, 0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by
    simp only [siteData]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    change (if h : t.val < n then _ else _) = _
    split_ifs <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨⟨⟨c.1.U + c'.1.U, c.1.V + c'.1.V, c.1.Y + c'.1.Y, c.1.I + c'.1.I, c.1.J + c'.1.J⟩,
      fun a t h => (congrArg₂ (· + ·) (c.2.U a t h) (c'.2.U a t h)).trans (add_zero 0),
      fun a t h => (congrArg₂ (· + ·) (c.2.V a t h) (c'.2.V a t h)).trans (add_zero 0),
      fun t b h => (congrArg₂ (· + ·) (c.2.Y t b h) (c'.2.Y t b h)).trans (add_zero 0)⟩,
      siteData_add t c.1 c'.1⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨⟨⟨-c.1.U, -c.1.V, -c.1.Y, -c.1.I, -c.1.J⟩,
      fun a t h => (congrArg Neg.neg (c.2.U a t h)).trans neg_zero,
      fun a t h => (congrArg Neg.neg (c.2.V a t h)).trans neg_zero,
      fun t b h => (congrArg Neg.neg (c.2.Y t b h)).trans neg_zero⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    change (if h : t.val < n then _ else _) = -(if h : t.val < n then _ else _)
    split_ifs <;> rfl

/-- The type of allowed data at a site. -/
abbrev Site (q n : ℕ) (t : Fin (2 * n)) : Type := siteGroup q n t

variable [NeZero q]

noncomputable instance (t : Fin (2 * n)) : Fintype (Site q n t) :=
  Fintype.ofFinite _

/-- Local dimensions of the chain. -/
noncomputable def dims (q n : ℕ) [NeZero q] (t : Fin (2 * n)) : ℕ := Fintype.card (Site q n t)

theorem dims_dvd (t : Fin (2 * n)) : dims q n t ∣ q ^ (4 * n) := by
  have h := AddSubgroup.card_addSubgroup_dvd_card (siteGroup q n t)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  refine h.trans (dvd_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- The word of a configuration. -/
noncomputable def wordFun (c : Conf q n) : SpinWord (dims q n) :=
  fun t => Fintype.equivFin (Site q n t) ⟨siteData t c.1, c, rfl⟩

theorem wordFun_eq_iff {c c' : Conf q n} {t : Fin (2 * n)} :
    wordFun c t = wordFun c' t ↔ siteData t c.1 = siteData t c'.1 := by
  exact (Fintype.equivFin (Site q n t)).injective.eq_iff.trans Subtype.mk_eq_mk

theorem wordFun_bijective : Function.Bijective (wordFun (q := q) (n := n)) := by
  constructor
  · intro c c' h
    have h' := fun t => siteData_eq_iff.mp (wordFun_eq_iff.mp (congrFun h t))
    refine Subtype.ext (Arr.ext ?_ ?_ ?_ ?_ ?_)
    · ext a t; exact (h' t).1 a
    · ext a t; exact (h' t).2.1 a
    · ext t b; exact (h' t).2.2.1 b
    · ext a b; exact (h' (lft a)).2.2.2.1 a rfl b
    · ext a b; exact (h' (rgt b)).2.2.2.2 b rfl a
  · intro w
    choose c hc using fun t => ((Fintype.equivFin (Site q n t)).symm (w t)).2
    refine ⟨⟨⟨fun a t => (c t).1.U a t, fun a t => (c t).1.V a t, fun t b => (c t).1.Y t b,
      fun a b => (c (lft a)).1.I a b, fun a b => (c (rgt b)).1.J a b⟩,
      fun a t h => (c t).2.U a t h, fun a t h => (c t).2.V a t h,
      fun t b h => (c t).2.Y t b h⟩, ?_⟩
    ext1 t
    refine Eq.trans ?_ (Equiv.apply_symm_apply (Fintype.equivFin (Site q n t)) (w t))
    refine congrArg (Fintype.equivFin (Site q n t)) (Subtype.ext (Eq.trans ?_ (hc t)))
    refine siteData_eq_iff.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · rintro a rfl b; rfl
    · rintro b rfl a; rfl

/-- The configuration space is the basis of a tensor product over the sites. -/
noncomputable def word : Conf q n ≃ SpinWord (dims q n) := Equiv.ofBijective _ wordFun_bijective

theorem word_eq_iff {c c' : Conf q n} {t : Fin (2 * n)} :
    word c t = word c' t ↔ siteData t c.1 = siteData t c'.1 := wordFun_eq_iff

/-- The phase whose coboundary makes all moves local. -/
def phase (c : Conf q n) : ZMod q := c.1.gauge

open Classical in
theorem supportedOn_shear (j : Fin (2 * n - 1)) (s : ZMod q) :
    SupportedOn (bondSites j) (opMat word (SA (q := q) (n := n) phase ⟨j, by omega⟩
      ⟨j + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) s)) := by
  set t : Fin (2 * n) := ⟨j, by omega⟩ with ht
  set t' : Fin (2 * n) := ⟨j + 1, by omega⟩ with ht'
  have hsucc : t.val + 1 = t'.val := rfl
  have hne : t ≠ t' := fun h => by have := Fin.mk.inj h; omega
  have hmem : ∀ i, i ∈ bondSites j ↔ i = t ∨ i = t' := fun i => by
    rw [bondSites, Finset.mem_insert, Finset.mem_singleton]
  refine supportedOn_gop word _ phase _ _ (fun c i hi => ?_) (fun c c' h i hi => ?_)
    fun c c' h => ?_
  · rw [hmem, not_or] at hi
    refine word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun a => ?_, fun a => ?_, fun b => ?_,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    · exact (Arr.smv_U t t' s c.1 a i).trans (by simp [Ne.symm hi.2])
    · exact (Arr.smv_V t t' s c.1 a i).trans (by simp [Ne.symm hi.2])
    · exact (Arr.smv_Y t t' s c.1 i b).trans (by simp [Ne.symm hi.1])
  · have h1 := siteData_eq_iff.mp (word_eq_iff.mp (h t ((hmem t).mpr (Or.inl rfl))))
    have h2 := siteData_eq_iff.mp (word_eq_iff.mp (h t' ((hmem t').mpr (Or.inr rfl))))
    have h3 := siteData_eq_iff.mp (word_eq_iff.mp (h i hi))
    refine word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun a => ?_, fun a => ?_, fun b => ?_,
      h3.2.2.2.1, h3.2.2.2.2⟩)
    · refine (Arr.smv_U t t' s c.1 a i).trans (Eq.trans ?_ (Arr.smv_U t t' s c'.1 a i).symm)
      rw [h3.1, h1.1]
    · refine (Arr.smv_V t t' s c.1 a i).trans (Eq.trans ?_ (Arr.smv_V t t' s c'.1 a i).symm)
      rw [h3.2.1, h1.2.1]
    · refine (Arr.smv_Y t t' s c.1 i b).trans (Eq.trans ?_ (Arr.smv_Y t t' s c'.1 i b).symm)
      rw [h3.2.2.1, h2.2.2.1]
  · have h1 := siteData_eq_iff.mp (word_eq_iff.mp (h t ((hmem t).mpr (Or.inl rfl))))
    have h2 := siteData_eq_iff.mp (word_eq_iff.mp (h t' ((hmem t').mpr (Or.inr rfl))))
    rw [add_zero, add_zero]
    refine (Arr.gauge_smv c.1 s hsucc).trans (Eq.trans ?_ (Arr.gauge_smv c'.1 s hsucc).symm)
    simp only [h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.2.1]

open Classical in
theorem supportedOn_left (a : Fin n) (X : Finset (Fin (2 * n))) (hX : lft a ∈ X)
    (w : ZMod q × ZMod q) :
    SupportedOn X (opMat word (LA (q := q) (n := n) phase a (lft a) le_rfl w)) := by
  refine supportedOn_gop word _ phase _ _ (fun c i hi => ?_) (fun c c' h i hi => ?_)
    fun c c' h => ?_
  · have hne : lft a ≠ i := fun h => hi (h ▸ hX)
    refine word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun a' => ?_, fun a' => ?_, fun _ => rfl,
      fun a' ha' b => ?_, fun _ _ _ => rfl⟩)
    · exact (Arr.lmv_U a (lft a) w c.1 a' i).trans (by simp [hne])
    · exact (Arr.lmv_V a (lft a) w c.1 a' i).trans (by simp [hne])
    · have : a ≠ a' := by rintro rfl; exact hne ha'.symm
      exact (Arr.lmv_I a (lft a) w c.1 a' b).trans (by simp [this])
  · have h1 := siteData_eq_iff.mp (word_eq_iff.mp (h (lft a) hX))
    have h3 := siteData_eq_iff.mp (word_eq_iff.mp (h i hi))
    refine word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun a' => ?_, fun a' => ?_, h3.2.2.1,
      fun a' ha' b => ?_, h3.2.2.2.2⟩)
    · refine (Arr.lmv_U _ _ w c.1 a' i).trans (Eq.trans ?_ (Arr.lmv_U _ _ w c'.1 a' i).symm)
      rw [h3.1]
    · refine (Arr.lmv_V _ _ w c.1 a' i).trans (Eq.trans ?_ (Arr.lmv_V _ _ w c'.1 a' i).symm)
      rw [h3.2.1]
    · refine (Arr.lmv_I _ _ w c.1 a' b).trans (Eq.trans ?_ (Arr.lmv_I _ _ w c'.1 a' b).symm)
      rw [h3.2.2.2.1 a' ha', h1.2.2.1]
  · have h1 := siteData_eq_iff.mp (word_eq_iff.mp (h (lft a) hX))
    rw [add_zero, add_zero]
    refine (Arr.gauge_lmv c.2 a w).trans (Eq.trans ?_ (Arr.gauge_lmv c'.2 a w).symm)
    simp only [h1.1, h1.2.2.1, h1.2.2.2.1 a rfl]

open Classical in
theorem supportedOn_right (b : Fin n) (X : Finset (Fin (2 * n))) (hX : rgt b ∈ X) (w : ZMod q) :
    SupportedOn X (opMat word (RA (q := q) (n := n) phase (rgt b) b le_rfl w)) := by
  refine supportedOn_gop word _ phase _ _ (fun c i hi => ?_) (fun c c' h i hi => ?_)
    fun c c' h => ?_
  · have hne : rgt b ≠ i := fun h => hi (h ▸ hX)
    refine word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun _ => rfl, fun _ => rfl, fun b' => ?_,
      fun _ _ _ => rfl, fun b' hb' a => ?_⟩)
    · exact (Arr.rmv_Y (rgt b) b w c.1 i b').trans (by simp [hne])
    · have : b ≠ b' := by rintro rfl; exact hne hb'.symm
      exact (Arr.rmv_J (rgt b) b w c.1 a b').trans (by simp [this])
  · have h1 := siteData_eq_iff.mp (word_eq_iff.mp (h (rgt b) hX))
    have h3 := siteData_eq_iff.mp (word_eq_iff.mp (h i hi))
    refine word_eq_iff.mpr (siteData_eq_iff.mpr ⟨h3.1, h3.2.1, fun b' => ?_, h3.2.2.2.1,
      fun b' hb' a => ?_⟩)
    · refine (Arr.rmv_Y _ _ w c.1 i b').trans (Eq.trans ?_ (Arr.rmv_Y _ _ w c'.1 i b').symm)
      rw [h3.2.2.1]
    · refine (Arr.rmv_J _ _ w c.1 a b').trans (Eq.trans ?_ (Arr.rmv_J _ _ w c'.1 a b').symm)
      rw [h3.2.2.2.2 b' hb', h1.1]
  · have h1 := siteData_eq_iff.mp (word_eq_iff.mp (h (rgt b) hX))
    refine (Arr.gauge_rmv c.2 b w).trans (Eq.trans ?_ (Arr.gauge_rmv c'.2 b w).symm)
    simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2 b rfl]

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
