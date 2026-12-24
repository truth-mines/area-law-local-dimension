module

public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Gap

/-!
# Uniqueness of the common fixed vector

A common fixed vector of the projections is, after the gauge transformation, invariant under all
allowed translations of the clock.  The scalars of the right translations force it to vanish where
the terminals mismatch, and it is constant where they match.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {q n : ℕ} [NeZero q]

namespace Arr

/-- Invariance under all shears and translations of the clock, with the scalars of the right
translations. -/
structure IsInvariant (G : Arr q n → ℂ) : Prop where
  shear : ∀ (t : Fin (2 * n)) (h : t.val + 1 < 2 * n) (s : ZMod q) (r : Arr q n),
    G (smv t ⟨t + 1, h⟩ s r) = G r
  left : ∀ (a : Fin n) (w : ZMod q × ZMod q) (r : Arr q n), G (lmv a (lft a) w r) = G r
  right : ∀ (b : Fin n) (w : ZMod q) (r : Arr q n),
    G r = ZMod.stdAddChar (rres (rgt b) b w r) * G (rmv (rgt b) b w r)

variable {G : Arr q n → ℂ}

theorem IsInvariant.lmv (hG : IsInvariant G) (a : Fin n) : ∀ (k : ℕ) (hk : a + k < 2 * n)
    (w : ZMod q × ZMod q) (r : Arr q n), G (lmv a ⟨a + k, hk⟩ w r) = G r
  | 0, _, w, r => hG.left a w r
  | k + 1, hk, w, r => by
    have hk' : a.val + k < 2 * n := by omega
    have hne : (⟨a + k, hk'⟩ : Fin (2 * n)) ≠ ⟨a + (k + 1), hk⟩ := fun h => by
      have := Fin.mk.inj h; omega
    have h1 := lmv_smv_same hne a w 1 r
    rw [one_smul] at h1
    have h2 := congrArg G h1
    have h3 : ∀ r', G (smv ⟨a + k, hk'⟩ ⟨a + (k + 1), hk⟩ 1 r') = G r' :=
      fun r' => hG.shear ⟨a + k, hk'⟩ hk 1 r'
    rw [h3, hG.lmv a k hk', hG.lmv a k hk', h3] at h2
    exact h2.symm

theorem IsInvariant.rmv (hG : IsInvariant G) (b : Fin n) : ∀ (k : ℕ) (t : Fin (2 * n))
    (_ : t.val + k = n + b.val) (w : ZMod q) (r : Arr q n),
    G r = ZMod.stdAddChar (rres t b w r) * G (rmv t b w r)
  | 0, t, ht, w, r => by
    obtain rfl : t = rgt b := Fin.ext ht
    exact hG.right b w r
  | k + 1, t, ht, w, r => by
    have hlt : t.val + 1 < 2 * n := by omega
    have hne : t ≠ ⟨t + 1, hlt⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    have ih := hG.rmv b k ⟨t + 1, hlt⟩ (by simp only; omega) w
    have h1 := rmv_smv_same hne b w (-1) r
    have h2 := rres_smv_same hne b w (-1) r
    rw [neg_one_mul, neg_neg] at h1 h2
    have h3 := ih (smv t ⟨t + 1, hlt⟩ (-1) r)
    rw [hG.shear, h1, h2, hG.shear, AddChar.map_add_eq_mul, mul_assoc, ← ih] at h3
    exact h3

theorem IsInvariant.left_matrix (hG : IsInvariant G) {X₁ X₂ : Matrix (Fin n) (Fin (2 * n)) (ZMod q)}
    (h₁ : ∀ a t, t.val < a.val → X₁ a t = 0) (h₂ : ∀ a t, t.val < a.val → X₂ a t = 0)
    (r : Arr q n) : G (Arr.left X₁ X₂ r) = G r := by
  let M : AddSubmonoid (Matrix (Fin n) (Fin (2 * n)) (ZMod q) ×
      Matrix (Fin n) (Fin (2 * n)) (ZMod q)) :=
    { carrier := {p | ∀ r, G (Arr.left p.1 p.2 r) = G r}
      zero_mem' := fun r => by
        congr 1; ext1 <;> simp [Arr.left]
      add_mem' := fun {p p'} hp hp' r => by
        change G (Arr.left (p.1 + p'.1) (p.2 + p'.2) r) = G r
        rw [← left_left, hp', hp] }
  have h : (X₁, X₂) = ∑ a, ∑ t, (Matrix.single a t (X₁ a t), Matrix.single a t (X₂ a t)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum]; exact Matrix.matrix_eq_sum_single X₁
    · simp only [Prod.snd_sum]; exact Matrix.matrix_eq_sum_single X₂
  have hM : (X₁, X₂) ∈ M := by
    rw [h]
    refine sum_mem fun a _ => sum_mem fun t _ => ?_
    by_cases hat : t.val < a.val
    · rw [h₁ a t hat, h₂ a t hat, Matrix.single_zero]
      exact M.zero_mem
    · intro r
      have := hG.lmv a (t - a) (by omega) (X₁ a t, X₂ a t) r
      have ht : (⟨a + (t - a), by omega⟩ : Fin (2 * n)) = t := Fin.ext (by simp only; omega)
      rw [ht] at this
      exact this
  exact hM r

theorem IsInvariant.right_matrix (hG : IsInvariant G) {D : Matrix (Fin (2 * n)) (Fin n) (ZMod q)}
    (h : ∀ t b, n + b.val < t.val → D t b = 0) (r : Arr q n) :
    G r = ZMod.stdAddChar (res D r) * G (Arr.right D r) := by
  let M : AddSubmonoid (Matrix (Fin (2 * n)) (Fin n) (ZMod q)) :=
    { carrier := {D | ∀ r, G r = ZMod.stdAddChar (res D r) * G (Arr.right D r)}
      zero_mem' := fun r => by
        have h1 : Arr.right 0 r = r := by ext1 <;> simp [Arr.right]
        rw [h1]; simp [res]
      add_mem' := fun {D D'} hD hD' r => by
        change G r = ZMod.stdAddChar (res (D + D') r) * G (Arr.right (D + D') r)
        rw [res_add, AddChar.map_add_eq_mul, mul_assoc, ← right_right, ← hD', ← hD] }
  have hM : D ∈ M := by
    rw [Matrix.matrix_eq_sum_single D]
    refine sum_mem fun t _ => sum_mem fun b _ => ?_
    by_cases htb : n + b.val < t.val
    · rw [h t b htb, Matrix.single_zero]
      exact M.zero_mem
    · exact fun r => hG.rmv b (n + b - t) t (by omega) (D t b) r
  exact hM r

/-- An invariant function supported on allowed arrays vanishes where the terminals mismatch. -/
theorem IsInvariant.eq_zero (hG : IsInvariant G) {r : Arr q n} (hr : r.Supp)
    (h : r.defect ≠ 0) : G r = 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, r.defect a b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (Matrix.ext hcon)
  set V := Matrix.single a (lft a) (1 : ZMod q) with hV
  set D := Matrix.single (lft a) b (1 : ZMod q) with hD
  have hV0 : ∀ a' t, t.val < a'.val → V a' t = 0 := by
    intro a' t ht
    rw [hV, Matrix.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact absurd ht (lt_irrefl _)
  have hD0 : ∀ t b', n + b'.val < t.val → D t b' = 0 := by
    intro t b' ht
    rw [hD, Matrix.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    have : (lft a).val = a.val := rfl
    omega
  have e₀ : G (Arr.left (-r.U) (-r.V) r) = G r :=
    hG.left_matrix (fun a t h => by rw [Matrix.neg_apply, hr.U a t h, neg_zero])
      (fun a t h => by rw [Matrix.neg_apply, hr.V a t h, neg_zero]) r
  set r₀ := Arr.left (-r.U) (-r.V) r with hr₀
  have hU₀ : r₀.U = 0 := by simp [hr₀, Arr.left]
  have hV₀ : r₀.V = 0 := by simp [hr₀, Arr.left]
  have hE₀ : r₀.defect = r.defect := defect_left _ _ _
  have e₁ : G r₀ = G (Arr.right D r₀) := by
    rw [hG.right_matrix hD0 r₀]
    simp [res, hV₀]
  have e₂ : G (Arr.left 0 V r₀) = G r₀ := hG.left_matrix (fun _ _ _ => rfl) hV0 r₀
  have e₃ := hG.right_matrix hD0 (Arr.left 0 V r₀)
  have e₄ : G (Arr.left 0 V (Arr.right D r₀)) = G r₀ :=
    (hG.left_matrix (X₁ := 0) (fun _ _ _ => rfl) hV0 _).trans e₁.symm
  rw [← left_right (Matrix.zero_mul D), e₄, e₂] at e₃
  have hres : res D (Arr.left 0 V r₀) = -r.defect a b := by
    have hVD : (Arr.left 0 V r₀).V * D = Matrix.single a b 1 := by
      simp [Arr.left, hV₀, hV, hD]
    rw [res, hVD, defect_left, hE₀, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb'), zero_mul]
    · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [Matrix.single_apply_of_row_ne (Ne.symm ha'), zero_mul]
    · simp
  rw [hres] at e₃
  have hne : ZMod.stdAddChar (-r.defect a b) ≠ (1 : ℂ) := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)), ZMod.injective_stdAddChar.ne_iff,
      neg_ne_zero]
    exact hab
  have h4 : (1 - ZMod.stdAddChar (-r.defect a b)) * G r₀ = 0 := by
    rw [sub_mul, one_mul, ← e₃, sub_self]
  rw [← e₀]
  exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hne.symm)

/-- An invariant function is constant where the terminals match. -/
theorem IsInvariant.eq_const (hG : IsInvariant G) {r : Arr q n} (hr : r.Supp)
    (h : r.defect = 0) : G r = G ⟨0, 0, 0, 0, 0⟩ := by
  have hIJ : r.I - r.U * r.Y = r.J := by
    rw [defect, sub_right_comm, sub_eq_zero] at h
    exact h
  set X : Matrix (Fin n) (Fin (2 * n)) (ZMod q) := Matrix.of fun a t => if t = lft a then 1 else 0
    with hX
  set D : Matrix (Fin (2 * n)) (Fin n) (ZMod q) :=
    Matrix.of fun t b => if h : t.val < n then r.J ⟨t, h⟩ b else 0 with hD
  have hXD : X * D = r.J := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (lft a)]
    · simp [hX, hD, lft]
    · intro t _ ht
      simp [hX, ht]
    · simp
  have hX0 : ∀ a t, t.val < a.val → X a t = 0 := by
    intro a t ht
    simp only [hX, Matrix.of_apply]
    rw [ite_eq_right]
    rintro rfl
    exact absurd ht (lt_irrefl _)
  have hD0 : ∀ t b, n + b.val < t.val → D t b = 0 := by
    intro t b ht
    simp only [hD, Matrix.of_apply]
    rw [dite_eq_right (by omega)]
  have e₀ : G r = G ⟨0, 0, r.Y, r.J, r.J⟩ := by
    rw [← hG.left_matrix (X₁ := -r.U) (X₂ := -r.V)
      (fun a t h => by rw [Matrix.neg_apply, hr.U a t h, neg_zero])
      (fun a t h => by rw [Matrix.neg_apply, hr.V a t h, neg_zero]) r]
    congr 1
    ext1 <;> simp [Arr.left, ← hIJ, sub_eq_add_neg]
  have e₁ : G ⟨0, 0, r.Y, r.J, r.J⟩ = G ⟨0, 0, 0, r.J, r.J⟩ := by
    rw [hG.right_matrix (D := -r.Y)
      (fun t b h => by rw [Matrix.neg_apply, hr.Y t b h, neg_zero])]
    simp [res, Arr.right]
  have e₂ : G ⟨0, 0, 0, r.J, r.J⟩ = G ⟨X, 0, 0, r.J, r.J⟩ := by
    rw [← hG.left_matrix (X₁ := X) (X₂ := 0) hX0 (fun _ _ _ => rfl) ⟨0, 0, 0, r.J, r.J⟩]
    simp [Arr.left]
  have e₃ : G ⟨X, 0, 0, r.J, r.J⟩ = G ⟨X, 0, D, r.J, 0⟩ := by
    rw [hG.right_matrix hD0]
    simp [res, Arr.right, hXD]
  have e₄ : G ⟨X, 0, D, r.J, 0⟩ = G ⟨0, 0, D, 0, 0⟩ := by
    rw [← hG.left_matrix (X₁ := -X) (X₂ := 0)
      (fun a t h => by rw [Matrix.neg_apply, hX0 a t h, neg_zero]) (fun _ _ _ => rfl)]
    simp [Arr.left, hXD]
  have e₅ : G ⟨0, 0, D, 0, 0⟩ = G ⟨0, 0, 0, 0, 0⟩ := by
    rw [hG.right_matrix (D := -D)
      (fun t b h => by rw [Matrix.neg_apply, hD0 t b h, neg_zero])]
    simp [res, Arr.right]
  rw [e₀, e₁, e₂, e₃, e₄, e₅]

end Arr

section Fixed

variable (φ : Conf q n → ZMod q)

open Classical in
/-- The unnormalized common fixed vector of the projections. -/
noncomputable def ground : EuclideanSpace ℂ (Conf q n) :=
  WithLp.toLp 2 fun c => if c.1.defect = 0 then ZMod.stdAddChar (-φ c) else 0

theorem ground_apply (c : Conf q n) [Decidable (c.1.defect = 0)] :
    ground φ c = if c.1.defect = 0 then ZMod.stdAddChar (-φ c) else 0 := by
  simp only [ground]
  congr

theorem gop_ground {σ : Conf q n → Conf q n} {r : Conf q n → ZMod q}
    (hσ : ∀ c, (σ c).1.defect = c.1.defect) (hr : ∀ c, c.1.defect = 0 → r c = 0) :
    gop φ σ r (ground φ) = ground φ := by
  classical
  ext c
  rw [gop_apply, ground_apply, ground_apply, hσ]
  split_ifs with h
  · rw [hr c h, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  · rw [mul_zero]

theorem P_ground : ∀ i, P φ i (ground φ) = ground φ
  | .bond _ => IsUnitaryAction.avg_eq_of_fixed _ fun s => gop_ground φ
      (fun c => Arr.defect_smv (fun h => by have := Fin.mk.inj h; omega) s c.1) fun _ _ => rfl
  | .left a => IsUnitaryAction.avg_eq_of_fixed _ fun w => gop_ground φ
      (fun c => Arr.defect_lmv a (lft a) w c.1) fun _ _ => rfl
  | .right b => IsUnitaryAction.avg_eq_of_fixed _ fun w => gop_ground φ
      (fun c => Arr.defect_rmv (rgt b) b w c.1) fun c hc => by simp [Arr.rres, Arr.res, hc]

open Classical in
/-- Remove the gauge and extend by zero to all arrays. -/
noncomputable def ungauge (f : EuclideanSpace ℂ (Conf q n)) (r : Arr q n) : ℂ :=
  if h : r.Supp then ZMod.stdAddChar (φ ⟨r, h⟩) * f ⟨r, h⟩ else 0

theorem ungauge_eq {f : EuclideanSpace ℂ (Conf q n)} {σ : Conf q n → Conf q n}
    {r : Conf q n → ZMod q} (h : gop φ σ r f = f) (c : Conf q n) :
    ungauge φ f c.1 = ZMod.stdAddChar (r c) * ungauge φ f (σ c).1 := by
  have h1 : f c = ZMod.stdAddChar (φ (σ c) - φ c + r c) * f (σ c) := by
    rw [← gop_apply, h]
  rw [ungauge, ungauge, dite_eq_left c.2, dite_eq_left (σ c).2, ← mul_assoc,
    ← AddChar.map_add_eq_mul]
  change ZMod.stdAddChar (φ c) * f c = ZMod.stdAddChar (r c + φ (σ c)) * f (σ c)
  rw [h1, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem ungauge_of_not {f : EuclideanSpace ℂ (Conf q n)} {r : Arr q n} (h : ¬ r.Supp) :
    ungauge φ f r = 0 := by
  rw [ungauge, dite_eq_right h]

theorem isInvariant_ungauge {f : EuclideanSpace ℂ (Conf q n)} (h : ∀ i, P φ i f = f) :
    Arr.IsInvariant (ungauge φ f) where
  shear t ht s r := by
    have hlt : t < ⟨t + 1, ht⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
    by_cases hr : r.Supp
    · have h1 := (isUnitaryAction_SA φ t ⟨t + 1, ht⟩ hlt).fixed_of_avg_eq
        (h (.bond ⟨t, by omega⟩)) s
      have h2 := ungauge_eq φ h1 ⟨r, hr⟩
      rw [AddChar.map_zero_eq_one, one_mul] at h2
      exact h2.symm
    · rw [ungauge_of_not φ hr, ungauge_of_not φ]
      intro h'
      apply hr
      have h3 := Arr.supp_smv hlt (-s) h'
      rwa [← Arr.smv_add hlt.ne, add_neg_cancel, Arr.smv_zero] at h3
  left a w r := by
    by_cases hr : r.Supp
    · have h1 := (isUnitaryAction_LA φ a (lft a) le_rfl).fixed_of_avg_eq (h (.left a)) w
      have h2 := ungauge_eq φ h1 ⟨r, hr⟩
      rw [AddChar.map_zero_eq_one, one_mul] at h2
      exact h2.symm
    · rw [ungauge_of_not φ hr, ungauge_of_not φ]
      intro h'
      apply hr
      have h3 := Arr.supp_lmv (a := a) (t := lft a) le_rfl (-w) h'
      rwa [← Arr.lmv_add, add_neg_cancel, Arr.lmv_zero] at h3
  right b w r := by
    by_cases hr : r.Supp
    · have h1 := (isUnitaryAction_RA φ (rgt b) b le_rfl).fixed_of_avg_eq (h (.right b)) w
      exact ungauge_eq φ h1 ⟨r, hr⟩
    · rw [ungauge_of_not φ hr, ungauge_of_not φ, mul_zero]
      intro h'
      apply hr
      have h3 := Arr.supp_rmv (t := rgt b) (b := b) le_rfl (-w) h'
      rwa [← Arr.rmv_add, add_neg_cancel, Arr.rmv_zero] at h3

/-- **Uniqueness.**  The common fixed vectors of the projections are the multiples of one
vector. -/
theorem exists_eq_smul_ground {f : EuclideanSpace ℂ (Conf q n)} (h : ∀ i, P φ i f = f) :
    ∃ z : ℂ, f = z • ground φ := by
  classical
  have hG := isInvariant_ungauge φ h
  refine ⟨ungauge φ f ⟨0, 0, 0, 0, 0⟩, ?_⟩
  ext c
  have h1 : f c = ZMod.stdAddChar (-φ c) * ungauge φ f c.1 := by
    rw [ungauge, dite_eq_left c.2, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, one_mul]
  rw [PiLp.smul_apply, ground_apply, h1]
  split_ifs with hc
  · rw [hG.eq_const c.2 hc, smul_eq_mul, mul_comm]
  · rw [hG.eq_zero c.2 hc, smul_zero, mul_zero]

end Fixed

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
