module

public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Chain
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Locality

/-!
# Chains with equal site dimensions

If all site dimensions of a chain divide `D`, an auxiliary register at each site brings its
dimension to `D`.  A bond term acts as before when both registers of its bond are in their first
basis state, and as the identity otherwise.  Ground state, gap and locality are preserved.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

open Core.OperatorTheory.ManyBody.LiebRobinson

variable {m : ℕ} {d : Fin m → ℕ} {D : ℕ} (hD : ∀ t, d t ∣ D)

/-- Values of the auxiliary registers. -/
abbrev Aux (d : Fin m → ℕ) (D : ℕ) := (t : Fin m) → Fin (D / d t)

/-- A site of dimension `D` is an original site with an auxiliary register. -/
def siteSplit (t : Fin m) : Fin D ≃ Fin (d t) × Fin (D / d t) :=
  (finCongr (Nat.mul_div_cancel' (hD t)).symm).trans finProdFinEquiv.symm

/-- A word of the padded chain is an original word with the values of the auxiliary registers. -/
def wordSplit : SpinWord (fun _ : Fin m => D) ≃ SpinWord d × Aux d D where
  toFun y := (fun t => (siteSplit hD t (y t)).1, fun t => (siteSplit hD t (y t)).2)
  invFun p t := (siteSplit hD t).symm (p.1 t, p.2 t)
  left_inv y := by funext t; simp
  right_inv p := by simp

theorem wordSplit_eq_iff {y y' : SpinWord (fun _ : Fin m => D)} {t : Fin m} :
    y t = y' t ↔ (wordSplit hD y).1 t = (wordSplit hD y').1 t ∧
      (wordSplit hD y).2 t = (wordSplit hD y').2 t := by
  rw [← (siteSplit hD t).injective.eq_iff, Prod.ext_iff]
  rfl

/-- The auxiliary registers in a set of sites are in their first basis state. -/
def Idle (X : Finset (Fin m)) (a : Aux d D) : Prop := ∀ t ∈ X, (a t).val = 0

instance (X : Finset (Fin m)) (a : Aux d D) : Decidable (Idle X a) :=
  inferInstanceAs (Decidable (∀ t ∈ X, (a t).val = 0))

/-- The part of a vector with prescribed values of the auxiliary registers. -/
def slice (a : Aux d D) (f : SpinWord (fun _ : Fin m => D) → ℂ) : SpinWord d → ℂ :=
  fun x => f ((wordSplit hD).symm (x, a))

/-- The padded operator. -/
def padTerm (X : Finset (Fin m)) (A : SpinOp d) : SpinOp (fun _ : Fin m => D) :=
  Matrix.of fun y y' => if (wordSplit hD y).2 = (wordSplit hD y').2 then
    (if Idle X (wordSplit hD y).2 then A else 1) (wordSplit hD y).1 (wordSplit hD y').1 else 0

theorem slice_padTerm (X : Finset (Fin m)) (A : SpinOp d) (a : Aux d D)
    (f : SpinWord (fun _ : Fin m => D) → ℂ) :
    slice hD a (padTerm hD X A *ᵥ f) = (if Idle X a then A else 1) *ᵥ slice hD a f := by
  funext x
  simp only [slice, Matrix.mulVec, dotProduct, padTerm, Matrix.of_apply]
  rw [← Equiv.sum_comp (wordSplit hD).symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem slice_ext {f g : SpinWord (fun _ : Fin m => D) → ℂ}
    (h : ∀ a, slice hD a f = slice hD a g) : f = g := by
  funext y
  have := congrFun (h (wordSplit hD y).2) (wordSplit hD y).1
  simpa [slice] using this

theorem padTerm_isHermitian (X : Finset (Fin m)) {A : SpinOp d} (hA : A.IsHermitian) :
    (padTerm hD X A).IsHermitian := by
  ext y y'
  rw [Matrix.conjTranspose_apply]
  simp only [padTerm, Matrix.of_apply]
  by_cases h : (wordSplit hD y).2 = (wordSplit hD y').2
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
    split_ifs
    · exact hA.apply _ _
    · exact Matrix.isHermitian_one.apply _ _
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

theorem padTerm_mul_self (X : Finset (Fin m)) {A : SpinOp d} (hA : A * A = A) :
    padTerm hD X A * padTerm hD X A = padTerm hD X A := by
  refine Matrix.ext_of_mulVec_single fun y => slice_ext hD fun a => ?_
  rw [← Matrix.mulVec_mulVec, slice_padTerm, slice_padTerm, Matrix.mulVec_mulVec]
  split_ifs
  · rw [hA]
  · rw [Matrix.one_mul]

theorem supportedOn_padTerm {X : Finset (Fin m)} {A : SpinOp d} (hA : SupportedOn X A) :
    SupportedOn X (padTerm hD X A) := by
  have hB : ∀ a : Aux d D, SupportedOn X (if Idle X a then A else 1) := fun a => by
    split_ifs
    · exact hA
    · exact supportedOn_one X
  refine supportedOn_of_local X _ (fun y y' => ?_) fun y y' w w' hy hy' hyy hww => ?_
  · rintro ⟨i, hi, hne⟩
    rw [padTerm, Matrix.of_apply]
    by_cases h : (wordSplit hD y).2 = (wordSplit hD y').2
    · rw [ite_eq_left h]
      refine supportedOn_apply_eq_zero (hB _) hi fun h' => hne ?_
      exact (wordSplit_eq_iff hD).mpr ⟨h', congrFun h i⟩
    · rw [ite_eq_right h]
  · have h1 := fun i hi => (wordSplit_eq_iff hD).mp (hy i hi)
    have h2 := fun i hi => (wordSplit_eq_iff hD).mp (hy' i hi)
    have h3 := fun i hi => (wordSplit_eq_iff hD).mp (hyy i hi)
    have h4 := fun i hi => (wordSplit_eq_iff hD).mp (hww i hi)
    have key : (wordSplit hD y).2 = (wordSplit hD y').2 ↔
        (wordSplit hD w).2 = (wordSplit hD w').2 := by
      constructor <;> intro h <;> funext i <;> by_cases hi : i ∈ X
      · rw [← (h1 i hi).2, ← (h2 i hi).2, h]
      · exact (h4 i hi).2
      · rw [(h1 i hi).2, (h2 i hi).2, h]
      · exact (h3 i hi).2
    have hidle : Idle X (wordSplit hD y).2 ↔ Idle X (wordSplit hD w).2 :=
      forall₂_congr fun i hi => by rw [(h1 i hi).2]
    simp only [padTerm, Matrix.of_apply, key, hidle]
    split_ifs with h h'
    · exact supportedOn_apply_congr hA (fun i hi => (h1 i hi).1) (fun i hi => (h2 i hi).1)
        (fun i hi => (h3 i hi).1) fun i hi => (h4 i hi).1
    · exact supportedOn_apply_congr (supportedOn_one X) (fun i hi => (h1 i hi).1)
        (fun i hi => (h2 i hi).1) (fun i hi => (h3 i hi).1) fun i hi => (h4 i hi).1
    · rfl

/-- The padded vector: the original vector with all auxiliary registers in their first state. -/
def padVec (g : SpinWord d → ℂ) : SpinWord (fun _ : Fin m => D) → ℂ :=
  fun y => if Idle Finset.univ (wordSplit hD y).2 then g (wordSplit hD y).1 else 0

theorem slice_padVec (g : SpinWord d → ℂ) (a : Aux d D) :
    slice hD a (padVec hD g) = if Idle Finset.univ a then g else 0 := by
  funext x
  simp only [slice, padVec, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem norm_padVec (hD0 : 0 < D) {g : SpinWord d → ℂ} (hg : ∑ x, ‖g x‖ ^ 2 = 1) :
    ∑ y, ‖padVec hD g y‖ ^ 2 = 1 := by
  have hpos : ∀ t, 0 < D / d t := fun t =>
    Nat.div_pos (Nat.le_of_dvd hD0 (hD t)) (Nat.pos_of_dvd_of_pos (hD t) hD0)
  rw [← Equiv.sum_comp (wordSplit hD).symm, Fintype.sum_prod_type_right,
    Fintype.sum_eq_single (fun t => ⟨0, hpos t⟩ : Aux d D)]
  · have h0 : Idle Finset.univ (fun t => ⟨0, hpos t⟩ : Aux d D) := fun _ _ => rfl
    simp only [padVec, Equiv.apply_symm_apply, h0, ite_true, hg]
  · intro a ha
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [padVec, Equiv.apply_symm_apply, ite_eq_right, norm_zero, zero_pow two_ne_zero]
    exact fun h => ha (funext fun t => Fin.ext (h t (Finset.mem_univ t)))

variable {γ : ℝ}

theorem slice_sum_padTerm (C : ProjectionChain d γ) (S : Finset (Fin (m - 1))) (a : Aux d D)
    (f : SpinWord (fun _ : Fin m => D) → ℂ) :
    slice hD a ((∑ b ∈ S, padTerm hD (bondSites b) (C.h b)) *ᵥ f) =
      (∑ b ∈ S.filter fun b => Idle (bondSites b) a, C.h b) *ᵥ slice hD a f +
        ((S.filter fun b => ¬ Idle (bondSites b) a).card : ℂ) • slice hD a f := by
  have h1 : slice hD a ((∑ b ∈ S, padTerm hD (bondSites b) (C.h b)) *ᵥ f) =
      ∑ b ∈ S, slice hD a (padTerm hD (bondSites b) (C.h b) *ᵥ f) := by
    funext x
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    simp only [slice, Finset.sum_apply]
  have h2 : ∀ b, slice hD a (padTerm hD (bondSites b) (C.h b) *ᵥ f) =
      if Idle (bondSites b) a then C.h b *ᵥ slice hD a f else slice hD a f := by
    intro b
    rw [slice_padTerm]
    split_ifs
    · rfl
    · rw [Matrix.one_mulVec]
  rw [h1, Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_ite, Finset.sum_const,
    Matrix.sum_mulVec, Nat.cast_smul_eq_nsmul]

theorem pad_gap (C : ProjectionChain d γ) (hγ : γ ≤ 1) (S : Finset (Fin (m - 1))) (μ : ℝ)
    {a : Aux d D} {f : SpinWord (fun _ : Fin m => D) → ℂ} (hf : slice hD a f ≠ 0)
    (h : (∑ b ∈ S, padTerm hD (bondSites b) (C.h b)) *ᵥ f = (μ : ℂ) • f) :
    (S.filter fun b => ¬ Idle (bondSites b) a).card = 0 ∧ μ = 0 ∨ γ ≤ μ := by
  set k := (S.filter fun b => ¬ Idle (bondSites b) a).card with hk
  have h1 := slice_sum_padTerm hD C S a f
  rw [h, ← hk] at h1
  have h2 : (∑ b ∈ S.filter fun b => Idle (bondSites b) a, C.h b) *ᵥ slice hD a f =
      ((μ - k : ℝ) : ℂ) • slice hD a f := by
    have h3 : slice hD a ((μ : ℂ) • f) = (μ : ℂ) • slice hD a f := rfl
    rw [h3] at h1
    rw [Complex.ofReal_sub, sub_smul, h1, Complex.ofReal_natCast, add_sub_cancel_right]
  rcases C.gap _ _ _ hf h2 with h4 | h4
  · rcases Nat.eq_zero_or_pos k with h5 | h5
    · left
      refine ⟨h5, ?_⟩
      rw [h5, Nat.cast_zero, sub_zero] at h4
      exact h4
    · right
      have h6 : (1 : ℝ) ≤ k := by exact_mod_cast h5
      linarith
  · right
    have h6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- **Padding.**  A chain whose site dimensions divide `D` extends to a chain with all site
dimensions equal to `D`. -/
def ProjectionChain.pad (C : ProjectionChain d γ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hD0 : 0 < D)
    (hm : 2 ≤ m) : ProjectionChain (fun _ : Fin m => D) γ where
  h b := padTerm hD (bondSites b) (C.h b)
  supported b := supportedOn_padTerm hD (C.supported b)
  isHermitian b := padTerm_isHermitian hD _ (C.isHermitian b)
  idempotent b := padTerm_mul_self hD _ (C.idempotent b)
  ground := padVec hD C.ground
  norm_ground := norm_padVec hD hD0 C.norm_ground
  h_ground b := by
    refine slice_ext hD fun a => ?_
    rw [slice_padTerm, slice_padVec]
    split_ifs with h1 h2 h2
    · exact C.h_ground b
    · exact Matrix.mulVec_zero _
    · exact absurd (fun t _ => h2 t (Finset.mem_univ t)) h1
    · exact Matrix.mulVec_zero _
  unique f hf := by
    have hf' : (∑ b, padTerm hD (bondSites b) (C.h b)) *ᵥ f = ((0 : ℝ) : ℂ) • f := by
      rw [hf, Complex.ofReal_zero, zero_smul]
    have hpos : ∀ t, 0 < D / d t := fun t =>
      Nat.div_pos (Nat.le_of_dvd hD0 (hD t)) (Nat.pos_of_dvd_of_pos (hD t) hD0)
    let a₀ : Aux d D := fun t => ⟨0, hpos t⟩
    have h0 : ∀ b : Fin (m - 1), Idle (bondSites b) a₀ := fun _ _ _ => rfl
    have h1 := slice_sum_padTerm hD C Finset.univ a₀ f
    rw [hf, Finset.filter_true_of_mem fun b _ => h0 b,
      Finset.filter_false_of_mem fun b _ => not_not.mpr (h0 b), Finset.card_empty, Nat.cast_zero,
      zero_smul, add_zero] at h1
    obtain ⟨z, hz⟩ := C.unique _ h1.symm
    refine ⟨z, slice_ext hD fun a => ?_⟩
    have h2 : slice hD a (z • padVec hD C.ground) = z • slice hD a (padVec hD C.ground) := rfl
    rw [h2, slice_padVec]
    by_cases ha : Idle Finset.univ a
    · have : a = a₀ := funext fun t => Fin.ext (ha t (Finset.mem_univ t))
      rw [ite_eq_left ha, this, hz]
    · rw [ite_eq_right ha, smul_zero]
      by_contra hne
      rcases pad_gap hD C hγ1 Finset.univ 0 hne hf' with h3 | h3
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3
        refine ha fun t _ => ?_
        by_cases ht : t.val + 1 < m
        · exact not_not.mp (h3.1 (Finset.mem_univ (⟨t, by omega⟩ : Fin (m - 1)))) t
            (Finset.mem_insert.mpr (Or.inl rfl))
        · refine not_not.mp (h3.1 (Finset.mem_univ (⟨t - 1, by omega⟩ : Fin (m - 1)))) t ?_
          rw [bondSites, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Fin.ext (by simp only; omega))
      · exact absurd h3 (not_le.mpr hγ0)
  gap S μ f hf h := by
    obtain ⟨a, ha⟩ : ∃ a, slice hD a f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf (slice_ext hD fun a => hcon a)
    exact (pad_gap hD C hγ1 S μ ha h).imp_left fun h' => h'.2

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
