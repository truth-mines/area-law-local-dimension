module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Gap of a sum of projections with small angles

Two orthogonal projections that commute on the range of a third commuting projection `z`, and
satisfy `p r p = ε² p` on the kernel of `z`, have anticommutator at least `-ε` times their sum
after passing to complements.  A finite family of projections in which every member is related in
this way to at most four others, and commutes with the rest, therefore has a sum of complements
whose nonzero spectrum is at least `1 - 4 ε`.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An orthogonal projection, presented by the two identities used below.  It is a linear map,
because the projections of the chain are averages of linear maps. -/
structure IsProj (p : E →ₗ[ℂ] E) : Prop where
  symm : p.IsSymmetric
  idem : ∀ x, p (p x) = p x

namespace IsProj

variable {p r z : E →ₗ[ℂ] E}

theorem compl (hp : IsProj p) : IsProj (LinearMap.id - p) where
  symm x y := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right,
      hp.symm x y]
  idem x := by simp [hp.idem]

theorem inner_apply (hp : IsProj p) (x y : E) : ⟪p x, p y⟫_ℂ = ⟪x, p y⟫_ℂ := by
  rw [hp.symm x (p y), hp.idem]

theorem re_inner_self (hp : IsProj p) (x : E) : (⟪x, p x⟫_ℂ).re = ‖p x‖ ^ 2 := by
  rw [← hp.inner_apply x x, inner_self_eq_norm_sq_to_K]
  norm_cast

end IsProj

/-- Complements of commuting projections have nonnegative correlation. -/
theorem re_inner_nonneg_of_commute {p r : E →ₗ[ℂ] E} (hp : IsProj p) (hr : IsProj r) (x : E)
    (h : p (r x) = r (p x)) : 0 ≤ (⟪x - p x, x - r x⟫_ℂ).re := by
  have hq := hp.compl
  have hs := hr.compl
  have h1 : ⟪x - p x, x - r x⟫_ℂ = ⟪x - p x, (LinearMap.id - r : E →ₗ[ℂ] E) (x - p x)⟫_ℂ := by
    have h2 := hq.symm x (x - r x)
    have h3 : (LinearMap.id - p : E →ₗ[ℂ] E) (x - r x)
        = (LinearMap.id - r : E →ₗ[ℂ] E) (x - p x) := by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, h]
      abel
    have h4 := hq.inner_apply x (x - r x)
    rw [h3] at h4
    have h5 : ⟪x - p x, x - r x⟫_ℂ = ⟪x, (LinearMap.id - p : E →ₗ[ℂ] E) (x - r x)⟫_ℂ := h2
    rw [h5, h3, ← h4]
    rfl
  rw [h1, hs.re_inner_self]
  positivity

/-- The estimate on the complement of the center. -/
theorem angle_bound_aux {p r : E →ₗ[ℂ] E} (hp : IsProj p) (hr : IsProj r) {ε : ℝ} (hε : 0 ≤ ε)
    (g : E) (hang : p (r (p g)) = ((ε ^ 2 : ℝ) : ℂ) • p g) :
    -(ε * (‖g - p g‖ ^ 2 + ‖g - r g‖ ^ 2)) ≤ 2 * (⟪g - p g, g - r g⟫_ℂ).re := by
  have hpg := hp.re_inner_self g
  have hrg := hr.re_inner_self g
  have hrp : ‖r (p g)‖ ^ 2 = ε ^ 2 * ‖p g‖ ^ 2 := by
    rw [← hr.re_inner_self (p g), hp.symm g (r (p g)), hang, inner_smul_right,
      Complex.re_ofReal_mul, hpg]
  have hrp' : ‖r (p g)‖ = ε * ‖p g‖ := by
    have h : ‖r (p g)‖ ^ 2 = (ε * ‖p g‖) ^ 2 := by rw [hrp]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  have hab : (⟪p g, r g⟫_ℂ).re ≤ ε * ‖p g‖ * ‖r g‖ := by
    rw [← hr.inner_apply (p g) g, ← hrp']
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hu : ‖g - p g‖ ^ 2 = ‖g‖ ^ 2 - ‖p g‖ ^ 2 := by
    have h := @norm_sub_sq ℂ E _ _ _ g (p g)
    have h' : RCLike.re ⟪g, p g⟫_ℂ = ‖p g‖ ^ 2 := hpg
    rw [h, h']; ring
  have hv : ‖g - r g‖ ^ 2 = ‖g‖ ^ 2 - ‖r g‖ ^ 2 := by
    have h := @norm_sub_sq ℂ E _ _ _ g (r g)
    have h' : RCLike.re ⟪g, r g⟫_ℂ = ‖r g‖ ^ 2 := hrg
    rw [h, h']; ring
  have hsum : ‖p g + r g‖ ^ 2 ≤ (1 + ε) * (‖p g‖ ^ 2 + ‖r g‖ ^ 2) := by
    have h := @norm_add_sq ℂ E _ _ _ (p g) (r g)
    have h' : RCLike.re ⟪p g, r g⟫_ℂ ≤ ε * ‖p g‖ * ‖r g‖ := hab
    rw [h]
    nlinarith [sq_nonneg (‖p g‖ - ‖r g‖), mul_nonneg hε (sq_nonneg (‖p g‖ - ‖r g‖))]
  have hM : ‖p g‖ ^ 2 + ‖r g‖ ^ 2 ≤ ‖g‖ * ‖p g + r g‖ := by
    have h : (⟪g, p g + r g⟫_ℂ).re = ‖p g‖ ^ 2 + ‖r g‖ ^ 2 := by
      rw [inner_add_right, Complex.add_re, hpg, hrg]
    rw [← h]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hM' : ‖p g‖ ^ 2 + ‖r g‖ ^ 2 ≤ (1 + ε) * ‖g‖ ^ 2 := by
    set M := ‖p g‖ ^ 2 + ‖r g‖ ^ 2 with hMdef
    have hM0 : 0 ≤ M := by positivity
    rcases hM0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have h1 : M ^ 2 ≤ ‖g‖ ^ 2 * ((1 + ε) * M) := by
        calc M ^ 2 ≤ (‖g‖ * ‖p g + r g‖) ^ 2 := by gcongr
          _ = ‖g‖ ^ 2 * ‖p g + r g‖ ^ 2 := by ring
          _ ≤ ‖g‖ ^ 2 * ((1 + ε) * M) := by gcongr
      have h2 : M * M ≤ ((1 + ε) * ‖g‖ ^ 2) * M := by nlinarith
      exact le_of_mul_le_mul_right h2 h0
  have hm : ‖g - p g‖ ^ 2 + ‖g - r g‖ ^ 2 ≤ ‖g‖ * ‖(g - p g) + (g - r g)‖ := by
    have h1 := hp.compl.re_inner_self g
    have h2 := hr.compl.re_inner_self g
    simp only [LinearMap.sub_apply, LinearMap.id_apply] at h1 h2
    have h : (⟪g, (g - p g) + (g - r g)⟫_ℂ).re = ‖g - p g‖ ^ 2 + ‖g - r g‖ ^ 2 := by
      rw [inner_add_right, Complex.add_re, h1, h2]
    rw [← h]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hexp : ‖(g - p g) + (g - r g)‖ ^ 2
      = ‖g - p g‖ ^ 2 + 2 * (⟪g - p g, g - r g⟫_ℂ).re + ‖g - r g‖ ^ 2 :=
    @norm_add_sq ℂ E _ _ _ (g - p g) (g - r g)
  set m := ‖g - p g‖ ^ 2 + ‖g - r g‖ ^ 2 with hmdef
  have hm0 : 0 ≤ m := by positivity
  have key : (1 - ε) * m ≤ ‖(g - p g) + (g - r g)‖ ^ 2 := by
    rcases le_total ε 1 with h1 | h1
    · rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have h2 : (1 - ε) * ‖g‖ ^ 2 ≤ m := by rw [hmdef, hu, hv]; nlinarith
        have h3 : m ^ 2 ≤ ‖g‖ ^ 2 * ‖(g - p g) + (g - r g)‖ ^ 2 := by
          calc m ^ 2 ≤ (‖g‖ * ‖(g - p g) + (g - r g)‖) ^ 2 := by gcongr
            _ = _ := by ring
        have h4 : ((1 - ε) * m) * m ≤ ‖(g - p g) + (g - r g)‖ ^ 2 * m := by
          have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h1)
          have h6 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖(g - p g) + (g - r g)‖)
          nlinarith
        exact le_of_mul_le_mul_right h4 h0
    · have : (1 - ε) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hm0
      exact this.trans (sq_nonneg _)
  rw [hexp] at key
  have : ‖g - p g‖ ^ 2 + 2 * (⟪g - p g, g - r g⟫_ℂ).re + ‖g - r g‖ ^ 2
      = m + 2 * (⟪g - p g, g - r g⟫_ℂ).re := by rw [hmdef]; ring
  rw [this] at key
  linarith

/-- Two projections with a common center `z` on which they commute, and a fixed angle off it. -/
theorem angle_bound {p r z : E →ₗ[ℂ] E} (hp : IsProj p) (hr : IsProj r) (hz : IsProj z)
    (hzp : ∀ x, z (p x) = p (z x)) (hzr : ∀ x, z (r x) = r (z x))
    (hcomm : ∀ x, z x = x → p (r x) = r (p x)) {ε : ℝ} (hε : 0 ≤ ε)
    (hang : ∀ x, z x = 0 → p (r (p x)) = ((ε ^ 2 : ℝ) : ℂ) • p x) (f : E) :
    -(ε * (‖f - p f‖ ^ 2 + ‖f - r f‖ ^ 2)) ≤ 2 * (⟪f - p f, f - r f⟫_ℂ).re := by
  set h := z f with hh
  set g := f - z f with hg
  have hzh : z h = h := hz.idem f
  have hzg : z g = 0 := by rw [hg, map_sub, hz.idem, sub_self]
  have hf : f = g + h := by rw [hg, hh]; abel
  -- vectors in the kernel and in the range of `z` are orthogonal
  have horth : ∀ u v : E, z u = 0 → z v = v → ⟪u, v⟫_ℂ = 0 := by
    intro u v hu hv
    rw [← hv, ← hz.symm u v, hu, inner_zero_left]
  have horth' : ∀ u v : E, z u = 0 → z v = v → ⟪v, u⟫_ℂ = 0 := by
    intro u v hu hv
    rw [← hv, hz.symm v u, hu, inner_zero_right]
  have kp : z (g - p g) = 0 := by rw [map_sub, hzp, hzg, map_zero, sub_zero]
  have kr : z (g - r g) = 0 := by rw [map_sub, hzr, hzg, map_zero, sub_zero]
  have ip : z (h - p h) = h - p h := by rw [map_sub, hzp, hzh]
  have ir : z (h - r h) = h - r h := by rw [map_sub, hzr, hzh]
  have ep : f - p f = (g - p g) + (h - p h) := by
    conv_lhs => rw [hf]
    rw [map_add]; abel
  have er : f - r f = (g - r g) + (h - r h) := by
    conv_lhs => rw [hf]
    rw [map_add]; abel
  have np : ‖f - p f‖ ^ 2 = ‖g - p g‖ ^ 2 + ‖h - p h‖ ^ 2 := by
    rw [ep, @norm_add_sq ℂ E _ _ _ (g - p g) (h - p h), horth _ _ kp ip]
    simp
  have nr : ‖f - r f‖ ^ 2 = ‖g - r g‖ ^ 2 + ‖h - r h‖ ^ 2 := by
    rw [er, @norm_add_sq ℂ E _ _ _ (g - r g) (h - r h), horth _ _ kr ir]
    simp
  have hin : ⟪f - p f, f - r f⟫_ℂ = ⟪g - p g, g - r g⟫_ℂ + ⟪h - p h, h - r h⟫_ℂ := by
    rw [ep, er, inner_add_left, inner_add_right, inner_add_right, horth _ _ kp ir,
      horth' _ _ kr ip]
    simp
  have h1 := angle_bound_aux hp hr hε g (hang g hzg)
  have h2 := re_inner_nonneg_of_commute hp hr h (hcomm h hzh)
  rw [np, nr, hin, Complex.add_re]
  have h3 : 0 ≤ ε * (‖h - p h‖ ^ 2 + ‖h - r h‖ ^ 2) := by positivity
  nlinarith

/-- A finite family of projections in which each member fails to commute with at most four
others, each time with angle at most `ε`. -/
theorem sum_compl_gap {ι : Type*} [DecidableEq ι] (p : ι → E →ₗ[ℂ] E) (hp : ∀ i, IsProj (p i))
    (N : ι → Finset ι) (hN : ∀ i j, j ∈ N i → i ∈ N j) (hcard : ∀ i, (N i).card ≤ 4)
    (hcomm : ∀ i j, i ≠ j → j ∉ N i → ∀ x, p i (p j x) = p j (p i x)) {ε : ℝ} (hε : 0 ≤ ε)
    (hang : ∀ i j, j ∈ N i → ∀ x : E, -(ε * (‖x - p i x‖ ^ 2 + ‖x - p j x‖ ^ 2))
      ≤ 2 * (⟪x - p i x, x - p j x⟫_ℂ).re) (T : Finset ι) (f : E) :
    (1 - 4 * ε) * ∑ i ∈ T, ‖f - p i f‖ ^ 2 ≤ ‖∑ i ∈ T, (f - p i f)‖ ^ 2 := by
  set v : ι → E := fun i => f - p i f with hv
  have hexp : ‖∑ i ∈ T, v i‖ ^ 2 = ∑ i ∈ T, ∑ j ∈ T, (⟪v i, v j⟫_ℂ).re := by
    have h : (⟪∑ i ∈ T, v i, ∑ j ∈ T, v j⟫_ℂ).re = ‖∑ i ∈ T, v i‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← h, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
  have hterm : ∀ i ∈ T, ∀ j ∈ T, (if i = j then ‖v i‖ ^ 2 else 0)
      - (if j ∈ N i then ε / 2 * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) else 0) ≤ (⟪v i, v j⟫_ℂ).re := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij
      have h0 : (⟪v i, v i⟫_ℂ).re = ‖v i‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [ite_eq_left rfl, h0]
      split
      · have : 0 ≤ ε / 2 * (‖v i‖ ^ 2 + ‖v i‖ ^ 2) := by positivity
        linarith
      · simp
    · rw [ite_eq_right hij]
      split
      · next hj =>
        have := hang i j hj f
        simp only [hv]
        linarith
      · next hj =>
        have := re_inner_nonneg_of_commute (hp i) (hp j) f (hcomm i j hij hj f)
        simp only [hv]
        linarith
  have hlow : ∑ i ∈ T, ∑ j ∈ T, ((if i = j then ‖v i‖ ^ 2 else 0)
      - (if j ∈ N i then ε / 2 * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) else 0)) ≤ ‖∑ i ∈ T, v i‖ ^ 2 := by
    rw [hexp]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
  refine le_trans ?_ hlow
  have hdiag : ∑ i ∈ T, ∑ j ∈ T, (if i = j then ‖v i‖ ^ 2 else 0) = ∑ i ∈ T, ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hi]
  -- the contribution of the neighbours
  have hA : ∑ i ∈ T, ∑ j ∈ T, (if j ∈ N i then ε / 2 * ‖v i‖ ^ 2 else 0)
      ≤ 2 * ε * ∑ i ∈ T, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((T.filter (fun j => j ∈ N i)).card : ℝ) ≤ 4 := by
      have : (T.filter (fun j => j ∈ N i)).card ≤ (N i).card :=
        Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
      exact_mod_cast this.trans (hcard i)
    have h0 : 0 ≤ ε / 2 * ‖v i‖ ^ 2 := by positivity
    calc _ ≤ 4 * (ε / 2 * ‖v i‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hB : ∑ i ∈ T, ∑ j ∈ T, (if j ∈ N i then ε / 2 * ‖v j‖ ^ 2 else 0)
      ≤ 2 * ε * ∑ i ∈ T, ‖v i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_) hA
    by_cases h : j ∈ N i
    · rw [ite_eq_left h, ite_eq_left (hN i j h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hN j i h')]
  have hsplit : ∑ i ∈ T, ∑ j ∈ T, ((if i = j then ‖v i‖ ^ 2 else 0)
      - (if j ∈ N i then ε / 2 * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) else 0))
      = ∑ i ∈ T, ‖v i‖ ^ 2 - (∑ i ∈ T, ∑ j ∈ T, (if j ∈ N i then ε / 2 * ‖v i‖ ^ 2 else 0)
        + ∑ i ∈ T, ∑ j ∈ T, (if j ∈ N i then ε / 2 * ‖v j‖ ^ 2 else 0)) := by
    rw [← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> split <;> ring
  rw [hsplit]
  linarith

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
