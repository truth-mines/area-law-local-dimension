module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Projections

/-!
# Merging projections without losing the gap

If all partial sums of a family of complementary projections have a uniform gap, and the family is
partitioned into groups of at most three members, then the projections onto the common fixed spaces
of the groups inherit a third of this gap.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem IsProj.norm_sub_le {p : E →ₗ[ℂ] E} (hp : IsProj p) (x : E) : ‖x - p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 := hp.re_inner_self x
  have h2 := hp.compl.re_inner_self x
  simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right, Complex.sub_re] at h2
  have h3 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  nlinarith [sq_nonneg ‖p x‖]

theorem IsProj.re_inner_sub {p : E →ₗ[ℂ] E} (hp : IsProj p) (x : E) :
    (⟪x, x - p x⟫_ℂ).re = ‖x - p x‖ ^ 2 := hp.compl.re_inner_self x

/-- A quadratic gap inequality bounds the energy on the orthogonal complement of the kernel. -/
theorem energy_of_orthogonal [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) {γ : ℝ}
    (hpos : ∀ f, 0 ≤ (⟪f, A f⟫_ℂ).re) (hgap : ∀ f, γ * (⟪f, A f⟫_ℂ).re ≤ ‖A f‖ ^ 2) {f : E}
    (hf : ∀ w, A w = 0 → ⟪w, f⟫_ℂ = 0) : γ * ‖f‖ ^ 2 ≤ (⟪f, A f⟫_ℂ).re := by
  set b := hA.eigenvectorBasis rfl with hb
  set l := hA.eigenvalues rfl with hl
  have hAb : ∀ i, A (b i) = (l i : ℂ) • b i := hA.apply_eigenvectorBasis rfl
  have hbb : ∀ i, (⟪b i, b i⟫_ℂ).re = 1 := by
    intro i
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    norm_num
  have hbA : ∀ i, (⟪b i, A (b i)⟫_ℂ).re = l i := by
    intro i
    rw [hAb, inner_smul_right, Complex.re_ofReal_mul, hbb, mul_one]
  have hcase : ∀ i, l i = 0 ∨ γ ≤ l i := by
    intro i
    have h1 := hpos (b i)
    have h2 := hgap (b i)
    rw [hbA] at h1 h2
    rw [hAb, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at h2
    rcases h1.lt_or_eq with h3 | h3
    · right
      by_contra h4
      nlinarith [not_le.mp h4]
    · exact Or.inl h3.symm
  have hterm : ∀ i, γ * ‖⟪b i, f⟫_ℂ‖ ^ 2 ≤ (⟪f, b i⟫_ℂ * ⟪b i, A f⟫_ℂ).re := by
    intro i
    have h1 : ⟪b i, A f⟫_ℂ = (l i : ℂ) * ⟪b i, f⟫_ℂ := by
      rw [← hA (b i) f, hAb, inner_smul_left, Complex.conj_ofReal]
    have h2 : ⟪f, b i⟫_ℂ * ⟪b i, A f⟫_ℂ = ((l i * ‖⟪b i, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, ← inner_conj_symm f (b i), mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h2, Complex.ofReal_re]
    rcases hcase i with h3 | h3
    · rw [hf (b i) (by rw [hAb, h3]; simp)]
      simp
    · exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  calc γ * ‖f‖ ^ 2 = ∑ i, γ * ‖⟪b i, f⟫_ℂ‖ ^ 2 := by
        rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]
    _ ≤ ∑ i, (⟪f, b i⟫_ℂ * ⟪b i, A f⟫_ℂ).re := Finset.sum_le_sum fun i _ => hterm i
    _ = (⟪f, A f⟫_ℂ).re := by rw [← Complex.re_sum, b.sum_inner_mul_inner]

/-- **Merging projections.** -/
theorem group_gap [FiniteDimensional ℂ E] {ι β : Type*} [Fintype ι] [DecidableEq β]
    {p : ι → E →ₗ[ℂ] E} (hp : ∀ i, IsProj (p i)) {g : β → E →ₗ[ℂ] E} (hg : ∀ b, IsProj (g b))
    (π : ι → β) (hπ : ∀ b, (Finset.univ.filter fun i => π i = b).card ≤ 3)
    (hfix : ∀ b f, g b f = f ↔ ∀ i, π i = b → p i f = f) {γ : ℝ}
    (hgap : ∀ (T : Finset ι) (f : E),
      γ * ∑ i ∈ T, ‖f - p i f‖ ^ 2 ≤ ‖∑ i ∈ T, (f - p i f)‖ ^ 2)
    (S : Finset β) {μ : ℝ} {f : E} (hf : f ≠ 0) (h : ∑ b ∈ S, (f - g b f) = (μ : ℂ) • f) :
    μ = 0 ∨ γ / 3 ≤ μ := by
  rcases eq_or_ne μ 0 with hμ | hμ
  · exact Or.inl hμ
  right
  set T : Finset ι := Finset.univ.filter fun i => π i ∈ S with hT
  let A : E →ₗ[ℂ] E := ∑ i ∈ T, (LinearMap.id - p i)
  have hAf : ∀ x, A x = ∑ i ∈ T, (x - p i x) := fun x => by
    simp [A, LinearMap.sum_apply]
  have hAx : ∀ x, (⟪x, A x⟫_ℂ).re = ∑ i ∈ T, ‖x - p i x‖ ^ 2 := fun x => by
    rw [hAf, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => (hp i).re_inner_sub x
  have hAs : A.IsSymmetric := fun x y => by
    rw [hAf, hAf, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => (hp i).compl.symm x y
  have horth : ∀ w, A w = 0 → ⟪w, f⟫_ℂ = 0 := by
    intro w hw
    have h1 : ∑ i ∈ T, ‖w - p i w‖ ^ 2 = 0 := by rw [← hAx, hw]; simp
    have h2 : ∀ b ∈ S, g b w = w := by
      intro b hb
      refine (hfix b w).mpr fun i hi => ?_
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h1 i
        (by rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi ▸ hb⟩)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3))).symm
    have h4 : (μ : ℂ) * ⟪w, f⟫_ℂ = 0 := by
      rw [← inner_smul_right, ← h, inner_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [inner_sub_right, ← (hg b).symm w f, h2 b hb, sub_self]
    exact (mul_eq_zero.mp h4).resolve_left (by exact_mod_cast hμ)
  have h1 := energy_of_orthogonal hAs (γ := γ)
    (fun x => by rw [hAx]; exact Finset.sum_nonneg fun i _ => sq_nonneg _)
    (fun x => by rw [hAx, hAf]; exact hgap T x) horth
  have h2 : ∑ i ∈ T, ‖f - p i f‖ ^ 2 ≤ 3 * ∑ b ∈ S, ‖f - g b f‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := π)
      (fun i hi => (Finset.mem_filter.mp hi).2), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h3 : ∀ i ∈ T.filter fun i => π i = b, ‖f - p i f‖ ^ 2 ≤ ‖f - g b f‖ ^ 2 := by
      intro i hi
      have h4 : p i (g b f) = g b f :=
        (hfix b (g b f)).mp ((hg b).idem f) i (Finset.mem_filter.mp hi).2
      have h5 := (hp i).norm_sub_le (f - g b f)
      rwa [map_sub, h4, sub_sub_sub_cancel_right] at h5
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h6 : (T.filter fun i => π i = b).card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hπ b)
    exact_mod_cast h6
  have h3 : μ * ‖f‖ ^ 2 = ∑ b ∈ S, ‖f - g b f‖ ^ 2 := by
    have h4 : (⟪f, ∑ b ∈ S, (f - g b f)⟫_ℂ).re = ∑ b ∈ S, ‖f - g b f‖ ^ 2 := by
      rw [inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun b _ => (hg b).re_inner_sub f
    rw [← h4, h, inner_smul_right, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hAx] at h1
  have h4 : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.mpr hf) 2
  refine le_of_mul_le_mul_right ?_ h4
  linarith

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
