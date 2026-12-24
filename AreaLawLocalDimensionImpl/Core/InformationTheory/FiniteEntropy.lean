module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Finite probability laws, Shannon entropy, and pushforward observations

All entropies are in nats (`Real.log`). Zero probability masses are permitted; the finite Gibbs
variational inequality (`Law.gibbs`) and conditional code comparison (`Law.code`, `Law.code_cond`)
only require positive prediction weights on outcomes of positive mass, yielding subadditivity
(`Law.subadd`) and conditioning monotonicity (`Law.marginal_gain`) on fiberwise observations
without choosing canonical fiber representatives.
-/

@[expose] public section

noncomputable section

namespace AreaLawLocalDimensionImpl.Core.InformationTheory

open Finset Real
open scoped Classical

/-- A probability distribution on a `Fintype` sample space `Ω`, allowing zero masses. -/
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

variable {Ω Γ Δ I : Type} [Fintype Ω]

namespace Law

def mean (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ a, p.w a * f a

variable (p : Law Ω)

@[simp] theorem const (c : ℝ) : p.mean (fun _ ↦ c) = c := by
  rw [mean, ← sum_mul, p.total, one_mul]

theorem add (f g : Ω → ℝ) :
    p.mean (fun i ↦ f i + g i) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    p.mean (fun i ↦ f i - g i) = p.mean f - p.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem neg (f : Ω → ℝ) : p.mean (fun i ↦ -f i) = -p.mean f := by
  simp [mean]

theorem mul (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun i ↦ c * f i) = c * p.mean f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem rmul (f : Ω → ℝ) (c : ℝ) :
    p.mean (fun i ↦ f i * c) = p.mean f * c := by
  simp only [mean, sum_mul, mul_assoc]

theorem sum_mean (s : Finset I) (f : Ω → I → ℝ) :
    p.mean (fun a ↦ ∑ i ∈ s, f a i) = ∑ i ∈ s, p.mean (fun a ↦ f a i) := by
  simp only [mean, mul_sum]
  exact sum_comm

theorem mono {f g : Ω → ℝ} (h : ∀ a, 0 < p.w a → f a ≤ g a) : p.mean f ≤ p.mean g := by
  apply sum_le_sum
  intro a _
  rcases (p.nonneg a).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h a hp) hp.le

theorem congr {f g : Ω → ℝ} (h : ∀ a, 0 < p.w a → f a = g a) : p.mean f = p.mean g :=
  le_antisymm (p.mono fun a ha ↦ (h a ha).le) (p.mono fun a ha ↦ (h a ha).ge)

theorem mean_nonneg {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.mean f :=
  sum_nonneg fun a _ ↦ mul_nonneg (p.nonneg _) (h a)

theorem mean_le {f : Ω → ℝ} {c : ℝ} (h : ∀ a, 0 < p.w a → f a ≤ c) : p.mean f ≤ c :=
  (p.mono (g := fun _ ↦ c) h).trans_eq (p.const c)

theorem le_mean {f : Ω → ℝ} {c : ℝ} (h : ∀ a, 0 < p.w a → c ≤ f a) : c ≤ p.mean f :=
  (p.const c).symm.trans_le (p.mono h)

/-- Shannon entropy in nats of a finite probability law `p`. -/
def entropy : ℝ := p.mean (fun i ↦ -log (p.w i))

/-- Finite Gibbs inequality: the expected negative log-likelihood of any subprobability `q`
upper bounds `p.entropy`. -/
theorem gibbs (q : Ω → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i ≤ 1)
    (hp : ∀ i, 0 < p.w i → 0 < q i) :
    p.entropy ≤ p.mean (fun i ↦ -log (q i)) := by
  have h (i : Ω) : p.w i * -log (p.w i) - p.w i * -log (q i) ≤ q i - p.w i := by
    rcases (p.nonneg i).eq_or_lt with hz | hi
    · simpa [← hz] using hq i
    have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (hp i hi) hi)) hi.le
    rw [log_div (hp i hi).ne' hi.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hi.ne'] at hh
    linarith
  have hh := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [sum_sub_distrib, sum_sub_distrib, p.total] at hh
  unfold entropy mean
  linarith

/-- Uniform distribution on a nonempty `Fintype`. -/
def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul, Fintype.card_ne_zero]

theorem entropy_uniform [Nonempty Ω] :
    (uniform Ω).entropy = log (Fintype.card Ω) := by
  unfold entropy
  change (uniform Ω).mean (fun _ ↦ -log (Fintype.card Ω : ℝ)⁻¹) = _
  simp

/-- Fiber probability mass `Pr_{a ~ p}[f a = x]`. -/
def cell (f : Ω → Γ) (x : Γ) : ℝ := ∑ a with f a = x, p.w a

theorem cell_nonneg (f : Ω → Γ) (x : Γ) : 0 ≤ p.cell f x :=
  sum_nonneg fun a _ ↦ p.nonneg a

theorem cell_pos (f : Ω → Γ) {a : Ω} (ha : 0 < p.w a) : 0 < p.cell f (f a) :=
  lt_of_lt_of_le ha (single_le_sum (fun i _ ↦ p.nonneg i) (by simp))

theorem on_cell (f : Ω → Γ) {x : Γ} (h : 0 < p.cell f x) :
    ∃ a, 0 < p.w a ∧ f a = x := by
  by_contra! h'
  have he : p.cell f x = 0 := by
    apply sum_eq_zero
    intro a ha
    by_contra hne
    exact h' a (lt_of_le_of_ne (p.nonneg a) (Ne.symm hne)) (mem_filter.mp ha).2
  exact h.ne' he

/-- Shannon entropy `H(f(X))` in nats of an observation `f : Ω → Γ` under `p`. -/
def info (f : Ω → Γ) : ℝ := p.mean (fun a ↦ -log (p.cell f (f a)))

theorem info_eq (f : Ω → Γ) (g : Ω → Δ)
    (h : ∀ a b, f a = f b ↔ g a = g b) : p.info f = p.info g := by
  unfold info
  apply p.congr
  intro a _
  have ht : univ.filter (fun b ↦ f b = f a) = univ.filter (fun b ↦ g b = g a) := by
    ext b
    simp [h]
  simp only [cell, ht]

theorem info_injective (f : Ω → Γ) (h : Function.Injective f) : p.info f = p.entropy := by
  have he (a : Ω) : p.cell f (f a) = p.w a := by
    simp [cell, h.eq_iff, sum_filter]
  simp only [info, he, entropy]

@[simp] theorem info_const (c : Γ) : p.info (fun _ ↦ c) = 0 := by
  simp [info, cell, p.total]

variable [Fintype Γ]

/-- Pushforward probability law of `p` along `f : Ω → Γ`. -/
def observe (f : Ω → Γ) : Law Γ where
  w := p.cell f
  nonneg := p.cell_nonneg f
  total := (sum_fiberwise univ f p.w).trans p.total

theorem mean_observe (f : Ω → Γ) (g : Γ → ℝ) :
    (p.observe f).mean g = p.mean (fun a ↦ g (f a)) := by
  unfold mean
  rw [← sum_fiberwise univ f (fun a ↦ p.w a * g (f a))]
  apply sum_congr rfl
  intro i _
  simp only [observe, cell, sum_mul]
  exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]

/-- Output-space expansion `p.info f = ∑ x, negMulLog (p.cell f x)`. -/
theorem info_eq_sum_negMulLog (f : Ω → Γ) :
    p.info f = ∑ x, negMulLog (p.cell f x) := by
  rw [info, ← p.mean_observe f (fun x ↦ -log (p.cell f x))]
  simp only [mean, observe, negMulLog_def, mul_neg, neg_mul]

theorem code (f : Ω → Γ) (q : Γ → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i ≤ 1)
    (hp : ∀ a, 0 < p.w a → 0 < q (f a)) :
    p.info f ≤ p.mean (fun a ↦ -log (q (f a))) := by
  have hh := (p.observe f).gibbs q hq hs (by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := p.on_cell f hi
    exact hp a ha)
  rw [entropy, mean_observe, mean_observe] at hh
  exact hh

variable [Fintype Δ]

def join (f : Ω → Γ) (g : Ω → Δ) : Ω → Γ × Δ := fun i ↦ (f i, g i)

theorem code_cond (f : Ω → Γ) (g : Ω → Δ) (q : Γ → Δ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i, ∑ j, q i j ≤ 1)
    (hp : ∀ a, 0 < p.w a → 0 < q (f a) (g a)) :
    p.info (join f g) ≤ p.info f + p.mean (fun a ↦ -log (q (f a) (g a))) := by
  have hh := p.code (join f g) (fun z ↦ p.cell f z.1 * q z.1 z.2)
    (fun z ↦ mul_nonneg (p.cell_nonneg f _) (hq _ _)) (by
      rw [Fintype.sum_prod_type]
      refine le_trans ?_ (p.observe f).total.le
      exact sum_le_sum fun i _ ↦ by
        dsimp only
        rw [← mul_sum]
        exact mul_le_of_le_one_right (p.cell_nonneg ..) (hs i))
    (fun a ha ↦ mul_pos (p.cell_pos f ha) (hp a ha))
  refine hh.trans_eq ?_
  rw [info, ← p.add]
  apply p.congr
  intro a ha
  simp only [join, log_mul (p.cell_pos f ha).ne' (hp a ha).ne', neg_add]

theorem subadd (f : Ω → Γ) (g : Ω → Δ) :
    p.info (join f g) ≤ p.info f + p.info g :=
  p.code_cond f g (fun _ ↦ p.cell g) (fun _ ↦ p.cell_nonneg _) (fun _ ↦ (p.observe g).total.le)
    (fun _ ↦ p.cell_pos g)

omit [Fintype Γ] in
theorem marginal (f : Ω → Γ) (g : Ω → Δ) (i : Γ) :
    (∑ j, p.cell (join f g) (i, j)) = p.cell f i := by
  have he (j : Δ) :
      p.cell (join f g) (i, j) = ∑ a ∈ (univ.filter fun a ↦ f a = i) with g a = j, p.w a := by
    simp [cell, filter_filter, join]
  simp_rw [he]
  exact sum_fiberwise _ _ _

theorem marginal_gain {Λ : Type} [Fintype Λ] (f : Ω → Γ) (g : Ω → Δ) (k : Γ → Λ) :
    p.info (join f g) - p.info f ≤ p.info (join (k ∘ f) g) - p.info (k ∘ f) := by
  let l := k ∘ f
  let q := fun i j ↦ p.cell (join l g) (k i, j) / p.cell l (k i)
  have hh := p.code_cond f g q (fun i j ↦ div_nonneg (p.cell_nonneg ..) (p.cell_nonneg ..))
    (fun i ↦ by
      unfold q
      simp only [div_eq_mul_inv, ← sum_mul, p.marginal]
      rcases (p.cell_nonneg l (k i)).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [mul_inv_cancel₀ hp.ne'])
    (fun a ha ↦ div_pos (p.cell_pos (join l g) ha) (p.cell_pos l ha))
  have he : p.mean (fun a ↦ -log (q (f a) (g a))) = p.info (join l g) - p.info l := by
    rw [info, info, ← p.sub]
    apply p.congr
    intro a ha
    change -log (p.cell (join l g) (join l g a) / p.cell l (l a)) = _
    rw [log_div (p.cell_pos _ ha).ne' (p.cell_pos _ ha).ne']
    ring
  rw [he] at hh
  exact sub_le_iff_le_add'.mpr hh

end Law

end AreaLawLocalDimensionImpl.Core.InformationTheory
