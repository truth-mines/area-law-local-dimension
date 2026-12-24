module

public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.FlatEntropy
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Kernel
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Padding
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Sites

/-!
# The entropy of the ground state at the middle cut

The mismatch is the difference of a matrix computed on the left half and a matrix computed on the
right half, and where it vanishes the cubic phase is a sum of two phases of the same kind.  Every
value of either matrix occurs equally often, so the Schmidt spectrum is flat on `q ^ (n ^ 2)`
values.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

open Core.InformationTheory.Quantum
open Core.OperatorTheory.ManyBody.LiebRobinson

section Extend

variable {ι : Type*} {d : ι → ℕ} {C : Type*} (e : C ≃ SpinWord d) (p : ι → Prop) [DecidablePred p]
  (c₀ : C)

/-- The configuration with prescribed values at the sites of `p` and reference values elsewhere. -/
def extend (u : (i : {i // p i}) → Fin (d i.1)) : C :=
  e.symm fun i => if h : p i then u ⟨i, h⟩ else e c₀ i

theorem extend_of {i : ι} (h : p i) (u : (i : {i // p i}) → Fin (d i.1)) :
    e (extend e p c₀ u) i = u ⟨i, h⟩ := by
  rw [extend, Equiv.apply_symm_apply, dite_eq_left h]

theorem extend_of_not {i : ι} (h : ¬ p i) (u : (i : {i // p i}) → Fin (d i.1)) :
    e (extend e p c₀ u) i = e c₀ i := by
  rw [extend, Equiv.apply_symm_apply, dite_eq_right h]

theorem sum_extend_fiber [Fintype ((i : {i // p i}) → Fin (d i.1))] {G : Type*} [AddCommGroup G]
    [DecidableEq G] (F : C → G) (w : C → ℝ) (S : G → C → C) (hF : ∀ k c, F (S k c) = F c + k)
    (hw : ∀ k c, w (S k c) = w c) (hS : ∀ k c, S (-k) (S k c) = c)
    (hloc : ∀ k c i, ¬ p i → e (S k c) i = e c i) (k : G) :
    ∑ u with F (extend e p c₀ u) = k, w (extend e p c₀ u) =
      ∑ u with F (extend e p c₀ u) = 0, w (extend e p c₀ u) := by
  have hext : ∀ k u, extend e p c₀ (fun i => e (S k (extend e p c₀ u)) i.1) =
      S k (extend e p c₀ u) := by
    intro k u
    apply e.injective
    funext i
    by_cases h : p i
    · rw [extend_of e p c₀ h]
    · rw [extend_of_not e p c₀ h, hloc _ _ _ h, extend_of_not e p c₀ h]
  refine sum_fiber_eq (fun u => F (extend e p c₀ u)) (fun u => w (extend e p c₀ u))
    (fun k u i => e (S k (extend e p c₀ u)) i.1) (fun k u => ?_) (fun k u => ?_) (fun k u => ?_) k
  · simp only [hext, hF]
  · simp only [hext, hw]
  · funext i
    simp only [hext, hS]
    exact extend_of e p c₀ i.2 u

end Extend

namespace Arr

variable {q n : ℕ}

/-- The part of the mismatch computed on the left half. -/
def leftPart (r : Arr q n) : Matrix (Fin n) (Fin n) (ZMod q) :=
  Matrix.of fun a b => r.I a b - ∑ t : Fin (2 * n), if t.val < n then r.U a t * r.Y t b else 0

/-- The part of the mismatch computed on the right half. -/
def rightPart (r : Arr q n) : Matrix (Fin n) (Fin n) (ZMod q) :=
  Matrix.of fun a b => r.J a b + ∑ t : Fin (2 * n), if t.val < n then 0 else r.U a t * r.Y t b

/-- The part of the phase computed on the left half. -/
def leftPhase (r : Arr q n) : ZMod q := ∑ a, ∑ b, ∑ t : Fin (2 * n), if t.val < n then
  r.V a t * r.Y t b * (r.I a b - psum (fun x => r.U a x * r.Y x b) t) else 0

/-- The part of the phase computed on the right half. -/
def rightPhase (r : Arr q n) : ZMod q := ∑ a, ∑ b, ∑ t : Fin (2 * n), if t.val < n then 0 else
  r.V a t * r.Y t b * (r.J a b + ∑ x, if x ≤ t then 0 else r.U a x * r.Y x b)

theorem defect_eq (r : Arr q n) : r.defect = r.leftPart - r.rightPart := by
  ext a b
  have h : ∑ t, r.U a t * r.Y t b =
      (∑ t : Fin (2 * n), if t.val < n then r.U a t * r.Y t b else 0) +
        ∑ t : Fin (2 * n), if t.val < n then 0 else r.U a t * r.Y t b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [defect, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, leftPart,
    rightPart, Matrix.of_apply, Matrix.of_apply, h]
  ring

theorem gauge_eq {r : Arr q n} (h : r.defect = 0) : r.gauge = r.leftPhase + r.rightPhase := by
  simp only [gauge, leftPhase, rightPhase, cub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun t _ => ?_
  have h1 : r.I a b = r.J a b + ∑ x, r.U a x * r.Y x b := by
    have := congrFun (congrFun h a) b
    rw [defect, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
      sub_sub, sub_eq_zero] at this
    exact this
  have h2 : ∑ x, r.U a x * r.Y x b = psum (fun x => r.U a x * r.Y x b) t +
      ∑ x, if x ≤ t then 0 else r.U a x * r.Y x b := by
    rw [psum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  split_ifs with ht
  · rw [add_zero]
  · rw [zero_add, h1, h2]
    ring

theorem left_congr {r r' : Arr q n}
    (h : ∀ t : Fin (2 * n), t.val < n → siteData t r = siteData t r') :
    r.leftPart = r'.leftPart ∧ r.leftPhase = r'.leftPhase := by
  have h' := fun t ht => siteData_eq_iff.mp (h t ht)
  have hI : ∀ a b, r.I a b = r'.I a b := fun a b => (h' (lft a) a.2).2.2.2.1 a rfl b
  constructor
  · ext a b
    simp only [leftPart, Matrix.of_apply, hI]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rw [(h' t ht).1, (h' t ht).2.2.1]
    · rfl
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · have hp : psum (fun x => r.U a x * r.Y x b) t = psum (fun x => r'.U a x * r'.Y x b) t := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · have hx' : x.val < n := lt_of_le_of_lt hx ht
          exact congrArg₂ (· * ·) ((h' x hx').1 a) ((h' x hx').2.2.1 b)
        · rfl
      rw [(h' t ht).2.1, (h' t ht).2.2.1, hI, hp]
    · rfl

theorem right_congr {r r' : Arr q n}
    (h : ∀ t : Fin (2 * n), ¬ t.val < n → siteData t r = siteData t r') :
    r.rightPart = r'.rightPart ∧ r.rightPhase = r'.rightPhase := by
  have h' := fun t ht => siteData_eq_iff.mp (h t ht)
  have hJ : ∀ a b, r.J a b = r'.J a b := fun a b =>
    (h' (rgt b) (by simp [rgt])).2.2.2.2 b rfl a
  constructor
  · ext a b
    simp only [rightPart, Matrix.of_apply, hJ]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · rw [(h' t ht).1, (h' t ht).2.2.1]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · have hp : (∑ x, if x ≤ t then 0 else r.U a x * r.Y x b) =
          ∑ x, if x ≤ t then 0 else r'.U a x * r'.Y x b := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rfl
        · have hx' : ¬ x.val < n := fun h1 => hx (by rw [Fin.le_def]; omega)
          rw [(h' x hx').1, (h' x hx').2.2.1]
      rw [(h' t ht).2.1, (h' t ht).2.2.1, hJ, hp]

end Arr

variable {q n : ℕ}

/-- Translate the left terminal. -/
def shiftI (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) : Conf q n :=
  ⟨⟨c.1.U, c.1.V, c.1.Y, c.1.I + K, c.1.J⟩, c.2.U, c.2.V, c.2.Y⟩

/-- Translate the right terminal. -/
def shiftJ (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) : Conf q n :=
  ⟨⟨c.1.U, c.1.V, c.1.Y, c.1.I, c.1.J + K⟩, c.2.U, c.2.V, c.2.Y⟩

theorem shiftI_neg (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    shiftI (-K) (shiftI K c) = c :=
  Subtype.ext (Arr.ext rfl rfl rfl (add_neg_cancel_right _ _) rfl)

theorem shiftJ_neg (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    shiftJ (-K) (shiftJ K c) = c :=
  Subtype.ext (Arr.ext rfl rfl rfl rfl (add_neg_cancel_right _ _))

theorem leftPart_shiftI (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    (shiftI K c).1.leftPart = c.1.leftPart + K := by
  ext a b
  simp only [shiftI, Arr.leftPart, Matrix.of_apply, Matrix.add_apply]
  ring

theorem rightPart_shiftJ (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) :
    (shiftJ K c).1.rightPart = c.1.rightPart + K := by
  ext a b
  simp only [shiftJ, Arr.rightPart, Matrix.of_apply, Matrix.add_apply]
  ring

variable [NeZero q]

theorem word_shiftI (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) (t : Fin (2 * n))
    (ht : ¬ t.val < n) : word (shiftI K c) t = word c t :=
  word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun a ha => absurd (ha ▸ a.2 : t.val < n) ht, fun _ _ _ => rfl⟩)

theorem word_shiftJ (K : Matrix (Fin n) (Fin n) (ZMod q)) (c : Conf q n) (t : Fin (2 * n))
    (ht : t.val < n) : word (shiftJ K c) t = word c t :=
  word_eq_iff.mpr (siteData_eq_iff.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun b hb => absurd ht (by rw [hb]; simp [rgt])⟩)

variable {D : ℕ} (hD : ∀ t, dims q n t ∣ D)

/-- Words of the padded chain are configurations with values of the auxiliary registers. -/
noncomputable def fullWord : Conf q n × Aux (dims q n) D ≃ SpinWord (fun _ : Fin (2 * n) => D) :=
  (word.prodCongr (Equiv.refl _)).trans (wordSplit hD).symm

theorem fullWord_eq_iff {p p' : Conf q n × Aux (dims q n) D} {t : Fin (2 * n)} :
    fullWord hD p t = fullWord hD p' t ↔
      siteData t p.1.1 = siteData t p'.1.1 ∧ p.2 t = p'.2 t := by
  rw [wordSplit_eq_iff hD, ← word_eq_iff]
  simp [fullWord]

/-- **Entropy at the middle cut.**  Every normalized multiple of the padded ground vector has
entanglement entropy `n ^ 2 log q` between the two halves of the chain. -/
theorem entropy_ground (hD0 : 0 < D) {z : ℂ}
    (hΩ : ∑ x, ‖padVec hD (fun x => z * ground phase (word.symm x)) x‖ ^ 2 = 1) :
    entanglementEntropy (firstSites (2 * n) n) hΩ = (n : ℝ) ^ 2 * Real.log q := by
  classical
  set X := firstSites (2 * n) n with hX
  have hmem : ∀ {t : Fin (2 * n)}, t ∈ X ↔ t.val < n := fun {t} => by simp [hX, firstSites]
  let c₀ : Conf q n × Aux (dims q n) D :=
    (⟨⟨0, 0, 0, 0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      fun t => ⟨0, Nat.div_pos (Nat.le_of_dvd hD0 (hD t)) (Nat.pos_of_dvd_of_pos (hD t) hD0)⟩)
  let cl : WordOn (fun _ : Fin (2 * n) => D) X → _ := extend (fullWord hD) (fun i => i ∈ X) c₀
  let cr : WordOff (fun _ : Fin (2 * n) => D) X → _ := extend (fullWord hD) (fun i => i ∉ X) c₀
  let α : Conf q n × Aux (dims q n) D → ℂ := fun p =>
    if Idle X p.2 then ZMod.stdAddChar (-p.1.1.leftPhase) else 0
  let β : Conf q n × Aux (dims q n) D → ℂ := fun p =>
    if Idle Xᶜ p.2 then ZMod.stdAddChar (-p.1.1.rightPhase) else 0
  have hα : ∀ p, ‖α p‖ ^ 2 = if Idle X p.2 then 1 else 0 := by
    intro p
    simp only [α]
    split_ifs
    · rw [AddChar.norm_apply, one_pow]
    · rw [norm_zero, zero_pow two_ne_zero]
  have hβ : ∀ p, ‖β p‖ ^ 2 = if Idle Xᶜ p.2 then 1 else 0 := by
    intro p
    simp only [β]
    split_ifs
    · rw [AddChar.norm_apply, one_pow]
    · rw [norm_zero, zero_pow two_ne_zero]
  have key := entropy_flat (K := Matrix (Fin n) (Fin n) (ZMod q))
    ((Equiv.sum_comp (splitSpinSites (fun _ : Fin (2 * n) => D) X).symm fun x =>
      ‖padVec hD (fun x => z * ground phase (word.symm x)) x‖ ^ 2).trans hΩ)
    (fun u => (cl u).1.1.leftPart) (fun v => (cr v).1.1.rightPart)
    (fun u => α (cl u)) (fun v => β (cr v)) z (fun u v => ?_) _ _
    (sum_extend_fiber (fullWord hD) (fun i => i ∈ X) c₀ (fun p => p.1.1.leftPart)
      (fun p => ‖α p‖ ^ 2) (fun K p => (shiftI K p.1, p.2)) (fun K p => leftPart_shiftI K p.1)
      (fun K p => by rw [hα, hα]) (fun K p => by rw [shiftI_neg])
      fun K p i hi => (fullWord_eq_iff hD).mpr
        ⟨word_eq_iff.mp (word_shiftI K p.1 i fun h' => hi (hmem.mpr h')), rfl⟩)
    (sum_extend_fiber (fullWord hD) (fun i => i ∉ X) c₀ (fun p => p.1.1.rightPart)
      (fun p => ‖β p‖ ^ 2) (fun K p => (shiftJ K p.1, p.2)) (fun K p => rightPart_shiftJ K p.1)
      (fun K p => by rw [hβ, hβ]) (fun K p => by rw [shiftJ_neg])
      fun K p i hi => (fullWord_eq_iff hD).mpr
        ⟨word_eq_iff.mp (word_shiftJ K p.1 i (hmem.mp (not_not.mp hi))), rfl⟩)
  · rw [entanglementEntropy, key]
    have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod q)) = q ^ (n ^ 2) := by
      rw [← Fintype.card_congr (Matrix.of : (Fin n → Fin n → ZMod q) ≃ _), Fintype.card_fun,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, sq]
    rw [hcard, Nat.cast_pow, Real.log_pow, Nat.cast_pow]
  · set y := (splitSpinSites (fun _ : Fin (2 * n) => D) X).symm (u, v) with hy
    set p := (fullWord hD).symm y with hp
    have hl : ∀ t : Fin (2 * n), t.val < n →
        siteData t p.1.1 = siteData t (cl u).1.1 ∧ p.2 t = (cl u).2 t := by
      intro t ht
      refine (fullWord_eq_iff hD).mp ?_
      rw [hp, Equiv.apply_symm_apply]
      refine Eq.trans ?_ (extend_of (fullWord hD) (fun i => i ∈ X) c₀ (hmem.mpr ht) u).symm
      exact congrFun (congrArg Prod.fst
        ((splitSpinSites (fun _ : Fin (2 * n) => D) X).apply_symm_apply (u, v))) ⟨t, hmem.mpr ht⟩
    have hr : ∀ t : Fin (2 * n), ¬ t.val < n →
        siteData t p.1.1 = siteData t (cr v).1.1 ∧ p.2 t = (cr v).2 t := by
      intro t ht
      have ht' : t ∉ X := fun h' => ht (hmem.mp h')
      refine (fullWord_eq_iff hD).mp ?_
      rw [hp, Equiv.apply_symm_apply]
      refine Eq.trans ?_ (extend_of (fullWord hD) (fun i => i ∉ X) c₀ ht' v).symm
      exact congrFun (congrArg Prod.snd
        ((splitSpinSites (fun _ : Fin (2 * n) => D) X).apply_symm_apply (u, v))) ⟨t, ht'⟩
    have h1 := Arr.left_congr fun t ht => (hl t ht).1
    have h2 := Arr.right_congr fun t ht => (hr t ht).1
    have hidle : Idle Finset.univ p.2 ↔ Idle X (cl u).2 ∧ Idle Xᶜ (cr v).2 := by
      constructor
      · refine fun h => ⟨fun t ht => ?_, fun t ht => ?_⟩
        · rw [← (hl t (hmem.mp ht)).2]; exact h t (Finset.mem_univ t)
        · rw [← (hr t fun h' => Finset.mem_compl.mp ht (hmem.mpr h')).2]
          exact h t (Finset.mem_univ t)
      · rintro ⟨h, h'⟩ t -
        by_cases ht : t.val < n
        · rw [(hl t ht).2]; exact h t (hmem.mpr ht)
        · rw [(hr t ht).2]; exact h' t (Finset.mem_compl.mpr fun h'' => ht (hmem.mp h''))
    have hpad : padVec hD (fun x => z * ground phase (word.symm x)) y =
        if Idle Finset.univ p.2 then z * ground phase p.1 else 0 := rfl
    have hdef : p.1.1.defect = 0 ↔ (cl u).1.1.leftPart = (cr v).1.1.rightPart := by
      rw [Arr.defect_eq, sub_eq_zero, h1.1, h2.1]
    rw [hpad, ground_apply]
    simp only [α, β, hidle, ← hdef]
    by_cases hE : p.1.1.defect = 0
    · rw [ite_eq_left hE, ite_eq_left hE, phase, Arr.gauge_eq hE, neg_add,
        AddChar.map_add_eq_mul, h1.2, h2.2]
      by_cases ha : Idle X (cl u).2 <;> by_cases hb : Idle Xᶜ (cr v).2 <;> simp [ha, hb, mul_assoc]
    · rw [ite_eq_right hE, ite_eq_right hE, mul_zero, ite_self]

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
