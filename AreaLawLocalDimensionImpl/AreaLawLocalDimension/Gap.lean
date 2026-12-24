module

public import Mathlib.Tactic.DeriveFintype
public import AreaLawLocalDimensionImpl.AreaLawLocalDimension.Configurations

/-!
# The projections of the chain and the uniform gap of all their partial sums

Each bond carries the average over its shears.  The left translations at the first allowed site
of every row, and the right translations at the last allowed site of every column, are added as
on-site terms.  Every noncommuting pair is a Heisenberg pair, and each term has at most four
noncommuting partners.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace AreaLawLocalDimensionImpl.AreaLawLocalDimension

variable {q n : ℕ}

/-- Names of the projections of the chain. -/
inductive Term (n : ℕ)
  | bond (j : Fin (2 * n - 1))
  | left (a : Fin n)
  | right (b : Fin n)
  deriving DecidableEq, Fintype

namespace Term

/-- Pairs of terms that need not commute. -/
def Adj : Term n → Term n → Prop
  | bond j, bond k => j.val + 1 = k.val ∨ k.val + 1 = j.val
  | bond j, left a => j.val = a.val
  | left a, bond j => j.val = a.val
  | bond j, right b => j.val + 1 = n + b.val
  | right b, bond j => j.val + 1 = n + b.val
  | left _, left _ => False
  | left _, right _ => False
  | right _, left _ => False
  | right _, right _ => False

theorem Adj.symm : ∀ {i j : Term n}, Adj i j → Adj j i
  | bond _, bond _, h => Or.symm h
  | bond _, left _, h => h
  | left _, bond _, h => h
  | bond _, right _, h => h
  | right _, bond _, h => h

open Classical in
/-- Neighbours of a term. -/
noncomputable def nbhd (i : Term n) : Finset (Term n) := Finset.univ.filter (Adj i)

theorem mem_nbhd {i j : Term n} : j ∈ nbhd i ↔ Adj i j := by
  classical
  simp [nbhd]

/-- A labelling that separates the neighbours of a term. -/
def label : Term n → Term n → ℕ
  | bond j, bond k => if k.val < j.val then 0 else 1
  | left _, bond _ => 0
  | right _, bond _ => 0
  | _, left _ => 2
  | _, right _ => 3

theorem card_nbhd_le (i : Term n) : (nbhd i).card ≤ 4 := by
  rw [← Finset.card_range 4]
  refine Finset.card_le_card_of_injOn (label i) ?_ ?_
  · intro j _
    rw [Finset.coe_range, Set.mem_Iio]
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [label] <;>
      first | omega | (split <;> omega)
  · intro j hj k hk hjk
    rw [Finset.mem_coe, mem_nbhd] at hj hk
    rcases i with i | i | i <;> rcases j with j | j | j <;> rcases k with k | k | k <;>
      simp only [Adj, label] at hj hk hjk <;>
      first
        | omega
        | (split_ifs at hjk <;> omega)
        | (congr 1; ext; omega)
        | (congr 1; ext; split_ifs at hjk <;> omega)

end Term

/-- The correlation bound between the complements of two projections. -/
def HasAngle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ε : ℝ)
    (p r : E →ₗ[ℂ] E) : Prop :=
  ∀ x : E, -(ε * (‖x - p x‖ ^ 2 + ‖x - r x‖ ^ 2)) ≤ 2 * (⟪x - p x, x - r x⟫_ℂ).re

theorem HasAngle.symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ε : ℝ}
    {p r : E →ₗ[ℂ] E} (h : HasAngle ε p r) : HasAngle ε r p := fun x => by
  have h1 : (⟪x - r x, x - p x⟫_ℂ).re = (⟪x - p x, x - r x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [h1, add_comm (‖x - r x‖ ^ 2)]
  exact h x

section Chain

variable [NeZero q] (φ : Conf q n → ZMod q)

/-- The projections of the chain. -/
noncomputable def P : Term n →
    (EuclideanSpace ℂ (Conf q n) →ₗ[ℂ] EuclideanSpace ℂ (Conf q n))
  | .bond j => avg (SA φ ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  | .left a => avg (LA φ a (lft a) le_rfl)
  | .right b => avg (RA φ (rgt b) b le_rfl)

theorem isProj_P : ∀ i, IsProj (P φ i)
  | .bond _ => (isUnitaryAction_SA φ _ _ _).isProj_avg
  | .left _ => (isUnitaryAction_LA φ _ _ _).isProj_avg
  | .right _ => (isUnitaryAction_RA φ _ _ _).isProj_avg

theorem P_comm (i j : Term n) (_ : i ≠ j) (h : j ∉ Term.nbhd i)
    (x : EuclideanSpace ℂ (Conf q n)) : P φ i (P φ j x) = P φ j (P φ i x) := by
  rw [Term.mem_nbhd] at h
  rcases i with i | a | b <;> rcases j with j | a' | b'
  · refine avg_comm (fun s s' f => SA_SA φ f _ _ _ _ _ _ (fun h' => h ?_) (fun h' => h ?_) s s') x
    · exact Or.inl (Fin.mk.inj h')
    · exact Or.inr (Fin.mk.inj h')
  · refine avg_comm (fun s w f => (LA_SA φ f _ _ _ _ _ _ (fun h' => h ?_) w s).symm) x
    exact (Fin.mk.inj h').symm
  · refine avg_comm (fun s w f => (RA_SA φ f _ _ _ _ _ _ (fun h' => h ?_) w s).symm) x
    exact Fin.mk.inj h'
  · refine avg_comm (fun w s f => LA_SA φ f _ _ _ _ _ _ (fun h' => h ?_) w s) x
    exact (Fin.mk.inj h').symm
  · exact avg_comm (fun w w' f => LA_LA φ f _ _ _ _ _ _ w w') x
  · refine avg_comm (fun w w' f => LA_RA φ f _ _ _ _ _ _ (fun h' => ?_) w w') x
    have := Fin.mk.inj h'; omega
  · refine avg_comm (fun w s f => RA_SA φ f _ _ _ _ _ _ (fun h' => h ?_) w s) x
    exact Fin.mk.inj h'
  · refine avg_comm (fun w' w f => (LA_RA φ f _ _ _ _ _ _ (fun h' => ?_) w w').symm) x
    have := Fin.mk.inj h'; omega
  · exact avg_comm (fun w w' f => RA_RA φ f _ _ _ _ _ _ w w') x

end Chain

section Angles

variable [Fact q.Prime] (φ : Conf q n → ZMod q) {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ^ 2 = (q : ℝ)⁻¹)

include hε hε2

theorem angle_LA_SA (a : Fin n) (u u' : Fin (2 * n)) (h : a.val ≤ u.val) (h' : u < u') :
    HasAngle ε (avg (LA φ a u h)) (avg (SA φ u u' h')) := by
  have h'' : a.val ≤ u'.val := h.trans h'.le
  exact heisenberg_angle (isUnitaryAction_LA φ a u h) (isUnitaryAction_LA φ a u' h'')
    (isUnitaryAction_SA φ u u' h') (fun s w x => SA_LA φ x a u u' h h' h'' w s)
    (fun w w' x => LA_LA φ x a a u' u h'' h w w')
    (fun w s x => LA_SA φ x a u' u u' h'' h' h'.ne' w s) hε (by rw [hε2, ZMod.card])

theorem angle_RA_SA (b : Fin n) (u u' : Fin (2 * n)) (h : u'.val ≤ n + b.val) (h' : u < u') :
    HasAngle ε (avg (RA φ u' b h)) (avg (SA φ u u' h')) := by
  have h'' : u.val ≤ n + b.val := le_trans h'.le h
  exact heisenberg_angle (isUnitaryAction_RA φ u' b h) (isUnitaryAction_RA φ u b h'').neg
    (isUnitaryAction_SA φ u u' h') (fun s w x => SA_RA φ x b u u' h h' h'' w s)
    (fun w w' x => RA_RA φ x u u' b b h'' h (-w) w')
    (fun w s x => RA_SA φ x b u u u' h'' h' h'.ne' (-w) s) hε (by rw [hε2, ZMod.card])

theorem angle_SA_SA (v u u' : Fin (2 * n)) (h : v < u) (h' : u < u') :
    HasAngle ε (avg (SA φ u u' h')) (avg (SA φ v u h)) :=
  heisenberg_angle (isUnitaryAction_SA φ u u' h') (isUnitaryAction_SA φ v u' (h.trans h')).neg
    (isUnitaryAction_SA φ v u h) (fun s s' x => SA_SA_consecutive φ x v u u' h h' s s')
    (fun s s' x => SA_SA φ x v u' u u' (h.trans h') h' h'.ne' (h.trans h').ne' (-s) s')
    (fun s s' x => SA_SA φ x v u' v u (h.trans h') h (h.trans h').ne' h.ne' (-s) s') hε
    (by rw [hε2, ZMod.card])

theorem angle_right_bond (b : Fin n) (j : Fin (2 * n - 1)) (h : j.val + 1 = n + b.val) :
    HasAngle ε (P φ (.right b)) (P φ (.bond j)) := by
  have h1 := angle_RA_SA φ hε hε2 b ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (le_of_eq h)
    (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have h2 : ∀ (t : Fin (2 * n)) (ht : t.val ≤ n + b.val), t = rgt b →
      RA φ t b ht = RA φ (rgt b) b le_rfl := by
    rintro _ _ rfl
    rfl
  rw [h2 _ _ (Fin.ext h)] at h1
  exact h1

theorem angle_P : ∀ i j, j ∈ Term.nbhd i → HasAngle ε (P φ i) (P φ j) := by
  intro i j hij
  rw [Term.mem_nbhd] at hij
  rcases i with i | a | b <;> rcases j with j | a' | b' <;> try exact hij.elim
  · rcases hij with h | h
    · obtain ⟨j, hj⟩ := j
      obtain rfl : i.val + 1 = j := h
      exact (angle_SA_SA φ hε hε2 _ _ _ _ _).symm
    · obtain ⟨i, hi⟩ := i
      obtain rfl : j.val + 1 = i := h
      exact angle_SA_SA φ hε hε2 _ _ _ _ _
  · obtain ⟨i, hi⟩ := i
    obtain rfl : i = a'.val := hij
    exact (angle_LA_SA φ hε hε2 _ _ _ _ _).symm
  · exact (angle_right_bond φ hε hε2 b' i hij).symm
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = a.val := hij
    exact angle_LA_SA φ hε hε2 _ _ _ _ _
  · exact angle_right_bond φ hε hε2 b j hij

/-- **Uniform gap.**  Every partial sum of the complementary projections satisfies
`H ^ 2 ≥ (1 - 4 ε) H`. -/
theorem sum_gap (T : Finset (Term n)) (f : EuclideanSpace ℂ (Conf q n)) :
    (1 - 4 * ε) * ∑ i ∈ T, ‖f - P φ i f‖ ^ 2 ≤ ‖∑ i ∈ T, (f - P φ i f)‖ ^ 2 :=
  sum_compl_gap (P φ) (isProj_P φ) Term.nbhd
    (fun _ _ h => Term.mem_nbhd.mpr (Term.mem_nbhd.mp h).symm) Term.card_nbhd_le (P_comm φ) hε
    (angle_P φ hε hε2) T f

end Angles

end AreaLawLocalDimensionImpl.AreaLawLocalDimension
