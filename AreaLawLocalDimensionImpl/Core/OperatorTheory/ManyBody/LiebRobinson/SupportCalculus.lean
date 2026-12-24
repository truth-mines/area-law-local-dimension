module

public import AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson.SpinSupport

/-!
# Calculus of exact spin support

Physical tensor-factor support is monotone under enlargement and implies
commutation for disjoint supports. Extraction at any fixed spectator word
inverts the physical embedding on its range.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- Restriction of a configuration to its indicated sites. -/
def restrictWord (X : Finset ι) (x : SpinWord d) : WordOn d X :=
  fun i => x i.1

/-- The two configurations have the same spectator word. -/
def EqOutside (X : Finset ι) (x y : SpinWord d) : Prop :=
  ∀ i ∉ X, x i = y i

theorem spinLift_entry_of_eqOutside {X : Finset ι} (A : Kitaev.Op (WordOn d X))
    {x y : SpinWord d} (h : EqOutside X x y) :
    spinLift X A x y = A (restrictWord X x) (restrictWord X y) := by
  have hh : (splitSpinSites d X x).2 = (splitSpinSites d X y).2 :=
    funext fun i => h i.1 i.2
  rw [spinLift, Kitaev.inflate_apply, ite_eq_left hh]
  rfl

theorem spinLift_entry_of_not_eqOutside {X : Finset ι} (A : Kitaev.Op (WordOn d X))
    {x y : SpinWord d} (h : ¬ EqOutside X x y) : spinLift X A x y = 0 := by
  have hh : (splitSpinSites d X x).2 ≠ (splitSpinSites d X y).2 :=
    fun he => h fun i hi => congrFun he ⟨i, hi⟩
  rw [spinLift, Kitaev.inflate_apply, ite_eq_right hh]

theorem SupportedOn.mono {X Y : Finset ι} {A : SpinOp d}
    (hA : SupportedOn X A) (hXY : X ⊆ Y) : SupportedOn Y A := by
  classical
  obtain ⟨A', rfl⟩ := hA
  let B : Kitaev.Op (WordOn d Y) := Matrix.of fun u v =>
    if ∀ i : {j // j ∈ Y}, i.1 ∉ X → u i = v i then
      A' (fun i => u ⟨i.1, hXY i.2⟩) (fun i => v ⟨i.1, hXY i.2⟩)
    else 0
  refine ⟨B, ?_⟩
  ext x y
  by_cases hX : EqOutside X x y
  · have hY : EqOutside Y x y := fun i hi => hX i fun hx => hi (hXY hx)
    rw [spinLift_entry_of_eqOutside A' hX, spinLift_entry_of_eqOutside B hY]
    have hR : ∀ i : {j // j ∈ Y}, i.1 ∉ X →
        restrictWord Y x i = restrictWord Y y i := fun i hi => hX i.1 hi
    simp only [B, Matrix.of_apply, ite_eq_left hR]
    rfl
  · rw [spinLift_entry_of_not_eqOutside A' hX]
    by_cases hY : EqOutside Y x y
    · rw [spinLift_entry_of_eqOutside B hY]
      have hR : ¬ ∀ i : {j // j ∈ Y}, i.1 ∉ X →
          restrictWord Y x i = restrictWord Y y i := by
        intro h
        apply hX
        intro i hi
        by_cases hiy : i ∈ Y
        · exact h ⟨i, hiy⟩ hi
        · exact hY i hiy
      simp only [B, Matrix.of_apply, ite_eq_right hR]
    · rw [spinLift_entry_of_not_eqOutside B hY]

private theorem spinLift_mul_entry_of_eqOutside {X Y : Finset ι} (hXY : Disjoint X Y)
    (A : Kitaev.Op (WordOn d X)) (B : Kitaev.Op (WordOn d Y))
    {x y : SpinWord d} (hR : EqOutside (X ∪ Y) x y) :
    (spinLift X A * spinLift Y B) x y =
      A (restrictWord X x) (restrictWord X y) *
        B (restrictWord Y x) (restrictWord Y y) := by
  classical
  let z : SpinWord d := fun i => if i ∈ X then y i else x i
  have hxz : EqOutside X x z := fun i hi => by simp [z, hi]
  have hzy : EqOutside Y z y := by
    intro i hiy
    by_cases hix : i ∈ X
    · simp [z, hix]
    · simpa only [z, ite_eq_right hix] using
        hR i (fun h => (Finset.mem_union.mp h).elim hix hiy)
  have hzX : restrictWord X z = restrictWord X y := by
    funext i
    exact ite_eq_left i.2
  have hzY : restrictWord Y z = restrictWord Y x := by
    funext i
    exact ite_eq_right (Finset.disjoint_left.mp hXY.symm i.2)
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · rw [spinLift_entry_of_eqOutside A hxz, spinLift_entry_of_eqOutside B hzy, hzX, hzY]
  · intro w _ hw
    by_cases hxw : EqOutside X x w
    · by_cases hwy : EqOutside Y w y
      · exfalso
        apply hw
        funext i
        by_cases hix : i ∈ X
        · have hiy : i ∉ Y := Finset.disjoint_left.mp hXY hix
          simpa only [z, ite_eq_left hix] using hwy i hiy
        · simpa only [z, ite_eq_right hix] using (hxw i hix).symm
      · rw [spinLift_entry_of_not_eqOutside B hwy, mul_zero]
    · rw [spinLift_entry_of_not_eqOutside A hxw, zero_mul]
  · simp

private theorem spinLift_mul_entry_of_not_eqOutside {X Y : Finset ι}
    (A : Kitaev.Op (WordOn d X)) (B : Kitaev.Op (WordOn d Y))
    {x y : SpinWord d} (hR : ¬ EqOutside (X ∪ Y) x y) :
    (spinLift X A * spinLift Y B) x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hxw : EqOutside X x w
  · by_cases hwy : EqOutside Y w y
    · exfalso
      apply hR
      intro i hi
      exact (hxw i (fun hx => hi (Finset.mem_union.mpr (.inl hx)))).trans
        (hwy i (fun hy => hi (Finset.mem_union.mpr (.inr hy))))
    · rw [spinLift_entry_of_not_eqOutside B hwy, mul_zero]
  · rw [spinLift_entry_of_not_eqOutside A hxw, zero_mul]

/-- Operators on disjoint tensor factors commute. -/
theorem SupportedOn.commute {X Y : Finset ι} {A B : SpinOp d}
    (hA : SupportedOn X A) (hB : SupportedOn Y B) (hXY : Disjoint X Y) : Commute A B := by
  classical
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  change spinLift X A' * spinLift Y B' = spinLift Y B' * spinLift X A'
  ext x y
  by_cases hR : EqOutside (X ∪ Y) x y
  · have hR' : EqOutside (Y ∪ X) x y := by simpa only [Finset.union_comm X Y] using hR
    rw [spinLift_mul_entry_of_eqOutside hXY A' B' hR,
      spinLift_mul_entry_of_eqOutside hXY.symm B' A' hR', mul_comm]
  · have hR' : ¬ EqOutside (Y ∪ X) x y := by simpa only [Finset.union_comm X Y] using hR
    rw [spinLift_mul_entry_of_not_eqOutside A' B' hR,
      spinLift_mul_entry_of_not_eqOutside B' A' hR']

/-- Compress to the tensor factors X by fixing a spectator word. -/
def spinExtract (X : Finset ι) (z : WordOff d X) (A : SpinOp d) : Kitaev.Op (WordOn d X) :=
  Matrix.of fun x y => A ((splitSpinSites d X).symm (x, z)) ((splitSpinSites d X).symm (y, z))

@[simp]
theorem spinExtract_spinLift (X : Finset ι) (z : WordOff d X) (A : Kitaev.Op (WordOn d X)) :
    spinExtract X z (spinLift X A) = A := by
  ext x y
  simp [spinExtract, spinLift, Kitaev.inflate_apply]

theorem SupportedOn.spinLift_extract {X : Finset ι} {A : SpinOp d}
    (hA : SupportedOn X A) (z : WordOff d X) : spinLift X (spinExtract X z A) = A := by
  obtain ⟨A', rfl⟩ := hA
  simp only [spinExtract_spinLift]

omit [Fintype ι] in
theorem spinExtract_adjoint (X : Finset ι) (z : WordOff d X) (A : SpinOp d) :
    spinExtract X z Aᴴ = (spinExtract X z A)ᴴ :=
  rfl

end AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson
