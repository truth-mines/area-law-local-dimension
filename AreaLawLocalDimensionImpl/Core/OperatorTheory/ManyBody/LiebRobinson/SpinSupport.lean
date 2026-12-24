module

public import AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.Kitaev.SupportedOperators

/-!
# Physical support of finite spin operators

A basis word chooses one configuration at each site. Local matrices are
extended by the identity on the complementary tensor factors, reusing the
basis-factor construction for the physical unary-clock Hamiltonian.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson

/-- Computational basis of a finite system with possibly unequal on-site dimensions. -/
abbrev SpinWord {ι : Type*} (d : ι → ℕ) := (i : ι) → Fin (d i)

/-- Computational basis of the specified tensor factors. -/
abbrev WordOn {ι : Type*} (d : ι → ℕ) (X : Finset ι) :=
  (i : {i // i ∈ X}) → Fin (d i.1)

/-- Computational basis of the complementary tensor factors. -/
abbrev WordOff {ι : Type*} (d : ι → ℕ) (X : Finset ι) :=
  (i : {i // i ∉ X}) → Fin (d i.1)

/-- A complex operator matrix in the tensor-product computational basis. -/
abbrev SpinOp {ι : Type*} (d : ι → ℕ) := Kitaev.Op (SpinWord d)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

/-- Split a spin word into its active and spectator factors. -/
def splitSpinSites (d : ι → ℕ) (X : Finset ι) :
    SpinWord d ≃ WordOn d X × WordOff d X :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) (fun i => Fin (d i))

/-- Act by the given operator on X and by the identity on its complement. -/
def spinLift (X : Finset ι) (A : Kitaev.Op (WordOn d X)) : SpinOp d :=
  Kitaev.inflate (splitSpinSites d X) A

/-- The exact tensor-factor support condition, not an entrywise sparsity condition. -/
def SupportedOn (X : Finset ι) (A : SpinOp d) : Prop :=
  ∃ B : Kitaev.Op (WordOn d X), A = spinLift X B

@[simp]
theorem spinLift_one (X : Finset ι) : spinLift (d := d) X 1 = 1 :=
  Kitaev.inflate_one (splitSpinSites d X)

@[simp]
theorem spinLift_zero (X : Finset ι) : spinLift (d := d) X 0 = 0 := by
  ext x y
  simp [spinLift, Kitaev.inflate_apply]

theorem spinLift_add (X : Finset ι) (A B : Kitaev.Op (WordOn d X)) :
    spinLift X (A + B) = spinLift X A + spinLift X B := by
  ext x y
  simp only [spinLift, Kitaev.inflate_apply, Matrix.add_apply]
  split <;> simp_all

theorem spinLift_smul (X : Finset ι) (c : ℂ) (A : Kitaev.Op (WordOn d X)) :
    spinLift X (c • A) = c • spinLift X A :=
  Kitaev.inflate_smul (splitSpinSites d X) c A

theorem spinLift_mul (X : Finset ι) (A B : Kitaev.Op (WordOn d X)) :
    spinLift X (A * B) = spinLift X A * spinLift X B :=
  Kitaev.inflate_mul (splitSpinSites d X) A B

theorem spinLift_adjoint (X : Finset ι) (A : Kitaev.Op (WordOn d X)) :
    (spinLift X A)ᴴ = spinLift X Aᴴ :=
  Kitaev.inflate_adjoint (splitSpinSites d X) A

/-- The physical embedding is definitionally the existing one when every site is a qubit. -/
theorem spinLift_qubits (X : Finset ι) (A : Kitaev.Op (Kitaev.On X)) :
    spinLift (d := fun _ => 2) X A = Kitaev.lift X A :=
  rfl

theorem supportedOn_zero (X : Finset ι) : SupportedOn X (0 : SpinOp d) :=
  ⟨0, (spinLift_zero X).symm⟩

theorem supportedOn_add {X : Finset ι} {A B : SpinOp d}
    (hA : SupportedOn X A) (hB : SupportedOn X B) : SupportedOn X (A + B) := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  exact ⟨A' + B', (spinLift_add X A' B').symm⟩

/-- Exact spin support is closed under finite sums on a fixed set of sites. -/
theorem supportedOn_sum {γ : Type*} (X : Finset ι) (s : Finset γ) (A : γ → SpinOp d)
    (hA : ∀ i ∈ s, SupportedOn X (A i)) : SupportedOn X (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (supportedOn_zero (d := d) X)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact supportedOn_add (hA i (Finset.mem_insert_self i s))
      (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

theorem supportedOn_smul {X : Finset ι} {A : SpinOp d}
    (hA : SupportedOn X A) (c : ℂ) : SupportedOn X (c • A) := by
  obtain ⟨A', rfl⟩ := hA
  exact ⟨c • A', (spinLift_smul X c A').symm⟩

theorem supportedOn_mul {X : Finset ι} {A B : SpinOp d}
    (hA : SupportedOn X A) (hB : SupportedOn X B) : SupportedOn X (A * B) := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨B', rfl⟩ := hB
  exact ⟨A' * B', (spinLift_mul X A' B').symm⟩

theorem supportedOn_adjoint {X : Finset ι} {A : SpinOp d}
    (hA : SupportedOn X A) : SupportedOn X Aᴴ := by
  obtain ⟨A', rfl⟩ := hA
  exact ⟨A'ᴴ, spinLift_adjoint X A'⟩

end AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson
