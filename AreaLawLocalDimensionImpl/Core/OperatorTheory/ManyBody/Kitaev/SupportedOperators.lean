module
/- SPDX-License-Identifier: MIT -/

public import AreaLawLocalDimensionImpl.Core.LinearAlgebra.Unitary
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Computational bases and local operators for the unary history clock

A support specifies an actual subsystem of a qubit register. Its action on the
whole register is the Kronecker product with identity on the spectator subsystem,
transported to the computational basis by the canonical restriction equivalence.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker

namespace AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

/-- The computational basis of the qubits indexed by the sites. -/
abbrev Qubits (ι : Type*) := ι → Fin 2

/-- Qubits at the sites of a specified subsystem. -/
abbrev On {ι : Type*} (S : Finset ι) := Qubits {i // i ∈ S}

/-- Qubits outside a specified subsystem. -/
abbrev Off {ι : Type*} (S : Finset ι) := Qubits {i // i ∉ S}

/-- A square complex matrix in the given computational basis. -/
abbrev Op (α : Type*) := Matrix α α ℂ

variable {α β γ ι κ : Type*}

/-- Split a basis word into its supported qubits and its spectators. -/
def splitSites [DecidableEq ι] (S : Finset ι) :
    Qubits ι ≃ On S × Off S :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Fin 2)

/-- Split the clock and data registers simultaneously. -/
def splitPair [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (R : Finset κ) :
    Qubits ι × Qubits κ ≃ (On S × On R) × (Off S × Off R) :=
  ((splitSites S).prodCongr (splitSites R)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- Use a basis decomposition to extend an operator by the identity. -/
def inflate [DecidableEq γ] (e : α ≃ β × γ) (A : Op β) : Op α :=
  Matrix.reindex e.symm e.symm (A ⊗ₖ (1 : Op γ))

theorem inflate_apply [DecidableEq γ] (e : α ≃ β × γ) (A : Op β) (x y : α) :
    inflate e A x y = if (e x).2 = (e y).2 then A (e x).1 (e y).1 else 0 := by
  change A (e x).1 (e y).1 * (1 : Op γ) (e x).2 (e y).2 = _
  rw [Matrix.one_apply]
  split <;> simp_all

theorem inflate_adjoint [DecidableEq γ] (e : α ≃ β × γ) (A : Op β) :
    (inflate e A)ᴴ = inflate e Aᴴ := by
  unfold inflate
  rw [Matrix.conjTranspose_reindex, AreaLawLocalDimensionImpl.Core.kronecker_conjTranspose,
    Matrix.conjTranspose_one]

theorem inflate_mul [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ β × γ) (A B : Op β) :
    inflate e (A * B) = inflate e A * inflate e B := by
  have h := (Matrix.reindexRingEquiv ℂ e.symm).map_mul
    (A ⊗ₖ (1 : Op γ)) (B ⊗ₖ (1 : Op γ))
  rw [AreaLawLocalDimensionImpl.Core.kronecker_mul_kronecker, one_mul] at h
  exact h

@[simp] theorem inflate_one [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ β × γ) : inflate e 1 = 1 := by
  simp [inflate, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem inflate_diagonal [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ β × γ) (d : β → ℂ) :
    inflate e (Matrix.diagonal d) = Matrix.diagonal (fun x => d (e x).1) := by
  ext x y
  rw [inflate_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hx : x = y
  · subst y
    simp
  · by_cases hp : (e x).1 = (e y).1
    · have hs : (e x).2 ≠ (e y).2 := fun hs => hx (e.injective (Prod.ext hp hs))
      simp [hs, hx]
    · simp [hp, hx]

theorem inflate_sub [DecidableEq γ] (e : α ≃ β × γ) (A B : Op β) :
    inflate e (A - B) = inflate e A - inflate e B := by
  ext x y
  simp only [inflate_apply, Matrix.sub_apply]
  split <;> simp_all

theorem inflate_smul [DecidableEq γ] (e : α ≃ β × γ) (z : ℂ) (A : Op β) :
    inflate e (z • A) = z • inflate e A := by
  ext x y
  simp only [inflate_apply, Matrix.smul_apply]
  split <;> simp_all

theorem inflate_unitary [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ β × γ) {A : Op β} (hA : A ∈ Matrix.unitaryGroup β ℂ) :
    inflate e A ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA ⊢
  change Aᴴ * A = 1 at hA
  change (inflate e A)ᴴ * inflate e A = 1
  rw [inflate_adjoint, ← inflate_mul, hA, inflate_one]

/-- Extend a subsystem matrix to one register. -/
def lift [Fintype ι] [DecidableEq ι] (S : Finset ι) (A : Op (On S)) : Op (Qubits ι) :=
  inflate (splitSites S) A

/-- Extend a matrix on clock and data subsystems to the entire two-register system. -/
def liftPair [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (R : Finset κ) (A : Op (On S × On R)) : Op (Qubits ι × Qubits κ) :=
  inflate (splitPair S R) A

theorem liftPair_kronecker [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (R : Finset κ) (A : Op (On S)) (B : Op (On R)) :
    liftPair S R (A ⊗ₖ B) = lift S A ⊗ₖ lift R B := by
  ext ⟨x, u⟩ ⟨y, v⟩
  simp only [liftPair, lift, inflate_apply, Matrix.kronecker_apply]
  change (if ((splitSites S x).2, (splitSites R u).2) =
      ((splitSites S y).2, (splitSites R v).2)
    then A (splitSites S x).1 (splitSites S y).1 * B (splitSites R u).1 (splitSites R v).1
    else 0) = _
  by_cases hxy : (splitSites S x).2 = (splitSites S y).2 <;>
    by_cases huv : (splitSites R u).2 = (splitSites R v).2 <;>
    simp only [Prod.mk.injEq, hxy, huv, ite_true, ite_false, false_and, and_false,
      zero_mul, mul_zero]

/-- The actual tensor-factor locality of a matrix; the bound counts qubits,
not clock times or dimensions of blocks. -/
def IsLocal [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : ℕ) (H : Op (Qubits ι × Qubits κ)) : Prop :=
  ∃ (S : Finset ι) (R : Finset κ) (A : Op (On S × On R)),
    S.card + R.card ≤ k ∧ H = liftPair S R A

/-- A gate supplied on at most two of the data qubits, unitary on those qubits. -/
structure Gate (n : ℕ) where
  sites : Finset (Fin n)
  card_le : sites.card ≤ 2
  matrix : Matrix.unitaryGroup (On sites) ℂ

/-- The given gate acting on the full data register. -/
def Gate.onRegister {n : ℕ} (G : Gate n) : Op (Qubits (Fin n)) :=
  lift G.sites G.matrix.val

theorem Gate.onRegister_unitary {n : ℕ} (G : Gate n) :
    G.onRegister ∈ Matrix.unitaryGroup (Qubits (Fin n)) ℂ :=
  inflate_unitary (splitSites G.sites) G.matrix.property

end

end AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.Kitaev
