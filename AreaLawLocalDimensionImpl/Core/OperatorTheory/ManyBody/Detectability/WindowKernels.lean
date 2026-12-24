module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.Detectability.Sandwich

/-!
# Staggered windows and their supported kernel projections

Each local zero-energy projector is constructed by the Hermitian spectral theorem on the
actual window Hilbert space and embedded by the existing exact spin-support calculus.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody

namespace Detectability.Internal.Windows

open Detectability.Internal.Words
open scoped Classical

/-- The two staggered partitions have window width twice the half-width. The offset is zero or the half-width.
The use of Fin n clips both end windows without introducing any wraparound. -/
def windowNumber (q offset i : ℕ) : ℕ := (i+offset)/(2*q)

/-- Actual sites in a clipped window on the given open chain. -/
def windowSites (n q offset block : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => windowNumber q offset x.val = block)

def windowIndices (n q offset : ℕ) : Finset ℕ :=
  Finset.univ.image (fun x : Fin n => windowNumber q offset x.val)

/-- A change of quotient across a nearest-neighbor bond is exactly a cut. -/
theorem quotient_jump_iff (w a : ℕ) : a/w ≠ (a+1)/w ↔ w ∣ (a+1) := by
  rw [Nat.succ_div]
  by_cases h : w ∣ a+1 <;> simp [h]

theorem ordinary_seam_iff (q i : ℕ) :
    oddBlockSeam q i = true ↔ windowNumber q 0 i ≠ windowNumber q 0 (i+1) := by
  unfold windowNumber
  simp only [add_zero]
  rw [quotient_jump_iff]
  simp only [oddBlockSeam, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.trans (by ring)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.trans (by ring)⟩

theorem shifted_seam_iff (q i : ℕ) :
    evenBlockSeam q i = true ↔ windowNumber q q i ≠ windowNumber q q (i+1) := by
  unfold windowNumber
  rw [show i+1+q=(i+q)+1 by omega, quotient_jump_iff]
  simp only [evenBlockSeam, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k+1, ?_⟩
    calc
      i+q+1 = (i+1)+q := by omega
      _ = (2*k+1)*q+q := by rw [hk]
      _ = (2*q)*(k+1) := by ring
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      have hpoly : (2*q)*(k+1) = (2*k+1)*q+q := by ring
      exact ⟨k, by omega⟩

theorem window_mem {n q off b : ℕ} {x : Fin n} :
    x ∈ windowSites n q off b ↔ windowNumber q off x.val=b := by
  simp [windowSites]

theorem window_disjoint (n q off : ℕ) {b c : ℕ} (hbc : b ≠ c) :
    Disjoint (windowSites n q off b) (windowSites n q off c) := by
  apply Finset.disjoint_left.mpr
  intro x hb hc
  exact hbc ((window_mem.mp hb).symm.trans (window_mem.mp hc))

theorem window_bounds {n q off b : ℕ} (hq : 0 < q) {x : Fin n}
    (hx : x ∈ windowSites n q off b) :
    b*(2*q) ≤ x.val+off ∧ x.val+off < (b+1)*(2*q) := by
  have hb := window_mem.mp hx
  unfold windowNumber at hb
  have hw : 0 < 2*q := by omega
  refine ⟨(Nat.le_div_iff_mul_le hw).mp (by omega), (Nat.div_lt_iff_lt_mul hw).mp (by omega)⟩

theorem window_card_le (n q off b : ℕ) (hq : 0 < q) :
    (windowSites n q off b).card ≤ 2*q := by
  rw [← Finset.card_range (2*q)]
  apply Finset.card_le_card_of_injOn (fun x : Fin n => x.val+off-b*(2*q))
  · intro x hx
    have h := window_bounds hq hx
    change x.val+off-b*(2*q) ∈ Finset.range (2*q)
    rw [Finset.mem_range]
    have he : (b+1)*(2*q) = b*(2*q)+2*q := by ring
    omega
  · intro x hx y hy hxy
    have h1 := (window_bounds hq hx).1
    have h2 := (window_bounds hq hy).1
    change x.val+off-b*(2*q) = y.val+off-b*(2*q) at hxy
    apply Fin.ext
    omega

theorem internal_bond_in_window (n q off i : ℕ) (hi : i+1<n)
    (h : windowNumber q off i=windowNumber q off (i+1)) :
    ∃ b ∈ windowIndices n q off, bondSites n i ⊆ windowSites n q off b := by
  refine ⟨windowNumber q off i, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩
  · intro x hx
    rw [window_mem]
    rcases (Finset.mem_filter.mp hx).2 with heq | heq
    · rw [heq]
    · rw [heq, ← h]

/-- Every physical bond is internal to at least one of the two staggered windows.
Their respective cut sets may not intersect. -/
theorem staggered_cover (n q i : ℕ) (hq : 0 < q) (hi : i+1<n) :
    (∃ b ∈ windowIndices n q 0, bondSites n i ⊆ windowSites n q 0 b) ∨
      (∃ b ∈ windowIndices n q q, bondSites n i ⊆ windowSites n q q b) := by
  by_cases h : windowNumber q 0 i = windowNumber q 0 (i+1)
  · exact Or.inl (internal_bond_in_window n q 0 i hi h)
  · apply Or.inr
    apply internal_bond_in_window n q q i hi
    by_contra hbad
    have h1 := (ordinary_seam_iff q i).mpr h
    have h2 := (shifted_seam_iff q i).mpr hbad
    exact seams_not_close q i i 0 (by omega) h2 h1 (close_self i)

end Detectability.Internal.Windows

namespace Detectability.Internal.WindowKernels

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def kernelDiag {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    Matrix I I ℂ :=
  Matrix.diagonal (fun i => if hH.eigenvalues i = 0 then 1 else 0)

noncomputable def kernelProjector {H : Matrix I I ℂ} (hH : H.IsHermitian) : Matrix I I ℂ :=
  (↑hH.eigenvectorUnitary : Matrix I I ℂ) * kernelDiag hH * (↑hH.eigenvectorUnitary : Matrix I I ℂ)ᴴ

theorem kernelProjector_hermitian {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    (kernelProjector hH).IsHermitian := by
  have hd : (kernelDiag hH)ᴴ = kernelDiag hH := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : hH.eigenvalues i = 0 <;> simp [kernelDiag, hi]
    · simp [kernelDiag, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  change (kernelProjector hH)ᴴ = _
  rw [kernelProjector, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

theorem kernelProjector_idempotent {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    kernelProjector hH * kernelProjector hH = kernelProjector hH := by
  let U : Matrix I I ℂ := ↑hH.eigenvectorUnitary
  let D := kernelDiag hH
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hD : D * D = D := by
    dsimp [D, kernelDiag]
    rw [Matrix.diagonal_mul_diagonal']
    congr 1
    funext i
    by_cases hi : hH.eigenvalues i = 0 <;> simp [hi]
  change (U * D * Uᴴ) * (U * D * Uᴴ) = _
  calc
    _ = U * (D * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * D * Uᴴ := by rw [hUU, Matrix.mul_one, hD]

theorem mul_kernelProjector {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    H * kernelProjector hH = 0 := by
  let U : Matrix I I ℂ := ↑hH.eigenvectorUnitary
  let D := Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have heq : H = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have hzero : D * kernelDiag hH = 0 := by
    dsimp [D, kernelDiag]
    rw [Matrix.diagonal_mul_diagonal']
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : hH.eigenvalues i = 0 <;> simp [Function.comp_apply, hi]
    · simp [hij]
  calc
    H * kernelProjector hH = (U * D * Uᴴ) * (U * kernelDiag hH * Uᴴ) := by
      conv_lhs => lhs; rw [heq]
      rfl
    _ = U * (D * (Uᴴ * U) * kernelDiag hH) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hUU, Matrix.mul_one, hzero, Matrix.mul_zero, Matrix.zero_mul]

variable {α : Type*}

noncomputable def blockAllowedProjector (s : Finset α) (Q : α → Matrix I I ℂ)
    (hQ : ∀ i ∈ s, (Q i).PosSemidef) : Matrix I I ℂ :=
  kernelProjector (Matrix.posSemidef_sum s hQ).isHermitian

theorem blockAllowedProjector_hermitian (s : Finset α) (Q : α → Matrix I I ℂ)
    (hQ : ∀ i ∈ s, (Q i).PosSemidef) :
    (blockAllowedProjector s Q hQ).IsHermitian :=
  kernelProjector_hermitian _

theorem blockAllowedProjector_idempotent (s : Finset α) (Q : α → Matrix I I ℂ)
    (hQ : ∀ i ∈ s, (Q i).PosSemidef) :
    blockAllowedProjector s Q hQ * blockAllowedProjector s Q hQ = blockAllowedProjector s Q hQ :=
  kernelProjector_idempotent _

/-- A positive-projection summand vanishes on the concrete common kernel projector. -/
theorem mul_blockAllowedProjector (s : Finset α) (Q : α → Matrix I I ℂ)
    (hQ : ∀ i ∈ s, (Q i).PosSemidef)
    (hiQ : ∀ i ∈ s, Q i * Q i = Q i) {i : α} (hi : i ∈ s) :
    Q i * blockAllowedProjector s Q hQ = 0 := by
  classical
  let G := blockAllowedProjector s Q hQ
  let H : Matrix I I ℂ := ∑ j ∈ s, Q j
  have hHG : H * G = 0 := mul_kernelProjector _
  have hGQ (j : α) (hj : j ∈ s) : 0 ≤ Gᴴ * Q j * G := by
    exact (by simpa only [Matrix.conjTranspose_conjTranspose] using
      (hQ j hj).mul_mul_conjTranspose_same Gᴴ : (Gᴴ * Q j * G).PosSemidef).nonneg
  have hsum : (∑ j ∈ s, Gᴴ * Q j * G) = 0 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    change (Gᴴ * H) * G = 0
    rw [Matrix.mul_assoc, hHG, Matrix.mul_zero]
  have he : Gᴴ * Q i * G = 0 := by
    have hh : Gᴴ * Q i * G ≤ ∑ j ∈ s, Gᴴ * Q j * G := Finset.single_le_sum hGQ hi
    rw [hsum] at hh
    exact le_antisymm hh (hGQ i hi)
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_mul, (hQ i hi).isHermitian.eq]
  calc
    (Gᴴ * Q i) * (Q i * G) = Gᴴ * (Q i * Q i) * G := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hiQ i hi, he]

section Native

open AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson

variable {Site : Type*} [Fintype Site] [DecidableEq Site] {d : Site → ℕ}

/-- Restrict an actual supported physical term to a block by fixing spectator basis factors. -/
theorem extract_projection (X : Finset Site) (z : WordOff d X) {Q : SpinOp d}
    (hs : SupportedOn X Q) (hP : Q.PosSemidef) (hi : Q*Q=Q) :
    (spinExtract X z Q).PosSemidef ∧ spinExtract X z Q * spinExtract X z Q = spinExtract X z Q := by
  refine ⟨hP.submatrix _, ?_⟩
  have he := hs.spinLift_extract z
  calc
    spinExtract X z Q * spinExtract X z Q =
        spinExtract X z (spinLift X (spinExtract X z Q * spinExtract X z Q)) :=
      (spinExtract_spinLift X z _).symm
    _ = spinExtract X z (Q * Q) :=
      congrArg (spinExtract X z) (by rw [spinLift_mul]; exact congrArg₂ (· * ·) he he)
    _ = spinExtract X z Q := by rw [hi]

omit [Fintype Site] in
theorem extract_positive (X : Finset Site) (z : WordOff d X) {Q : SpinOp d}
    (h : Q.PosSemidef) : (spinExtract X z Q).PosSemidef :=
  h.submatrix _

/-- The physical block projection is the supported lift of its genuine local kernel projection. -/
noncomputable def physicalBlockAllowed (X : Finset Site) (z : WordOff d X)
    (s : Finset α) (Q : α → SpinOp d)
    (hQ : ∀ i ∈ s, (Q i).PosSemidef) : SpinOp d :=
  spinLift X (blockAllowedProjector s (fun i => spinExtract X z (Q i))
    (fun i hi => extract_positive X z (hQ i hi)))

theorem physicalBlockAllowed_supported (X : Finset Site) (z : WordOff d X)
    (s : Finset α) (Q : α → SpinOp d)
    (hQ : ∀ i ∈ s, (Q i).PosSemidef) : SupportedOn X (physicalBlockAllowed X z s Q hQ) :=
  ⟨_, rfl⟩

theorem physicalBlockAllowed_hermitian (X : Finset Site) (z : WordOff d X)
    (s : Finset α) (Q : α → SpinOp d) (hQ : ∀ i ∈ s, (Q i).PosSemidef) :
    (physicalBlockAllowed X z s Q hQ).IsHermitian := by
  unfold physicalBlockAllowed
  change (spinLift X _)ᴴ = _
  rw [spinLift_adjoint, (blockAllowedProjector_hermitian s _ _).eq]

theorem physicalBlockAllowed_idempotent (X : Finset Site) (z : WordOff d X)
    (s : Finset α) (Q : α → SpinOp d) (hQ : ∀ i ∈ s, (Q i).PosSemidef) :
    physicalBlockAllowed X z s Q hQ * physicalBlockAllowed X z s Q hQ =
      physicalBlockAllowed X z s Q hQ := by
  unfold physicalBlockAllowed
  rw [←spinLift_mul, blockAllowedProjector_idempotent]

/-- Every internal fine allowed projector fixes the supported block projection on both sides. -/
theorem physicalBlockAbsorbs (X : Finset Site) (z : WordOff d X)
    (s : Finset α) (Q : α → SpinOp d)
    (hs : ∀ i ∈ s, SupportedOn X (Q i))
    (hQ : ∀ i ∈ s, (Q i).PosSemidef) (hiQ : ∀ i ∈ s, Q i * Q i = Q i)
    {i : α} (hi : i ∈ s) :
    (1 - Q i) * physicalBlockAllowed X z s Q hQ = physicalBlockAllowed X z s Q hQ ∧
      physicalBlockAllowed X z s Q hQ * (1 - Q i) = physicalBlockAllowed X z s Q hQ := by
  let F := fun j => spinExtract X z (Q j)
  have hF : ∀ j ∈ s, (F j).PosSemidef := fun j hj => extract_positive X z (hQ j hj)
  have hFi : ∀ j ∈ s, F j * F j = F j :=
    fun j hj => (extract_projection X z (hs j hj) (hQ j hj) (hiQ j hj)).2
  have hmul : Q i * physicalBlockAllowed X z s Q hQ = 0 := by
    change Q i * spinLift X (blockAllowedProjector s F hF) = 0
    calc
      _ = spinLift X (F i * blockAllowedProjector s F hF) := by
        rw [spinLift_mul]
        exact congrArg (· * spinLift X (blockAllowedProjector s F hF)) ((hs i hi).spinLift_extract z).symm
      _ = 0 := by rw [mul_blockAllowedProjector s F hF hFi hi, spinLift_zero]
  have hmul' : physicalBlockAllowed X z s Q hQ * Q i = 0 := by
    have hh := congrArg Matrix.conjTranspose hmul
    simpa only [Matrix.conjTranspose_mul, (physicalBlockAllowed_hermitian X z s Q hQ).eq,
      (hQ i hi).isHermitian.eq, Matrix.conjTranspose_zero] using hh
  constructor
  · rw [sub_mul, one_mul, hmul, sub_zero]
  · rw [mul_sub, mul_one, hmul', sub_zero]

end Native

end Detectability.Internal.WindowKernels

namespace Detectability.Internal.WindowKernels

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact spectral factor of the complement: the zero eigenspace is not assumed. -/
theorem exists_kernel_complement_factor {H : Matrix I I ℂ} (hH : H.IsHermitian) :
    ∃ Z : Matrix I I ℂ, Z * H = 1 - kernelProjector hH := by
  let V := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hH.eigenvectorUnitary
  let D := Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues)
  let ZD := Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ))⁻¹)
  have hEq : H = V D := hH.spectral_theorem
  have hG : V (kernelDiag hH) = kernelProjector hH := by
    simp [V, kernelProjector, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  have hz : ZD * D = 1 - kernelDiag hH := by
    dsimp [ZD, D]
    rw [Matrix.diagonal_mul_diagonal']
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : hH.eigenvalues i = 0
      · simp [kernelDiag, hi, Function.comp_apply]
      · have hi' : (hH.eigenvalues i : ℂ) ≠ 0 := by exact_mod_cast hi
        simp [kernelDiag, hi, hi', Function.comp_apply]
    · simp [kernelDiag, hij, Matrix.one_apply_ne hij]
  refine ⟨V ZD, ?_⟩
  calc
    V ZD * H = V (ZD * D) := by
      rw [map_mul]
      exact congrArg (V ZD * ·) hEq
    _ = 1 - kernelProjector hH := by rw [hz, map_sub, map_one, hG]

section Native

open AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson
variable {Site α : Type*} [Fintype Site] [DecidableEq Site] {d : Site → ℕ}

private def spinLiftAdd (X : Finset Site) : (Matrix (WordOn d X) (WordOn d X) ℂ) →+ SpinOp d where
  toFun := spinLift X
  map_zero' := spinLift_zero X
  map_add' := spinLift_add X

theorem physicalBlockComplementFactor (X : Finset Site) (z : WordOff d X)
    (s : Finset α) (Q : α → SpinOp d)
    (hs : ∀ i ∈ s, SupportedOn X (Q i))
    (hQ : ∀ i ∈ s, (Q i).PosSemidef) :
    ∃ Z : SpinOp d, SupportedOn X Z ∧ Z * (∑ i ∈ s, Q i) = 1 - physicalBlockAllowed X z s Q hQ := by
  let F := fun i => spinExtract X z (Q i)
  have hF (j : α) (hj : j ∈ s) : (F j).PosSemidef := extract_positive X z (hQ j hj)
  obtain ⟨Z, hZ⟩ := exists_kernel_complement_factor (Matrix.posSemidef_sum s hF).isHermitian
  have hsum : spinLift X (∑ i ∈ s, F i) = ∑ i ∈ s, Q i := by
    change spinLiftAdd X (∑ i ∈ s, F i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i hi => (hs i hi).spinLift_extract z)
  refine ⟨spinLift X Z, ⟨Z,rfl⟩, ?_⟩
  rw [← hsum, ← spinLift_mul, hZ]
  change spinLift X (1 + -(blockAllowedProjector s F hF)) = 1 - physicalBlockAllowed X z s Q hQ
  rw [spinLift_add, spinLift_one]
  have hn : spinLift X (-(blockAllowedProjector s F hF)) =
      -(spinLift X (blockAllowedProjector s F hF)) := map_neg (spinLiftAdd X) _
  rw [hn, ← sub_eq_add_neg]
  rfl

/-- The physical block projection's range is exactly the common kernel of the internal terms,
not just a subspace fixed by their complements. -/
theorem physicalBlockFixed_iff (X : Finset Site) (z : WordOff d X)
    (s : Finset α) (Q : α → SpinOp d)
    (hs : ∀ i ∈ s, SupportedOn X (Q i))
    (hQ : ∀ i ∈ s, (Q i).PosSemidef)
    (hiQ : ∀ i ∈ s, Q i * Q i = Q i)
    (v : SpinWord d → ℂ) :
    (physicalBlockAllowed X z s Q hQ) *ᵥ v = v ↔ ∀ i ∈ s, Q i *ᵥ v = 0 := by
  let G := physicalBlockAllowed X z s Q hQ
  constructor
  · intro hG i hi
    have hA := (physicalBlockAbsorbs X z s Q hs hQ hiQ hi).1
    change (1-Q i) * G = G at hA
    rw [sub_mul, one_mul] at hA
    have hzero : Q i * G = 0 := sub_eq_self.mp hA
    calc
      Q i *ᵥ v = Q i *ᵥ (G *ᵥ v) := by rw [show G *ᵥ v = v from hG]
      _ = (Q i * G) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.zero_mulVec]
  · intro h
    obtain ⟨Z, -, hZ⟩ := physicalBlockComplementFactor X z s Q hs hQ
    have h0 : (∑ i ∈ s, Q i) *ᵥ v = 0 := by
      rw [Matrix.sum_mulVec]
      exact Finset.sum_eq_zero h
    have he : (1 - G) *ᵥ v = 0 := by
      change Z * (∑ i ∈ s, Q i) = 1 - G at hZ
      rw [← hZ, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at he
    exact he.symm

end Native

end Detectability.Internal.WindowKernels

end AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody
