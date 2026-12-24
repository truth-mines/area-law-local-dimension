module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson.SupportCalculus

/-!
# Local algebra for the staggered spin-chain sandwich

The proof tracks the proximity of remaining fine gates to each of two coarse seams.
At maximal even half-width, one initially absorbed layer reduces the reach by one.
-/

@[expose] public section

set_option autoImplicit false

namespace AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody

namespace Detectability

/-- The two sites of a nearest-neighbor bond of a finite open chain. -/
def bondSites (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => k.val = i ∨ k.val = i + 1)

end Detectability

namespace Detectability.Internal.Words

def Close (r i j : ℕ) : Prop := i ≤ j + r ∧ j ≤ i + r

instance (r i j : ℕ) : Decidable (Close r i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem close_self (i : ℕ) : Close 0 i i := ⟨le_rfl, le_rfl⟩

theorem close_mono {r s i j : ℕ} (hr : r ≤ s) (h : Close r i j) : Close s i j := by
  unfold Close at *
  omega

theorem close_trans {r s i j k : ℕ} (h : Close r i j) (g : Close s j k) :
    Close (r + s) i k := by
  unfold Close at *
  omega

def keep (bad : ℕ → Bool) (earlier : List ℕ) (i : ℕ) : Bool :=
  bad i || earlier.any (fun j => decide (Close 1 i j))

def prune (bad : ℕ → Bool) (earlier : List ℕ) : List (List ℕ) → List ℕ
  | [] => earlier
  | layer :: layers => prune bad (earlier ++ layer.filter (keep bad earlier)) layers

section Word

variable {M : Type*} [Monoid M]

def word (P : ℕ → M) (xs : List ℕ) : M := (xs.map P).prod

theorem word_append (P : ℕ → M) (xs ys : List ℕ) :
    word P (xs ++ ys) = word P xs * word P ys := by
  simp [word]

@[simp] theorem word_nil (P : ℕ → M) : word P [] = 1 := rfl

@[simp] theorem word_cons (P : ℕ → M) (i : ℕ) (xs : List ℕ) :
    word P (i :: xs) = P i * word P xs := rfl

theorem commute_word (P : ℕ → M) (B : M) (xs : List ℕ)
    (h : ∀ i ∈ xs, Commute B (P i)) : Commute B (word P xs) := by
  unfold word
  apply Commute.list_prod_right
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact h i hi

theorem filter_absorb (P : ℕ → M) (s : ℕ → Bool) (xs : List ℕ) (B : M)
    (hfixed : ∀ i ∈ xs, s i = false → B * P i = B)
    (hcomm : ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j)) :
    B * word P xs = B * word P (xs.filter s) := by
  induction xs generalizing B with
  | nil => rfl
  | cons i xs ih =>
    have hcomm' (a : ℕ) (ha : a ∈ xs) (b : ℕ) (hb : b ∈ xs) :
        Commute (P a) (P b) := hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    cases hi : s i with
    | false =>
      have hBi : B * P i = B := hfixed i (by simp) hi
      calc
        B * word P (i :: xs) = B * word P xs := by rw [word_cons, ← mul_assoc, hBi]
        _ = B * word P (xs.filter s) :=
          ih B (fun a ha h => hfixed a (List.mem_cons_of_mem _ ha) h) hcomm'
        _ = B * word P ((i :: xs).filter s) := by simp [hi]
    | true =>
      have hBi (a : ℕ) (ha : a ∈ xs) (h : s a = false) :
          (B * P i) * P a = B * P i := by
        rw [mul_assoc, (hcomm i (by simp) a (List.mem_cons_of_mem _ ha)).eq,
          ← mul_assoc, hfixed a (List.mem_cons_of_mem _ ha) h]
      calc
        B * word P (i :: xs) = (B * P i) * word P xs := by rw [word_cons, mul_assoc]
        _ = (B * P i) * word P (xs.filter s) := ih _ hBi hcomm'
        _ = B * word P ((i :: xs).filter s) := by simp [hi, mul_assoc]

theorem prune_preserves (P : ℕ → M) (L : M) (bad : ℕ → Bool)
    (layers : List (List ℕ)) (earlier : List ℕ)
    (hfix : ∀ i, bad i = false → L * P i = L)
    (hne : ∀ i j, ¬ Close 1 i j → Commute (P i) (P j))
    (hlayer : ∀ xs ∈ layers, ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j)) :
    L * word P earlier * word P layers.flatten = L * word P (prune bad earlier layers) := by
  induction layers generalizing earlier with
  | nil => simp [prune]
  | cons xs layers ih =>
    let s := keep bad earlier
    let B := L * word P earlier
    have hf (i : ℕ) (_ : i ∈ xs) (hi : s i = false) : B * P i = B := by
      have hbad : bad i = false := by simpa [s, keep] using (Bool.or_eq_false_iff.mp hi).1
      have hno (j : ℕ) (hj : j ∈ earlier) : ¬ Close 1 i j := by
        intro hij
        have hyes : (earlier.any fun k => decide (Close 1 i k)) = true :=
          List.any_eq_true.mpr ⟨j, hj, by simp [hij]⟩
        simp [s, keep, hyes] at hi
      have hc := commute_word P (P i) earlier fun j hj => hne i j (hno j hj)
      change L * word P earlier * P i = L * word P earlier
      rw [mul_assoc, hc.symm.eq, ← mul_assoc, hfix i hbad]
    have hthin := filter_absorb P s xs B hf (hlayer xs (by simp))
    calc
      L * word P earlier * word P (xs :: layers).flatten =
          (B * word P xs) * word P layers.flatten := by
            simp only [List.flatten_cons, word_append, B, mul_assoc]
      _ = (B * word P (xs.filter s)) * word P layers.flatten :=
        congrArg (· * word P layers.flatten) hthin
      _ = L * word P (earlier ++ xs.filter s) * word P layers.flatten := by
        rw [word_append, ← mul_assoc]
      _ = L * word P (prune bad earlier (xs :: layers)) :=
        ih _ (fun t ht => hlayer t (List.mem_cons_of_mem _ ht))

end Word

theorem prune_reaches (bad : ℕ → Bool) (layers : List (List ℕ))
    (earlier : List ℕ) (r : ℕ)
    (hprev : ∀ i ∈ earlier, ∃ b, bad b = true ∧ Close r i b) :
    ∀ i ∈ prune bad earlier layers, ∃ b, bad b = true ∧ Close (r + layers.length) i b := by
  induction layers generalizing earlier r with
  | nil => simpa [prune] using hprev
  | cons xs layers ih =>
    have hs (i : ℕ) (hi : i ∈ earlier ++ xs.filter (keep bad earlier)) :
        ∃ b, bad b = true ∧ Close (r+1) i b := by
      rcases List.mem_append.mp hi with hc | hc
      · obtain ⟨b, hb, hb'⟩ := hprev i hc
        exact ⟨b, hb, close_mono (by omega) hb'⟩
      · have h := (List.mem_filter.mp hc).2
        simp only [keep, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
        rcases h with hb | ⟨j, hj, hij⟩
        · exact ⟨i, hb, close_mono (by omega) (close_self i)⟩
        · obtain ⟨b, hb, hb'⟩ := hprev j hj
          exact ⟨b, hb, by simpa [Nat.add_comm] using close_trans hij hb'⟩
    intro i hi
    obtain ⟨b, hb, hcl⟩ := ih _ _ hs i hi
    exact ⟨b, hb, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcl⟩

/-- A surviving gate can be at most one edge farther from a defective seam each layer. -/
theorem prune_from_empty (bad : ℕ → Bool) (layers : List (List ℕ)) :
    ∀ i ∈ prune bad [] layers, ∃ b, bad b = true ∧ Close (layers.length - 1) i b := by
  cases layers with
  | nil => simp [prune]
  | cons xs layers =>
    have hfirst (i : ℕ) (hi : i ∈ xs.filter (keep bad [])) :
        ∃ b, bad b = true ∧ Close 0 i b := by
      exact ⟨i, by simpa [keep] using (List.mem_filter.mp hi).2, close_self i⟩
    simpa [prune] using prune_reaches bad layers (xs.filter (keep bad [])) 0 hfirst

/-- An initially absorbed layer consumes depth but does not seed a causal cone. -/
theorem prune_after_clean_layer (bad : ℕ → Bool) (xs : List ℕ) (layers : List (List ℕ))
    (hxs : ∀ i ∈ xs, bad i = false) :
    ∀ i ∈ prune bad [] (xs :: layers), ∃ b, bad b = true ∧ Close (layers.length - 1) i b := by
  have hempty : xs.filter (keep bad []) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [keep, hxs i hi]
  simpa [prune, hempty] using prune_from_empty bad layers

section Spin

open AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson

variable {n : ℕ} {d : Fin n → ℕ}

theorem bonds_disjoint {i j : ℕ} (h : ¬ Close 1 i j) :
    Disjoint (bondSites n i) (bondSites n j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hxi : x.val = i ∨ x.val = i+1 := (Finset.mem_filter.mp hx).2
  have hxj : x.val = j ∨ x.val = j+1 := (Finset.mem_filter.mp hy).2
  apply h
  rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj <;> exact ⟨by omega, by omega⟩

theorem native_bond_commutes (P : ℕ → SpinOp d)
    (hP : ∀ i, SupportedOn (bondSites n i) (P i)) (i j : ℕ) (h : ¬ Close 1 i j) :
    Commute (P i) (P j) :=
  (hP i).commute (hP j) (bonds_disjoint h)

theorem native_layer_commutes (P : ℕ → SpinOp d) (xs : List ℕ)
    (hP : ∀ i, SupportedOn (bondSites n i) (P i)) (r : ℕ)
    (hpar : ∀ i ∈ xs, i % 2 = r % 2) :
    ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j) := by
  intro i hi j hj
  by_cases hij : i = j
  · simp [hij]
  · apply native_bond_commutes P hP i j
    intro h
    have hi' := hpar i hi
    have hj' := hpar j hj
    unfold Close at h
    omega

end Spin

end Detectability.Internal.Words

namespace Detectability.Internal.Words

theorem close_symm {r i j : ℕ} (h : Close r i j) : Close r j i := ⟨h.2, h.1⟩

def reverseLayers (layers : List (List ℕ)) : List (List ℕ) :=
  layers.reverse.map List.reverse

theorem reverseLayers_flatten (layers : List (List ℕ)) :
    (reverseLayers layers).flatten = layers.flatten.reverse := by
  induction layers with
  | nil => rfl
  | cons xs ss ih =>
    simp [reverseLayers] at ih ⊢
    rw [ih]

section Double

open MulOpposite

variable {M : Type*} [Monoid M]

theorem op_word (P : ℕ → M) (xs : List ℕ) :
    op (word P xs) = word (fun i => op (P i)) xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [word_append, ih]

theorem reverse_prune_preserves (P : ℕ → M) (R : M) (bad : ℕ → Bool)
    (layers : List (List ℕ))
    (hfix : ∀ i, bad i = false → P i * R = R)
    (hne : ∀ i j, ¬ Close 1 i j → Commute (P i) (P j))
    (hlayer : ∀ xs ∈ layers, ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j)) :
    word P layers.flatten * R =
      word P (prune bad [] (reverseLayers layers)).reverse * R := by
  have hfixop (i : ℕ) (h : bad i = false) : op R * op (P i) = op R :=
    congrArg op (hfix i h)
  have hneop (i j : ℕ) (h : ¬ Close 1 i j) : Commute (op (P i)) (op (P j)) :=
    congrArg op (hne i j h).symm.eq
  have hly (ys : List ℕ) (hy : ys ∈ reverseLayers layers) (i : ℕ) (hi : i ∈ ys)
      (j : ℕ) (hj : j ∈ ys) : Commute (op (P i)) (op (P j)) := by
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hy
    have hc := hlayer xs (List.mem_reverse.mp hx) i (List.mem_reverse.mp hi) j (List.mem_reverse.mp hj)
    exact congrArg op hc.symm.eq
  apply op_injective
  rw [op_mul, op_mul, op_word, op_word, List.reverse_reverse, ← reverseLayers_flatten]
  simpa only [word_nil, mul_one] using
    prune_preserves (fun i => op (P i)) (op R) bad (reverseLayers layers) [] hfixop hneop hly

theorem word_commute_word (P : ℕ → M) (xs ys : List ℕ)
    (h : ∀ i ∈ xs, ∀ j ∈ ys, Commute (P i) (P j)) :
    Commute (word P xs) (word P ys) := by
  exact (commute_word P (word P ys) xs fun i hi =>
    (commute_word P (P i) ys (h i hi)).symm).symm

theorem left_fixed_word (P : ℕ → M) (L : M) (xs : List ℕ)
    (h : ∀ i ∈ xs, L * P i = L) : L * word P xs = L := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [word_cons, ← mul_assoc, h a (by simp)]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem right_fixed_word (P : ℕ → M) (R : M) (xs : List ℕ)
    (h : ∀ i ∈ xs, P i * R = R) : word P xs * R = R := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [word_cons, mul_assoc, ih (fun i hi => h i (List.mem_cons_of_mem _ hi)), h a (by simp)]

/-- Explicit two-sided causal-cone cancellation across separated seams. -/
theorem sandwich_of_reaches
    (P : ℕ → M) (L R : M) (leftBad rightBad : ℕ → Bool)
    (left right : List (List ℕ)) (l r : ℕ)
    (hL : ∀ i, leftBad i = false → L * P i = L)
    (hR : ∀ i, rightBad i = false → P i * R = R)
    (hne : ∀ i j, ¬ Close 1 i j → Commute (P i) (P j))
    (hLeftLayers : ∀ xs ∈ left, ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j))
    (hRightLayers : ∀ xs ∈ right, ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j))
    (hLeftReach : ∀ i ∈ prune leftBad [] left, ∃ b, leftBad b = true ∧ Close l i b)
    (hRightReach : ∀ i ∈ prune rightBad [] (reverseLayers right),
      ∃ b, rightBad b = true ∧ Close r i b)
    (hseam : ∀ i j, leftBad i = true → rightBad j = true → ¬ Close (l+1+r) i j) :
    L * word P (left ++ right).flatten * R = L * R := by
  let pL := prune leftBad [] left
  let pR := (prune rightBad [] (reverseLayers right)).reverse
  have hLR : ∀ i ∈ pL, P i * R = R := by
    intro i hi
    obtain ⟨b, hb, hbi⟩ := hLeftReach i hi
    apply hR
    cases h : rightBad i with
    | false => rfl
    | true =>
      exact False.elim (hseam b i hb h (close_mono (by omega) (close_symm hbi)))
  have hRL : ∀ i ∈ pR, L * P i = L := by
    intro i hi
    obtain ⟨b, hb, hbi⟩ := hRightReach i (List.mem_reverse.mp hi)
    apply hL
    cases h : leftBad i with
    | false => rfl
    | true =>
      exact False.elim (hseam i b h hb (close_mono (by omega) hbi))
  have hcross : ∀ i ∈ pL, ∀ j ∈ pR, Commute (P i) (P j) := by
    intro i hi j hj
    obtain ⟨a, ha, hai⟩ := hLeftReach i hi
    obtain ⟨b, hb, hbj⟩ := hRightReach j (List.mem_reverse.mp hj)
    apply hne i j
    intro h
    exact hseam a b ha hb (close_trans (close_trans (close_symm hai) h) hbj)
  have hp := prune_preserves P L leftBad left [] hL hne hLeftLayers
  have hq := reverse_prune_preserves P R rightBad right hR hne hRightLayers
  calc
    L * word P (left ++ right).flatten * R =
        (L * word P left.flatten) * (word P right.flatten * R) := by
          rw [List.flatten_append, word_append]
          simp only [mul_assoc]
    _ = (L * word P pL) * (word P pR * R) := by
          rw [show L * word P left.flatten = L * word P pL by simpa [pL] using hp, hq]
    _ = (L * word P pR) * (word P pL * R) := by
          simp only [← mul_assoc]
          rw [mul_assoc L (word P pL) (word P pR), (word_commute_word P pL pR hcross).eq,
            ← mul_assoc]
    _ = L * R := by rw [left_fixed_word P L pR hRL, right_fixed_word P R pL hLR]

end Double

end Detectability.Internal.Words

namespace Detectability.Internal.Words

open AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson
open scoped Classical

noncomputable def oddBlockSeam (s i : ℕ) : Bool := decide (∃ t : ℕ, i+1 = (2*t)*s)
noncomputable def evenBlockSeam (s i : ℕ) : Bool := decide (∃ t : ℕ, i+1 = (2*t+1)*s)

/-- The boundary bonds of two staggered partitions are s edges apart. -/
theorem seams_not_close (s i j r : ℕ) (hrs : r < s)
    (hi : evenBlockSeam s i = true) (hj : oddBlockSeam s j = true) :
    ¬ Close r i j := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, i+1 = (2*a+1)*s := by simpa [evenBlockSeam] using hi
  obtain ⟨b, hb⟩ : ∃ b : ℕ, j+1 = (2*b)*s := by simpa [oddBlockSeam] using hj
  intro hc
  unfold Close at hc
  by_cases h : 2*a+1 ≤ 2*b
  · have hk : 2*a+1+1 ≤ 2*b := by omega
    have hmul := Nat.mul_le_mul_right s hk
    rw [Nat.add_mul, one_mul, ← ha, ← hb] at hmul
    omega
  · have hk : 2*b+1 ≤ 2*a+1 := by omega
    have hmul := Nat.mul_le_mul_right s hk
    rw [Nat.add_mul, one_mul, ← hb, ← ha] at hmul
    omega

theorem first_odd_layer_avoids_even_seams (q i : ℕ) (hi : (i+1) % 2 = 1) :
    evenBlockSeam (2*q) i = false := by
  cases h : evenBlockSeam (2*q) i with
  | false => rfl
  | true =>
    obtain ⟨a, ha⟩ : ∃ a : ℕ, i+1 = (2*a+1)*(2*q) := by simpa [evenBlockSeam] using h
    have hm : i+1 = ((2*a+1)*q)*2 := by rw [ha, Nat.mul_comm 2 q, ← Nat.mul_assoc]
    have hz : (i+1) % 2 = 0 := by rw [hm]; simp
    omega

section Physical

variable {n : ℕ} {d : Fin n → ℕ}

/-- The corrected maximal-depth sandwich, on existing physical spin matrices, once each
coarse block projection is known to absorb the fine gates internal to its block. -/
theorem native_corrected_sandwich (P : ℕ → SpinOp d) (L R : SpinOp d) (s k : ℕ)
    (hk : 0 < k) (hks : 2*k ≤ s) (head : List ℕ) (leftTail right : List (List ℕ))
    (hlenLeft : leftTail.length = k) (hlenRight : right.length = k)
    (hP : ∀ i, SupportedOn (bondSites n i) (P i))
    (hL : ∀ i, evenBlockSeam s i = false → L * P i = L)
    (hR : ∀ i, oddBlockSeam s i = false → P i * R = R)
    (hhead : ∀ i ∈ head, (i+1) % 2 = 1)
    (hleftLayers : ∀ xs ∈ head :: leftTail, ∃ r : ℕ, ∀ i ∈ xs, i % 2 = r % 2)
    (hrightLayers : ∀ xs ∈ right, ∃ r : ℕ, ∀ i ∈ xs, i % 2 = r % 2) :
    L * word P (((head :: leftTail) ++ right).flatten) * R = L * R := by
  let l : ℕ := if 2*k = s then k-1 else k
  refine sandwich_of_reaches P L R (evenBlockSeam s) (oddBlockSeam s)
    (head :: leftTail) right l (k-1) hL hR (native_bond_commutes P hP) ?_ ?_ ?_ ?_ ?_
  · intro xs hxs
    obtain ⟨r, hr⟩ := hleftLayers xs hxs
    exact native_layer_commutes P xs hP r hr
  · intro xs hxs
    obtain ⟨r, hr⟩ := hrightLayers xs hxs
    exact native_layer_commutes P xs hP r hr
  · by_cases hfull : 2*k = s
    · have hclean (i) (hi : i ∈ head) : evenBlockSeam s i = false := by
        rw [← hfull]
        exact first_odd_layer_avoids_even_seams k i (hhead i hi)
      simpa [l, hfull, hlenLeft] using
        prune_after_clean_layer (evenBlockSeam s) head leftTail hclean
    · simpa [l, hfull, hlenLeft] using
        prune_from_empty (evenBlockSeam s) (head :: leftTail)
  · simpa [reverseLayers, hlenRight] using prune_from_empty (oddBlockSeam s) (reverseLayers right)
  · intro i j hi hj
    exact seams_not_close s i j (l+1+(k-1)) (by dsimp [l]; split <;> omega) hi hj

end Physical

end Detectability.Internal.Words

namespace Detectability.Internal.Words

section Product

variable {M : Type*} [Monoid M]

theorem word_idempotent (P : ℕ → M) (xs : List ℕ)
    (hidem : ∀ i ∈ xs, P i * P i = P i)
    (hcomm : ∀ i ∈ xs, ∀ j ∈ xs, Commute (P i) (P j)) :
    word P xs * word P xs = word P xs := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have comm := commute_word P (P i) xs fun j hj => hcomm i (by simp) j (by simp [hj])
    have ht := ih (fun j hj => hidem j (by simp [hj]))
      (fun j hj k hk => hcomm j (by simp [hj]) k (by simp [hk]))
    rw [word_cons]
    calc
      (P i * word P xs) * (P i * word P xs) =
          P i * (word P xs * P i) * word P xs := by simp only [mul_assoc]
      _ = (P i * P i) * (word P xs * word P xs) := by
          rw [comm.symm.eq]; simp only [mul_assoc]
      _ = P i * word P xs := by rw [ht, hidem i (by simp)]

def alternating (O E : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | k+1 => O :: E :: alternating O E k

@[simp] theorem alternating_length (O E : List ℕ) (k : ℕ) :
    (alternating O E k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [alternating, ih]; omega

theorem mem_alternating (O E : List ℕ) (k : ℕ) (xs : List ℕ)
    (h : xs ∈ alternating O E k) : xs = O ∨ xs = E := by
  induction k with
  | zero => simp [alternating] at h
  | succ k ih =>
    simp only [alternating, List.mem_cons] at h
    exact h.elim Or.inl (fun hh => hh.elim Or.inr ih)

theorem alternating_word (P : ℕ → M) (O E : List ℕ) (k : ℕ) :
    word P (alternating O E k).flatten = (word P O * word P E)^k := by
  induction k with
  | zero => simp [alternating]
  | succ k ih =>
    rw [alternating, List.flatten_cons, List.flatten_cons, word_append, word_append,
      ih, pow_succ', mul_assoc]

theorem palindrome_pos_power (o e : M) (ho : o * o = o) (k : ℕ) :
    (o * e * o)^(k+1) = (o * e)^(k+1) * o := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (o*e*o) (k+1), ih, pow_succ (o*e) (k+1)]
    calc
      ((o * e)^(k+1) * o) * (o * e * o) = (o * e)^(k+1) * ((o * o) * e * o) := by
        simp only [mul_assoc]
      _ = ((o * e)^(k+1) * (o * e)) * o := by rw [ho]; simp only [mul_assoc]

end Product

section ConcretePower

open AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody.LiebRobinson
open scoped Matrix

variable {n : ℕ} {d : Fin n → ℕ}

/-- A^k can be inserted between staggered block products at twice the degree at most s, with
A = (odd layer)(even layer)(odd layer). O and E are the ordinary two lists of chain bonds. -/
theorem native_palindrome_sandwich (P : ℕ → SpinOp d) (L R : SpinOp d) (s k : ℕ)
    (hks : 2*k ≤ s) (O E : List ℕ)
    (hP : ∀ i, SupportedOn (bondSites n i) (P i))
    (hO : ∀ i ∈ O, i % 2 = 0) (hE : ∀ i ∈ E, i % 2 = 1)
    (hiO : ∀ i ∈ O, P i * P i = P i)
    (hL : ∀ i, evenBlockSeam s i = false → L * P i = L)
    (hR : ∀ i, oddBlockSeam s i = false → P i * R = R) :
    L * (word P O * word P E * word P O)^k * R = L * R := by
  cases k with
  | zero => simp
  | succ j =>
    let k := j+1
    let tail := E :: (alternating O E j ++ [O])
    let leftTail := tail.take k
    let right := tail.drop k
    have hShape : (O :: leftTail) ++ right = alternating O E k ++ [O] := by
      simp [leftTail, right, k, tail, alternating]
    have hlen : tail.length = 2*k := by
      simp [tail, k]
      omega
    have hLeftLen : leftTail.length = k := by
      simp [leftTail, hlen]
      omega
    have hRightLen : right.length = k := by
      simp [right, hlen]
      omega
    have hLayers (xs : List ℕ) (h : xs ∈ (O :: leftTail) ++ right) :
        ∃ r : ℕ, ∀ i ∈ xs, i % 2 = r % 2 := by
      rw [hShape, List.mem_append] at h
      have h' : xs = O ∨ xs = E := by
        rcases h with h | h
        · exact mem_alternating O E k xs h
        · exact Or.inl (by simpa using h)
      rcases h' with rfl | rfl
      · exact ⟨0, by simpa using hO⟩
      · exact ⟨1, by simpa using hE⟩
    have hComm := native_layer_commutes P O hP 0 (by simpa using hO)
    have hid := word_idempotent P O hiO hComm
    have hPow := palindrome_pos_power (word P O) (word P E) hid j
    change L * (word P O * word P E * word P O)^k * R = L * R
    have hw : ((O :: leftTail) ++ right).flatten = (alternating O E k).flatten ++ O := by
      rw [hShape, List.flatten_append]
      simp
    rw [show (word P O * word P E * word P O)^k = (word P O * word P E)^k * word P O from hPow,
      ← alternating_word P O E k, ← word_append, ← hw]
    exact native_corrected_sandwich P L R s k (by omega) hks O leftTail right
      hLeftLen hRightLen hP hL hR (fun i hi => by have h := hO i hi; omega)
      (fun xs h => hLayers xs (List.mem_append.mpr (.inl h)))
      (fun xs h => hLayers xs (List.mem_append.mpr (.inr h)))

/-- A normalized polynomial filter of degree at most q gives the same spatial sandwich. -/
theorem native_polynomial_sandwich (P : ℕ → SpinOp d) (L R : SpinOp d) (s q : ℕ) (hqs : 2*q ≤ s)
    (O E : List ℕ) (c : Fin (q+1) → ℝ) (hc : ∑ k, c k = 1)
    (hP : ∀ i, SupportedOn (bondSites n i) (P i))
    (hO : ∀ i ∈ O, i % 2 = 0) (hE : ∀ i ∈ E, i % 2 = 1)
    (hiO : ∀ i ∈ O, P i * P i = P i)
    (hL : ∀ i, evenBlockSeam s i = false → L * P i = L)
    (hR : ∀ i, oddBlockSeam s i = false → P i * R = R) :
    L * (∑ k : Fin (q+1), c k • (word P O * word P E * word P O)^k.val) * R = L * R := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  have h (k : Fin (q+1)) :
      L * (word P O * word P E * word P O)^k.val * R = L * R :=
    native_palindrome_sandwich P L R s k.val (by omega) O E hP hO hE hiO hL hR
  simp_rw [h]
  rw [← Finset.sum_smul, hc, one_smul]

end ConcretePower

end Detectability.Internal.Words

end AreaLawLocalDimensionImpl.Core.OperatorTheory.ManyBody
