/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact finite BLR linearity

The proof uses the unnormalized integer Walsh transform. Its squared and cubed
coefficient sums give Parseval and the BLR acceptance identity without any
asymptotic or probabilistic assumptions.
-/

open scoped BigOperators

namespace SuperlinearMcsp.Walsh

abbrev V (n : Nat) := Fin n → ZMod 2

def pairing {n : Nat} (a x : V n) : ZMod 2 := ∑ i, a i * x i

def signBit (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma signBit_zero : signBit 0 = 1 := by simp [signBit]

lemma signBit_add (x y : ZMod 2) : signBit (x + y) = signBit x * signBit y := by
  fin_cases x <;> fin_cases y <;> decide

lemma signBit_mul_self (x : ZMod 2) : signBit x * signBit x = 1 := by
  by_cases h : x = 0 <;> simp [signBit, h]

lemma zmod_add_eq_zero_iff_eq (x y : ZMod 2) : x + y = 0 ↔ y = x := by
  constructor
  · intro h
    calc
      y = 0 + y := by simp
      _ = (x + y) + y := by simp [h]
      _ = x + (y + y) := by rw [add_assoc]
      _ = x := by rw [ZModModule.add_self, add_zero]
  · rintro rfl
    exact ZModModule.add_self y

lemma signBit_mul (x y : ZMod 2) :
    signBit x * signBit y = if x = y then 1 else -1 := by
  by_cases h : x = y
  · subst y
    simp [signBit_mul_self]
  · have hxy : x + y ≠ 0 := by
      intro hz
      exact h (zmod_add_eq_zero_iff_eq x y |>.mp hz).symm
    rw [← signBit_add]
    simp [signBit, hxy, h]

def character {n : Nat} (a x : V n) : ℤ := signBit (pairing a x)

lemma pairing_add_left {n : Nat} (a a' x : V n) :
    pairing (a + a') x = pairing a x + pairing a' x := by
  simp [pairing, Finset.sum_add_distrib, add_mul]

lemma pairing_add_right {n : Nat} (a x y : V n) :
    pairing a (x + y) = pairing a x + pairing a y := by
  simp [pairing, Finset.sum_add_distrib, mul_add]

lemma character_add_left {n : Nat} (a a' x : V n) :
    character (a + a') x = character a x * character a' x := by
  simp [character, pairing_add_left, signBit_add]

lemma character_add_right {n : Nat} (a x y : V n) :
    character a (x + y) = character a x * character a y := by
  simp [character, pairing_add_right, signBit_add]

def basis {n : Nat} (i : Fin n) : V n := fun j => if j = i then 1 else 0

lemma basis_add_self {n : Nat} (i : Fin n) : basis i + basis i = 0 := by
  ext j
  change basis i j + basis i j = 0
  exact ZModModule.add_self _

def translateBasis {n : Nat} (i : Fin n) : V n ≃ V n where
  toFun x := x + basis i
  invFun x := x + basis i
  left_inv x := by
    change (x + basis i) + basis i = x
    rw [add_assoc, basis_add_self, add_zero]
  right_inv x := by
    change (x + basis i) + basis i = x
    rw [add_assoc, basis_add_self, add_zero]

lemma pairing_basis {n : Nat} (i : Fin n) (x : V n) : pairing (basis i) x = x i := by
  simp [pairing, basis]

lemma character_basis {n : Nat} (i : Fin n) (x : V n) : character (basis i) x = signBit (x i) := by
  simp [character, pairing_basis]

lemma sum_character {n : Nat} (x : V n) :
    (∑ a : V n, character a x) = if x = 0 then (Fintype.card (V n) : ℤ) else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [character, pairing, signBit_zero]
  · have hxcoord : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hxcoord
    have hxi : x i = 1 := by
      have hv : (x i).val ≠ 0 := (ZMod.val_ne_zero _).2 hi
      have hlt : (x i).val < 2 := ZMod.val_lt _
      have hval : (x i).val = 1 := by omega
      have honeval : (1 : ZMod 2).val = 1 := by
        rw [ZMod.val_one_eq_one_mod]
      apply (ZMod.val_injective 2)
      rw [hval, honeval]
    have hshift : (∑ a : V n, character a x) =
        ∑ a : V n, character ((translateBasis i) a) x := by
      simpa using ((translateBasis i).sum_comp (fun a => character a x)).symm
    have hflip : ∀ a : V n, character ((translateBasis i) a) x = -character a x := by
      intro a
      change character (a + basis i) x = -character a x
      rw [character_add_left, character_basis, hxi]
      simp [signBit]
    have hneg : (∑ a : V n, character a x) = -(∑ a : V n, character a x) := by
      calc
        (∑ a : V n, character a x) = ∑ a : V n, character ((translateBasis i) a) x := hshift
        _ = ∑ a : V n, -character a x := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hflip a
        _ = -(∑ a : V n, character a x) := by simp
    have hsumzero : (∑ a : V n, character a x) = 0 := by omega
    simpa [hx] using hsumzero

def signal {n : Nat} (b : V n → ZMod 2) (x : V n) : ℤ := signBit (b x)

def coefficient {n : Nat} (b : V n → ZMod 2) (a : V n) : ℤ :=
  ∑ x : V n, signal b x * character a x

lemma add_self {n : Nat} (x : V n) : x + x = 0 := by
  ext i
  exact ZModModule.add_self (x i)

lemma signal_sq {n : Nat} (b : V n → ZMod 2) (x : V n) : (signal b x) ^ 2 = 1 := by
  by_cases h : b x = 0 <;> simp [signal, signBit, h]

lemma signal_mul_self {n : Nat} (b : V n → ZMod 2) (x : V n) :
    signal b x * signal b x = 1 := by
  simpa [pow_two] using signal_sq b x

lemma expand_square {n : Nat} (b : V n → ZMod 2) :
    (∑ a : V n, coefficient b a ^ 2) =
      ∑ x : V n, ∑ y : V n, ∑ a : V n,
        (signal b x * character a x) * (signal b y * character a y) := by
  classical
  unfold coefficient
  simp_rw [pow_two, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext x
  rw [Finset.sum_comm]

lemma sum_cube_expand {α : Type} [Fintype α] (f : α → ℤ) :
    (∑ x : α, f x) ^ 3 = ∑ x : α, ∑ y : α, ∑ z : α, f x * f y * f z := by
  calc
    (∑ x : α, f x) ^ 3 = (∑ x : α, f x) * (∑ y : α, f y) * (∑ z : α, f z) := by ring
    _ = (∑ x : α, ∑ y : α, f x * f y) * (∑ z : α, f z) := by rw [Fintype.sum_mul_sum]
    _ = ∑ x : α, ∑ y : α, ∑ z : α, f x * f y * f z := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]

lemma sum2_mul_const {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → ℤ) (c : ℤ) :
    (∑ x : α, ∑ y : β, f x y * c) = (∑ x : α, ∑ y : β, f x y) * c := by
  calc
    (∑ x : α, ∑ y : β, f x y * c) = ∑ x : α, (∑ y : β, f x y) * c := by
      congr 1
      funext x
      simpa using (Finset.sum_mul (Finset.univ : Finset β) (f x) c).symm
    _ = (∑ x : α, ∑ y : β, f x y) * c := by
      simpa using (Finset.sum_mul (Finset.univ : Finset α) (fun x => ∑ y : β, f x y) c).symm

lemma sum_const_mul {α : Type} [Fintype α] (c : ℤ) (f : α → ℤ) :
    (∑ x : α, c * f x) = c * ∑ x : α, f x := by
  simpa using (Finset.mul_sum (Finset.univ : Finset α) f c).symm

lemma sum_if_bad {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, if p x then (-1 : ℤ) else 1) =
      (Fintype.card α : ℤ) - 2 * (Finset.univ.filter p).card := by
  classical
  have hpoint : ∀ x : α,
      (if p x then (-1 : ℤ) else 1) = 1 - 2 * (if p x then (1 : ℤ) else 0) := by
    intro x
    by_cases h : p x <;> simp [h]
  have hcard : (∑ x : α, if p x then (1 : ℤ) else 0) =
      (Finset.univ.filter p).card := by
    exact_mod_cast (Finset.card_filter p (Finset.univ : Finset α)).symm
  calc
    _ = ∑ x : α, (1 - 2 * (if p x then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hpoint x
    _ = (∑ x : α, (1 : ℤ)) - ∑ x : α, 2 * (if p x then (1 : ℤ) else 0) := by
      exact Finset.sum_sub_distrib (s := Finset.univ)
        (fun x : α => (1 : ℤ)) (fun x => 2 * (if p x then (1 : ℤ) else 0))
    _ = (Fintype.card α : ℤ) - 2 * (Finset.univ.filter p).card := by
      rw [show (∑ x : α, 2 * (if p x then (1 : ℤ) else 0)) =
          2 * ∑ x : α, (if p x then (1 : ℤ) else 0) by
        simpa using (Finset.mul_sum (Finset.univ : Finset α)
          (fun x => if p x then (1 : ℤ) else 0) 2).symm]
      rw [hcard]
      simp

def errorCount {n : Nat} (b : V n → ZMod 2) (a : V n) : Nat :=
  (Finset.univ.filter fun x : V n => pairing a x ≠ b x).card

def defectCount {n : Nat} (b : V n → ZMod 2) : Nat :=
  (Finset.univ.filter fun p : V n × V n =>
    b (p.1 + p.2) ≠ b p.1 + b p.2).card

lemma coefficient_eq_error {n : Nat} (b : V n → ZMod 2) (a : V n) :
    coefficient b a = (Fintype.card (V n) : ℤ) - 2 * errorCount b a := by
  classical
  calc
    coefficient b a = ∑ x : V n, if pairing a x ≠ b x then (-1 : ℤ) else 1 := by
      unfold coefficient
      apply Finset.sum_congr rfl
      intro x hx
      unfold signal character
      rw [signBit_mul]
      by_cases h : pairing a x = b x
      · simp [h]
      · have h' : b x ≠ pairing a x := Ne.symm h
        simp [h, h']
    _ = (Fintype.card (V n) : ℤ) - 2 * errorCount b a := by
      simpa [errorCount] using sum_if_bad
        (fun x : V n => pairing a x ≠ b x)

lemma triple_signal_eq {n : Nat} (b : V n → ZMod 2) (x y : V n) :
    signal b x * signal b y * signal b (x + y) =
      if b (x + y) ≠ b x + b y then -1 else 1 := by
  unfold signal
  rw [← signBit_add, ← signBit_add]
  unfold signBit
  have hzero : (b x + b y) + b (x + y) = 0 ↔ b (x + y) = b x + b y :=
    zmod_add_eq_zero_iff_eq _ _
  by_cases h : b (x + y) = b x + b y
  · simp [h, ZModModule.add_self]
  · have hnz : (b x + b y) + b (x + y) ≠ 0 := fun hz => h (hzero.mp hz)
    simp [hnz, h]

lemma correlation_identity {n : Nat} (b : V n → ZMod 2) :
    (∑ x : V n, ∑ y : V n, signal b x * signal b y * signal b (x + y)) =
      (Fintype.card (V n) : ℤ) ^ 2 - 2 * defectCount b := by
  classical
  calc
    _ = ∑ p : V n × V n,
          if b (p.1 + p.2) ≠ b p.1 + b p.2 then (-1 : ℤ) else 1 := by
      calc
        (∑ x : V n, ∑ y : V n, signal b x * signal b y * signal b (x + y)) =
            ∑ p : V n × V n, signal b p.1 * signal b p.2 * signal b (p.1 + p.2) := by
          simpa using (Fintype.sum_prod_type
            (fun p : V n × V n => signal b p.1 * signal b p.2 * signal b (p.1 + p.2))).symm
        _ = ∑ p : V n × V n,
            if b (p.1 + p.2) ≠ b p.1 + b p.2 then (-1 : ℤ) else 1 := by
          apply Finset.sum_congr rfl
          intro p hp
          exact triple_signal_eq b p.1 p.2
    _ = (Fintype.card (V n) : ℤ) ^ 2 - 2 * defectCount b := by
      rw [pow_two]
      simpa [defectCount, Fintype.card_prod] using
        (sum_if_bad (fun p : V n × V n => b (p.1 + p.2) ≠ b p.1 + b p.2))

lemma expand_cube {n : Nat} (b : V n → ZMod 2) :
    (∑ a : V n, coefficient b a ^ 3) =
      ∑ x : V n, ∑ y : V n, ∑ z : V n, ∑ a : V n,
        (signal b x * character a x) * (signal b y * character a y) *
          (signal b z * character a z) := by
  classical
  unfold coefficient
  calc
    (∑ a : V n, (∑ x : V n, signal b x * character a x) ^ 3) =
        ∑ a : V n, ∑ x : V n, ∑ y : V n, ∑ z : V n,
          (signal b x * character a x) * (signal b y * character a y) *
            (signal b z * character a z) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact sum_cube_expand (fun x : V n => signal b x * character a x)
    _ = ∑ x : V n, ∑ y : V n, ∑ z : V n, ∑ a : V n,
          (signal b x * character a x) * (signal b y * character a y) *
            (signal b z * character a z) := by
      rw [Finset.sum_comm]
      congr 1
      funext x
      rw [Finset.sum_comm]
      congr 1
      funext y
      rw [Finset.sum_comm]

lemma cube_character_sum {n : Nat} (b : V n → ZMod 2) (x y z : V n) :
    (∑ a : V n,
        (signal b x * character a x) * (signal b y * character a y) *
          (signal b z * character a z)) =
      signal b x * signal b y * signal b z *
        (if x + y + z = 0 then (Fintype.card (V n) : ℤ) else 0) := by
  classical
  calc
    _ = ∑ a : V n, signal b x * signal b y * signal b z *
        (character a x * character a y * character a z) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = signal b x * signal b y * signal b z *
        ∑ a : V n, character a x * character a y * character a z := by
      rw [Finset.mul_sum]
    _ = signal b x * signal b y * signal b z *
        ∑ a : V n, character a (x + y + z) := by
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [← character_add_right a x y, ← character_add_right a (x + y) z]
    _ = signal b x * signal b y * signal b z *
        (if x + y + z = 0 then (Fintype.card (V n) : ℤ) else 0) := by
      rw [sum_character]

lemma add_eq_zero_iff_eq {n : Nat} (x y : V n) : x + y = 0 ↔ y = x := by
  constructor
  · intro h
    calc
      y = 0 + y := by simp
      _ = (x + y) + y := by simp [h]
      _ = x + (y + y) := by rw [add_assoc]
      _ = x := by rw [add_self, add_zero]
  · rintro rfl
    exact add_self y

lemma square_character_sum {n : Nat} (b : V n → ZMod 2) (x y : V n) :
    (∑ a : V n, (signal b x * character a x) * (signal b y * character a y)) =
      signal b x * signal b y *
        (if x + y = 0 then (Fintype.card (V n) : ℤ) else 0) := by
  classical
  calc
    _ = ∑ a : V n, signal b x * signal b y * (character a x * character a y) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = signal b x * signal b y * ∑ a : V n, character a x * character a y := by
      rw [Finset.mul_sum]
    _ = signal b x * signal b y *
          (if x + y = 0 then (Fintype.card (V n) : ℤ) else 0) := by
      simp_rw [← character_add_right]
      rw [sum_character]

lemma parseval {n : Nat} (b : V n → ZMod 2) :
    (∑ a : V n, coefficient b a ^ 2) = (Fintype.card (V n) : ℤ) ^ 2 := by
  classical
  rw [expand_square]
  calc
    _ = ∑ x : V n, ∑ y : V n,
          signal b x * signal b y *
            (if x + y = 0 then (Fintype.card (V n) : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact square_character_sum b x y
    _ = ∑ x : V n, (Fintype.card (V n) : ℤ) := by
      simp [add_eq_zero_iff_eq, signal_mul_self]
    _ = (Fintype.card (V n) : ℤ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [pow_two]

lemma cubic_identity {n : Nat} (b : V n → ZMod 2) :
    (∑ a : V n, coefficient b a ^ 3) =
      (Fintype.card (V n) : ℤ) *
        ∑ x : V n, ∑ y : V n, signal b x * signal b y * signal b (x + y) := by
  classical
  rw [expand_cube]
  calc
    _ = ∑ x : V n, ∑ y : V n, ∑ z : V n,
          signal b x * signal b y * signal b z *
            (if x + y + z = 0 then (Fintype.card (V n) : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      exact cube_character_sum b x y z
    _ = (Fintype.card (V n) : ℤ) *
          ∑ x : V n, ∑ y : V n, signal b x * signal b y * signal b (x + y) := by
      simp [add_eq_zero_iff_eq, mul_ite, Finset.sum_ite_eq']
      rw [sum2_mul_const]
      ring

theorem blr_soundness {n : Nat} (b : V n → ZMod 2) :
    ∃ a : V n, Fintype.card (V n) * errorCount b a ≤ defectCount b := by
  classical
  obtain ⟨a₀, ha₀, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V n)) (coefficient b)
      ⟨0, Finset.mem_univ _⟩
  have hterm : ∀ a : V n,
      coefficient b a ^ 3 ≤ coefficient b a₀ * coefficient b a ^ 2 := by
    intro a
    have hle : coefficient b a ≤ coefficient b a₀ := hmax a (Finset.mem_univ _)
    have hnonneg : 0 ≤ coefficient b a ^ 2 * (coefficient b a₀ - coefficient b a) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle)
    nlinarith
  have hsum : (∑ a : V n, coefficient b a ^ 3) ≤
      coefficient b a₀ * (∑ a : V n, coefficient b a ^ 2) := by
    calc
      (∑ a : V n, coefficient b a ^ 3) ≤
          ∑ a : V n, coefficient b a₀ * coefficient b a ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        exact hterm a
      _ = coefficient b a₀ * (∑ a : V n, coefficient b a ^ 2) := by
        simpa using sum_const_mul (coefficient b a₀)
          (fun a : V n => coefficient b a ^ 2)
  have hmain : (Fintype.card (V n) : ℤ) *
        ((Fintype.card (V n) : ℤ) ^ 2 - 2 * defectCount b) ≤
        ((Fintype.card (V n) : ℤ) - 2 * errorCount b a₀) *
          (Fintype.card (V n) : ℤ) ^ 2 := by
    calc
      _ = ∑ a : V n, coefficient b a ^ 3 := by
        rw [cubic_identity, correlation_identity]
      _ ≤ coefficient b a₀ * (∑ a : V n, coefficient b a ^ 2) := hsum
      _ = _ := by rw [parseval, coefficient_eq_error]
  have hNpos : 0 < (Fintype.card (V n) : ℤ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : V n)⟩)
  have hfinal : (Fintype.card (V n) : ℤ) * errorCount b a₀ ≤ defectCount b := by
    have hfactor :
        (Fintype.card (V n) : ℤ) *
            ((Fintype.card (V n) : ℤ) ^ 2 - 2 * defectCount b) -
          ((Fintype.card (V n) : ℤ) - 2 * errorCount b a₀) *
            (Fintype.card (V n) : ℤ) ^ 2 =
          2 * (Fintype.card (V n) : ℤ) *
            ((Fintype.card (V n) : ℤ) * errorCount b a₀ - defectCount b) := by ring
    have hnonpos : 2 * (Fintype.card (V n) : ℤ) *
        ((Fintype.card (V n) : ℤ) * errorCount b a₀ - defectCount b) ≤ 0 := by
      rw [← hfactor]
      linarith
    by_contra h
    have hpos : 0 < 2 * (Fintype.card (V n) : ℤ) *
        ((Fintype.card (V n) : ℤ) * errorCount b a₀ - defectCount b) :=
      mul_pos (mul_pos (by norm_num) hNpos) (sub_pos.mpr (by omega))
    omega
  refine ⟨a₀, ?_⟩
  exact_mod_cast hfinal

def linearVector {n m : Nat} (rows : Fin m → V n) (x : V n) : Fin m → ZMod 2 :=
  fun i => pairing (rows i) x

def hammingDistance {m : Nat} (u v : Fin m → ZMod 2) : Nat :=
  (Finset.univ.filter fun i => u i ≠ v i).card

def hammingErrorCount {n m : Nat} (b : V n → Fin m → ZMod 2)
    (rows : Fin m → V n) : Nat :=
  ∑ x : V n, hammingDistance (b x) (linearVector rows x)

def hammingDefectCount {n m : Nat} (b : V n → Fin m → ZMod 2) : Nat :=
  ∑ p : V n × V n, hammingDistance (b (p.1 + p.2)) (fun i => b p.1 i + b p.2 i)

lemma sum_filter_card_swap {α β : Type} [Fintype α] [Fintype β] (p : α → β → Prop)
    [∀ x y, Decidable (p x y)] :
    (∑ x : α, (Finset.univ.filter fun y : β => p x y).card) =
      ∑ y : β, (Finset.univ.filter fun x : α => p x y).card := by
  classical
  calc
    (∑ x : α, (Finset.univ.filter fun y : β => p x y).card) =
        ∑ x : α, ∑ y : β, if p x y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.card_filter (fun y : β => p x y) (Finset.univ : Finset β)
    _ = ∑ y : β, ∑ x : α, if p x y then 1 else 0 := by rw [Finset.sum_comm]
    _ = ∑ y : β, (Finset.univ.filter fun x : α => p x y).card := by
      apply Finset.sum_congr rfl
      intro y hy
      symm
      exact Finset.card_filter (fun x : α => p x y) (Finset.univ : Finset α)

lemma hamming_error_eq_coordinate_sum {n m : Nat} (b : V n → Fin m → ZMod 2)
    (rows : Fin m → V n) :
    hammingErrorCount b rows = ∑ i : Fin m, errorCount (fun x => b x i) (rows i) := by
  classical
  unfold hammingErrorCount hammingDistance errorCount linearVector
  calc
    (∑ x : V n, (Finset.univ.filter fun i : Fin m => b x i ≠ pairing (rows i) x).card) =
        ∑ i : Fin m, (Finset.univ.filter fun x : V n =>
          b x i ≠ pairing (rows i) x).card := by
      apply sum_filter_card_swap
    _ = ∑ i : Fin m, (Finset.univ.filter fun x : V n =>
          pairing (rows i) x ≠ b x i).card := by
      congr 1
      funext i
      congr 1
      ext x
      simp [eq_comm]

lemma hamming_defect_eq_coordinate_sum {n m : Nat} (b : V n → Fin m → ZMod 2) :
    hammingDefectCount b =
      ∑ i : Fin m, defectCount (fun x => b x i) := by
  classical
  unfold hammingDefectCount hammingDistance defectCount
  exact sum_filter_card_swap (fun p : V n × V n => fun i : Fin m =>
    b (p.1 + p.2) i ≠ b p.1 i + b p.2 i)

theorem vector_blr_soundness {n m : Nat} (b : V n → Fin m → ZMod 2) :
    ∃ rows : Fin m → V n,
      Fintype.card (V n) * hammingErrorCount b rows ≤ hammingDefectCount b := by
  classical
  let rows : Fin m → V n := fun i => Classical.choose
    (blr_soundness (fun x : V n => b x i))
  have hrows : ∀ i : Fin m,
      Fintype.card (V n) * errorCount (fun x : V n => b x i) (rows i) ≤
        defectCount (fun x : V n => b x i) := by
    intro i
    exact Classical.choose_spec (blr_soundness (fun x : V n => b x i))
  refine ⟨rows, ?_⟩
  rw [hamming_error_eq_coordinate_sum, hamming_defect_eq_coordinate_sum]
  calc
    Fintype.card (V n) * ∑ i : Fin m, errorCount (fun x : V n => b x i) (rows i) =
        ∑ i : Fin m, Fintype.card (V n) *
          errorCount (fun x : V n => b x i) (rows i) := by
      simpa using Finset.mul_sum (Finset.univ : Finset (Fin m))
        (fun i => errorCount (fun x : V n => b x i) (rows i)) (Fintype.card (V n))
    _ ≤ ∑ i : Fin m, defectCount (fun x : V n => b x i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hrows i

end SuperlinearMcsp.Walsh
