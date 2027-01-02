/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Filler

/-!
# A choice of the truth-table input order for the restriction

Use a k by q address grid. Put the w columns of y first, the w columns of x
next, and the filler and zero suffix in the remaining columns. This is just a
permutation of the outer input pins. Thus a table with arbitrary word width
can be read using a single h-bit permutation and a small column selector.
-/

namespace SuperlinearMcsp.ColumnLayout

open Research.B2 Filler

variable {k q w F : ℕ}

def Capacity (k q w F : ℕ) := k * w + F + k * w ≤ k * q

def raw (i : Fin k) (j w F : ℕ) :=
  if j < w then j + w * i.val
  else if j < w + w then k * w + F + ((j - w) + w * i.val)
  else
    let r := i.val + k * (j - (w + w))
    if r < F then k * w + r else k * w + k * w + r

theorem stride (i : Fin k) {j : ℕ} (hj : j < w) : j + w * i.val < k * w :=
  (finProdFinEquiv (i, ⟨j, hj⟩)).isLt

theorem offset_injective {a b : ℕ} {u u' : Fin a} {v v' : ℕ}
    (hv : v < b) (hv' : v' < b) (h : v + b * u.val = v' + b * u'.val) :
    u = u' ∧ v = v' := by
  have he : finProdFinEquiv (u, (⟨v, hv⟩ : Fin b)) =
      finProdFinEquiv (u', (⟨v', hv'⟩ : Fin b)) := Fin.ext h
  have hp := Prod.mk.inj (finProdFinEquiv.injective he)
  exact ⟨hp.1, congrArg Fin.val hp.2⟩

theorem room (hk : 0 < k) (hc : Capacity k q w F) : w + w ≤ q := by
  apply Nat.le_of_mul_le_mul_left _ hk
  unfold Capacity at hc
  rw [Nat.mul_add]
  omega

theorem raw_lt (hk : 0 < k) (hc : Capacity k q w F) (i : Fin k) (j : Fin q) :
    raw i j.val w F < k * q := by
  have hh := room hk hc
  unfold Capacity at hc
  unfold raw
  split
  · rename_i h
    have := stride i h
    omega
  split
  · have := stride i (j := j.val - w) (w := w) (by omega)
    omega
  · have hs : i.val + k * (j.val - (w + w)) < (q - (w + w)) * k :=
      stride (⟨j.val - (w + w), by omega⟩ : Fin (q - (w + w))) i.isLt
    have he : (q - (w + w)) * k + (k * w + k * w) = k * q := by
      rw [Nat.mul_comm _ k, ← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel hh]
    dsimp only
    split <;> omega

def place (hk : 0 < k) (hc : Capacity k q w F) (z : Fin k × Fin q) : Fin (k * q) :=
  ⟨raw z.1 z.2.val w F, raw_lt hk hc _ _⟩

set_option maxHeartbeats 600000 in
theorem injective (hk : 0 < k) (hc : Capacity k q w F) : Function.Injective (place hk hc) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  have h : raw i j.val w F = raw i' j'.val w F := congrArg Fin.val he
  have h₁ := @stride k w i j.val
  have h₂ := @stride k w i' j'.val
  have h₃ := @stride k w i (j.val - w)
  have h₄ := @stride k w i' (j'.val - w)
  by_cases a : j.val < w
  · have := h₁ a
    by_cases b : j'.val < w
    · simp only [raw, a, b, ite_true] at h
      obtain ⟨rfl, hj⟩ := offset_injective a b h
      rw [Fin.ext hj]
    · simp only [raw, a, b, ite_true, ite_false] at h
      split at h
      · omega
      · split at h <;> omega
  by_cases b : j'.val < w
  · have := h₂ b
    simp only [raw, a, b, ite_true, ite_false] at h
    split at h
    · omega
    · split at h <;> omega
  simp only [raw, a, b, ite_false] at h
  by_cases c : j.val < w + w
  · have hc₁ : j.val - w < w := by omega
    have := h₃ hc₁
    by_cases d : j'.val < w + w
    · rw [ite_eq_left c, ite_eq_left d] at h
      have hh := offset_injective hc₁ (show j'.val - w < w by omega)
        (Nat.add_left_cancel h)
      exact Prod.ext hh.1 (Fin.ext (by dsimp; omega))
    · rw [ite_eq_left c, ite_eq_right d] at h
      split at h <;> omega
  by_cases d : j'.val < w + w
  · have := h₄ (by omega)
    rw [ite_eq_right c, ite_eq_left d] at h
    split at h <;> omega
  rw [ite_eq_right c, ite_eq_right d] at h
  have heq : i.val + k * (j.val - (w + w)) = i'.val + k * (j'.val - (w + w)) := by
    split at h <;> split at h <;> omega
  obtain ⟨hu, hv⟩ := offset_injective
    (u := (⟨j.val - (w + w), by omega⟩ : Fin q))
    (u' := (⟨j'.val - (w + w), by omega⟩ : Fin q)) i.isLt i'.isLt heq
  have := congrArg Fin.val hu
  simp only at this
  exact Prod.ext (Fin.ext hv) (Fin.ext (by dsimp; omega))

noncomputable def equiv (hk : 0 < k) (hc : Capacity k q w F) :
    Fin k × Fin q ≃ Fin (k * q) :=
  Equiv.ofBijective (place hk hc) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective hk hc, by simp⟩)

def columns (k w F : ℕ) := w + F / k + 1

def address (w j : ℕ) := if j < w then j else j - w

def redirect (w j : ℕ) := w ≤ j ∧ j < w + w

instance (w j : ℕ) : Decidable (redirect w j) := by unfold redirect; infer_instance

def column (f : Filler.Bits F) (x : Filler.Bits (k * w + k * w))
    (t : Fin (columns k w F)) (i : Fin k) : Bool :=
  if h : t.val < w then
    x (Fin.natAdd (k * w) (finProdFinEquiv (i, ⟨t.val, h⟩)))
  else
    let r := i.val + k * (t.val - w)
    if hr : r < F then f ⟨r, hr⟩ else false

def read (data : Fin (columns k w F) → Fin k → Bool)
    (π : Equiv.Perm (Fin k)) (i : Fin k) (j : ℕ) :=
  if h : address w j < columns k w F then
    data ⟨address w j, h⟩ (if redirect w j then π i else i)
  else false

theorem read_pin (hk : 0 < k) (hc : Capacity k q w F) (f : Filler.Bits F)
    (x : Filler.Bits (k * w + k * w)) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, x ((finProdFinEquiv (i, j)).castAdd (k * w)) =
      x (Fin.natAdd (k * w) (finProdFinEquiv (π i, j)))) (i : Fin k) (j : Fin q) :
    (pin (k * w) f (place hk hc (i, j))).eval x =
      read (w := w) (F := F) (column f x) π i j.val := by
  by_cases hy : j.val < w
  · have hs := stride i hy
    have hcol : j.val < columns k w F :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hy) (Nat.le_add_right _ _))
    have hn : ¬ redirect w j.val := by unfold redirect; omega
    simp only [place, raw, hy, ite_true, pin, hs, dite_true, Wire.eval, read, address,
      hcol, hn, ite_false, column]
    rfl
  by_cases hx : j.val < w + w
  · have hj : j.val - w < w := by omega
    let j' : Fin w := ⟨j.val - w, hj⟩
    let a := finProdFinEquiv (i, j')
    have hpos : (place hk hc (i, j)).val = k * w + F + a.val := by
      simp only [place, raw, hy, hx, ite_false, ite_true]
      rfl
    have hcol : j.val - w < columns k w F :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_add_right _ _))
    have hred : redirect w j.val := ⟨by omega, hx⟩
    have lhs : (pin (k * w) f (place hk hc (i, j))).eval x =
        x (a.castAdd (k * w)) := by
      simp [pin, hpos, Wire.eval, show ¬k * w + F + a.val < k * w by omega, a.isLt]
      rfl
    rw [lhs]
    refine (hπ i j').trans ?_
    simp only [read, address, hy, ite_false, hcol, dite_true, hred, ite_true, column, hj]
    rfl
  have hn : ¬redirect w j.val := by unfold redirect; omega
  have hj : ¬j.val - w < w := by omega
  let r := i.val + k * (j.val - (w + w))
  have hr : j.val - w - w = j.val - (w + w) := by omega
  by_cases h : r < F
  · have hpos : (place hk hc (i, j)).val = k * w + r := by
      simp only [place, raw, hy, hx, ite_false]
      exact ite_eq_left h
    have hl : j.val - (w + w) ≤ F / k := by
      apply (Nat.le_div_iff_mul_le hk).mpr
      rw [Nat.mul_comm]
      unfold r at h
      omega
    have hcol : j.val - w < columns k w F := by unfold columns; omega
    have lhs : (pin (k * w) f (place hk hc (i, j))).eval x = f ⟨r, h⟩ := by
      simp [pin, hpos, h, Wire.eval]
    rw [lhs]
    simp only [read, address, hy, ite_false, hcol, dite_true, hn, column, hj, dite_false, hr]
    unfold r at h
    rw [dite_eq_left h]
  · have hpos : (place hk hc (i, j)).val = k * w + k * w + r := by
      simp only [place, raw, hy, hx, ite_false]
      exact ite_eq_right h
    have lhs : (pin (k * w) f (place hk hc (i, j))).eval x = false := by
      simp only [pin, hpos, dite_eq_right (show ¬k * w + k * w + r < k * w by omega),
        dite_eq_right (show ¬k * w + k * w + r < k * w + F by omega),
        dite_eq_right (show ¬k * w + k * w + r < k * w + F + k * w by omega)]
      rfl
    rw [lhs]
    simp only [read, address, hy, ite_false, hn]
    split
    · simp only [column, hj, dite_false, hr]
      unfold r at h
      rw [dite_eq_right h]
    · rfl

end SuperlinearMcsp.ColumnLayout
