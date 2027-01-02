/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.AccessKeys

/-!
# Certifying the sorted memory image with the three-stage layout

Any fixed ordering of the input slots is allowed. In particular a block
may put its initialization records and padding next to its own time slots.
The unique output is independent of that initial ordering.
-/

noncomputable section

namespace SuperlinearMcsp.ScheduledRam

open Memory AccessKeys LogBuffer Initialization ThreeStage Execution ChoiceTape
open scoped Classical

variable {σ : Type} {ℓ s t b H a : ℕ}

def verified (e : Slots ℓ s t) (u v : Input ℓ s (Key b)) (w : Witness ℓ s t (Key b)) :=
  Checks e u v w ∧ adjacent zeros zeros (rows v)

def value (e : Slots ℓ s t) (u : Input ℓ s (Key b)) (r : Bool) :=
  ∑ v : Input ℓ s (Key b), ∑ w : Witness ℓ s t (Key b),
    if verified e u v w then r.toNat else 0

theorem exact (e : Slots ℓ s t) (u : Input ℓ s (Key b)) (r : Bool)
    (hd : 2^ℓ * 2^ℓ ≤ s) (ht : 2*s / 2^ℓ ≤ t)
    {xs : List Access} (hc : Chronological xs) (hp : (rows u).Perm xs) :
    value e u r = if adjacent zeros zeros (sortedLog xs) then r.toNat else 0 := by
  let v := u ∘ Tuple.sort u
  have he := sort_eq hc hp
  have hu := AccessKeys.inj hc hp
  have hm (y : Input ℓ s (Key b)) :
      (∑ w, if verified e u y w then r.toNat else 0) =
        (if y = v then 1 else 0) * (if adjacent zeros zeros (rows y) then r.toNat else 0) := by
    unfold v
    rw [← check_sum ℕ e hu y hd ht, Finset.sum_mul]
    apply Fintype.sum_congr
    intro w
    unfold verified
    by_cases h : Checks e u y w <;> simp [h]
  unfold value
  simp only [hm,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']
  unfold v
  rw [he]

def blockSize (H : ℕ) := 2^H/2
def runs (ℓ H : ℕ) := 2^H/2^ℓ

theorem doubled (hh : 1 ≤ H) : blockSize H + blockSize H = 2^H := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
  rw [blockSize,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.mul_two]

def slots (hh : 1 ≤ H) (hℓ : ℓ ≤ H) : Slots ℓ (blockSize H) (runs ℓ H) :=
  finProdFinEquiv.trans (finCongr (by
    rw [doubled hh]
    exact Nat.mul_div_cancel' (pow_dvd_pow 2 hℓ)))

theorem slotRoom (h : 2*ℓ+1 ≤ H) :
    2^ℓ * 2^ℓ ≤ blockSize H ∧ 2*blockSize H / 2^ℓ ≤ runs ℓ H := by
  constructor
  · rw [← pow_add, blockSize, Nat.le_div_iff_mul_le (by decide : 0 < 2), ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [two_mul,doubled (by omega)]
    exact le_rfl

theorem replay_sort (p : Code σ) (q : State σ) (u : Choices H (2^ℓ) a)
    {input : WordRead.Bits} (hf : Valid (format H (2^ℓ) a) input)
    (h : 2*ℓ+1 ≤ H) (x : Input ℓ (blockSize H) (Key (a+1)))
    (hx : (rows x).Perm (full (format H (2^ℓ) a) input (trace p q u))) :
    value (slots (by omega) (by omega)) x (accepting (trace p q u).final) =
      replay (format H (2^ℓ) a) input (trace p q u) :=
  exact _ _ _ (slotRoom h).1 (slotRoom h).2 (checked_fields p q u hf).2.1 hx

theorem sorted_input (p : Code σ) (q : State σ) (u : Choices H (2^ℓ) a)
    {input : WordRead.Bits} (hf : Valid (format H (2^ℓ) a) input) :
    ∃ x : Input ℓ (blockSize H) (Key (a+1)),
      rows x = full (format H (2^ℓ) a) input (trace p q u) := by
  have h := checked_fields p q u hf
  exact exists_rows _ h.1 h.2.2

end SuperlinearMcsp.ScheduledRam
