/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.AddPrepares

/-! # Preparing fixed-width variable shifts

Barrel shifts are connected to the usual natural-number shifts on the
little-endian integer inputs and then exposed as `Prepares` operations.
-/

namespace SuperlinearMcsp.WordOps

open ParityCost Research.WireBuild Research.B2 Research.LookupBank Wires

def shiftInput {h w : Nat} (amount : Fin (2 ^ h)) (data : Fin (2 ^ w)) :
    (Fin h ⊕ Fin w) → ZMod 2 :=
  Sum.elim (fun i => val (amount.val.testBit i.val))
    (fun i => val (data.val.testBit i.val))

private theorem shiftRightBy_add {w : Nat} (x : Word w) (a b : Nat) :
    shiftRightBy (shiftRightBy x a) b = shiftRightBy x (a + b) := by
  funext i
  by_cases hsum : i.val + (a + b) < w
  · have hb : i.val + b < w := by omega
    have hidx : i.val + b + a = i.val + (a + b) := by omega
    simp [shiftRightBy, hb, hsum, hidx]
  · by_cases hb : i.val + b < w
    · have hab : ¬ i.val + b + a < w := by omega
      simp [shiftRightBy, hb, hab, hsum]
    · simp [shiftRightBy, hb, hsum]

private theorem shiftLeftBy_add {w : Nat} (x : Word w) (a b : Nat) :
    shiftLeftBy (shiftLeftBy x a) b = shiftLeftBy x (a + b) := by
  funext i
  by_cases hsum : a + b ≤ i.val
  · have hb : b ≤ i.val := by omega
    have ha : a ≤ i.val - b := by omega
    have hidx : i.val - b - a = i.val - (a + b) := by omega
    simp [shiftLeftBy, hb, ha, hsum, hidx]
  · by_cases hb : b ≤ i.val
    · have ha : ¬ a ≤ i.val - b := by omega
      simp [shiftLeftBy, hb, ha, hsum]
    · simp [shiftLeftBy, hb, hsum]

private theorem muxWord_one {a b : ZMod 2} : a + 1 * (a + b) = b := by
  have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  calc
    a + 1 * (a + b) = a + a + b := by ring
    _ = (2 : ZMod 2) * a + b := by ring
    _ = b := by rw [h2, zero_mul, zero_add]

private theorem rightStages_amount {h w : Nat} (x : (Fin h ⊕ Fin w) → ZMod 2)
    (amount : Nat) (hc : ∀ i, x (Sum.inl i) = val (amount.testBit i.val)) :
    ∀ k (hk : k ≤ h),
      rightStages x k hk = shiftRightBy (fun i => x (Sum.inr i)) (amount % 2 ^ k) := by
  intro k
  induction k with
  | zero =>
      intro hk
      ext i
      simp [rightStages, shiftRightBy, Nat.mod_one]
  | succ k ih =>
      intro hk
      have hk' : k ≤ h := by omega
      have hkle : k < h := by omega
      have hctrl := hc ⟨k, hkle⟩
      have hnext := TickCost.next_digit amount k
      rw [rightStages]
      rw [ih hk']
      by_cases hbit : amount.testBit k
      · have hmod : amount % 2 ^ (k + 1) = amount % 2 ^ k + 2 ^ k := by
          simpa [hbit] using hnext
        rw [hmod]
        rw [← shiftRightBy_add]
        have hctrl' : x (Sum.inl ⟨k, hkle⟩) = val (amount.testBit k) := by
          simpa using hctrl
        have hv : val (amount.testBit k) = 1 := by simp [val, hbit]
        ext i
        simpa [muxWord, hctrl', hv] using
          (muxWord_one (a := shiftRightBy (fun j => x (Sum.inr j)) (amount % 2 ^ k) i)
            (b := shiftRightBy
              (shiftRightBy (fun j => x (Sum.inr j)) (amount % 2 ^ k)) (2 ^ k) i))
      · have hmod : amount % 2 ^ (k + 1) = amount % 2 ^ k := by
          simpa [hbit] using hnext
        rw [hmod]
        have hctrl' : x (Sum.inl ⟨k, hkle⟩) = val (amount.testBit k) := by
          simpa using hctrl
        have hv : val (amount.testBit k) = 0 := by simp [val, hbit]
        ext i
        simp [muxWord, hctrl', hv]

private theorem leftStages_amount {h w : Nat} (x : (Fin h ⊕ Fin w) → ZMod 2)
    (amount : Nat) (hc : ∀ i, x (Sum.inl i) = val (amount.testBit i.val)) :
    ∀ k (hk : k ≤ h),
      leftStages x k hk = shiftLeftBy (fun i => x (Sum.inr i)) (amount % 2 ^ k) := by
  intro k
  induction k with
  | zero =>
      intro hk
      ext i
      simp [leftStages, shiftLeftBy, Nat.mod_one]
  | succ k ih =>
      intro hk
      have hk' : k ≤ h := by omega
      have hkle : k < h := by omega
      have hctrl := hc ⟨k, hkle⟩
      have hnext := TickCost.next_digit amount k
      rw [leftStages]
      rw [ih hk']
      by_cases hbit : amount.testBit k
      · have hmod : amount % 2 ^ (k + 1) = amount % 2 ^ k + 2 ^ k := by
          simpa [hbit] using hnext
        rw [hmod]
        rw [← shiftLeftBy_add]
        have hctrl' : x (Sum.inl ⟨k, hkle⟩) = val (amount.testBit k) := by
          simpa using hctrl
        have hv : val (amount.testBit k) = 1 := by simp [val, hbit]
        ext i
        simpa [muxWord, hctrl', hv] using
          (muxWord_one (a := shiftLeftBy (fun j => x (Sum.inr j)) (amount % 2 ^ k) i)
            (b := shiftLeftBy
              (shiftLeftBy (fun j => x (Sum.inr j)) (amount % 2 ^ k)) (2 ^ k) i))
      · have hmod : amount % 2 ^ (k + 1) = amount % 2 ^ k := by
          simpa [hbit] using hnext
        rw [hmod]
        have hctrl' : x (Sum.inl ⟨k, hkle⟩) = val (amount.testBit k) := by
          simpa using hctrl
        have hv : val (amount.testBit k) = 0 := by simp [val, hbit]
        ext i
        simp [muxWord, hctrl', hv]

private theorem shiftRightBy_field_bit_correct {w : Nat} (data : Fin (2 ^ w))
    (amount : Nat) (i : Fin w) :
    bit (shiftRightBy (fun j => val (data.val.testBit j.val)) amount i) =
      (AccessKeys.field w (data.val >>> amount)).val.testBit i.val := by
  by_cases h : i.val + amount < w
  · calc
      bit (shiftRightBy (fun j => val (data.val.testBit j.val)) amount i) =
          data.val.testBit (i.val + amount) := by
        simp [shiftRightBy, h, Research.WireBuild.right]
      _ = (AccessKeys.field w (data.val >>> amount)).val.testBit i.val := by
        symm
        simp [AccessKeys.field, Nat.testBit_mod_two_pow, i.isLt,
          Nat.testBit_shiftRight, Nat.add_comm]
  · have hge : w ≤ amount + i.val := by omega
    have hpow : 2 ^ w ≤ 2 ^ (amount + i.val) :=
      Nat.pow_le_pow_right (by decide) hge
    have hxlt : data.val < 2 ^ (amount + i.val) := data.isLt.trans_le hpow
    have hz : (data.val >>> amount).testBit i.val = false := by
      rw [Nat.testBit_shiftRight]
      exact Nat.testBit_lt_two_pow hxlt
    simp [shiftRightBy, h, AccessKeys.field, Nat.testBit_mod_two_pow, i.isLt, hz,
      Research.WireBuild.bit]

private theorem shiftLeftBy_field_bit_correct {w : Nat} (data : Fin (2 ^ w))
    (amount : Nat) (i : Fin w) :
    bit (shiftLeftBy (fun j => val (data.val.testBit j.val)) amount i) =
      (AccessKeys.field w (data.val <<< amount)).val.testBit i.val := by
  by_cases h : amount ≤ i.val
  · simp [shiftLeftBy, h, AccessKeys.field, Nat.testBit_mod_two_pow, i.isLt,
      Nat.testBit_shiftLeft, Research.WireBuild.right]
  · simp [shiftLeftBy, h, AccessKeys.field, Nat.testBit_mod_two_pow, i.isLt,
      Nat.testBit_shiftLeft, Research.WireBuild.bit]

theorem shiftRight_prepares (w h : Nat) :
    Prepares ((TickCost.digits w).pair (TickCost.digits h)) (TickCost.digits w)
      (fun u => AccessKeys.field w (u.1.val >>> u.2.val)) (3 * w * h) := by
  intro n A j x hx hs
  rcases hx with ⟨hdata, hamount⟩
  let input : Bits n → (Fin h ⊕ Fin w) → ZMod 2 := fun b =>
    shiftInput (x b).2 (x b).1
  let output : Bits n → Word w := fun b => variableShiftRight (input b)
  have hready : Ready A input := by
    intro i
    cases i with
    | inl i =>
        change (fun b => bit (val ((x b).2.val.testBit i.val))) ∈ A
        simpa [Function.comp_def, shiftInput, Research.WireBuild.right] using hamount i
    | inr i =>
        change (fun b => bit (val ((x b).1.val.testBit i.val))) ∈ A
        simpa [Function.comp_def, shiftInput, Research.WireBuild.right] using hdata i
  have hcost : Wires.Cost A output (3 * w * h) :=
    hready.compute (variableShiftRight_sc (h := h) (w := w))
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hs, ?_⟩
  intro i
  have hbits : Wires.encoded output i = fun b =>
      (AccessKeys.field w ((x b).1.val >>> (x b).2.val)).val.testBit i.val := by
    funext b
    simp only [Wires.encoded, output]
    have hstage := rightStages_amount (input b) (x b).2.val
      (by intro k; rfl) h le_rfl
    have hfinal : variableShiftRight (input b) =
        shiftRightBy (fun k => val ((x b).1.val.testBit k.val)) (x b).2.val := by
      simpa [input, variableShiftRight, shiftInput,
        Nat.mod_eq_of_lt (x b).2.isLt] using hstage
    rw [hfinal]
    exact shiftRightBy_field_bit_correct (x b).1 (x b).2.val i
  change (fun b =>
    (AccessKeys.field w ((x b).1.val >>> (x b).2.val)).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

theorem shiftLeft_prepares (w h : Nat) :
    Prepares ((TickCost.digits w).pair (TickCost.digits h)) (TickCost.digits w)
      (fun u => AccessKeys.field w (u.1.val <<< u.2.val)) (3 * w * h) := by
  intro n A j x hx hs
  rcases hx with ⟨hdata, hamount⟩
  let input : Bits n → (Fin h ⊕ Fin w) → ZMod 2 := fun b =>
    shiftInput (x b).2 (x b).1
  let output : Bits n → Word w := fun b => variableShiftLeft (input b)
  have hready : Ready A input := by
    intro i
    cases i with
    | inl i =>
        change (fun b => bit (val ((x b).2.val.testBit i.val))) ∈ A
        simpa [Function.comp_def, shiftInput, Research.WireBuild.right] using hamount i
    | inr i =>
        change (fun b => bit (val ((x b).1.val.testBit i.val))) ∈ A
        simpa [Function.comp_def, shiftInput, Research.WireBuild.right] using hdata i
  have hcost : Wires.Cost A output (3 * w * h) :=
    hready.compute (variableShiftLeft_sc (h := h) (w := w))
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hs, ?_⟩
  intro i
  have hbits : Wires.encoded output i = fun b =>
      (AccessKeys.field w ((x b).1.val <<< (x b).2.val)).val.testBit i.val := by
    funext b
    simp only [Wires.encoded, output]
    have hstage := leftStages_amount (input b) (x b).2.val
      (by intro k; rfl) h le_rfl
    have hfinal : variableShiftLeft (input b) =
        shiftLeftBy (fun k => val ((x b).1.val.testBit k.val)) (x b).2.val := by
      simpa [input, variableShiftLeft, shiftInput,
        Nat.mod_eq_of_lt (x b).2.isLt] using hstage
    rw [hfinal]
    exact shiftLeftBy_field_bit_correct (x b).1 (x b).2.val i
  change (fun b =>
    (AccessKeys.field w ((x b).1.val <<< (x b).2.val)).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

end SuperlinearMcsp.WordOps
