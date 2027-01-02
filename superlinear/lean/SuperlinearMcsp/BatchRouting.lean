/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchProof
import SuperlinearMcsp.CodeExistence

/-!
# A single relation supplies all levels of the batch

At the large parameters of the reduction, two banks of k addresses
and a blank fit in the short alphabet. A common prefix labels each
of the 32 calls of length k/32. This file treats the values of the
tests. Gate bounds for the encoder and collector are separate.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows

open Finset Subcalls Records Splice Disagreements LookupRows Neighbors
open scoped Classical

variable {h w : ℕ}

def banks (k : ℕ) : Bool × Fin k ≃ Fin (k+k) :=
  let b : Bool × Fin k ≃ Fin k ⊕ Fin k :=
    { toFun := fun i ↦ if i.1 then .inl i.2 else .inr i.2
      invFun := Sum.elim (fun i ↦ (true,i)) (fun i ↦ (false,i))
      left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
      right_inv := by rintro (i|i) <;> rfl }
  b.trans (halves _)

abbrev slotsPerBank (h : ℕ) := 2^h / 64
abbrev rowCount (h : ℕ) := 2^h + 2^h
abbrev Physical (h w : ℕ) := Layout h w (rowCount h) (slotsPerBank h)
abbrev LocalData (h w : ℕ) := Layer h w (rowCount h) (slotsPerBank h)
abbrev Addressing (h : ℕ) := Prefixes (Fin (slotsPerBank h + slotsPerBank h)) (K h)

theorem lanes (hh : 256 ≤ h) : 64 * slotsPerBank h = 2^h := by
  apply Nat.mul_div_cancel'
  exact pow_dvd_pow 2 (show 6 ≤ h by omega)

def routing (hh : 256 ≤ h) : Addressing h := prefixes _ _ (lanes hh)

theorem short_bound (hh : 256 ≤ h) (hw : 2*h ≤ w) :
    2 * rowCount h + 1 ≤ 2 ^ w := by
  have ha : 1 ≤ 2^h := Nat.two_pow_pos _
  calc
    _ ≤ 2^h * 2^3 := by unfold rowCount; omega
    _ = 2^(h+3) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

def configure (hh : 256 ≤ h) (hw : 2*h ≤ w) (τ : Fin 48 → Equiv.Perm (W w))
    (code : Code (Binary (W w)) (W w)) (p : Collector (rowCount h) (slotsPerBank h)) :
    Physical h w where
  addr := address _ _ (Nat.pow_le_pow_right (by decide) (by omega))
  idx := banks _
  tag := (short _).trans (address _ _ (short_bound hh hw))
  collect := p
  τ := τ
  code := code

theorem sufficient_slots (h : ℕ) : 2^h / 2^20 ≤ slotsPerBank h :=
  Nat.div_le_div_left (by decide : 64 ≤ 2^20) (by decide)

theorem physical {τ : Fin 48 → Equiv.Perm (W w)} (he : Flow.Spreads τ)
    (hr : Disagreements.Rigid τ) (hh : 256 ≤ h) (hw : 2*h ≤ w) :
    ∃ D : Physical h w, Works D := by
  obtain ⟨code,hc⟩ := CodeExistence.exists_separating_code w
  exact ⟨configure hh hw τ code (inOrder _ _),he,hr,hc,collects_inOrder _ (sufficient_slots h)⟩

set_option exponentiation.threshold 300

theorem batch {D : Physical h w} (hd : Works D) (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    {S : Finset (Pair (X h w))} (lo : Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w))
    {L : Finset (Binary (W w))} (hl : L.card ≤ 2^(2*h)) :
    ∃ s : Fin (Transfer.levels h) → LocalData h w, (∀ j, FixedLayout D (s j)) ∧
      AllWeights S (fun _ _ F ↦ Exact L (run F (routing hh) (Transfer.levels h) s)) :=
  hd.all hh hw lo hi (routing hh) _ 0 (by omega) L (by simpa only [cap,zero_mul,add_zero] using hl)

end SuperlinearMcsp.BatchRows
