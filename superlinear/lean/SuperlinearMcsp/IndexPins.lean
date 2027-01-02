/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockControl
import SuperlinearMcsp.MemoryLink

/-! # The control bits of a block from its binary index. -/

noncomputable section

namespace SuperlinearMcsp.BlockControl

open Router BoundaryMasks TickCost ParityCost
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {α : Type} {ℓ k a : ℕ}

theorem complement (x n : ℕ) :
    (x ^^^ (2^n-1)) % 2^n = 2^n-(x%2^n+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_succ (Nat.mod_lt x (Nat.two_pow_pos n)),Nat.testBit_mod_two_pow]
  cases decide (i < n) <;> simp

theorem predecessor_iff (i : Word ℓ) (d : Fin ℓ) :
    predecessor i d ↔ i.val % 2^(d.val+1) = 2^d.val := by
  let n := d.val+1
  have hp := Nat.two_pow_pos n
  have hb : 2^n - 1 < 2^n := Nat.sub_lt hp (by decide)
  have he : (i.val ^^^ (2^n-1)) / 2^n = i.val / 2^n := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hb,Nat.xor_zero]
  have hx := Nat.div_add_mod (i.val ^^^ (2^n-1)) (2^n)
  rw [he,complement] at hx
  have hi := Nat.div_add_mod i.val (2^n)
  have hr := Nat.mod_lt i.val hp
  have hq : 2^n = 2*2^d.val := (Nat.pow_succ _ _).trans (Nat.mul_comm _ _)
  change (i.val ^^^ (2^n-1)) + 1 = i.val ↔ i.val % 2^n = 2^d.val
  omega

theorem equality {P : Ports α} (hp : Codec P k a) :
    Checks (P.pair P) (fun u ↦ u.1 = u.2) (2*k) := by
  obtain ⟨z,he,_⟩ := hp
  let S := XorNetwork.lines (Fin k)
  have hu : Prepares (P.pair P) (S.pair S) (fun u ↦ (z.encode u.1,z.encode u.2)) 0 :=
    Prepares.free (fun hx ↦ ⟨he hx.1,he hx.2⟩)
  have hh := XorNetwork.bus_eq.free hu
  rw [Fintype.card_fin,Nat.mul_comm] at hh
  exact hh.congr (fun _ ↦ (Function.LeftInverse.injective z.exact).eq_iff)

theorem is_value {P : Ports α} (hp : Codec P k a) (v : α) :
    Checks P (fun u ↦ u = v) (2*k) := by
  obtain ⟨z,he,_⟩ := hp
  let S := XorNetwork.lines (Fin k)
  have hu : Prepares P (S.pair S) (fun u ↦ (z.encode u,z.encode v)) 0 :=
    Prepares.fixed (fun hc hx ↦ ⟨he hx,fun i ↦ hc (z.encode v i)⟩)
  have hh := XorNetwork.bus_eq.free hu
  rw [Fintype.card_fin,Nat.mul_comm] at hh
  exact hh.congr (fun _ ↦ (Function.LeftInverse.injective z.exact).eq_iff)

theorem low (d : Fin ℓ) :
    Checks (digits ℓ) (fun i ↦ predecessor i d) (2*ℓ) := by
  let n := d.val+1
  let v : Word n := ⟨2^d.val,by dsimp [n]; rw [pow_succ]; have := Nat.two_pow_pos d.val; omega⟩
  have hc : Prepares (digits ℓ) (digits n) (fun i ↦ AccessKeys.field n i.val) 0 := by
    apply Prepares.free
    intro m A x hx j
    simp only [Function.comp_apply,AccessKeys.field,Nat.testBit_mod_two_pow,
      decide_eq_true j.isLt,Bool.true_and]
    exact hx ⟨j.val, j.isLt.trans_le d.isLt⟩
  apply (((is_value (Codec.word n) v).free hc).mono (by unfold n;omega : 2*n ≤ 2*ℓ)).congr
  intro i
  rw [predecessor_iff,Function.comp_apply,Fin.ext_iff]
  rfl

end SuperlinearMcsp.BlockControl
