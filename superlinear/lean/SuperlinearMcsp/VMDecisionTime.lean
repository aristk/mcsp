/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDecisionData

/-!
# Running the score scans within the per-layout budget
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open Fragment

variable {N B b : ℕ} {P : T → Prop} {z : T → Column.Tape S L}

namespace Decision

variable {m : ℕ} (h : L = g+j) (D : Decision z n N B P) (loc : TestSlot n → ℕ)
    [Fintype S]

def scanCharge (q : ℕ) (e : Fin n → Bool → Fin N → Expr) (i : Fin n) :=
  q * ((∑ x, (e i false x).cost) + (∑ x, (e i true x).cost) + 18*N + 52) + 81

theorem single_time (hn : 256 ≤ n) (hm : 1 ≤ m) (hd : N ≤ m*n) (i : Fin n) :
    scanCharge (2^g) (D.code h loc k) i ≤ m*2^g*n^7 := by
  have hc := D.one_size (k := k) (a := 0) h loc hn hm hd i
  rw [VM.Score.comparison_size,List.sum_ofFn,List.sum_ofFn] at hc
  have hb := Nat.mul_le_mul_left (2^g) hc
  rw [mul_left_comm (2^g) m, ← mul_assoc m] at hb
  have ho : 1 ≤ 2^g := Nat.two_pow_pos _
  have hx : 256*(m*2^g*n^6) ≤ m*2^g*n^7 := scaled_step hn (m*2^g) 6
  have hh := scaled_pos hn (Nat.mul_pos hm ho) 6
  unfold scanCharge
  rw [mul_add _ _ 52]
  rw [mul_add _ _ 123] at hb
  omega

theorem time (hn : 256 ≤ n) (hm : 1 ≤ m) (hd : N ≤ m*n) :
    6 + (∑ i, scanCharge (2^g) (D.code h loc k) i) + 7 ≤ m*2^g*n^12 := by
  have ht := sum_fin (D.single_time (k := k) h loc hn hm hd)
  rw [List.sum_ofFn,scaled_next] at ht
  have hx : 256*(m*2^g*n^8) ≤ m*2^g*n^9 := scaled_step hn (m*2^g) 8
  have hh := scaled_pos hn (Nat.mul_pos hm (Nat.two_pow_pos g)) 8
  have hy := scaled_restrict hn (m*2^g) (show 9 ≤ 12 by decide)
  simp only [Nat.reduceAdd] at ht
  omega

theorem ticks (hn : 256 ≤ n) (hm : 1 ≤ m) (hd : N ≤ m*n) :
    VM.Score.programTicks g (D.code h loc k) + 7 ≤ m*2^g*n^12 := by
  simpa only [scanCharge,VM.Score.programTicks,List.sum_ofFn] using
    D.time (k := k) h loc hn hm hd

end Decision

end SuperlinearMcsp.WordBlock.VM.Columns
