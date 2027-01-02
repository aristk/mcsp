/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDecision

/-!
# Source counts and instruction budgets for layout testing
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open Fragment

variable {N B b : ℕ} {P : T → Prop} {z : T → Column.Tape S L}

variable {m d e r : ℕ}

theorem scaled_step (hn : 256 ≤ n) (m r : ℕ) :
    256 * (m*n^r) ≤ m*n^(r+1) := by
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left m (promote hn r)

theorem scaled_next (m n r : ℕ) : n * (m*n^r) = m*n^(r+1) := by
  rw [pow_succ',mul_left_comm]

theorem scaled_pos (hn : 256 ≤ n) (hm : 1 ≤ m) (r : ℕ) : 1 ≤ m*n^r :=
  Nat.mul_pos hm (Nat.pow_pos (by omega))

theorem below_scaled (hd : d ≤ m*n) (r : ℕ) :
    d ≤ m*n^(r+1) :=
  hd.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))

theorem scale_mul (hd : d ≤ m*n) (r : ℕ) :
    d*n^r ≤ m*n^(r+1) := by
  refine (Nat.mul_le_mul_right _ hd).trans_eq ?_
  rw [pow_succ',Nat.mul_assoc]

theorem sum_fin {f : Fin N → ℕ} (hf : ∀ i, f i ≤ d) :
    (List.ofFn f).sum ≤ N*d := by
  rw [List.sum_ofFn]
  simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ f d (fun i _ ↦ hf i)

namespace Decision

variable (h : L = g+j) (D : Decision z n N B P) (loc : TestSlot n → ℕ)
    [Fintype S]

theorem costs (hn : 256 ≤ n) (i : Fin n) (side : Bool) (x : Fin N) :
    (D.code h loc k i side x).cost ≤ n^4 :=
  (Sums.cost h (D.parts i side) x).trans (score_bound hn)

theorem one_size (hn : 256 ≤ n) (hm : 1 ≤ m) (hd : N ≤ m*n) (i : Fin n) :
    (VM.Score.comparison (a := a) g (D.code h loc k) i).size ≤ m*n^6 := by
  rw [VM.Score.comparison_size]
  have hc := scale_mul hd 4
  have h₀ := (sum_fin (D.costs (k := k) h loc hn i false)).trans hc
  have h₁ := (sum_fin (D.costs (k := k) h loc hn i true)).trans hc
  have ht := scaled_step hn m 5
  have hx := scaled_pos hn hm 5
  have hy := below_scaled hd 4
  simp only [Nat.reduceAdd] at h₀ h₁ ht hy
  omega

theorem size (hn : 256 ≤ n) (hm : 1 ≤ m) (hd : N ≤ m*n) :
    (D.run h loc k a).size ≤ m*n^8 := by
  change (VM.Score.program (a := a) g (D.code h loc k)).size +
    (user a (last (loc (.inr ())))).size ≤ _
  rw [VM.Score.program_size,user_size,last_size]
  have h₁ := sum_fin (D.one_size (k := k) (a := a) h loc hn hm hd)
  rw [scaled_next] at h₁
  have ht := scaled_step hn m 7
  have hx := scaled_pos hn hm 7
  simp only [Nat.reduceAdd] at ht h₁
  omega

end Decision

end SuperlinearMcsp.WordBlock.VM.Columns
