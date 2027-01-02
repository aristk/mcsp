/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockImage
import SuperlinearMcsp.RecordCode

/-!
# A fixed-length header and a bounded record per base vertex
-/

noncomputable section

namespace SuperlinearMcsp.BlockImage

open FactorNet XorNetwork ShiftLeg Router VerifierGraph VerifierPanel
open scoped Classical

variable {X M E : Type} {ℓ H r m : ℕ}


open WordRead

def sigmaCode {Y : X → Type} {a b : ℕ} (u : ListCode X a) (v : ∀ i, ListCode (Y i) b) :
    ListCode (Σ i, Y i) (a+b) where
  put t := u.put t.1 ++ (v t.1).put t.2
  width t := by rw [List.length_append,u.width,(v t.1).width]
  unique := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hi := congrArg (List.take a) h
    dsimp only at hi
    simp only [List.take_left' (u.width _)] at hi
    obtain rfl := u.unique hi
    have hx := congrArg (List.drop a) h
    dsimp only at hx
    simp only [List.drop_left' (u.width _)] at hx
    exact congrArg (Sigma.mk i) ((v i).unique hx)

def truth : ListCode BundleRules.Table 8 :=
  Classical.choice (ListCode.exists_code (by
    simp only [BundleRules.Table,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card]
    decide))

theorem input_bound (hh : 4 ≤ H) (hi : ℓ ≤ H) :
    Fintype.card (Input ℓ H) ≤ 2 ^ (6*H) := by
  simp only [Input,Fintype.card_sum,Fintype.card_fin]
  calc
    _ ≤ 2^H + 2^H := Nat.add_le_add (hi.trans Nat.lt_two_pow_self.le) (Nat.div_le_self _ _)
    _ = 2^(H+1) := by rw [pow_succ,Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem source_bound (hh : 4 ≤ H) (hi : ℓ ≤ H) (hr : r < 2 ^ (6*H)) :
    Fintype.card (Source (Input ℓ H) ℓ r) ≤ 2 ^ (8*H) := by
  change Fintype.card (Input ℓ H ⊕ Fin r × Word ℓ) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have h : r * 2 ^ ℓ ≤ 2 ^ (7*H) := by
    refine le_trans (Nat.mul_le_mul hr.le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)) ?_
    rw [← pow_add,show 6*H+H = 7*H by omega]
  have ha := (input_bound hh hi).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 6*H ≤ 7*H))
  apply (Nat.add_le_add ha h).trans
  rw [← Nat.mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

abbrev Image (ℓ H m : ℕ) := Σ i : Word (6 * H), Rows (Input ℓ H) ℓ m i.val
def size (H m : ℕ) := 6 * H + m * (8 + 3 * (8 * H + 1))

def code (m : ℕ) (hh : 4 ≤ H) (hi : ℓ ≤ H) : ListCode (Image ℓ H m) (size H m) :=
  sigmaCode (ListCode.word (6*H)) (fun i ↦
    (truth.pair ((Classical.choice (ListCode.exists_code (source_bound hh hi i.isLt))).maybe.vector 3)).vector m)

theorem size_bound (hh : 4 ≤ H) (hm : 1 ≤ m) : size H m ≤ 64 * m * H := by
  have hc : 6 * H ≤ 6*m*H := Nat.mul_le_mul_right _ (by omega)
  have he : 8 + 3 * (8*H+1) ≤ 32*H := by omega
  exact (Nat.add_le_add hc (Nat.mul_le_mul_left m he)).trans (by nlinarith)

end SuperlinearMcsp.BlockImage
