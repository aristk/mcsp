/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchRows
import SuperlinearMcsp.Transfer

/-!
# Alphabet growth along the batch recursion

Lists can be reused by all instances in a node. Their *missing* halves
are independent guesses. The alphabet for each child contains only
the five prescribed halves, the incoming alphabet and the short tags.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows

open Finset Subcalls Records Splice Disagreements LookupRows
open scoped Classical

variable {X K W : Type} {m q h : ℕ}

def short (m : ℕ) : Slot m ↪ Fin (2*m+1) where
  toFun i := ⟨key i,by cases i <;> simp only [key] <;> omega⟩
  inj' := by
    intro i j h
    have he : key i = key j := congrArg Fin.val h
    cases i <;> cases j <;> simp only [key] at he <;> try omega
    · exact congrArg Slot.table (Fin.ext (by omega))
    · exact congrArg Slot.ask (Fin.ext (by omega))
    · rfl

theorem slot_card (m : ℕ) : Fintype.card (Slot m) ≤ 2*m+1 := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (short m)

variable [Fintype K]

def Setup.extend (s : Setup X K W m q) (L : Finset (Binary W)) :=
  insert 0 (L ∪ univ.image s.addr ∪ univ.image s.tag ∪
    univ.image fun i : Fin 5 × K ↦ split s.e (s.fixedString i.1) i.2)

theorem Setup.extends_alphabet (s : Setup X K W m q) (L : Finset (Binary W)) :
    s.Includes L (s.extend L) := by
  refine ⟨?_,mem_insert_self ..,?_,?_,?_⟩
  · intro x hx
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_left _ hx)))
  · intro i
    exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ i)))))
  · intro v
    exact mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ v))))
  · intro l i
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ (l,i))))

theorem Setup.extend_size (s : Setup X K W m q) (L : Finset (Binary W))
    (hm : m = 2 * Fintype.card K) (hk : 1 ≤ Fintype.card K) :
    (s.extend L).card ≤ L.card + 12 * Fintype.card K := by
  have bound {I : Type} [Fintype I] (f : I → Binary W) :
      (univ.image f).card ≤ Fintype.card I := card_image_le.trans (card_univ.le)
  unfold extend
  refine (card_insert_le ..).trans ?_
  have h₁ := bound s.addr
  have h₂ := (bound s.tag).trans (slot_card m)
  have h₃ := bound (fun i : Fin 5 × K ↦ split s.e (s.fixedString i.1) i.2)
  rw [Fintype.card_prod, Fintype.card_fin] at h₃
  have ha := card_union_le L (univ.image s.addr)
  have hb := card_union_le (L ∪ univ.image s.addr) (univ.image s.tag)
  have hc := card_union_le (L ∪ univ.image s.addr ∪ univ.image s.tag)
    (univ.image fun i : Fin 5 × K ↦ split s.e (s.fixedString i.1) i.2)
  omega

def cap (h i : ℕ) := 2 ^ (2*h) + i * (12 * 2^h)

theorem cap_succ (h i : ℕ) : cap h (i+1) = cap h i + 12 * 2^h := by
  simp only [cap, Nat.succ_mul, add_assoc]

theorem cap_le (hh : 256 ≤ h) {i : ℕ} (hi : i ≤ Transfer.levels h) :
    cap h i ≤ 2 ^ (5*h) := by
  have room := Transfer.stage_room hh
  have hi' : i ≤ 2^h := le_trans (by omega : i ≤ h) (Nat.lt_two_pow_self.le)
  calc
    cap h i ≤ 2 ^ (2*h) + 2^h * (12 * 2^h) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _
    _ = 13 * 2^(2*h) := by rw [show 2*h = h+h by omega,pow_add]; ring
    _ ≤ 2^4 * 2^(2*h) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 2^(5*h) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end SuperlinearMcsp.BatchRows
