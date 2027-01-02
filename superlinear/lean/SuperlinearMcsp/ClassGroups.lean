/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassWindow

/-!
# A shared bank of signed lookups for the lists and filler
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open ColumnLayout (address redirect columns)
open scoped Classical

variable {h a d r w F A B L U t v : ℕ}

def column (h r : ℕ) (x : Bits (h+r)) := (grid h r x).2.val

abbrev Choice (d L U A B : ℕ) :=
  (Fin A × (Fin L → Tag d × Bool)) ⊕ (Fin B × (Fin U → Tag d))

theorem choice_card (hL : (2^d+1)*L ≤ v) (hU : 2^d*U ≤ v) :
    Fintype.card (Choice d L U A B) ≤ (A+B)*2^v := by
  rw [Nat.add_mul A B]
  simp only [Choice,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,← pow_succ,← pow_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hL))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hU))

namespace Book

variable (C : Book h a d r)

def listGroup (w start : ℕ) (f : Fin L → Tag d × Bool) : Table (h+r) :=
  let len := min L (w-start)
  let left := window (column h r) start len (min_le_left _ _) (fun i ↦ C.bit (f i).1)
  let right := window (column h r) (w+start) len (min_le_left _ _)
    (fun i x ↦ C.bit (f i).1 x ^^ (f i).2)
  fun x ↦ left x || right x

def fillGroup (w start : ℕ) (f : Fin U → Tag d) : Table (h+r) :=
  window (column h r) (w+w+start) U le_rfl (fun i ↦ C.bit (f i))

def output (w : ℕ) : Choice d L U A B → Table (h+r)
  | .inl (j,f) => C.listGroup w (j.val*L) f
  | .inr (j,f) => C.fillGroup w (j.val*U) f

theorem output_ready (hi : Intervals (fun f ↦ (f,0) ∈ pins (h+r)) (column h r) t)
    (ht : t ≤ r) (hl : 0 < L) (hl' : L ≤ 2^t) (hu : 0 < U) (hu' : U ≤ 2^t)
    (w : ℕ) (ch : Choice d L U A B) :
    Ready (fun f ↦ (f,0) ∈ pins (h+r)) (C.output w ch) (t+6) := by
  let col := fun x j ↦ ColumnCircuit.cols h r j x
  have hc : Mux.Inputs (fun f ↦ (f,0) ∈ pins (h+r)) col :=
    fun i ↦ mem_pins (Fin.natAdd h i)
  rcases ch with ⟨j,f⟩|⟨j,f⟩
  · exact (window_ready col hc ht hi _ _ _ hl hl' _ (fun i ↦ C.pin (f i).1)).boolOr
      (window_ready col hc ht hi _ _ _ hl hl' _
        (fun i ↦ literal_flip (C.pin (f i).1) (f i).2))
  · exact (window_ready col hc ht hi _ _ le_rfl hu hu' _ (fun i ↦ C.pin (f i))).mono (by omega)

def owner (π : Equiv.Perm (Fin (2^a))) (w : ℕ) (x : Bits (h+r)) :=
  let s := (C.rows (grid h r x).1).1
  if redirect w (column h r x) then π s else s

def entry (data : Fin (columns (2^h) w F) → Fin (2^h) → Bool)
    (s : Fin (2^a)) (j : ℕ) : Tag d :=
  fun z ↦ padded data (C.rows.symm (s,z)) j

variable (π : Equiv.Perm (Fin (2^a)))
  (data : Fin (columns (2^h) w F) → Fin (2^h) → Bool)

theorem read_entry (x : Bits (h+r)) (s : Fin (2^a)) (hs : C.owner π w x = s) :
    lookup r (w := w) (F := F) (perm C.rows π) data x =
      C.entry (w := w) (F := F) data s (address w (column h r x)) (C.rows (grid h r x).1).2 := by
  subst s
  have he := perm_apply C.rows π (grid h r x).1
  by_cases hx : redirect w (grid h r x).2.val
  · have eq := congrArg C.rows.symm he
    rw [Equiv.symm_apply_apply] at eq
    simp [lookup,owner,entry,column,hx,← eq,padded,ColumnLayout.read]
  · simp [lookup,owner,entry,column,hx,padded,ColumnLayout.read]

end Book

end SuperlinearMcsp.RowClass
