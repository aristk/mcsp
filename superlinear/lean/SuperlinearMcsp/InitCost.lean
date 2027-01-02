/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.TickCost

/-! # Wiring initialized memory cells, dummy records and the concatenated block. -/

noncomputable section

namespace SuperlinearMcsp.TickCost

open Execution ChoiceTape BoundedRam AccessKeys AccessPins ParityCost
open ScheduledRam Initialization Memory
open Research.B2 Research.LookupBank Wires

variable {I σ : Type} {a b k n q c : ℕ}

theorem init_get (x : Fin n → Bool) (start : ℕ) (j : Fin n) :
    (init start (List.ofFn x))[j.val]'(by simp [init_length]) =
      (⟨start+j.val,0,0,(x j).toNat⟩ : Access) := by
  induction n generalizing start with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [List.ofFn_succ,init]
    · simp only [List.ofFn_succ,init,Fin.val_succ,List.getElem_cons_succ]
      rw [ih (fun l ↦ x l.succ) (start+1) i]
      simp only [Nat.add_assoc,Nat.add_comm 1 i.val]

theorem row_left (u v : List Access) (hu : u.length = n) (hv : v.length = q) (i : Fin n) :
    asRow (n+q) b (u++v) (by simp [hu,hv]) (i.castAdd q) = asRow n b u hu i := by
  simp only [asRow,List.get_eq_getElem,Fin.val_cast,Fin.val_castAdd,
    List.getElem_append_left (show i.val < u.length by rw [hu]; exact i.isLt)]

theorem row_right (u v : List Access) (hu : u.length = n) (hv : v.length = q) (i : Fin q) :
    asRow (n+q) b (u++v) (by simp [hu,hv]) (Fin.natAdd n i) = asRow q b v hv i := by
  simp only [asRow,List.get_eq_getElem,Fin.val_cast,Fin.val_natAdd,
    List.getElem_append_right (show u.length ≤ n+i.val by omega),hu,Nat.add_sub_cancel_left]

theorem concat_live {A : Set (Table k)} {u v : Bits k → List Access}
    (hu : ∀ i, (u i).length = n) (hv : ∀ i, (v i).length = q)
    (hx : (entries a n).live A (fun i ↦ asRow n (a+1) (u i) (hu i)))
    (hy : (entries a q).live A (fun i ↦ asRow q (a+1) (v i) (hv i))) :
    (entries a (n+q)).live A
      (fun i ↦ asRow (n+q) (a+1) (u i ++ v i) (by simp [hu,hv])) := by
  intro j
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
  · simp only [row_left _ _ (hu _) (hv _)]
    exact hx l
  · simp only [row_right _ _ (hu _) (hv _)]
    exact hy l

def fresh (a : ℕ) (start : ℕ) (x : Bits n) :=
  asRow n (a+1) (init start (List.ofFn x)) (by simp [init_length])

theorem fresh_at (start : ℕ) (x : Bits n) (j : Fin n) :
    fresh a start x j =
      AccessKeys.pack (a+1) ⟨start+j.val,0,0,(x j).toNat⟩ := by
  simp only [fresh,asRow,List.get_eq_getElem,Fin.val_cast,init_get]

theorem bit_at (b : Bool) (j : Fin (a+1)) :
    (field (a+1) b.toNat).val.testBit j.val = if j.val = 0 then b else false := by
  have hh : b.toNat < 2^(a+1) := by
    have := Nat.one_lt_two_pow (Nat.succ_ne_zero a)
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  simp only [field,Nat.mod_eq_of_lt hh]
  by_cases hj : j.val = 0
  · cases b <;> simp [hj]
  · have := Nat.one_lt_two_pow hj
    rw [ite_eq_right hj]
    apply Nat.testBit_lt_two_pow
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

def Addresses (R : Ports I) (a n c : ℕ) (base : I → ℕ) :=
  Prepares R ((integer (2^(a+1)) (a+1)).family (Fin n))
    (fun i j ↦ field (a+1) (base i+j.val)) c

theorem initial_cost {R : Ports I} {base : I → ℕ} (h : Addresses R a n c base) :
    Prepares (R.pair (wires n)) (entries a n) (fun u ↦ fresh a (base u.1) u.2) c := by
  let Q := (integer (2^(a+1)) (a+1)).family (Fin n)
  have he : Prepares (R.pair (wires n)) R Prod.fst 0 := Prepares.free (fun hx ↦ hx.1)
  have ha := Prepares.prior h he
  let f (z : (I × Bits n) × (Fin n → Router.Word (a+1))) : Fin n → Key (a+1) :=
    fun j ↦ toLex (z.2 j,toLex (field _ 0,toLex (field _ 0,field _ (z.1.2 j).toNat)))
  have hb : Prepares ((R.pair (wires n)).pair Q) (entries a n) f 0 := by
    apply Prepares.fixed
    intro k A x hc hx j
    refine ⟨hx.2 j,fixed_word hc (field _ 0),fixed_word hc (field _ 0),?_⟩
    intro l
    change (fun v ↦ (field (a+1) ((x v).1.2 j).toNat).val.testBit l.val) ∈ A
    simp only [bit_at]
    by_cases h : l.val = 0
    · simp only [h,↓reduceIte]
      exact hx.1.2 j
    · simp only [h,↓reduceIte]
      exact hc false
  convert ha.keep.after hb using 1
  funext u j
  exact fresh_at _ _ _

end SuperlinearMcsp.TickCost
