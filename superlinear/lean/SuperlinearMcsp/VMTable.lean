/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMArith
import SuperlinearMcsp.VMImage

/-!
# Compiling a fixed family of lookup tables into one RAM payload
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Tables

open Expr ProgramISA
open scoped Classical

variable {a n base j i m : ℕ} {ro s : Data a} {x : Expr} {ι : Type} [Fintype ι]

def number (t : ι) := (Fintype.equivFin ι t).val
def slot (base n : ℕ) (t : ι) := base + n * number t

def value (n : ℕ) (F : ι → ℕ → ℕ) (i : ℕ) :=
  if h : i / n < Fintype.card ι then F ((Fintype.equivFin ι).symm ⟨i/n,h⟩) (i%n) else 0

def payload (a n : ℕ) (F : ι → ℕ → ℕ) :=
  (List.range (n * Fintype.card ι)).map (fun i ↦ value n F i % 2^a)

theorem length (a n : ℕ) (F : ι → ℕ → ℕ) :
    (payload a n F).length = n * Fintype.card ι := by simp [payload]

theorem bound (a n : ℕ) (F : ι → ℕ → ℕ) :
    ∀ v ∈ payload a n F, v < 2 ^ a := by
  intro v hv
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem numbered (t : ι) : number t < Fintype.card ι := (Fintype.equivFin ι t).isLt

theorem index (t : ι) (hi : i < n) :
    i + n * number t < n * Fintype.card ι := by
  have hh := Nat.mul_le_mul_left n (numbered t)
  rw [Nat.mul_succ] at hh
  omega

theorem value_at (F : ι → ℕ → ℕ) (t : ι) (hi : i < n) :
    value n F (i + n*number t) = F t i := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  have hd : (i + n*number t)/n = number t := by
    rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hi,zero_add]
  have hr : (i+n*number t)%n = i := by simp [Nat.mod_eq_of_lt hi]
  simp only [value,hd,hr,dite_eq_left (numbered t)]
  exact congrArg (fun u ↦ F u i) ((Fintype.equivFin ι).symm_apply_apply t)

structure Loaded (ro : Data a) (base n : ℕ) (F : ι → ℕ → ℕ) : Prop where
  fits : base + n * Fintype.card ι ≤ half a
  bank : Image.Bank ro base (payload a n F)

def lookup (base n : ℕ) (t : ι) (x : Expr) := peek (bin .plus (.const (slot base n t)) x)

theorem lookup_cost (base n : ℕ) (t : ι) (x : Expr) :
    (lookup base n t x).cost = x.cost + 3 := by simp only [lookup,cost];omega

theorem read {F : ι → ℕ → ℕ} (h : Loaded ro base n F) (t : ι)
    (hi : i < n) (hx : Gives ro s x i) (hv : F t i = m) (hm : m < 2^a) :
    Gives ro s (lookup base n t x) m := by
  have hi' := index t hi
  have hpos : slot base n t + i < 2^a := by
    have := h.fits
    have hh : half a ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    unfold slot
    omega
  apply ((Gives.constant ro s (show slot base n t < 2^a by omega)).add hx hpos).input _ hm
  have hh := h.bank (i+n*number t) (by rw [length]; exact hi')
  simp only [payload,List.getElem_map,List.getElem_range,value_at F t hi,hv,Nat.mod_eq_of_lt hm] at hh
  rw [show slot base n t+i = base+(i+n*number t) by unfold slot;omega]
  exact hh

end SuperlinearMcsp.WordBlock.VM.Tables
