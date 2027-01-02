/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PrivateEnum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Fixed-length records with a partial decoder

A record need not use the whole code space. A failed parse contributes
zero to the sum. All indexing types, including an empty type, are allowed.
-/

noncomputable section

namespace SuperlinearMcsp

open WordRead
open scoped Classical

structure ListCode (X : Type) (n : ℕ) where
  put : X → Bits
  width : ∀ x, (put x).length = n
  unique : Function.Injective put

namespace ListCode

variable {X Y : Type} {n k p : ℕ}

def read (c : ListCode X n) := Function.partialInv c.put

@[simp] theorem read_put (c : ListCode X n) (x : X) : c.read (c.put x) = some x :=
  Function.partialInv_left c.unique x

theorem read_iff (c : ListCode X n) (u : Bits) (x : X) :
    c.read u = some x ↔ c.put x = u := c.unique.isPartialInv x u

def bits (n : ℕ) : ListCode (Fin n → Bool) n :=
  ⟨List.ofFn,fun _ ↦ List.length_ofFn,List.ofFn_injective⟩

def pre (c : ListCode Y n) (f : X → Y) (hf : Function.Injective f) : ListCode X n :=
  ⟨c.put ∘ f,fun x ↦ c.width (f x),c.unique.comp hf⟩

theorem exists_code [Fintype X] (h : Fintype.card X ≤ 2^n) : Nonempty (ListCode X n) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Fin n → Bool) from by
      simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using h)
  exact ⟨(bits n).pre e e.injective⟩

def pair (a : ListCode X n) (b : ListCode Y k) : ListCode (X × Y) (n+k) where
  put x := a.put x.1 ++ b.put x.2
  width x := by rw [List.length_append,a.width,b.width]
  unique := by
    intro x y he
    have hl := congrArg (List.take n) he
    have hr := congrArg (List.drop n) he
    simp only [List.take_left' (a.width _)] at hl
    simp only [List.drop_left' (a.width _)] at hr
    exact Prod.ext (a.unique hl) (b.unique hr)

def vector (a : ListCode X n) (k : ℕ) : ListCode (Fin k → X) (k*n) where
  put x := (List.ofFn (fun i ↦ a.put (x i))).flatten
  width x := by simp [List.length_flatten,List.map_ofFn,Function.comp_def,a.width]
  unique := by
    intro x y he
    have he' : (List.ofFn (fun i ↦ a.put (x i))) = List.ofFn (fun i ↦ a.put (y i)) := by
      have hx := Packet.unpack_flatten (List.ofFn (fun i ↦ a.put (x i))) []
      have hy := Packet.unpack_flatten (List.ofFn (fun i ↦ a.put (y i))) []
      simp only [List.append_nil,List.map_ofFn,Function.comp_def,a.width] at hx hy
      dsimp only at he
      rw [he] at hx
      exact hx.symm.trans hy
    exact funext fun i ↦ a.unique (congrFun (List.ofFn_injective he') i)

theorem weight [Fintype X] (a : ListCode X n) (f : X → ZMod p) :
    Weighted.sumPrivate n (fun u ↦ ((a.read u).map f).getD 0) = ∑ x, f x := by
  choose v hv using fun x ↦ Weighted.to_fn _ (a.width x)
  have he : Function.Injective v := by
    intro x y he
    apply a.unique
    rw [← hv,← hv,he]
  rw [Weighted.bit_sum]
  symm
  apply Fintype.sum_of_injective v he
  · intro y hy
    cases h : a.read (List.ofFn y) with
    | none => rfl
    | some x =>
      have hx := (a.read_iff _ _).mp h
      exact False.elim (hy ⟨x,List.ofFn_injective ((hv x).trans hx)⟩)
  · intro x
    rw [hv,read_put]
    rfl

end ListCode

end SuperlinearMcsp
