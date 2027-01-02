/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WeightedForest
import SuperlinearMcsp.GroupIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Basic

/-!
# Numbering the packets at a layer

A single enumeration is used at the producing and consuming ports.
The lemmas here relate ordered list traversals to sums over the indexing
types. All copies of a vertex form a contiguous block, so a port address
needs only one static block offset and the XOR-shifted copy index.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

variable {n : ℕ}

def order (n : ℕ) (X : Type) [Fintype X] : Fin n × X ≃ Fin (Fintype.card (Fin n × X)) :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr (Fintype.equivFin X) (Equiv.refl _)).trans <|
      finProdFinEquiv.trans (finCongr (by simp [mul_comm]))

def cells [Fintype X] (f : Fin n × X → Y) : List Y :=
  List.ofFn (f ∘ (order n X).symm)

def number [Fintype X] (x : Fin n × X) := (order n X x).val

theorem number_pair [Fintype X] (i : Fin n) (x : X) :
    number (i,x) = i.val + n * (Fintype.equivFin X x).val := rfl

theorem number_lt [Fintype X] (x : Fin n × X) :
    number x < Fintype.card (Fin n × X) := (order n X x).isLt

@[simp] theorem cells_length [Fintype X] (f : Fin n × X → Y) :
    (cells f).length = Fintype.card (Fin n × X) := List.length_ofFn

theorem mem_cells [Fintype X] {f : Fin n × X → Y} {y : Y} : y ∈ cells f ↔ ∃ x, f x = y := by
  rw [cells,List.mem_ofFn]
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨_,hi⟩,fun ⟨x,hx⟩ ↦ ⟨order n X x,by simp [hx]⟩⟩

theorem get_ofFn {n : ℕ} (f : Fin n → Y) (i : Fin n) (y : Y) :
    (List.ofFn f).getD i.val y = f i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp)]
  simp

@[simp] theorem get_cell [Fintype X] (f : Fin n × X → Y) (x : Fin n × X) (y : Y) :
    (cells f).getD (number x) y = f x := by
  rw [cells,number,get_ofFn]
  simp

theorem map_cells [Fintype X] {Z : Type} (f : Fin n × X → Y) (g : Y → Z) :
    (cells f).map g = cells (fun x ↦ g (f x)) := by
  rw [cells,List.map_ofFn]
  rfl

theorem range_fn (n : ℕ) : List.range' 0 n = List.ofFn (fun i : Fin n ↦ i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem range_cells [Fintype X] (f : ℕ → Y) :
    (List.range' 0 (Fintype.card (Fin n × X))).map f = cells (fun x : Fin n × X ↦ f (number x)) := by
  rw [range_fn,List.map_ofFn,cells]
  apply congrArg List.ofFn
  funext i
  simp [number]

theorem sum_cells [Fintype X] {M : Type} [AddCommMonoid M] (f : Fin n × X → M) :
    (cells f).sum = ∑ x, f x := by
  rw [cells,List.sum_ofFn]
  exact Equiv.sum_comp _ _

theorem prod_cells [Fintype X] {M : Type} [CommMonoid M] (f : Fin n × X → M) :
    (cells f).prod = ∏ x, f x := by
  rw [cells,List.prod_ofFn]
  exact Equiv.prod_comp _ _

theorem sum_flat {l : List X} {f : X → List Y} {t : Y → ℕ} :
    ((l.flatMap f).map t).sum = (l.map (fun x ↦ ((f x).map t).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem count_sum [DecidableEq X] (l : List X) (x : X) :
    l.count x = (l.map (fun y ↦ if y = x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.count_cons,List.map_cons,List.sum_cons,ih,beq_iff_eq,Nat.add_comm]

end SuperlinearMcsp.GraphPackets
