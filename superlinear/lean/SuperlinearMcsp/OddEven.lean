/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Stable
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Batcher's odd-even merging network

A cutoff in a sorted row selects an initial segment. Separating even and
odd indices from each input row splits the cutoff counts into ceilings
and floors. After recursion the two counts differ by at most two.
The last comparison layer restores the initial segment.
-/

namespace SuperlinearMcsp.OddEven

open Finset

abbrev Line (h : ℕ) (α : Type*) := Fin (2^h) → α

variable {α : Type*} [LinearOrder α] {h : ℕ}

def even (j : Fin (2^h)) : Fin (2^(h+1)) :=
  ⟨2*j.val, by rw [pow_succ]; omega⟩
def odd (j : Fin (2^h)) : Fin (2^(h+1)) :=
  ⟨2*j.val+1, by rw [pow_succ]; omega⟩

def half (j : Fin (2^(h+1))) : Fin (2^h) :=
  ⟨j.val/2, by have := pow_succ 2 h; omega⟩

def Cut (x : Line h α) (a : α) (p : ℕ) := ∀ j, x j ≤ a ↔ j.val < p

def finish (x y : Line h α) (j : Fin (2^(h+1))) : α :=
  let k := half j
  if j.val % 2 = 0 then
    if hk : 0 < k.val then max (y ⟨k.val-1,by omega⟩) (x k)
    else x k
  else
    if hk : k.val+1 < 2^h then min (y k) (x ⟨k.val+1,hk⟩)
    else y k

theorem finish_cut {x y : Line h α} {a : α} {p q : ℕ}
    (hx : Cut x a p) (hy : Cut y a q) (hp : p ≤ 2^h)
    (lo : q ≤ p) (hi : p ≤ q+2) :
    Cut (finish x y) a (p+q) := by
  unfold Cut at hx hy
  intro j
  unfold finish
  dsimp only [half]
  split <;> split <;> simp only [max_le_iff,min_le_iff,hx,hy] <;> omega

def pair (x y : Line 0 α) : Line 1 α :=
  fun i ↦ if i.val = 0 then min (x 0) (y 0) else max (x 0) (y 0)

def merge : (h : ℕ) → Line h α → Line h α → Line (h+1) α
  | 0, x, y => pair x y
  | k+1, x, y =>
    finish (merge k (x ∘ even) (y ∘ even)) (merge k (x ∘ odd) (y ∘ odd))

theorem merge_cut (h : ℕ) (a : α) (x y : Line h α) (p q : ℕ)
    (hp : p ≤ 2^h) (hq : q ≤ 2^h) (hx : Cut x a p) (hy : Cut y a q) :
    Cut (merge h x y) a (p+q) := by
  unfold Cut at hx hy
  induction h generalizing p q with
  | zero =>
    intro i
    have : i.val < 2 := i.isLt
    rw [merge,pair]
    simp only [pow_zero] at hp hq
    split <;> simp only [min_le_iff,max_le_iff,hx,hy,Fin.val_zero] <;> omega
  | succ h ih =>
    rw [pow_succ] at hp hq
    have left := ih (x ∘ even) (y ∘ even) ((p+1)/2) ((q+1)/2) (by omega) (by omega)
      (by intro i; simp only [Function.comp_apply,hx,even]; omega)
      (by intro i; simp only [Function.comp_apply,hy,even]; omega)
    have right := ih (x ∘ odd) (y ∘ odd) (p/2) (q/2) (by omega) (by omega)
      (by intro i; simp only [Function.comp_apply,hx,odd]; omega)
      (by intro i; simp only [Function.comp_apply,hy,odd]; omega)
    rw [merge,show p+q = ((p+1)/2+(q+1)/2)+(p/2+q/2) by omega]
    exact finish_cut left right (by rw [pow_succ]; omega) (by omega) (by omega)

end SuperlinearMcsp.OddEven
