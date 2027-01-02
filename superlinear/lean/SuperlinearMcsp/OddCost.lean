/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.OddSort
import SuperlinearMcsp.Wires

/-!
# Cost of the odd-even sorter in the binary wire model

A min or max of two records is charged at c gates. Recursive subcalls
work on disjoint lists of row positions. The two calls are charged in
full and the cost of the last layer includes a charge for the two
unchanged endpoints.
-/

noncomputable section

namespace SuperlinearMcsp.OddEven

open Research.B2 Research.LookupBank Wires

variable {α I : Type} {n h c : ℕ} {E : α → I → ZMod 2}
  {A : Set (Table n)}

def wires (E : α → I → ZMod 2) (x : Bits n → Line h α) :
    Bundle n (Fin (2^h) × I) := fun b p ↦ E (x b p.1) p.2

abbrev Live (A : Set (Table n)) (E : α → I → ZMod 2) (x : Bits n → Line h α) :=
  Ready A (wires E x)

theorem readAt {x : Bits n → Line h α} (hx : Live A E x) (j : Fin (2^h)) :
    Ready A (fun b ↦ E (x b j)) := fun i ↦ hx (j,i)

theorem subset {k : ℕ} {x : Bits n → Line h α} (hx : Live A E x) (f : Fin (2^k) → Fin (2^h)) :
    Live A E (fun b ↦ x b ∘ f) := fun i ↦ hx (f i.1,i.2)

variable [LinearOrder α]

structure Comparator (E : α → I → ZMod 2) (c : ℕ) : Prop where
  lower : ∀ {n : ℕ} {A : Set (Table n)} {x y : Bits n → α},
    Ready A (E ∘ x) → Ready A (E ∘ y) → Cost A (fun b ↦ E (min (x b) (y b))) c
  upper : ∀ {n : ℕ} {A : Set (Table n)} {x y : Bits n → α},
    Ready A (E ∘ x) → Ready A (E ∘ y) → Cost A (fun b ↦ E (max (x b) (y b))) c

theorem Comparator.pair_cost (hc : Comparator E c) (x y : Bits n → Line 0 α)
    (hx : Live A E x) (hy : Live A E y) : Cost A (wires E (fun b ↦ pair (x b) (y b))) (2*c) := by
  have he : 2*c = Fintype.card (Fin (2^1)) * c := by simp
  rw [he]
  apply Cost.parallel
  intro j
  change Cost A (fun b ↦ E (pair (x b) (y b) j)) c
  unfold pair
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte]
    exact hc.lower (readAt hx 0) (readAt hy 0)
  · simp only [hj, ↓reduceIte]
    exact hc.upper (readAt hx 0) (readAt hy 0)

theorem Comparator.finish_cost (hc : Comparator E c) (x y : Bits n → Line h α)
    (hx : Live A E x) (hy : Live A E y) :
    Cost A (wires E (fun b ↦ finish (x b) (y b))) (2^(h+1)*c) := by
  rw [show 2^(h+1)*c = Fintype.card (Fin (2^(h+1))) * c by simp]
  apply Cost.parallel
  intro j
  change Cost A (fun b ↦ E (finish (x b) (y b) j)) c
  unfold finish
  dsimp only
  split
  · split
    · exact hc.upper (readAt hy _) (readAt hx _)
    · exact (readAt hx _).free.mono (Nat.zero_le _)
  · split
    · exact hc.lower (readAt hy _) (readAt hx _)
    · exact (readAt hy _).free.mono (Nat.zero_le _)

def mergeBudget (h c : ℕ) := (h+1)*2^(h+1)*c

theorem Comparator.merge_cost (hc : Comparator E c) (h : ℕ) (x y : Bits n → Line h α)
    (hx : Live A E x) (hy : Live A E y) :
    Cost A (wires E (fun b ↦ merge h (x b) (y b))) (mergeBudget h c) := by
  induction h generalizing A with
  | zero => exact hc.pair_cost _ _ hx hy
  | succ h ih =>
    have hb : mergeBudget (h+1) c =
        mergeBudget h c + (mergeBudget h c + 2^(h+1+1)*c) := by
      unfold mergeBudget
      rw [Nat.add_mul (h+1) 1, Nat.one_mul,Nat.add_mul, pow_succ 2 (h+1),Nat.mul_two,
        Nat.mul_add (h+1),Nat.add_mul ( (h+1) * 2^(h+1))]
      omega
    rw [hb]
    apply (ih (fun b ↦ x b ∘ even) (fun b ↦ y b ∘ even)
      (subset hx _) (subset hy _)).follow
    intro B hB hu
    apply (ih (fun b ↦ x b ∘ odd) (fun b ↦ y b ∘ odd)
      ((subset hx _).more hB) ((subset hy _).more hB)).follow
    intro D hD hv
    exact hc.finish_cost _ _ (hu.more hD) hv


def sortBudget (h c : ℕ) := h^2 * 2^h * c

theorem sufficient (h c : ℕ) :
    sortBudget h c + (sortBudget h c + mergeBudget h c) ≤ sortBudget (h+1) c := by
  have he : h^2 + (h+1) ≤ (h+1)^2 := by
    rw [Nat.pow_two,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega
  unfold sortBudget mergeBudget
  rw [← Nat.add_assoc,← Nat.mul_two,show h^2 * 2^h * c * 2 = h^2 * 2^(h+1) * c by
    rw [pow_succ 2 h]; ac_rfl,← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)

theorem Comparator.sort_cost (hc : Comparator E c) (h : ℕ) (x : Bits n → Line h α)
    (hx : Live A E x) :
    Cost A (wires E (fun b ↦ sort h (x b))) (sortBudget h c) := by
  induction h generalizing A with
  | zero => simpa only [sort,sortBudget,Nat.zero_pow (by decide : 0 < 2),Nat.zero_mul] using hx.free
  | succ h ih =>
    apply Cost.mono _ (sufficient h c)
    apply (ih (fun b ↦ x b ∘ low) (subset hx _)).follow
    intro B hB hu
    apply (ih (fun b ↦ x b ∘ high) ((subset hx _).more hB)).follow
    intro D hD hv
    exact hc.merge_cost _ _ _ (hu.more hD) hv

theorem Comparator.tuple (hc : Comparator E c) (h : ℕ) (x : Bits n → Line h α)
    (hx : Live A E x) :
    Cost A (wires E (fun b ↦ x b ∘ Tuple.sort (x b))) (h^2 * 2^h * c) := by
  simpa only [sort_eq,sortBudget] using hc.sort_cost h x hx

end SuperlinearMcsp.OddEven
