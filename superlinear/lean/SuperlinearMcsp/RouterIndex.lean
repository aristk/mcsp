/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RouterPins
import SuperlinearMcsp.FactorPins
import Mathlib.Tactic.FinCases

/-!
# Four banks of little-endian bit positions

The equivalence is independent of every data and address bit. It is
used for both instances of the shift test, including their zero padding.
-/

noncomputable section

namespace SuperlinearMcsp.RouterIndex

open Router ShiftLeg FactorNet ParityCost

variable {H a j : ℕ}

def lane {α : Type} (x y z w : α) : Fin 4 → α :=
  Fin.cases x (Fin.cases y (Fin.cases z (fun _ ↦ w)))

def flat (H : ℕ) : Fin 4 × Word H × Fin H ≃ Fin (inputs H) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

theorem packed_at (s : Instance H) (t : Fin 4) (i : Word H) (k : Fin H) :
    prefixBits (inputs H) (pack s) (flat H (t,i,k)) =
      (lane s.a s.p s.x s.y t i).val.testBit k.val := by
  have he : readBank H ((pack s).drop (width H * t.val)) = lane s.a s.p s.x s.y t := by
    conv =>
      rhs
      rw [← parse_pack s]
    fin_cases t <;> simp [lane, parse, List.drop_drop, Nat.mul_succ] <;> rfl
  rw [← he, RouterPins.pin]
  have hf : (flat H (t,i,k)).val = k.val + H*i.val + width H*t.val := rfl
  simp only [prefixBits, hf, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [Nat.mul_comm H i.val, Nat.add_comm k.val, Nat.add_comm]

def index (a j : ℕ) : Fin 4 × Address a j × Fin (a+j) ≃ Fin (inputs (a+j)) :=
  ((Equiv.refl _).prodCongr ((addr a j).prodCongr (Equiv.refl _))).trans (flat (a+j))

theorem index_bit (s : Instance (a+j)) (t : Fin 4) (i : Address a j) (k : Fin (a+j)) :
    prefixBits (inputs (a+j)) (pack s) (index a j (t,i,k)) =
      (lane s.a s.p s.x s.y t (addr a j i)).val.testBit k.val :=
  packed_at s t (addr a j i) k

def pick (i : Address a j) (k : Fin (a+j)) : Option (Site a j) :=
  if h : k.val < 2^j then some (i,⟨k.val,h⟩) else none

def wiring (q : Fin 4 × Address a j × Fin (a+j)) : Option (Site a j ⊕ Site a j) :=
  let v := pick q.2.1 q.2.2
  lane none none (v.map Sum.inl) (v.map Sum.inr) q.1

theorem pick_sum (hp : 2^j ≤ a+j) (i : Address a j) (g : Site a j → ℕ) :
    (∑ k, (pick i k).elim 0 g) = ∑ t, g (i,t) := by
  let e : Fin (2^j + (a+j-2^j)) ≃ Fin (a+j) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have low (t : Word j) : pick i (e (Fin.castAdd _ t)) = some (i,t) := by
    simp [pick, e, t.isLt]
  have high (t : Fin (a+j-2^j)) : pick i (e (Fin.natAdd _ t)) = none := by
    simp [pick, e]
  simp only [low, high, Option.elim_some, Option.elim_none, Finset.sum_const_zero, add_zero]

theorem once (hp : 2^j ≤ a+j) (g : Site a j ⊕ Site a j → ℕ) :
    (∑ q, (wiring q).elim 0 g) = ∑ u, g u := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have split (t : Site a j ⊕ Site a j → ℕ) (f : Site a j → Site a j ⊕ Site a j) :
      (∑ q : Address a j × Fin (a+j), ((pick q.1 q.2).map f).elim 0 t) =
        ∑ u, t (f u) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun u ↦ t (f u))]
    apply Fintype.sum_congr
    intro i
    rw [← pick_sum hp i (fun u ↦ t (f u))]
    apply Fintype.sum_congr
    intro k
    cases pick i k <;> rfl
  simp only [Fin.sum_univ_succ, wiring, lane, Fin.cases_zero, Fin.cases_succ,
    Option.elim_none, Finset.sum_const_zero, zero_add, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  rw [split, split]

def pins (hp : 2^j ≤ a+j) :
    Pins (Fin (inputs (a+j))) (Site a j ⊕ Site a j) where
  read := wiring ∘ (index a j).symm
  once g := by
    rw [← Equiv.sum_comp (index a j)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact once hp g

end SuperlinearMcsp.RouterIndex
