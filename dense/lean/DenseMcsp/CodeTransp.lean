/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.TranspCost

set_option linter.unusedSectionVars false

/-!
# Cost of the transposed code
-/

namespace DenseMcsp

open Finset

theorem transp_step_eq (h Nh N' : ℕ) (ρ : Fin (2 * h) → Fin 8 → Fin h)
    (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2)) (hℰ : ∀ x y, ℰ (x + y) = ℰ x + ℰ y)
    (W : Fin N' → Fin (2 ^ 14) → Bool × Fin (2 * h + Nh)) :
    transp (stepMap h Nh N' ρ ℰ W) =
      appendT (transp (sparseMap ρ) ∘ transp ℰ) ∘
        transp (fun z : Fin (2 * h + Nh) → ZMod 2 => fun k : Fin N' => mixVal (2 ^ 14) z (W k)) := by
  have e := stepMap_eq_gen (h := h) (2 ^ 14) Nh N' ρ ℰ W
  have hF : ∀ x y : Fin (2 * h + Nh) → ZMod 2,
      (fun k : Fin N' => mixVal (2 ^ 14) (x + y) (W k)) =
        (fun k : Fin N' => mixVal (2 ^ 14) x (W k)) + (fun k : Fin N' => mixVal (2 ^ 14) y (W k)) :=
    fun x y => by funext k; exact mixVal_add _ x y (W k)
  unfold stepMap zvec
  rw [e]
  funext y
  rw [Function.comp_apply, transp_comp _ _ hF y, transp_append (ℰ ∘ sparseMap ρ)]
  have : transp (ℰ ∘ sparseMap ρ) = transp (sparseMap ρ) ∘ transp ℰ :=
    funext fun w => transp_comp _ _ hℰ w
  rw [this]

theorem transp_step_cost (h Nh N' : ℕ) (ρ : Fin (2 * h) → Fin 8 → Fin h)
    (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2)) (hℰ : ∀ x y, ℰ (x + y) = ℰ x + ℰ y)
    (cT : ℕ) (hT : HasCost (transp ℰ) cT)
    (W : Fin N' → Fin (2 ^ 14) → Bool × Fin (2 * h + Nh)) :
    HasCost (transp (stepMap h Nh N' ρ ℰ W)) (N' * 2 ^ 14 + ((cT + 16 * h) + 2 * h)) := by
  rw [transp_step_eq h Nh N' ρ ℰ hℰ W]
  exact HasCost.comp (transp_mix_cost W)
    (HasCost.appendT (HasCost.comp hT (transp_sparse_cost ρ)))

/-- The code with the cost of the map and of its transpose. -/
def CodeAtT (a : ℕ) : Prop :=
  ∃ N : ℕ, N = 64 * a ∧ ∃ E : (Fin a → ZMod 2) → (Fin N → ZMod 2), IsCode a N E ∧
    (∀ x y, E (x + y) = E x + E y) ∧
    (∃ c : ℕ, HasCost E c ∧ c ≤ (16 + 2 ^ 21) * a) ∧
    ∃ cT : ℕ, HasCost (transp E) cT ∧ cT ≤ (18 + 2 ^ 21) * a

theorem codeAtT_one : CodeAtT 1 := by
  have hd : HasCost (transp (fun x : Fin 1 → ZMod 2 => fun _ : Fin 64 => x 0)) 64 := by
    have := HasCost.direct (transp (fun x : Fin 1 → ZMod 2 => fun _ : Fin 64 => x 0))
      (fun _ => 64) (fun i => by
        have heq : (fun y : Fin 64 → ZMod 2 =>
            transp (fun x : Fin 1 → ZMod 2 => fun _ : Fin 64 => x 0) y i) =
            ∑ k : Fin 64, (fun y : Fin 64 → ZMod 2 => y k) := by
          funext y
          have hi : i = 0 := Subsingleton.elim _ _
          subst hi
          simp [transp, Finset.sum_apply]
        rw [heq]
        have := treecost_sum (B := coordB 64) (univ : Finset (Fin 64))
          (fun k => fun y : Fin 64 → ZMod 2 => y k) (fun k _ => TreeCost.base _ ⟨k, rfl⟩)
        simpa using this)
    simpa using this
  refine ⟨64, rfl, fun x _ => x 0, isCode_repeat, fun x y => by funext k; simp, ⟨0, ?_, by omega⟩,
    64, hd, by omega⟩
  have := HasCost.direct (fun x : Fin 1 → ZMod 2 => fun _ : Fin 64 => x 0) (fun _ => 0)
    (fun k => TreeCost.base _ ⟨0, rfl⟩)
  simpa using this

theorem codeAtT_double (h : ℕ) (hh : 1 ≤ h) (hc : CodeAtT h) : CodeAtT (2 * h) := by
  obtain ⟨Nh, hNh, ℰ, hℰ, hadd, ⟨c, hcost, hcle⟩, cT, hT, hTle⟩ := hc
  obtain ⟨ρ, W, hcode⟩ := code_step h Nh (128 * h) ℰ hℰ hh hNh rfl
  refine ⟨128 * h, by ring, stepMap h Nh (128 * h) ρ ℰ W, hcode,
    stepMap_add h Nh (128 * h) ρ ℰ hadd W,
    ⟨_, step_cost Nh (128 * h) ρ ℰ c hcost W, ?_⟩,
    _, transp_step_cost h Nh (128 * h) ρ ℰ hadd cT hT W, ?_⟩
  · have : 128 * h * 2 ^ 14 = 2 ^ 21 * h := by ring
    nlinarith
  · have : 128 * h * 2 ^ 14 = 2 ^ 21 * h := by ring
    nlinarith

theorem codeAtT_pow (k : ℕ) : CodeAtT (2 ^ k) := by
  induction k with
  | zero => simpa using codeAtT_one
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have := codeAtT_double (2 ^ k) h1 ih
    rwa [← pow_succ'] at this

end DenseMcsp
