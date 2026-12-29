/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CodeStep

set_option linter.unusedSectionVars false

/-!
# A cost model for XOR computations

`TreeCost B f c`: the function `f` is a sum of base wires `B` with `c` XOR gates, counted as a
formula (no sharing inside one output). `HasCost E c` builds a map from direct formulas over the
input coordinates, composition and appending a computed block to the input.
-/

namespace DenseMcsp

open Finset

/-- Functions computed by XOR formulas over the base wires `B` with at most `c` gates. -/
inductive TreeCost {α : Type} (B : Set (α → ZMod 2)) : (α → ZMod 2) → ℕ → Prop
  | zero : TreeCost B 0 0
  | base (f : α → ZMod 2) : f ∈ B → TreeCost B f 0
  | add (f g : α → ZMod 2) (c d : ℕ) : TreeCost B f c → TreeCost B g d →
      TreeCost B (f + g) (c + d + 1)

/-- The coordinate wires of a vector of length `a`. -/
def coordB (a : ℕ) : Set ((Fin a → ZMod 2) → ZMod 2) := {f | ∃ i, f = fun x => x i}

theorem treecost_sum {ι α : Type} [DecidableEq ι] {B : Set (α → ZMod 2)} (s : Finset ι)
    (w : ι → α → ZMod 2) (hw : ∀ i ∈ s, TreeCost B (w i) 0) :
    TreeCost B (∑ i ∈ s, w i) s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using TreeCost.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := TreeCost.add _ _ _ _ (hw a (Finset.mem_insert_self a s))
      (ih fun i hi => hw i (Finset.mem_insert_of_mem hi))
    simpa [Nat.add_comm] using this

/-- The transposed form of "append a computed block": `(u, v) ↦ u + H v`. -/
def appendT {a m : ℕ} (H : (Fin m → ZMod 2) → (Fin a → ZMod 2)) :
    (Fin (a + m) → ZMod 2) → (Fin a → ZMod 2) :=
  fun w i => w (Fin.castAdd m i) + H (fun j => w (Fin.natAdd a j)) i

/-- Cost of a map `Fin a → 𝔽₂` to `Fin N → 𝔽₂`: direct formulas, composition, appending a block. -/
inductive HasCost : ∀ {a N : ℕ}, ((Fin a → ZMod 2) → (Fin N → ZMod 2)) → ℕ → Prop
  | direct {a N : ℕ} (E : (Fin a → ZMod 2) → (Fin N → ZMod 2)) (cs : Fin N → ℕ)
      (h : ∀ k, TreeCost (coordB a) (fun x => E x k) (cs k)) : HasCost E (∑ k, cs k)
  | comp {a m N : ℕ} {G : (Fin a → ZMod 2) → (Fin m → ZMod 2)}
      {F : (Fin m → ZMod 2) → (Fin N → ZMod 2)} {c1 c2 : ℕ} :
      HasCost G c1 → HasCost F c2 → HasCost (F ∘ G) (c1 + c2)
  | append {a m : ℕ} {H : (Fin a → ZMod 2) → (Fin m → ZMod 2)} {c : ℕ} :
      HasCost H c → HasCost (fun x => Fin.append x (H x)) c
  | appendT {a m : ℕ} {H : (Fin m → ZMod 2) → (Fin a → ZMod 2)} {c : ℕ} :
      HasCost H c → HasCost (appendT H) (c + a)
  | weaken {a N : ℕ} {E : (Fin a → ZMod 2) → (Fin N → ZMod 2)} {c c' : ℕ} :
      HasCost E c → c ≤ c' → HasCost E c'

section Costs

variable {h : ℕ}

theorem sparse_cost (ρ : Fin (2 * h) → Fin 8 → Fin h) : HasCost (sparseMap ρ) (16 * h) := by
  classical
  let cs : Fin h → ℕ := fun r => (univ.filter fun p : Fin (2 * h) × Fin 8 => ρ p.1 p.2 = r).card
  have hsum : ∑ r, cs r = 16 * h := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (2 * h) × Fin 8)))
      (t := (univ : Finset (Fin h))) (f := fun p => ρ p.1 p.2) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    simp only [cs]
    omega
  have hd := HasCost.direct (sparseMap ρ) cs (fun r => by
    have heq : (fun x : Fin (2 * h) → ZMod 2 => sparseMap ρ x r) =
        ∑ p ∈ univ.filter (fun p : Fin (2 * h) × Fin 8 => ρ p.1 p.2 = r),
          (fun x : Fin (2 * h) → ZMod 2 => x p.1) := by
      funext x
      simp only [sparseMap, mult, Finset.sum_apply]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [heq]
    exact treecost_sum _ _ fun p _ => TreeCost.base _ ⟨p.1, rfl⟩)
  rw [hsum] at hd
  exact hd

theorem mix_cost {L N' : ℕ} (W : Fin N' → Fin (2 ^ 14) → Bool × Fin L) :
    HasCost (fun z : Fin L → ZMod 2 => fun k : Fin N' => mixVal (2 ^ 14) z (W k)) (N' * 2 ^ 14) := by
  classical
  have hd := HasCost.direct (fun z : Fin L → ZMod 2 => fun k : Fin N' => mixVal (2 ^ 14) z (W k))
    (fun _ => 2 ^ 14) (fun k => by
      have heq : (fun z : Fin L → ZMod 2 => mixVal (2 ^ 14) z (W k)) =
          ∑ t : Fin (2 ^ 14), (fun z : Fin L → ZMod 2 =>
            if (W k t).1 then z (W k t).2 else 0) := by
        funext z
        simp [mixVal, Finset.sum_apply]
      rw [heq]
      have := treecost_sum (B := coordB L) (univ : Finset (Fin (2 ^ 14)))
        (fun t => fun z : Fin L → ZMod 2 => if (W k t).1 then z (W k t).2 else 0) (fun t _ => by
          by_cases hb : (W k t).1
          · simp only [hb, ite_true]
            exact TreeCost.base _ ⟨(W k t).2, rfl⟩
          · simp only [hb, Bool.false_eq_true, ite_false]
            exact TreeCost.zero)
      rwa [Finset.card_univ, Fintype.card_fin] at this)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] using hd

theorem stepMap_eq_gen (T Nh N' : ℕ) (ρ : Fin (2 * h) → Fin 8 → Fin h)
    (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2))
    (W : Fin N' → Fin T → Bool × Fin (2 * h + Nh)) :
    (fun x : Fin (2 * h) → ZMod 2 => fun k : Fin N' =>
        mixVal T (Fin.append x (ℰ (sparseMap ρ x))) (W k)) =
      (fun z : Fin (2 * h + Nh) → ZMod 2 => fun k : Fin N' => mixVal T z (W k)) ∘
        (fun x : Fin (2 * h) → ZMod 2 => Fin.append x ((ℰ ∘ sparseMap ρ) x)) := by
  rfl

theorem step_cost (Nh N' : ℕ) (ρ : Fin (2 * h) → Fin 8 → Fin h)
    (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2)) (cℰ : ℕ) (hℰ : HasCost ℰ cℰ)
    (W : Fin N' → Fin (2 ^ 14) → Bool × Fin (2 * h + Nh)) :
    HasCost (stepMap h Nh N' ρ ℰ W) ((16 * h + cℰ) + N' * 2 ^ 14) := by
  have h1 := HasCost.comp (sparse_cost ρ) hℰ
  have h2 := HasCost.append h1
  have h3 := HasCost.comp h2 (mix_cost W)
  have e := stepMap_eq_gen (h := h) (2 ^ 14) Nh N' ρ ℰ W
  unfold stepMap zvec
  rw [e]
  exact h3

end Costs

end DenseMcsp
