/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityBatch

/-!
# A gate-cost recurrence for the exact two-child node

Each row has one private encoding shared by the tests at its parent.
The sums in the two children use separate private bits. The two
conjunction gates above the children are included in the bound.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Subcalls

variable {K V J A U : Type} {n a b : ℕ}

abbrev Scheme (K V J A : Type) := Plan K V J A (ZMod 2)
abbrev Calls (J V : Type) := Fin 8 → Call J V

def BlockCost (P : Ports (Call K V)) (Q : Ports (Calls J V))
    (p : Scheme K V J A) (a : ℕ) :=
  ∃ (k g u v : ℕ) (z : Guess A k), k + (g+1) + u + v + 2 ≤ a ∧
    Computes (P.privateBits k) (z.guarded p.factor) g ∧
    Prepares (P.privateBits k) Q (fun x ↦ p.front x.1 (z.decode x.2)) u ∧
    Prepares (P.privateBits k) Q (fun x ↦ p.rear x.1 (z.decode x.2)) v

theorem node_cost [Fintype A] {P : Ports (Call K V)} {Q : Ports (Calls J V)}
    {p : Scheme K V J A} (hn : 1 ≤ n) (hp : BlockCost P Q p a)
    {g : Grouping U (Fin n)} {e : Prefixes J K}
    (hw : Prepares (Q.family (Fin n)) (P.family U) (child g e) 0)
    {T : (U → Call K V) → ZMod 2} (ht : Computes (P.family U) T b) :
    Computes (P.family (Fin n)) (node p g e T T) (n*a + 2*b) := by
  obtain ⟨k,c,u,v,z,hbound,hscore,hf,hr⟩ := hp
  have ha := Prepares.then_do (Prepares.array (f := p.front) z hf n) hw
  have hb := Prepares.then_do (Prepares.array (f := p.rear) z hr n) hw
  have h := (hscore.factor n).mul ((ht.pre ha).mul (ht.pre hb))
  let F (c : Fin n → Call K V) (w : Fin n → A) :=
    (∏ i, p.factor (c i) (w i)) *
      (T (child g e (fun i ↦ p.front (c i) (w i))) *
       T (child g e (fun i ↦ p.rear (c i) (w i))))
  have he : Computes ((P.family (Fin n)).privateBits (n*k))
      ((z.array n).guarded F)
      (n*(c+1) + ((n*u+0+b) + (n*v+0+b) + 1) + 1) := by
    refine h.congr ?_
    intro x
    simp only [Guess.guarded,Function.comp_apply,F]
    split <;> simp
  have hh := he.guess
  refine (hh.mono (d := n*a + 2*b) ?_).congr ?_
  case refine_2 =>
    intro u
    unfold node
    congr 1
    ext i
    simp
  have hc := Nat.mul_le_mul_left n hbound
  simp only [Nat.mul_add] at hc ⊢
  omega

end SuperlinearMcsp.ParityCost
