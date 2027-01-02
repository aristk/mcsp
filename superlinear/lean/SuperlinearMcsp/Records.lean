/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.PieceDistance

/-!
# Five labels and the bad positions of a fixed instance

The record at j refers to the source named by p(j). The first label
recovers this name. The other four labels give the address, the data
and the two auxiliary word equalities. Swapping the two sides exchanges
the roles of the first two labels.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Disagreements
open scoped Classical

variable {X K W : Type*}

structure Base (X K : Type*) where
  a : K → K
  p : K → K
  data : Pair X
  seed : Pair X

def Base.swap (u : Base X K) : Base X K := ⟨u.p, u.a, u.data.swap, u.seed.swap⟩

@[simp] theorem Base.swap_swap (u : Base X K) : u.swap.swap = u := rfl

def split (e : X ≃ K × W) (x : Cube X) (k : K) : Binary W := fun i ↦ x (e.symm (k, i))

def aligned (e : X ≃ K × W) (p : K → K) (z : Pair X) (j : K) :=
  split e z.1 (p j) = split e z.2 j

def basic (e : X ≃ K × W) (u : Base X K) (j : K) :=
  u.a (u.p j) = j ∧ aligned e u.p u.data j ∧ aligned e u.p u.seed j

def valid (e : X ≃ K × W) (u : Base X K) (z : Pair X) (j : K) :=
  basic e u j ∧ aligned e u.p z j

def bad [Fintype K] (e : X ≃ K × W) (u : Base X K) (z : Pair X) :=
  univ.filter (fun j ↦ ¬ valid e u z j)

def left (e : X ≃ K × W) (addr : K ↪ Binary W) (u : Base X K) (z : Pair X) :
    Labels K (Binary W) :=
  ![addr, addr ∘ u.a, split e u.data.1, split e u.seed.1, split e z.1]

def right (e : X ≃ K × W) (addr : K ↪ Binary W) (u : Base X K) (z : Pair X) :
    Labels K (Binary W) :=
  ![addr ∘ u.p, addr, split e u.data.2, split e u.seed.2, split e z.2]

theorem valid_of_labels (e : X ≃ K × W) (addr : K ↪ Binary W)
    (u : Base X K) (z : Pair X) (q : K → K) (j : K)
    (ha : agrees q (left e addr u z) (right e addr u z) j) : valid e u z j := by
  have he : q j = u.p j := addr.injective (ha 0)
  have he' : u.a (q j) = j := addr.injective (ha 1)
  unfold valid basic aligned
  rw [← he]
  exact ⟨⟨he', ha 2, ha 3⟩, ha 4⟩

def Masks (e : X ≃ K × W) (addr : K ↪ Binary W)
    (τ : Fin 48 → Equiv.Perm W) (code : Code (Binary W) W)
    (u : Base X K) (z : Pair X) (x y : Cube X) : Prop :=
  (x = z.1 ∧ y = z.2) ∨
  (∃ i, x = z.1 ∘ inner e (τ i) ∧ y = z.2 ∘ inner e (τ i)) ∨
  (∃ l r, x = piece e code (left e addr u z l) r ∧ y = piece e code (right e addr u z l) r)

def exchange : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]

theorem swap_labels (e : X ≃ K × W) (addr : K ↪ Binary W)
    (u : Base X K) (z : Pair X) (l : Fin 5) :
    left e addr u.swap z.swap l = right e addr u z (exchange l) ∧
    right e addr u.swap z.swap l = left e addr u z (exchange l) := by
  fin_cases l <;> exact ⟨rfl, rfl⟩

variable {e : X ≃ K × W} {addr : K ↪ Binary W} {τ : Fin 48 → Equiv.Perm W}
  {code : Code (Binary W) W} {u : Base X K} {z : Pair X}

theorem Masks.reverse {x y : Cube X} (h : Masks e addr τ code u.swap z.swap x y) :
    Masks e addr τ code u z y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨l, r, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
  · obtain ⟨hl, hr⟩ := swap_labels e addr u z l
    rw [hl, hr]
    exact Or.inr (Or.inr ⟨exchange l, r, rfl, rfl⟩)

variable [Fintype X] [Fintype K] [Fintype W] [Nonempty K] [Nonempty W]

theorem small_bad (hc : Separates code) (p : K → K)
    (bound : ∀ b c, Masks e addr τ code u z b c →
      (dist (b ∘ outer e p) c : ℝ) ≤ 2 ^ 42 * (delta * Fintype.card X)) :
    2 ^ 22 * (bad e u z).card < Fintype.card K := by
  have hh : bad e u z ⊆ misses p (left e addr u z) (right e addr u z) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, fun he ↦ (mem_filter.mp hj).2
      (valid_of_labels e addr u z p j he)⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hh)) ?_
  exact few hc e (fun l r ↦ bound _ _ (Or.inr (Or.inr ⟨l,r,rfl,rfl⟩)))

end SuperlinearMcsp.Records
