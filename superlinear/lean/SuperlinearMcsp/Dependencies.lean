/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

/-!
# Backward expansion of short references (§13.3)

A stage supplies all possible sources of a position, including the alternatives of
conditional references. Absolute vertex numbers are used in a plan. At run time a
reference is replaced by its ordinal in a local list. No condition on sharing or
on repeated references is necessary.
-/

namespace SuperlinearMcsp.Dependencies

structure Ref where
  vertex : Nat
  mask : Nat
  deriving DecidableEq, Repr

/-- A fixed list of alternatives for each pair (stage, base position). -/
abbrev Sources := Nat → Nat → List Ref

/-- Compose a path with one more reference. -/
def follow (here edge : Ref) : Ref := ⟨edge.vertex, here.mask ^^^ edge.mask⟩

theorem follow_index (here edge : Ref) (index : Nat) :
    index ^^^ (follow here edge).mask = (index ^^^ here.mask) ^^^ edge.mask := by
  exact (Nat.xor_assoc ..).symm

structure Node where
  stage : Nat
  ref : Ref
  deriving DecidableEq, Repr

/-- Depth-first order, with exactly one record per node of the unfolded tree. -/
def expand (src : Sources) : Nat → Ref → List Node
  | 0, here => [⟨0, here⟩]
  | s + 1, here =>
    ⟨s + 1, here⟩ :: (src s here.vertex).flatMap (fun e ↦ expand src s (follow here e))

/-- Reachability through an arbitrary sequence of locally selected alternatives. -/
inductive Needs (src : Sources) : Nat → Ref → Node → Prop
  | self (s : Nat) (here : Ref) : Needs src s here ⟨s, here⟩
  | step {s : Nat} {here edge : Ref} {node : Node}
      (member : edge ∈ src s here.vertex) (deeper : Needs src s (follow here edge) node) :
      Needs src (s + 1) here node

theorem mem_expand {src : Sources} {s : Nat} {here : Ref} {n : Node} :
    n ∈ expand src s here ↔ Needs src s here n := by
  constructor
  · induction s generalizing here with
    | zero =>
      intro h
      rw [expand, List.mem_singleton] at h
      subst n
      exact .self _ _
    | succ s ih =>
      rw [expand, List.mem_cons, List.mem_flatMap]
      rintro (rfl | ⟨edge, hm, hn⟩)
      · exact .self _ _
      · exact .step hm (ih hn)
  · intro hn
    induction hn with
    | self s here => cases s <;> simp [expand]
    | step hm _ ih =>
      rw [expand, List.mem_cons, List.mem_flatMap]
      exact .inr ⟨_, hm, ih⟩

theorem flatMap_bound {α β : Type} {fn : α → List β} {xs : List α} {n : Nat}
    (h : ∀ x ∈ xs, (fn x).length ≤ n) : (xs.flatMap fn).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy ↦ h y (by simp [hy]))) (h x (by simp))

theorem expand_length {src : Sources} {b : Nat} (branch : ∀ s v, (src s v).length ≤ b)
    (s : Nat) (here : Ref) : (expand src s here).length ≤ (b + 1) ^ s := by
  induction s generalizing here with
  | zero => simp [expand]
  | succ s ih =>
    rw [expand, List.length_cons, Nat.pow_succ, Nat.mul_comm, Nat.succ_mul]
    have hn : 1 ≤ (b + 1) ^ s := Nat.pow_pos (by omega)
    apply Nat.add_le_add _ hn
    exact Nat.le_trans (flatMap_bound (fun e _ ↦ ih (follow here e)))
      (Nat.mul_le_mul_right _ (branch _ _))

/-- Ordinals are sufficient for all uses, even for coincident references. -/
theorem local_index {src : Sources} {b s : Nat} {here : Ref} {n : Node}
    (branch : ∀ u v, (src u v).length ≤ b) (h : Needs src s here n) :
    let nodes := expand src s here
    nodes.idxOf n < (b + 1) ^ s ∧ nodes[nodes.idxOf n]? = some n := by
  have hm := mem_expand.mpr h
  have hi := List.idxOf_lt_length_of_mem hm
  exact ⟨Nat.lt_of_lt_of_le hi (expand_length branch s here),
    (List.getElem?_eq_getElem hi).trans (congrArg some (List.getElem_idxOf hi))⟩

/-- One step chooses among local sources. The full composed XOR mask remains small. -/
theorem mask_bound {src : Sources} {s k : Nat} {here : Ref} {n : Node}
    (small : ∀ u v e, e ∈ src u v → e.mask < 2 ^ k) (init : here.mask < 2 ^ k)
    (h : Needs src s here n) : n.ref.mask < 2 ^ k := by
  induction h with
  | self => exact init
  | step hm _ ih => exact ih (Nat.xor_lt_two_pow init (small _ _ _ hm))

end SuperlinearMcsp.Dependencies
