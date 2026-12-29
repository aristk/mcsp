/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Reorder
import DenseMcsp.ExposeTree
import DenseMcsp.Affine

set_option linter.unusedSectionVars false

/-!
# Reversing one XOR gate (third part of `expose`)

If `k = p ⊕ q` up to complements, then `p` is recomputed from `k` and `q` by a gate of the same
operation and the same price. Reversing every gate on the path from the root of a XOR tree to a
leaf moves the root to the sources and the leaf to the gates without changing the price.
-/

namespace DenseMcsp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reversed instruction: `p` is recomputed from the old gate `k` and its other argument `q`. -/
def swapGate (op : Research.B2.Gate) (k q : ℕ) (s t : Bool) : Instr ι :=
  .gate op (.ref k false) (.ref q (xor s t))

theorem swapGate_cost (op : Research.B2.Gate) (k q : ℕ) (s t : Bool) :
    (swapGate op k q s t : Instr ι).cost = 1 := rfl

theorem swapGate_below {op : Research.B2.Gate} {k q m : ℕ} {s t : Bool}
    (hk : k < m) (hq : q < m) : (swapGate op k q s t : Instr ι).Below m :=
  ⟨hk, hq⟩

/-- If the node `k` is `op (p ⊕ s) (q ⊕ t)` for a XOR-like `op`, the reversed gate returns
the value of `p`. -/
theorem swapGate_eval {op : Research.B2.Gate} (hx : XorOp op) {k p q : ℕ} {s t : Bool}
    {X : ι → Bool} {v : ℕ → Bool}
    (hk : v k = op (xor (v p) s) (xor (v q) t)) :
    (swapGate op k q s t : Instr ι).eval X v = v p := by
  obtain ⟨c, hc⟩ := hx
  rw [hc] at hk
  show op (xor (v k) false) (xor (v q) (xor s t)) = v p
  rw [hc, hk]
  cases v p <;> cases v q <;> cases s <;> cases t <;> cases c <;> rfl

/-- The reversal is symmetric: the same holds for the second argument. -/
theorem swapGate_eval' {op : Research.B2.Gate} (hx : XorOp op) {k p q : ℕ} {s t : Bool}
    {X : ι → Bool} {v : ℕ → Bool}
    (hk : v k = op (xor (v p) s) (xor (v q) t)) :
    (swapGate op k p t s : Instr ι).eval X v = v q := by
  obtain ⟨c, hc⟩ := hx
  rw [hc] at hk
  show op (xor (v k) false) (xor (v p) (xor t s)) = v q
  rw [hc, hk]
  cases v p <;> cases v q <;> cases s <;> cases t <;> cases c <;> rfl

end DenseMcsp
