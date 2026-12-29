/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeNorm

set_option linter.unusedSectionVars false

/-!
# Ordering the arguments of a gate (seventeenth part)

The case theorems expect the first argument of a gate to have the smaller number. Swapping the
two arguments of a gate (and its operation) gives an equivalent plan of the same price.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section order

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

/-- A minimal plan has a gate with the arguments in the other order. -/
theorem Minimal.order_gate (hM : Minimal E φ P) {k : ℕ} (hk : k < P.len)
    {op : Research.B2.Gate} {a b : ℕ} {s t : Bool}
    (hn : P.node k = .gate op (.ref a s) (.ref b t)) (hab : a ≠ b) :
    ∃ P' : Plan ι, Minimal E φ P' ∧ P'.price = P.price ∧ P'.len = P.len ∧ P'.out = P.out ∧
      (∀ j, j ≠ k → P'.node j = P.node j) ∧
      (∃ (op' : Research.B2.Gate) (x y : ℕ) (s' t' : Bool),
        P'.node k = .gate op' (.ref x s') (.ref y t') ∧ x < y ∧
        ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ (XorOp op → XorOp op') ∧
          (AndOp op → AndOp op')) ∧
      (∀ c, Frag φ P' E c → Frag φ P E c) := by
  have hB := hM.1.1 k hk
  rw [hn] at hB
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨P, hM, rfl, rfl, rfl, fun _ _ => rfl, ⟨op, a, b, s, t, hn, h, Or.inl ⟨rfl, rfl⟩,
      id, id⟩, fun c hc => hc⟩
  · have hB' : (Instr.gate (ι := ι) (fun p q => op q p) (.ref b t) (.ref a s)).Below k := by
      simpa [Instr.Below] using And.symm hB
    have hid : ∀ X, InCell E X → ∀ w, P.Holds X w →
        w k = (Instr.gate (ι := ι) (fun p q => op q p) (.ref b t) (.ref a s)).eval X w := by
      intro X _ w hw
      rw [hw k hk, hn]; rfl
    have hc := Plan.set_computes_ident hM.1 hM.2.1 hk _ hB' hid
    have hv := Plan.set_valid hM.1 hk hB'
    have hpr : (P.set k (.gate (fun p q => op q p) (.ref b t) (.ref a s))).price = P.price := by
      have := Plan.tot_set Instr.cost P hk (.gate (fun p q => op q p) (.ref b t) (.ref a s))
      rw [Plan.price_eq, Plan.price_eq]
      rw [hn] at this
      simp [Instr.cost] at this
      omega
    have hnp : (P.set k (.gate (fun p q => op q p) (.ref b t) (.ref a s))).nPriv = P.nPriv := by
      have := Plan.tot_set Instr.isPriv P hk (.gate (fun p q => op q p) (.ref b t) (.ref a s))
      unfold Plan.nPriv
      rw [hn] at this
      simp [Instr.isPriv] at this
      omega
    refine ⟨_, hM.of_le hv hc hpr.le hnp.le, hpr, rfl, rfl,
      fun j hj => Plan.set_node_ne _ hj _, ⟨_, b, a, t, s, Plan.set_node_self _ _ _, h,
      Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩, fun c hc' => Frag.of_price_le hpr.le hc'⟩
    · rintro ⟨c0, hc0⟩
      exact ⟨c0, fun p q => by show op q p = _; rw [hc0 q p]; cases p <;> cases q <;> cases c0 <;> rfl⟩
    · rintro ⟨p0, q0, r0, h0⟩
      refine ⟨q0, p0, r0, fun p q => ?_⟩
      show op q p = _
      rw [h0 q p]
      simp [and_comm]

end order

end DenseMcsp
