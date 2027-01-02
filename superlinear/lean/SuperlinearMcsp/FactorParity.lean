/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FactorCircuit
import SuperlinearMcsp.ParityOutput

/-!
# Relating the network contraction to the enumerated parity test

In particular an unused guess is summed on a wire with factor one at
both ends. The construction of FactorCircuit works in odd characteristic
too, where that wire contributes two.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet

open Research.B2 ParityCost Router
open scoped Classical

variable {n r H cap : ℕ}

theorem run (c : Circuit (n+r)) (x : List Bool) (hx : x.length = n) :
    (test (ZMod 2) n r c).eval (prefixBits n x) = TestField.value (Enumeration.run n r c x) := by
  rw [test_eval, Enumeration.run, ← TestField.assignment_sum]
  apply Finset.sum_congr rfl
  intro z _
  have he := (join n r).symm_apply_apply (prefixBits (n+r) (x ++ List.ofFn z))
  rw [read_join x hx z] at he
  change Fin.append (prefixBits n x) z = _ at he
  rw [he]
  rfl

/-- An assignment fixes one bit per internal wire, shared by its two ends. -/
def routerWeight (D : Net (Fin (inputs H)) (ZMod 2)) (s : Instance H) (u : D.E → Bool) :=
  ∏ i, (D.cell i).eval (Sum.elim (prefixBits _ (pack s)) u)

theorem router_exact (c : Circuit (inputs H+r))
    (hf : Enumeration.Exact (inputs H) r c (Router.check H)) :
    ShiftLeg.Exact (routerWeight (test (ZMod 2) (inputs H) r c)) := by
  intro s
  change (test (ZMod 2) (inputs H) r c).eval (prefixBits _ (pack s)) = _
  rw [run c (pack s) (pack_length s), hf _ (pack_length s)]
  rfl

theorem network (h : Enumeration.Feasible (inputs H) cap (Router.check H)) :
    ∃ D : Net (Fin (inputs H)) (ZMod 2),
      D.order ≤ 4*cap+2 ∧ D.width ≤ 5*cap+2 ∧ ShiftLeg.Exact (routerWeight D) := by
  obtain ⟨r,c,hc,hf⟩ := h
  refine ⟨_, ?_, ?_, router_exact c hf⟩
  · rw [test_order]
    omega
  · exact (test_width _ _).trans (by omega)

end SuperlinearMcsp.FactorNet
