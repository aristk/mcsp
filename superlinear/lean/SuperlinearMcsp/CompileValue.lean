/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RoutingValue
import SuperlinearMcsp.TestField
import SuperlinearMcsp.Selection

/-!
# What is needed from a gate implementation of the routing evaluator

A compiler may choose the physical layout. It must handle the fixed
lists, without a correctness hypothesis on those lists. The Boolean
parity test must realize the resulting sum on the primary bits. Its
total budget includes the primary bits, private bits and binary gates.
-/

noncomputable section

namespace SuperlinearMcsp.CompileValue

open Research.B2 BatchRows RoutingValue Transfer Enumeration
open scoped Classical

variable {h w C H : ℕ}

set_option exponentiation.threshold 300

def Realizes (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (R : Circuit (2^h*w + 2^h*w)) (s : Lists h w) (cap : ℕ) :=
  ∃ (r : ℕ) (g : Circuit (Router.inputs (wordBits h)+r)),
    Router.inputs (wordBits h) + r + g.cost ≤ cap ∧
    ∀ x : WordRead.Bits, x.length = Router.inputs (wordBits h) →
      TestField.value (Enumeration.run (Router.inputs (wordBits h)) r g x) =
        RoutingValue.value hh hw s (BinaryRelation.asWeight R) (Router.parse (wordBits h) x)

/-- Costed implementation, separate from the proved specification. -/
def Compiler (C h₀ : ℕ) :=
  ∀ (h w : ℕ), h₀ ≤ h → ∀ (hh : 256 ≤ h) (hw : 2^267*h ≤ w),
    ∃ D : Physical h w, Works D ∧ ∀ R : Circuit (2^h*w + 2^h*w),
      ∀ s : Lists h w, (∀ j, FixedLayout D (s j)) →
        Realizes hh hw R s (C * Transfer.batch h * (R.cost + 2^h*w))

theorem boolean (x y : Bool) (h : TestField.value x = TestField.value y) : x = y := by
  revert h
  cases x <;> cases y <;> decide

theorem feasible {hh : 256 ≤ h} {hw : 2^267*h ≤ w} {cap : ℕ}
    {R : Circuit (2^h*w + 2^h*w)} {s : Lists h w}
    (hc : Realizes hh hw R s cap) (hs : Correct hh hw s (BinaryRelation.asWeight R)) :
    Feasible (Router.inputs (wordBits h)) cap (Router.check (wordBits h)) := by
  obtain ⟨r,g,hsize,he⟩ := hc
  refine ⟨r,g,hsize,?_⟩
  intro x hx
  apply boolean
  rw [he x hx,hs]
  exact if_congr ((Router.check_pack _).trans (Router.check_iff _).symm) rfl rfl

theorem Compiler.transfer {h₀ : ℕ} (hc : Compiler C h₀) (hmin : h₀ ≤ h)
    (hh : 256 ≤ h) (hw : 2^267*h ≤ w) {R : Circuit (2^h*w + 2^h*w)}
    (hr : Claims.Admits (2^h) w R) :
    Feasible (Router.inputs (wordBits h)) (C * Transfer.batch h * (R.cost + 2^h*w))
      (Router.check (wordBits h)) := by
  obtain ⟨D,hd,build⟩ := hc h w hmin hh hw
  obtain ⟨s,hfixed,hs⟩ := BatchRows.batch hd hh hw (BinaryRelation.contains hr)
    (BinaryRelation.size_upper hr) (alphabet_bound hh hw)
  exact feasible (build R s hfixed) (of_batch hh hw
    (hs _ _ (BinaryRelation.supported R) (BinaryRelation.normalized hr)))

def allowance (A H : ℕ) := Router.width H * 2^(H.log2 / (4*A))

def Excludes (A : ℕ) :=
  ∃ M, ∀ H, M ≤ H → ¬Feasible (Router.inputs H) (allowance A H) (Router.check H)

theorem Compiler.sparse {h₀ A : ℕ} (hc : Compiler C h₀) (ha : 0 < A) (he : Excludes A) :
    ∃ N, Claims.Discrete (8*A) N := by
  obtain ⟨M,hm⟩ := he
  refine ⟨max (max h₀ 256) (max M (2^cutoff C A)),?_⟩
  intro h k w hn hk hw R hr
  subst k
  have hh : 256 ≤ h := by omega
  have hlarge := (lengths hh).2.2.1
  have hlog : cutoff C A ≤ (wordBits h).log2 :=
    (Nat.le_log2 (by omega : wordBits h ≠ 0)).mpr (by omega)
  apply le_of_not_gt
  intro small
  have hcost : R.cost + 2^h*w ≤ 2^h*h*2^(h.log2/(8*A)+1) := by
    exact small.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb := route hh ha hlog (le_refl (C * Transfer.batch h * (R.cost + 2^h*w))) hcost
  obtain ⟨r,g,hg,hcheck⟩ := hc.transfer (by omega) hh hw hr
  exact hm (wordBits h) (by omega) ⟨r,g,hg.trans hb,hcheck⟩

end SuperlinearMcsp.CompileValue
