/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RouterIndex
import SuperlinearMcsp.TwoScales
import SuperlinearMcsp.WireWords
import SuperlinearMcsp.FactorParity

/-! # Calling the later parity test on live banks of words. -/

noncomputable section

namespace SuperlinearMcsp.RouterPins

open Router ParityCost Research.B2 Research.LookupBank Wires
open scoped Classical

variable {H n cap : ℕ}

theorem packed {A : Set (Table n)} {x : Bits n → Instance H}
    (h : (ports H).live A x) :
    WiresFor A (fun v ↦ prefixBits (inputs H) (pack (x v))) := by
  intro u
  obtain ⟨⟨t,i,j⟩,rfl⟩ := (RouterIndex.flat H).surjective u
  simp only [RouterIndex.packed_at]
  fin_cases t
  · exact ((live_bits (x := fun b ↦ (x b).a i)).mpr (h.a i)) j
  · exact ((live_bits (x := fun b ↦ (x b).p i)).mpr (h.p i)) j
  · exact ((live_bits (x := fun b ↦ (x b).x i)).mpr (h.x i)) j
  · exact ((live_bits (x := fun b ↦ (x b).y i)).mpr (h.y i)) j

theorem apply_test (t : TwoScales.Test H cap) : Computes (ports H)
    (fun s ↦ ∑ z, TestField.trace t.circuit s z) cap := by
  let f (s : Instance H) (z : Bits t.privateBits) :=
    t.circuit.eval (Fin.append (prefixBits (inputs H) (pack s)) z)
  refine ⟨t.privateBits,t.circuit.cost,f,?_,?_,?_⟩
  · have := t.fits
    omega
  · intro s
    refine Eq.trans ?_ (t.exact s).symm
    rw [← t.raw _ (pack_length s)]
    exact (FactorNet.test_eval (ZMod 2) t.circuit (prefixBits _ (pack s))).symm.trans
      (FactorNet.run t.circuit _ (pack_length s))
  · intro n A x z hx hz
    apply copy_circuit t.circuit (fun v ↦ Fin.append (prefixBits _ (pack (x v))) (z v))
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]
      exact packed hx _
    · simp only [Fin.append_right]
      exact hz j

end SuperlinearMcsp.RouterPins
