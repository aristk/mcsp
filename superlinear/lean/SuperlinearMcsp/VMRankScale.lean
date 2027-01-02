/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMProducts
import SuperlinearMcsp.VMStaged

/-!
# Uniform time, machine words and storage for the ranked product pass
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open WordRead Accounting Forest LaterScale PrimeScale VerifierSize LayoutFit
open Control (Format)
open scoped Classical

variable {H₀ H k d c a : ℕ} {f : Format} {w : Wiring}

theorem work_space (ha : 24 + leafCost d 14 ≤ a) : Work a d := by
  have he : a-2 < localSize a := Nat.lt_two_pow_self
  have hh : half a = 2 * localSize a := by
    unfold half localSize
    rw [show a-1 = (a-2)+1 by omega,pow_succ,mul_comm]
  exact ⟨by omega,by omega⟩

theorem charge (hf : Fits f H k a) (hw : Forest.Ready w f H)
    (rule : Evaluator.Rule) :
    total f H w ≤ 5 + (leafCost f.d 14 + 55) * Timeout.units rule w f H k (U H) := by
  have hh : H/4 ≤ wordWidth k := ((Nat.div_le_self _ _).trans hf.large).trans_eq hf.width.symm
  have hp := (Forest.evaluation rule hf.header hw hh).products
  have hu : RankedLeaves.queries w f H ≤ Timeout.units rule w f H k (U H) := by
    rw [RankedLeaves.queries_eq,Timeout.units,Forest.probes,hp]
    omega
  have hg : w.groups.length ≤ Timeout.units rule w f H k (U H) :=
    le_trans (by rw [RankedLeaves.queries_eq]; exact Nat.le_add_right _ _) hu
  have ht := Nat.mul_le_mul_right (leafCost f.d 14 + 17) hu
  rw [total,show leafCost f.d 14 + 55 = 38 + (leafCost f.d 14 + 17) by omega,
    Nat.add_mul,Nat.mul_comm (leafCost _ _ + 17)]
  omega

structure Scale (H₀ H d c : ℕ) : Prop where
  fits : Fits (format H d) H (wordIndex H) (wordSize H)
  work : Work (wordSize H) d
  time : ∀ w, Size H₀ H d c w → total (format H d) H w ≤ instructionLimit H₀ H / 4

theorem eventual (fixed : FirstScale.Fixed H₀) (c d : ℕ) :
    ∃ M, ∀ H, M ≤ H → Scale H₀ H d c := by
  obtain ⟨N,hN⟩ := LayoutFit.ready c
  obtain ⟨L,hL⟩ := LayoutFit.table d
  obtain ⟨M,hM⟩ := LayoutFit.timed fixed c d 0 (8192*(leafCost d 14+55))
  refine ⟨N+L+M+leafCost d 14+24,?_⟩
  intro H hh
  have ha : 8 * H ≤ wordSize H := (rounded (by omega : 2 ≤ H)).2.1
  have hf : Fits (format H d) H (wordIndex H) (wordSize H) :=
    ⟨(hL H (by omega)).1,rfl,by omega⟩
  refine ⟨hf,work_space (by omega),?_⟩
  intro w hw
  let rule : Evaluator.Rule := ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ false⟩
  have ht := hM H (by omega) w hw rule
  rw [pow_zero,mul_one,mul_assoc] at ht
  have hq : 2^18 ≤ Q H₀ H * 2^H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 18 ≤ H)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  apply (charge hf (hN H (by omega) _ _ _ hw) rule).trans
  change 5 + (leafCost d 14+55)*_ ≤ _
  unfold instructionLimit
  omega

/-- The nonuniform plan and a fixed number of table banks are charged in words. -/
def allowance (H₀ H c : ℕ) := c * (m H₀ H * Y H₀ H * U H + 2^(H/2))

theorem storage (fixed : FirstScale.Fixed H₀) (c : ℕ) :
    ∃ M, ∀ H, M ≤ H → allowance H₀ H c ≤ inputSize H₀ H / wordSize H := by
  obtain ⟨M,hM⟩ := LaterScale.storage fixed (16*c)
  refine ⟨M+2,?_⟩
  intro H hh
  have ha : 8 * H ≤ wordSize H := (rounded (by omega : 2 ≤ H)).2.1
  have hb : wordSize H < 16 * H := (rounded (by omega : 2 ≤ H)).2.2
  apply (Nat.le_div_iff_mul_le (by omega : 0 < wordSize H)).mpr
  apply (Nat.mul_le_mul_left _ hb.le).trans
  apply le_trans _ (hM H (by omega))
  unfold allowance
  apply le_of_eq
  ring

end SuperlinearMcsp.WordBlock.VM.Rank
