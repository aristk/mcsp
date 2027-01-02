/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramShift

/-! # Conditional selection of finite-control configurations -/

namespace SuperlinearMcsp.ProgramMux

open ParityCost ProgramISA ProgramPins ProgramShift
open Research.B2 Research.WireBuild Research.LookupBank Wires
open scoped Classical

private theorem prepares_congr {U V : Type} {P : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (hf : Prepares P Q f cost)
    (he : ∀ u, f u = g u) : Prepares P Q g cost := by
  intro n A j x hx hA
  obtain ⟨B, hAB, hB, hfg⟩ := hf x hx hA
  have hfun : f ∘ x = g ∘ x := by funext u; exact he (x u)
  exact ⟨B, hAB, hB, hfun ▸ hfg⟩

/-- A Boolean control selects either complete register configuration at cost
three gates per stored bit. -/
theorem config_mux {r c a : ℕ} :
    Prepares ((integer 2 1).pair ((configPorts r c a).pair (configPorts r c a)))
      (configPorts r c a)
      (fun z ↦ if z.1.val.testBit 0 then z.2.2 else z.2.1)
      (3 * c + 3 * r * a) := by
  let P := (integer 2 1).pair ((configPorts r c a).pair (configPorts r c a))
  have hctl : Prepares P (integer 2 1) (fun z ↦ z.1) 0 := by
    exact Prepares.free (fun z ↦ z.1)
  have hcfgL : Prepares P (configPorts r c a) (fun z ↦ z.2.1) 0 := by
    exact Prepares.free (fun z ↦ z.2.1)
  have hcfgR : Prepares P (configPorts r c a) (fun z ↦ z.2.2) 0 := by
    exact Prepares.free (fun z ↦ z.2.2)
  have hpc : Prepares (configPorts r c a) (integer (2 ^ c) c)
      (fun x ↦ x.pc) 0 := by
    apply Prepares.free
    intro n A x hx
    change (integer (2 ^ c) c).live A (fun b ↦ (x b).pc)
    change (configFields r c a).live A (fun b ↦ ((x b).pc, (x b).regs)) at hx
    exact hx.1
  have hpcl := hcfgL.then_do hpc
  have hpcr := hcfgR.then_do hpc
  have hpcInputs := hctl.both (hpcl.both hpcr)
  have hpcOut := hpcInputs.then_do (WordOps.muxWords_prepares c)
  have hpcMux : Prepares P (integer (2 ^ c) c)
      (fun z ↦ if z.1.val.testBit 0 then z.2.2.pc else z.2.1.pc) (3 * c) := by
    have hr : Prepares P (integer (2 ^ c) c)
        (fun z ↦ AccessKeys.field c
          (if z.1.val.testBit 0 then z.2.2.pc.val else z.2.1.pc.val)) (3 * c) := by
      simpa [P, TickCost.digits, Nat.zero_add, Function.comp_def] using hpcOut
    apply prepares_congr hr
    intro z
    by_cases hz : z.1.val.testBit 0
    · apply Fin.ext
      simp [hz, AccessKeys.field]
      exact Nat.mod_eq_of_lt z.2.2.pc.isLt
    · apply Fin.ext
      simp [hz, AccessKeys.field]
      exact Nat.mod_eq_of_lt z.2.1.pc.isLt
  have hreg (i : Fin r) : Prepares P (integer (2 ^ a) a)
      (fun z ↦ if z.1.val.testBit 0 then z.2.2.regs i else z.2.1.regs i) (3 * a) := by
    have hrl := hcfgL.then_do (ProgramOps.register (r := r) (c := c) (a := a) i)
    have hrr := hcfgR.then_do (ProgramOps.register (r := r) (c := c) (a := a) i)
    have hin := hctl.both (hrl.both hrr)
    have hr : Prepares P (integer (2 ^ a) a)
        (fun z ↦ AccessKeys.field a
          (if z.1.val.testBit 0 then (z.2.2.regs i).val else (z.2.1.regs i).val))
        (3 * a) := by
      simpa [P, TickCost.digits, Nat.zero_add, Function.comp_def] using
        hin.then_do (WordOps.muxWords_prepares a)
    apply prepares_congr hr
    intro z
    by_cases hz : z.1.val.testBit 0
    · apply Fin.ext
      simp [hz, AccessKeys.field]
      exact Nat.mod_eq_of_lt (z.2.2.regs i).isLt
    · apply Fin.ext
      simp [hz, AccessKeys.field]
      exact Nat.mod_eq_of_lt (z.2.1.regs i).isLt
  have hregs : Prepares P ((integer (2 ^ a) a).family (Fin r))
      (fun z i ↦ if z.1.val.testBit 0 then z.2.2.regs i else z.2.1.regs i)
      (r * (3 * a)) := by
    simpa [P, Fintype.card_fin] using Prepares.many hreg
  have hfields : Prepares P (configFields r c a)
      (fun z ↦ (if z.1.val.testBit 0 then z.2.2.pc else z.2.1.pc,
        fun i ↦ if z.1.val.testBit 0 then z.2.2.regs i else z.2.1.regs i))
      (3 * c + 3 * r * a) := by
    simpa [P, configFields, Nat.zero_add, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hpcMux.both hregs
  have he : Prepares (configFields r c a) (configPorts r c a)
      (configEquiv r c a) 0 := by
    apply Prepares.free
    intro n A x hx
    change (configFields r c a).live A
      (fun b ↦ ((configEquiv r c a (x b)).pc, (configEquiv r c a (x b)).regs))
    exact hx
  have hout := hfields.then_do he
  have hsem : ∀ z : Fin 2 × (Config r c a × Config r c a),
      configEquiv r c a
        (if z.1.val.testBit 0 then z.2.2.pc else z.2.1.pc,
          fun i ↦ if z.1.val.testBit 0 then z.2.2.regs i else z.2.1.regs i) =
        (if z.1.val.testBit 0 then z.2.2 else z.2.1) := by
    intro z
    by_cases hz : z.1.val.testBit 0 <;> simp [configEquiv, hz]
  have hfinal := prepares_congr hout hsem
  simpa [P, Nat.mul_assoc] using hfinal

end SuperlinearMcsp.ProgramMux
