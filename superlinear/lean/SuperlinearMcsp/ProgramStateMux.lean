/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramMux

/-! # Prepared muxes for transparent finite-register states -/

namespace SuperlinearMcsp.ProgramStateMux

open ParityCost ProgramISA ProgramPins ProgramMux StatePins SlotBits
open Research.B2 Research.WireBuild Research.LookupBank Wires
open scoped Classical

private theorem prepares_congr {U V : Type} {P : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (hf : Prepares P Q f cost)
    (he : ∀ u, f u = g u) : Prepares P Q g cost := by
  intro n A j x hx hA
  obtain ⟨B, hAB, hB, hfg⟩ := hf x hx hA
  have hfun : f ∘ x = g ∘ x := by funext u; exact he (x u)
  exact ⟨B, hAB, hB, hfun ▸ hfg⟩

private def boolWord (x : Bool) : Fin 2 := AccessKeys.field 1 x.toNat
private def wordBool (x : Fin 2) : Bool := x.val.testBit 0

private theorem boolWord_prepares :
    Prepares SlotBits.boolean (integer 2 1) boolWord 0 := by
  apply Prepares.free
  intro n A x hx
  change ∀ i : Fin 1, (fun b ↦ (boolWord (x b)).val.testBit i.val) ∈ A
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change (fun b ↦ (boolWord (x b)).val.testBit 0) ∈ A
  have he : (fun b ↦ (boolWord (x b)).val.testBit 0) = x := by
    funext b
    cases x b <;> rfl
  rw [he]
  exact hx

private theorem wordBool_prepares :
    Prepares (integer 2 1) SlotBits.boolean wordBool 0 := by
  apply Prepares.free
  intro n A x hx
  change (fun b ↦ (x b).val.testBit 0) ∈ A
  exact hx ⟨0, by decide⟩

/-- A Boolean control selects either Boolean input at three gates. -/
theorem bool_mux :
    Prepares ((integer 2 1).pair (SlotBits.boolean.pair SlotBits.boolean))
      SlotBits.boolean
      (fun z ↦ if z.1.val.testBit 0 then z.2.2 else z.2.1) 3 := by
  let P := (integer 2 1).pair (SlotBits.boolean.pair SlotBits.boolean)
  have hc : Prepares P (integer 2 1) (fun z ↦ z.1) 0 :=
    Prepares.free (fun hx ↦ hx.1)
  have hl : Prepares P SlotBits.boolean (fun z ↦ z.2.1) 0 :=
    Prepares.free (fun hx ↦ hx.2.1)
  have hr : Prepares P SlotBits.boolean (fun z ↦ z.2.2) 0 :=
    Prepares.free (fun hx ↦ hx.2.2)
  have hvals : Prepares P ((integer 2 1).pair (integer 2 1))
      (fun z ↦ (boolWord (z.2.1), boolWord (z.2.2))) 0 := by
    simpa [P, Nat.zero_add] using (hl.then_do boolWord_prepares).both
      (hr.then_do boolWord_prepares)
  have hinputs := hc.both hvals
  have hout := hinputs.then_do (WordOps.muxWords_prepares 1)
  have hfinal := hout.then_do wordBool_prepares
  have hsem : ∀ z : Fin 2 × (Bool × Bool),
      wordBool (AccessKeys.field 1
        (if z.1.val.testBit 0 then (boolWord z.2.2).val else (boolWord z.2.1).val)) =
        (if z.1.val.testBit 0 then z.2.2 else z.2.1) := by
    intro z
    cases z.1.val.testBit 0 <;> cases z.2.1 <;> cases z.2.2 <;>
      rfl
  exact prepares_congr (by simpa [P, Function.comp_def] using hfinal) hsem

private theorem state_active_prepares {r c a : ℕ} :
    Prepares (ProgramPins.statePorts r c a) SlotBits.boolean StatePins.active 0 := by
  apply Prepares.free
  intro n A x hx
  change (StatePins.fieldPorts (ProgramPins.configPorts r c a)).live A
    (StatePins.fields (zeroConfig r c a) ∘ x) at hx
  exact hx.1

private theorem state_payload_prepares {r c a : ℕ} :
    Prepares (ProgramPins.statePorts r c a) (ProgramPins.configPorts r c a)
      (StatePins.payload (zeroConfig r c a)) 0 := by
  apply Prepares.free
  intro n A x hx
  change (StatePins.fieldPorts (ProgramPins.configPorts r c a)).live A
    (StatePins.fields (zeroConfig r c a) ∘ x) at hx
  exact hx.2.1

private theorem state_accepted_prepares {r c a : ℕ} :
    Prepares (ProgramPins.statePorts r c a) SlotBits.boolean StatePins.accepted 0 := by
  apply Prepares.free
  intro n A x hx
  change (StatePins.fieldPorts (ProgramPins.configPorts r c a)).live A
    (StatePins.fields (zeroConfig r c a) ∘ x) at hx
  exact hx.2.2

/-- Select either finite-register machine state, including its halt tag and
payload, with three gates per stored state bit and tag. -/
theorem state_mux {r c a : ℕ} :
    Prepares ((integer 2 1).pair
      ((ProgramPins.statePorts r c a).pair (ProgramPins.statePorts r c a)))
      (ProgramPins.statePorts r c a)
      (fun z ↦ if z.1.val.testBit 0 then z.2.2 else z.2.1)
      (3 * c + 3 * r * a + 6) := by
  let SP := ProgramPins.statePorts r c a
  let P := (integer 2 1).pair (SP.pair SP)
  have hc : Prepares P (integer 2 1) (fun z ↦ z.1) 0 :=
    Prepares.free (fun hx ↦ hx.1)
  have hs₁ : Prepares P SP (fun z ↦ z.2.1) 0 :=
    Prepares.free (fun hx ↦ hx.2.1)
  have hs₂ : Prepares P SP (fun z ↦ z.2.2) 0 :=
    Prepares.free (fun hx ↦ hx.2.2)
  have hactive₁ := hs₁.then_do state_active_prepares
  have hactive₂ := hs₂.then_do state_active_prepares
  have hactive : Prepares P SlotBits.boolean
      (fun z ↦ if z.1.val.testBit 0 then StatePins.active z.2.2 else StatePins.active z.2.1) 3 := by
    have h := hc.both (hactive₁.both hactive₂)
    simpa [P, Function.comp_def] using h.then_do bool_mux
  have hpayload₁ := hs₁.then_do state_payload_prepares
  have hpayload₂ := hs₂.then_do state_payload_prepares
  have hpayload : Prepares P (ProgramPins.configPorts r c a)
      (fun z ↦ if z.1.val.testBit 0 then StatePins.payload (zeroConfig r c a) z.2.2
        else StatePins.payload (zeroConfig r c a) z.2.1) (3 * c + 3 * r * a) := by
    have h := hc.both (hpayload₁.both hpayload₂)
    simpa [P, Function.comp_def] using h.then_do (ProgramMux.config_mux (r := r) (c := c) (a := a))
  have haccepted₁ := hs₁.then_do state_accepted_prepares
  have haccepted₂ := hs₂.then_do state_accepted_prepares
  have haccepted : Prepares P SlotBits.boolean
      (fun z ↦ if z.1.val.testBit 0 then StatePins.accepted z.2.2 else
        StatePins.accepted z.2.1) 3 := by
    have h := hc.both (haccepted₁.both haccepted₂)
    simpa [P, Function.comp_def] using h.then_do bool_mux
  have hfields : Prepares P (StatePins.fieldPorts (ProgramPins.configPorts r c a))
      (fun z ↦ (if z.1.val.testBit 0 then StatePins.active z.2.2 else
          StatePins.active z.2.1,
        (if z.1.val.testBit 0 then StatePins.payload (zeroConfig r c a) z.2.2 else
          StatePins.payload (zeroConfig r c a) z.2.1,
          if z.1.val.testBit 0 then StatePins.accepted z.2.2 else
            StatePins.accepted z.2.1)))
      (3 * c + 3 * r * a + 6) := by
    have hfields₀ := hactive.both (hpayload.both haccepted)
    simpa [P, StatePins.fieldPorts, Function.comp_def] using
      hfields₀.mono (by omega :
        3 + ((3 * c + 3 * r * a) + 3) ≤ 3 * c + 3 * r * a + 6)
  have hfieldsEq : ∀ z : Fin 2 ×
      (Execution.State (Config r c a) × Execution.State (Config r c a)),
      (if z.1.val.testBit 0 then StatePins.active z.2.2 else StatePins.active z.2.1,
        (if z.1.val.testBit 0 then StatePins.payload (zeroConfig r c a) z.2.2 else
          StatePins.payload (zeroConfig r c a) z.2.1,
          if z.1.val.testBit 0 then StatePins.accepted z.2.2 else
            StatePins.accepted z.2.1)) =
      StatePins.fields (zeroConfig r c a)
        (if z.1.val.testBit 0 then z.2.2 else z.2.1) := by
    intro z
    by_cases hz : z.1.val.testBit 0 <;>
      simp [hz, StatePins.fields, StatePins.active, StatePins.payload, StatePins.accepted]
  have hfinal := prepares_congr hfields hfieldsEq
  intro n A j x hx hs
  obtain ⟨B, hAB, hB, hout⟩ := hfinal x hx hs
  refine ⟨B, hAB, hB, ?_⟩
  change (StatePins.fieldPorts (ProgramPins.configPorts r c a)).live B
    (StatePins.fields (zeroConfig r c a) ∘
      (fun z ↦ if z.1.val.testBit 0 then z.2.2 else z.2.1) ∘ x)
  exact hout

end SuperlinearMcsp.ProgramStateMux
