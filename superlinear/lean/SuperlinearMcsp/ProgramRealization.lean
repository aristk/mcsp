/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramMachine
import SuperlinearMcsp.ProgramShift
import SuperlinearMcsp.ProgramStateMux
import SuperlinearMcsp.ProgramTablePrepared
import SuperlinearMcsp.BlockDiagonal

/-!
# Realizing every fixed-control word program as a bounded verifier machine

For a fixed register count `r` and program-counter width `c`, every `Program r c a`
is compiled into a step circuit of size `O_{r,c}(a log a)` by preparing each of the
`2^c` instruction entries and multiplexing on the current program counter and active
tag. This discharges `WordBlock.Realization` with linear log-rate (`k = 1`).
-/

noncomputable section

namespace SuperlinearMcsp.ProgramRealization

open ParityCost ProgramISA ProgramPins ProgramMachine ProgramStateMux
open ProgramTable TickCost VerifierGraph StatePins
open Research.B2 Research.WireBuild Research.LookupBank Wires
open scoped Classical

variable {r c a : ℕ}

private abbrev StepInput (r c a : ℕ) :=
  Execution.State (Config r c a) × TickCost.Words a

private abbrev stepInputPorts (r c a : ℕ) : Ports (StepInput r c a) :=
  (statePorts r c a).pair (TickCost.draw a)

private theorem prepares_congr {U V : Type} {P : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (hf : Prepares P Q f cost)
    (he : ∀ u, f u = g u) : Prepares P Q g cost := by
  intro n A j x hx hs
  obtain ⟨B, hAB, hB, hout⟩ := hf x hx hs
  have hfun : f ∘ x = g ∘ x := by funext u; exact he (x u)
  exact ⟨B, hAB, hB, hfun ▸ hout⟩

private def boolWord (b : Bool) : Fin 2 := AccessKeys.field 1 b.toNat

private theorem boolWord_testBit (b : Bool) : (boolWord b).val.testBit 0 = b := by
  cases b <;> rfl

private theorem boolWord_prepares :
    Prepares SlotBits.boolean (integer 2 1) boolWord 0 := by
  apply Prepares.free
  intro n A x hx i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  have he : (fun b ↦ (boolWord (x b)).val.testBit 0) = x := by
    funext b
    exact boolWord_testBit (x b)
  change (fun b ↦ (boolWord (x b)).val.testBit 0) ∈ A
  rw [he]
  exact hx

private def isZeroWord (a : ℕ) (x : Fin (2 ^ a)) : Fin 2 :=
  boolWord (decide (x.val = 0))

private theorem isZeroWord_testBit (a : ℕ) (x : Fin (2 ^ a)) :
    (isZeroWord a x).val.testBit 0 = decide (x.val = 0) :=
  boolWord_testBit _

private theorem fin2_eq_boolWord (w : Fin 2) : w = boolWord (w.val.testBit 0) := by
  fin_cases w <;> rfl

private theorem isZeroWord_prepares (a : ℕ) :
    Prepares (integer (2 ^ a) a) (integer 2 1) (isZeroWord a) (2 * a) := by
  refine prepares_congr (ProgramShift.zeroFlag_prepares a) (fun x ↦ ?_)
  exact (fin2_eq_boolWord _).trans (by rw [ProgramShift.zeroFlag_testBit]; rfl)

private def zeroExtend (a : ℕ) (x : Fin (2 ^ a)) : Fin (2 ^ (a + 1)) :=
  AccessKeys.field (a + 1) x.val

private theorem zeroExtend_val (a : ℕ) (x : Fin (2 ^ a)) :
    (zeroExtend a x).val = x.val := by
  have hlt : x.val < 2 ^ (a + 1) := lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.mod_eq_of_lt hlt

private theorem zeroExtend_prepares (a : ℕ) :
    Prepares (integer (2 ^ a) a) (integer (2 ^ (a + 1)) (a + 1)) (zeroExtend a) 0 := by
  apply Prepares.fixed
  intro n A x hc hx i
  change (fun b ↦ (zeroExtend a (x b)).val.testBit i.val) ∈ A
  by_cases hi : i.val < a
  · have he : (fun b ↦ (zeroExtend a (x b)).val.testBit i.val) =
        (fun b ↦ (x b).val.testBit i.val) := by
      funext b
      rw [zeroExtend_val]
    rw [he]
    exact hx ⟨i.val, hi⟩
  · have hia : i.val = a := by omega
    have he : (fun b ↦ (zeroExtend a (x b)).val.testBit i.val) = (fun _ ↦ false) := by
      funext b
      rw [zeroExtend_val, hia]
      exact Nat.testBit_lt_two_pow (x b).isLt
    rw [he]
    exact hc false

private theorem constWord_prepares {U : Type} {P : Ports U} (w : ℕ) (v : Fin (2 ^ w)) :
    Prepares P (integer (2 ^ w) w) (fun _ ↦ v) 0 := by
  apply Prepares.fixed
  intro n A x hc _ i
  exact hc (v.val.testBit i.val)

private theorem constBool_prepares {U : Type} {P : Ports U} (b : Bool) :
    Prepares P SlotBits.boolean (fun _ ↦ b) 0 := by
  apply Prepares.fixed
  intro n A x hc _
  exact hc b

private theorem constState_prepares {U : Type} {P : Ports U} (s : Execution.State (Config r c a)) :
    Prepares P (statePorts r c a) (fun _ ↦ s) 0 := by
  apply Prepares.fixed
  intro n A x hc _
  refine ⟨hc (StatePins.active s), ?_, hc (StatePins.accepted s)⟩
  refine ⟨fun i ↦ hc ((StatePins.payload (zeroConfig r c a) s).pc.val.testBit i.val),
    fun j i ↦ hc (((StatePins.payload (zeroConfig r c a) s).regs j).val.testBit i.val)⟩

private theorem liveOfConfig_prepares :
    Prepares (configPorts r c a) (statePorts r c a) Execution.State.live 0 := by
  apply Prepares.fixed
  intro n A x hc hx
  refine ⟨hc true, hx, hc false⟩

private theorem inActive_prepares :
    Prepares (stepInputPorts r c a) SlotBits.boolean (fun u ↦ StatePins.active u.1) 0 :=
  Prepares.free (fun hx ↦ hx.1.1)

private theorem inPayload_prepares :
    Prepares (stepInputPorts r c a) (configPorts r c a)
      (fun u ↦ StatePins.payload (zeroConfig r c a) u.1) 0 :=
  Prepares.free (fun hx ↦ hx.1.2.1)

private theorem inAccepted_prepares :
    Prepares (stepInputPorts r c a) SlotBits.boolean (fun u ↦ StatePins.accepted u.1) 0 :=
  Prepares.free (fun hx ↦ hx.1.2.2)

private theorem inPC_prepares :
    Prepares (stepInputPorts r c a) (integer (2 ^ c) c)
      (fun u ↦ (StatePins.payload (zeroConfig r c a) u.1).pc) 0 :=
  Prepares.free (fun hx ↦ hx.1.2.1.1)

private theorem inChoice_prepares :
    Prepares (stepInputPorts r c a) (integer (2 ^ a) a) (fun u ↦ u.2.1) 0 :=
  Prepares.free (fun hx ↦ hx.2.1)

private theorem inOldVal_prepares :
    Prepares (stepInputPorts r c a) (integer (2 ^ (a + 1)) (a + 1)) (fun u ↦ u.2.2) 0 :=
  Prepares.free (fun hx ↦ hx.2.2)

private theorem inZeroFlag_prepares :
    Prepares (stepInputPorts r c a) (integer 2 1) (fun u ↦ isZeroWord a u.2.1) (2 * a) := by
  simpa [Nat.zero_add, Function.comp_def] using
    (inChoice_prepares (r := r) (c := c) (a := a)).then_do (isZeroWord_prepares a)

private theorem writeFromInput_prepares (dst : Fin r) (target : Fin (2 ^ c))
    {f : StepInput r c a → Fin (2 ^ a)} {cost : ℕ}
    (hf : Prepares (stepInputPorts r c a) (integer (2 ^ a) a) f cost) :
    Prepares (stepInputPorts r c a) (configPorts r c a)
      (fun u ↦ (StatePins.payload (zeroConfig r c a) u.1).write dst (f u) target) (r * cost) := by
  have hpc : Prepares (stepInputPorts r c a) (integer (2 ^ c) c) (fun _ ↦ target) 0 :=
    constWord_prepares c target
  have hreg_i (i : Fin r) :
      Prepares (stepInputPorts r c a) (integer (2 ^ a) a)
        (fun u ↦ Function.update (StatePins.payload (zeroConfig r c a) u.1).regs dst (f u) i)
        cost := by
    by_cases hi : i = dst
    · subst i
      exact prepares_congr hf (fun u ↦ by simp)
    · have hr : Prepares (stepInputPorts r c a) (integer (2 ^ a) a)
          (fun u ↦ (StatePins.payload (zeroConfig r c a) u.1).regs i) 0 :=
        (inPayload_prepares (r := r) (c := c) (a := a)).then_do (ProgramOps.register i)
      exact prepares_congr (hr.mono (Nat.zero_le cost)) (fun u ↦ by simp [Function.update, hi])
  have hregs : Prepares (stepInputPorts r c a) ((integer (2 ^ a) a).family (Fin r))
      (fun u ↦ Function.update (StatePins.payload (zeroConfig r c a) u.1).regs dst (f u))
      (r * cost) := by
    simpa [Fintype.card_fin] using Prepares.many hreg_i
  have hfields : Prepares (stepInputPorts r c a) (configFields r c a)
      (fun u ↦ (target, Function.update (StatePins.payload (zeroConfig r c a) u.1).regs dst (f u)))
      (r * cost) := by
    simpa [configFields, Nat.zero_add] using hpc.both hregs
  have hrewire : Prepares (configFields r c a) (configPorts r c a) (configEquiv r c a) 0 := by
    apply Prepares.free
    intro n A x hx
    exact hx
  exact prepares_congr (hfields.then_do hrewire) (fun _ ↦ rfl)

private theorem guardState_prepares {f : StepInput r c a → Execution.State (Config r c a)}
    {cost : ℕ} (hf : Prepares (stepInputPorts r c a) (statePorts r c a) f cost) :
    Prepares (stepInputPorts r c a) (statePorts r c a)
      (fun u ↦ if u.2.1.val = 0 then f u else .halt false)
      (2 * a + cost + (3 * c + 3 * r * a + 6)) := by
  have hctl := inZeroFlag_prepares (r := r) (c := c) (a := a)
  have hfalse : Prepares (stepInputPorts r c a) (statePorts r c a) (fun _ ↦ .halt false) 0 :=
    constState_prepares (.halt false)
  have hpair := hfalse.both hf
  have hin := hctl.both hpair
  have hmux := hin.then_do (ProgramStateMux.state_mux (r := r) (c := c) (a := a))
  have hsem : ∀ u : StepInput r c a,
      (if (isZeroWord a u.2.1).val.testBit 0 then f u else .halt false) =
        (if u.2.1.val = 0 then f u else .halt false) := by
    intro u
    rw [isZeroWord_testBit]
    by_cases hz : u.2.1.val = 0 <;> simp [hz]
  exact prepares_congr (by simpa [Function.comp_def, Nat.zero_add, Nat.add_assoc] using hmux) hsem

private theorem guardWord_prepares {f : StepInput r c a → Fin (2 ^ (a + 1))} {cost : ℕ}
    (vfalse : Fin (2 ^ (a + 1)))
    (hf : Prepares (stepInputPorts r c a) (integer (2 ^ (a + 1)) (a + 1)) f cost) :
    Prepares (stepInputPorts r c a) (integer (2 ^ (a + 1)) (a + 1))
      (fun u ↦ if u.2.1.val = 0 then f u else vfalse)
      (2 * a + cost + 3 * (a + 1)) := by
  have hctl := inZeroFlag_prepares (r := r) (c := c) (a := a)
  have hfalse : Prepares (stepInputPorts r c a) (integer (2 ^ (a + 1)) (a + 1))
      (fun _ ↦ vfalse) 0 := constWord_prepares (a + 1) vfalse
  have hpair := hfalse.both hf
  have hin := hctl.both hpair
  have hmux := hin.then_do (WordOps.muxWords_prepares (a + 1))
  have hsem : ∀ u : StepInput r c a,
      AccessKeys.field (a + 1)
        (if (isZeroWord a u.2.1).val.testBit 0 then (f u).val else vfalse.val) =
        (if u.2.1.val = 0 then f u else vfalse) := by
    intro u
    rw [isZeroWord_testBit]
    by_cases hz : u.2.1.val = 0
    · simp only [hz, decide_true, ite_true]
      exact Fin.ext (Nat.mod_eq_of_lt (f u).isLt)
    · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
      exact Fin.ext (Nat.mod_eq_of_lt vfalse.isLt)
  exact prepares_congr
    (by simpa [TickCost.digits, Function.comp_def, Nat.zero_add, Nat.add_assoc] using hmux) hsem

/-- The clipped scheduled step of one fixed ISA instruction on a live configuration. -/
def insOp (ins : Instruction r c a) (x : Config r c a) (d : ℕ) :
    Execution.Step (Config r c a) :=
  ScheduledRam.select (BoundedRam.clip a (a + 1) (fun y ↦ compileInstruction ins y)) (.live x) d

def insNext (ins : Instruction r c a) (u : StepInput r c a) : Execution.State (Config r c a) :=
  ScheduledRam.next u.2.2.val (insOp ins (StatePins.payload (zeroConfig r c a) u.1) u.2.1.val)

def insAddr (ins : Instruction r c a) (u : StepInput r c a) : Fin (2 ^ (a + 1)) :=
  AccessKeys.field (a + 1)
    (ScheduledRam.addr (2 ^ a) (insOp ins (StatePins.payload (zeroConfig r c a) u.1) u.2.1.val))

def insAfter (ins : Instruction r c a) (u : StepInput r c a) : Fin (2 ^ (a + 1)) :=
  AccessKeys.field (a + 1)
    (ScheduledRam.after u.2.2.val (insOp ins (StatePins.payload (zeroConfig r c a) u.1) u.2.1.val))

def instNextBound (r c a : ℕ) : ℕ :=
  r * (8 * a + 3 * a * (a.log2 + 1)) + 4 * a + 6 * c + 3 * r * a + 6

def instWordBound (a : ℕ) : ℕ := 2 * a + 3 * (a + 1)

private theorem wordOfNat_eq_self (w : Fin (2 ^ a)) : wordOfNat a w.val = w :=
  Fin.ext (Nat.mod_eq_of_lt w.isLt)

private theorem insNext_prepares (ha : 2 ≤ a) (ins : Instruction r c a) :
    Prepares (stepInputPorts r c a) (statePorts r c a) (insNext ins) (instNextBound r c a) := by
  let P := stepInputPorts r c a
  have hliveOf {f : Config r c a → Config r c a} {cost : ℕ}
      (hf : Prepares (configPorts r c a) (configPorts r c a) f cost)
      (hle : 2 * a + cost + (3 * c + 3 * r * a + 6) ≤ instNextBound r c a) :
      Prepares P (statePorts r c a)
        (fun u ↦ if u.2.1.val = 0 then
          .live (f (StatePins.payload (zeroConfig r c a) u.1)) else .halt false)
        (instNextBound r c a) := by
    have h1 : Prepares P (statePorts r c a)
        (fun u ↦ .live (f (StatePins.payload (zeroConfig r c a) u.1))) cost := by
      have h := (inPayload_prepares (r := r) (c := c) (a := a)).then_do
        (hf.then_do (liveOfConfig_prepares (r := r) (c := c) (a := a)))
      simpa [P, Function.comp_def, Nat.zero_add] using h
    exact (guardState_prepares h1).mono hle
  cases ins with
  | halt accept =>
      have h := guardState_prepares (constState_prepares (P := P) (.halt accept))
      have he : ∀ u : StepInput r c a,
          (if u.2.1.val = 0 then Execution.State.halt accept else .halt false) =
            insNext (.halt accept) u := by
        intro u
        by_cases hz : u.2.1.val = 0 <;>
          simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
            compileInstruction, ScheduledRam.next, hz]
      exact (prepares_congr h he).mono (by unfold instNextBound; omega)
  | jump target =>
      have hpc : Prepares (configPorts r c a) (integer (2 ^ c) c) (fun _ ↦ target) 0 :=
        constWord_prepares c target
      have h := hliveOf (ProgramShift.setPC_prepares hpc) (by unfold instNextBound; omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | branchZero src zt nzt =>
      have h := hliveOf (ProgramShift.branchZero src zt nzt) (by unfold instNextBound; omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | guess dst target =>
      have hw := writeFromInput_prepares dst target (inChoice_prepares (r := r) (c := c) (a := a))
      have hl : Prepares P (statePorts r c a)
          (fun u ↦ .live ((StatePins.payload (zeroConfig r c a) u.1).write dst u.2.1 target)) 0 := by
        simpa [P, Function.comp_def, Nat.mul_zero] using
          hw.then_do (liveOfConfig_prepares (r := r) (c := c) (a := a))
      refine (prepares_congr hl (fun u ↦ ?_)).mono (Nat.zero_le _)
      simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, compileInstruction,
        ScheduledRam.next, wordOfNat_eq_self]
  | move dst src target =>
      have h := hliveOf (ProgramOps.move_step dst src target) (by unfold instNextBound; omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | bitwise op dst lhs rhs target =>
      have h := hliveOf (ProgramOps.bitwise_step op dst lhs rhs target) (by
        unfold instNextBound
        have hm : r * (3 * a) ≤ r * (8 * a + 3 * a * (a.log2 + 1)) :=
          Nat.mul_le_mul_left r (by omega)
        omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | complement dst src target =>
      have h := hliveOf (ProgramOps.complement_step dst src target) (by
        unfold instNextBound
        have hm : r * a ≤ r * (8 * a + 3 * a * (a.log2 + 1)) :=
          Nat.mul_le_mul_left r (by omega)
        omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | add dst lhs rhs target =>
      have h := hliveOf (ProgramOps.add_step dst lhs rhs target) (by
        unfold instNextBound
        have hm : r * (5 * a) ≤ r * (8 * a + 3 * a * (a.log2 + 1)) :=
          Nat.mul_le_mul_left r (by omega)
        omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | sub dst lhs rhs target =>
      have h := hliveOf (ProgramOps.sub_step dst lhs rhs target) (by
        unfold instNextBound
        have hm : r * (6 * a) ≤ r * (8 * a + 3 * a * (a.log2 + 1)) :=
          Nat.mul_le_mul_left r (by omega)
        omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | shift dir dst src amount target =>
      have hcost : 2 * (a - (a.log2 + 1)) + 3 * a * (a.log2 + 1) + 3 * a ≤
          8 * a + 3 * a * (a.log2 + 1) := by omega
      have h := hliveOf (ProgramShift.shiftStep_log dst src amount target ha dir) (by
        unfold instNextBound
        have hm := Nat.mul_le_mul_left r hcost
        omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | selectBit dst test wc ws target =>
      have h := hliveOf (ProgramOps.selectBit_step (by omega) dst test wc ws target) (by
        unfold instNextBound
        have hm : r * (3 * a) ≤ r * (8 * a + 3 * a * (a.log2 + 1)) :=
          Nat.mul_le_mul_left r (by omega)
        omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | selectZero dst test wz wnz target =>
      have h := hliveOf (ProgramShift.selectZero_step dst test wz wnz target) (by
        unfold instNextBound
        have hm : r * (5 * a) ≤ r * (8 * a + 3 * a * (a.log2 + 1)) :=
          Nat.mul_le_mul_left r (by omega)
        omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | load dst address target =>
      have hlow : Prepares P (integer (2 ^ a) a)
          (fun u ↦ AccessKeys.field a u.2.2.val) 0 := by
        simpa [P, Function.comp_def, Nat.zero_add] using
          (inOldVal_prepares (r := r) (c := c) (a := a)).then_do
            (ProgramShift.lowBits (by omega : a ≤ a + 1))
      have hw := writeFromInput_prepares dst target hlow
      have hl : Prepares P (statePorts r c a)
          (fun u ↦ .live ((StatePins.payload (zeroConfig r c a) u.1).write dst
            (AccessKeys.field a u.2.2.val) target)) 0 := by
        simpa [P, Function.comp_def, Nat.mul_zero] using
          hw.then_do (liveOfConfig_prepares (r := r) (c := c) (a := a))
      have hg : Prepares P (statePorts r c a)
          (fun u ↦ if u.2.1.val = 0 then
            .live ((StatePins.payload (zeroConfig r c a) u.1).write dst
              (AccessKeys.field a u.2.2.val) target) else .halt false)
          (instNextBound r c a) :=
        (guardState_prepares hl).mono (by unfold instNextBound; omega)
      refine prepares_congr hg (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0
      · simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz, wordOfNat, AccessKeys.field]
      · simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]
  | store address value target =>
      have hpc : Prepares (configPorts r c a) (integer (2 ^ c) c) (fun _ ↦ target) 0 :=
        constWord_prepares c target
      have h := hliveOf (ProgramShift.setPC_prepares hpc) (by unfold instNextBound; omega)
      refine prepares_congr h (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insNext, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.next, hz]

private theorem insAddr_prepares (ins : Instruction r c a) :
    Prepares (stepInputPorts r c a) (integer (2 ^ (a + 1)) (a + 1))
      (insAddr ins) (instWordBound a) := by
  let P := stepInputPorts r c a
  let dummy : Fin (2 ^ (a + 1)) := AccessKeys.field (a + 1) (2 ^ a)
  have hdummy : Prepares P (integer (2 ^ (a + 1)) (a + 1)) (fun _ ↦ dummy) (instWordBound a) :=
    (constWord_prepares (a + 1) dummy).mono (Nat.zero_le _)
  have hreg (idx : Fin r) :
      Prepares P (integer (2 ^ (a + 1)) (a + 1))
        (fun u ↦ zeroExtend a ((StatePins.payload (zeroConfig r c a) u.1).regs idx)) 0 := by
    have h1 := (inPayload_prepares (r := r) (c := c) (a := a)).then_do (ProgramOps.register idx)
    simpa [P, Function.comp_def, Nat.zero_add] using h1.then_do (zeroExtend_prepares a)
  cases ins with
  | load dst address target =>
      have hg := guardWord_prepares dummy (hreg address)
      refine (prepares_congr hg (fun u ↦ ?_)).mono (by unfold instWordBound; omega)
      by_cases hz : u.2.1.val = 0
      · have hmod : ((StatePins.payload (zeroConfig r c a) u.1).regs address).val % 2 ^ a =
            ((StatePins.payload (zeroConfig r c a) u.1).regs address).val :=
          Nat.mod_eq_of_lt ((StatePins.payload (zeroConfig r c a) u.1).regs address).isLt
        simp [insAddr, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.addr, hz, zeroExtend, hmod]
      · simp [insAddr, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.addr, hz, dummy]
  | store address value target =>
      have hg := guardWord_prepares dummy (hreg address)
      refine (prepares_congr hg (fun u ↦ ?_)).mono (by unfold instWordBound; omega)
      by_cases hz : u.2.1.val = 0
      · have hmod : ((StatePins.payload (zeroConfig r c a) u.1).regs address).val % 2 ^ a =
            ((StatePins.payload (zeroConfig r c a) u.1).regs address).val :=
          Nat.mod_eq_of_lt ((StatePins.payload (zeroConfig r c a) u.1).regs address).isLt
        simp [insAddr, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.addr, hz, zeroExtend, hmod]
      · simp [insAddr, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.addr, hz, dummy]
  | _ =>
      refine prepares_congr hdummy (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insAddr, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.addr, hz, dummy]

private theorem insAfter_prepares (ins : Instruction r c a) :
    Prepares (stepInputPorts r c a) (integer (2 ^ (a + 1)) (a + 1))
      (insAfter ins) (instWordBound a) := by
  let P := stepInputPorts r c a
  let zword : Fin (2 ^ (a + 1)) := AccessKeys.field (a + 1) 0
  have hzero : Prepares P (integer (2 ^ (a + 1)) (a + 1)) (fun _ ↦ zword) (instWordBound a) :=
    (constWord_prepares (a + 1) zword).mono (Nat.zero_le _)
  cases ins with
  | load dst address target =>
      have hg := guardWord_prepares zword (inOldVal_prepares (r := r) (c := c) (a := a))
      refine (prepares_congr hg (fun u ↦ ?_)).mono (by unfold instWordBound; omega)
      by_cases hz : u.2.1.val = 0
      · simp only [hz, ite_true, insAfter, insOp, ScheduledRam.select, BoundedRam.clip,
          BoundedRam.clipOp, compileInstruction, ScheduledRam.after]
        exact (Fin.ext (Nat.mod_eq_of_lt u.2.2.isLt)).symm
      · simp [insAfter, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.after, hz, zword]
  | store address value target =>
      have hreg : Prepares P (integer (2 ^ (a + 1)) (a + 1))
          (fun u ↦ zeroExtend a ((StatePins.payload (zeroConfig r c a) u.1).regs value)) 0 := by
        have h1 := (inPayload_prepares (r := r) (c := c) (a := a)).then_do (ProgramOps.register value)
        simpa [P, Function.comp_def, Nat.zero_add] using h1.then_do (zeroExtend_prepares a)
      have hg := guardWord_prepares zword hreg
      refine (prepares_congr hg (fun u ↦ ?_)).mono (by unfold instWordBound; omega)
      by_cases hz : u.2.1.val = 0
      · have hlt : ((StatePins.payload (zeroConfig r c a) u.1).regs value).val < 2 ^ (a + 1) :=
          lt_of_lt_of_le ((StatePins.payload (zeroConfig r c a) u.1).regs value).isLt
            (Nat.pow_le_pow_right (by decide) (by omega))
        have hmod : ((StatePins.payload (zeroConfig r c a) u.1).regs value).val % 2 ^ (a + 1) =
            ((StatePins.payload (zeroConfig r c a) u.1).regs value).val := Nat.mod_eq_of_lt hlt
        simp [insAfter, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.after, hz, zeroExtend, hmod]
      · simp [insAfter, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.after, hz, zword]
  | _ =>
      refine prepares_congr hzero (fun u ↦ ?_)
      by_cases hz : u.2.1.val = 0 <;>
        simp [insAfter, insOp, ScheduledRam.select, BoundedRam.clip, BoundedRam.clipOp,
          compileInstruction, ScheduledRam.after, hz, zword]

private theorem selectedOp_live (p : Program r c a) (x : Config r c a) (z : TickCost.Words a) :
    TickCost.selectedOperation (ProgramISA.code p) a (.live x) z =
      insOp (p.instruction x.pc) x z.1.val := by
  simp [TickCost.selectedOperation, insOp, ScheduledRam.select, BoundedRam.clip, ProgramISA.code]

private def haltNext (u : StepInput r c a) : Execution.State (Config r c a) :=
  .halt (StatePins.accepted u.1 && (u.2.1.val == 0))

private theorem haltNext_prepares :
    Prepares (stepInputPorts r c a) (statePorts r c a) (haltNext (r := r) (c := c) (a := a))
      (2 * a + 3) := by
  let P := stepInputPorts r c a
  have hctl := inZeroFlag_prepares (r := r) (c := c) (a := a)
  have hfalse : Prepares P SlotBits.boolean (fun _ ↦ false) 0 := constBool_prepares false
  have hacc := inAccepted_prepares (r := r) (c := c) (a := a)
  have hb0 := (hctl.both (hfalse.both hacc)).then_do ProgramStateMux.bool_mux
  have hb0' : Prepares P SlotBits.boolean
      (fun u ↦ if (isZeroWord a u.2.1).val.testBit 0 then StatePins.accepted u.1 else false)
      (2 * a + 3) := by
    simpa only [P, Function.comp_def, Nat.zero_add, Nat.add_zero, Nat.add_assoc] using hb0
  have hb : Prepares P SlotBits.boolean
      (fun u ↦ StatePins.accepted u.1 && (u.2.1.val == 0)) (2 * a + 3) := by
    refine prepares_congr hb0' (fun u ↦ ?_)
    rw [isZeroWord_testBit]
    by_cases hz : u.2.1.val = 0 <;> simp [hz]
  have hact : Prepares P SlotBits.boolean (fun _ ↦ false) 0 := constBool_prepares false
  have hpay : Prepares P (configPorts r c a) (fun _ ↦ zeroConfig r c a) 0 := by
    apply Prepares.fixed
    intro n A x hc _
    exact ⟨fun i ↦ hc ((zeroConfig r c a).pc.val.testBit i.val),
      fun j i ↦ hc (((zeroConfig r c a).regs j).val.testBit i.val)⟩
  have hfields := hact.both (hpay.both hb)
  intro n A j x hx hs
  obtain ⟨B, hAB, hB, hout⟩ := hfields x hx hs
  refine ⟨B, hAB, ?_, ?_⟩
  · simpa [Nat.zero_add] using hB
  · change (StatePins.fieldPorts (configPorts r c a)).live B
      (StatePins.fields (zeroConfig r c a) ∘ haltNext ∘ x)
    exact hout

def nextCost (r c a : ℕ) : ℕ :=
  (2 * a + 3) +
    (2 ^ c * instNextBound r c a + (3 * c + 3 * r * a + 6) * (2 ^ c - 1)) +
    (3 * c + 3 * r * a + 6)

def wordCost (c a : ℕ) : ℕ :=
  (2 ^ c * instWordBound a + 3 * (a + 1) * (2 ^ c - 1)) + 3 * (a + 1)

theorem preparedStep (ha : 2 ≤ a) (p : Program r c a) :
    PreparedStep p (nextCost r c a) (wordCost c a) (wordCost c a) := by
  let P := stepInputPorts r c a
  have hid : Prepares P P id 0 := Prepares.free (fun hx ↦ hx)
  have hpc : Prepares P (integer (2 ^ c) c)
      (fun u ↦ (StatePins.payload (zeroConfig r c a) u.1).pc) 0 := inPC_prepares
  have hpairPC : Prepares P (P.pair (integer (2 ^ c) c))
      (fun u ↦ (u, (StatePins.payload (zeroConfig r c a) u.1).pc)) 0 := hid.both hpc
  have hact : Prepares P (integer 2 1) (fun u ↦ boolWord (StatePins.active u.1)) 0 :=
    (inActive_prepares (r := r) (c := c) (a := a)).then_do boolWord_prepares
  -- 1. Next state signal
  have hliveNextTable :=
    ProgramTable.lookupPreparedGeneral P (statePorts r c a) c (instNextBound r c a)
      (3 * c + 3 * r * a + 6) (fun i u ↦ insNext (p.instruction i) u)
      (fun i ↦ insNext_prepares ha (p.instruction i))
      (ProgramStateMux.state_mux (r := r) (c := c) (a := a))
  have hliveNext := hpairPC.then_do hliveNextTable
  have hnextMux := (hact.both ((haltNext_prepares (r := r) (c := c) (a := a)).both hliveNext)).then_do
    (ProgramStateMux.state_mux (r := r) (c := c) (a := a))
  have hnext : Prepares P (statePorts r c a)
      (fun u ↦ TickCost.nextSignal (ProgramISA.code p) a u) (nextCost r c a) := by
    have hnext' : Prepares P (statePorts r c a)
        (fun u ↦ if (boolWord (StatePins.active u.1)).val.testBit 0 then
          insNext (p.instruction (StatePins.payload (zeroConfig r c a) u.1).pc) u
        else haltNext u) (nextCost r c a) := by
      simpa [P, nextCost, Function.comp_def, Nat.zero_add, Nat.add_assoc] using hnextMux
    refine prepares_congr hnext' (fun u ↦ ?_)
    rw [boolWord_testBit]
    rcases u with ⟨s, z⟩
    cases s with
    | halt b =>
        simp [StatePins.active, StatePins.accepted, haltNext, TickCost.nextSignal,
          TickCost.selectedOperation, ScheduledRam.select, ScheduledRam.next]
    | live x =>
        simp [StatePins.active, StatePins.payload, insNext, TickCost.nextSignal, selectedOp_live]
  -- 2. Address signal
  have hliveAddrTable :=
    ProgramTable.lookupPrepared P c (a + 1) (instWordBound a)
      (fun i u ↦ insAddr (p.instruction i) u) (fun i ↦ insAddr_prepares (p.instruction i))
  have hliveAddr := hpairPC.then_do hliveAddrTable
  let dummy : Fin (2 ^ (a + 1)) := AccessKeys.field (a + 1) (2 ^ a)
  have hhaltAddr : Prepares P (integer (2 ^ (a + 1)) (a + 1)) (fun _ ↦ dummy) 0 :=
    constWord_prepares (a + 1) dummy
  have haddrMux := (hact.both (hhaltAddr.both hliveAddr)).then_do (WordOps.muxWords_prepares (a + 1))
  have haddr : Prepares P (integer (2 ^ (a + 1)) (a + 1))
      (fun u ↦ (TickCost.rowSignals (ProgramISA.code p) a u).1) (wordCost c a) := by
    have haddr' : Prepares P (integer (2 ^ (a + 1)) (a + 1))
        (fun u ↦ AccessKeys.field (a + 1)
          (if (boolWord (StatePins.active u.1)).val.testBit 0 then
            (insAddr (p.instruction (StatePins.payload (zeroConfig r c a) u.1).pc) u).val
          else dummy.val)) (wordCost c a) := by
      simpa [P, wordCost, TickCost.digits, Function.comp_def, Nat.zero_add, Nat.add_assoc] using
        haddrMux
    refine prepares_congr haddr' (fun u ↦ ?_)
    rw [boolWord_testBit]
    rcases u with ⟨s, z⟩
    cases s with
    | halt b =>
        simp only [StatePins.active, Bool.false_eq_true, ite_false, TickCost.rowSignals,
          TickCost.selectedOperation, ScheduledRam.select, ScheduledRam.addr]
        exact Fin.ext (Nat.mod_eq_of_lt dummy.isLt)
    | live x =>
        simp only [StatePins.active, StatePins.payload, ite_true, TickCost.rowSignals,
          selectedOp_live]
        exact Fin.ext (Nat.mod_eq_of_lt (insAddr (p.instruction x.pc) (.live x, z)).isLt)
  -- 3. After-value signal
  have hliveAfterTable :=
    ProgramTable.lookupPrepared P c (a + 1) (instWordBound a)
      (fun i u ↦ insAfter (p.instruction i) u) (fun i ↦ insAfter_prepares (p.instruction i))
  have hliveAfter := hpairPC.then_do hliveAfterTable
  let zword : Fin (2 ^ (a + 1)) := AccessKeys.field (a + 1) 0
  have hhaltAfter : Prepares P (integer (2 ^ (a + 1)) (a + 1)) (fun _ ↦ zword) 0 :=
    constWord_prepares (a + 1) zword
  have hafterMux :=
    (hact.both (hhaltAfter.both hliveAfter)).then_do (WordOps.muxWords_prepares (a + 1))
  have hafter : Prepares P (integer (2 ^ (a + 1)) (a + 1))
      (fun u ↦ (TickCost.rowSignals (ProgramISA.code p) a u).2.2.2) (wordCost c a) := by
    have hafter' : Prepares P (integer (2 ^ (a + 1)) (a + 1))
        (fun u ↦ AccessKeys.field (a + 1)
          (if (boolWord (StatePins.active u.1)).val.testBit 0 then
            (insAfter (p.instruction (StatePins.payload (zeroConfig r c a) u.1).pc) u).val
          else zword.val)) (wordCost c a) := by
      simpa [P, wordCost, TickCost.digits, Function.comp_def, Nat.zero_add, Nat.add_assoc] using
        hafterMux
    refine prepares_congr hafter' (fun u ↦ ?_)
    rw [boolWord_testBit]
    rcases u with ⟨s, z⟩
    cases s with
    | halt b =>
        simp only [StatePins.active, Bool.false_eq_true, ite_false, TickCost.rowSignals,
          TickCost.selectedOperation, ScheduledRam.select, ScheduledRam.after]
        exact Fin.ext (Nat.mod_eq_of_lt zword.isLt)
    | live x =>
        simp only [StatePins.active, StatePins.payload, ite_true, TickCost.rowSignals,
          selectedOp_live]
        exact Fin.ext (Nat.mod_eq_of_lt (insAfter (p.instruction x.pc) (.live x, z)).isLt)
  exact ⟨hnext, haddr, hafter⟩

/-- Package any finite-control word program with an arbitrary starting state
into a `VerifierGraph.Machine`. -/
def machineAt {H R : ℕ} (p : Program r c a) (start : Execution.State (Config r c a))
    (hword : a = VerifierSize.wordSize H) (hh : 4 ≤ H) (ha : a ≤ 16 * H)
    (hR : layoutFactor r c ≤ R) (cnext caddr cafter : ℕ)
    (hs : PreparedStep (r := r) (c := c) (a := a) p cnext caddr cafter)
    (hstep : cnext + caddr + cafter + 4 ≤ R * H) : Machine H R := by
  letI : Fintype (Config r c a) :=
    Fintype.ofEquiv (Fin (2 ^ c) × Regs r a) (configEquiv r c a)
  obtain ⟨hb, hd, hc⟩ := layout_bounds (r := r) (c := c) hh ha
  have hscale : layoutFactor r c * H ≤ R * H := Nat.mul_le_mul_right H hR
  have hlayout : Codec (statePorts r c a) (((c + r * a) + 1) + 1) (R * H) := by
    obtain ⟨g, henc, hdec⟩ := ProgramPins.codec_state (r := r) (c := c) (a := a)
    exact ⟨g, henc, hdec.mono (hd.trans hscale)⟩
  have hstep₀ : TickCost.InstructionCost (statePorts r c a) (ProgramISA.code p) a
      (cnext + caddr + cafter + 4) :=
    TickCost.instructionCost_of_signals (p := ProgramISA.code p) a cnext caddr cafter
      hs.next hs.address hs.after
  have hstep' : TickCost.InstructionCost (statePorts r c a) (ProgramISA.code p)
      (VerifierSize.wordSize H) (R * H) := by
    rw [← hword]
    exact hstep₀.mono hstep
  refine ⟨Config r c a, ProgramISA.code p, start, statePorts r c a,
    ((c + r * a) + 1) + 1, hb.trans hscale, hlayout,
    (ProgramPins.compact_state (r := r) (c := c) (a := a)).mono (hc.trans hscale), ?_⟩
  simpa [hword] using hstep'

private def rateFactor (r c : ℕ) : ℕ :=
  layoutFactor r c + 2 ^ c * (512 * r + 16 * c + 512) + 512 * r + 16 * c + 512

private theorem log_wordSize_le {H : ℕ} (hh : 4 ≤ H) :
    (VerifierSize.wordSize H).log2 + 1 ≤ 5 * (H.log2 + 1) := by
  have hr := (PrimeScale.rounded (by omega : 2 ≤ H)).2.2
  have ha : VerifierSize.wordSize H ≤ 16 * H := by unfold VerifierSize.wordSize; omega
  have hHpos : H ≠ 0 := by omega
  have hlt : VerifierSize.wordSize H < 2 ^ (H.log2 + 5) := by
    have hHlt : H < 2 ^ (H.log2 + 1) := Nat.lt_log2_self
    calc
      VerifierSize.wordSize H ≤ 16 * H := ha
      _ < 16 * 2 ^ (H.log2 + 1) := Nat.mul_lt_mul_of_pos_left hHlt (by decide)
      _ = 2 ^ 4 * 2 ^ (H.log2 + 1) := rfl
      _ = 2 ^ (H.log2 + 5) := by rw [← Nat.pow_add]; congr 1; omega
  have hlog : (VerifierSize.wordSize H).log2 < H.log2 + 5 := by
    by_cases hz : VerifierSize.wordSize H = 0
    · simp [hz]
    · exact (Nat.log2_lt hz).2 hlt
  omega

theorem step_cost_le {H : ℕ} (hh : 4 ≤ H) :
    let a := VerifierSize.wordSize H
    nextCost r c a + wordCost c a + wordCost c a + 4 ≤
      VerifierSize.rate (rateFactor r c) 1 H * H := by
  dsimp only
  set a := VerifierSize.wordSize H
  have hr := PrimeScale.rounded (by omega : 2 ≤ H)
  have ha_le : a ≤ 16 * H := by change WordRead.wordWidth (PrimeScale.wordIndex H) ≤ 16 * H; omega
  have hlog : a.log2 + 1 ≤ 5 * (H.log2 + 1) := log_wordSize_le hh
  set L := H.log2 + 1
  have hL : 1 ≤ L := by omega
  have hH : 4 ≤ H := hh
  have haL : a * (a.log2 + 1) ≤ 80 * (L * H) := by
    calc
      a * (a.log2 + 1) ≤ (16 * H) * (5 * L) := Nat.mul_le_mul ha_le hlog
      _ = 80 * (L * H) := by ring
  have hLH : H ≤ L * H := Nat.le_mul_of_pos_left H hL
  have h1LH : 1 ≤ L * H := le_trans (by omega : 1 ≤ H) hLH
  have haLH : a ≤ 16 * (L * H) := le_trans ha_le (Nat.mul_le_mul_left 16 hLH)
  have hcLH : c ≤ c * (L * H) := Nat.le_mul_of_pos_right c h1LH
  have hinst : instNextBound r c a ≤ (420 * r + 6 * c + 70) * (L * H) := by
    unfold instNextBound
    have h1 : r * (8 * a + 3 * a * (a.log2 + 1)) ≤ r * (368 * (L * H)) := by
      apply Nat.mul_le_mul_left r
      have : 3 * a * (a.log2 + 1) = 3 * (a * (a.log2 + 1)) := by ring
      omega
    have h2 : 3 * r * a ≤ 48 * r * (L * H) := by
      calc
        3 * r * a = r * (3 * a) := by ring
        _ ≤ r * (3 * (16 * (L * H))) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left 3 haLH)
        _ = 48 * r * (L * H) := by ring
    nlinarith
  have hword : instWordBound a ≤ 83 * (L * H) := by
    unfold instWordBound
    omega
  have hmuxS : 3 * c + 3 * r * a + 6 ≤ (48 * r + 3 * c + 6) * (L * H) := by
    have h2 : 3 * r * a ≤ 48 * r * (L * H) := by
      calc
        3 * r * a = r * (3 * a) := by ring
        _ ≤ r * (3 * (16 * (L * H))) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left 3 haLH)
        _ = 48 * r * (L * H) := by ring
    nlinarith
  have hmuxW : 3 * (a + 1) ≤ 51 * (L * H) := by omega
  have hpow : 2 ^ c - 1 ≤ 2 ^ c := Nat.sub_le _ _
  have hnext : nextCost r c a ≤
      (2 ^ c * (468 * r + 9 * c + 76) + 48 * r + 3 * c + 41) * (L * H) := by
    unfold nextCost
    have hA : 2 * a + 3 ≤ 35 * (L * H) := by omega
    have hB : 2 ^ c * instNextBound r c a ≤ 2 ^ c * ((420 * r + 6 * c + 70) * (L * H)) :=
      Nat.mul_le_mul_left _ hinst
    have hC : (3 * c + 3 * r * a + 6) * (2 ^ c - 1) ≤
        ((48 * r + 3 * c + 6) * (L * H)) * 2 ^ c := Nat.mul_le_mul hmuxS hpow
    nlinarith
  have hwC : wordCost c a ≤ (2 ^ c * 134 + 51) * (L * H) := by
    unfold wordCost
    have hB : 2 ^ c * instWordBound a ≤ 2 ^ c * (83 * (L * H)) := Nat.mul_le_mul_left _ hword
    have hC : 3 * (a + 1) * (2 ^ c - 1) ≤ (51 * (L * H)) * 2 ^ c := Nat.mul_le_mul hmuxW hpow
    nlinarith
  have hrate : VerifierSize.rate (rateFactor r c) 1 H * H = rateFactor r c * (L * H) := by
    unfold VerifierSize.rate
    simp only [pow_one, L]
    ring
  rw [hrate]
  have htot :
      (2 ^ c * (468 * r + 9 * c + 76) + 48 * r + 3 * c + 41) +
        (2 ^ c * 134 + 51) + (2 ^ c * 134 + 51) + 4 ≤ rateFactor r c := by
    unfold rateFactor layoutFactor
    have hpowPos : 1 ≤ 2 ^ c := Nat.two_pow_pos c
    nlinarith
  have hmul := Nat.mul_le_mul_right (L * H) htot
  nlinarith

/-- Every finite-control word program with arbitrary initial state is realized
as a verifier machine with linear log-rate overhead (`k = 1`). -/
theorem realization : WordBlock.Realization := by
  intro r c
  refine ⟨rateFactor r c, 1, 4, ?_, le_rfl, ?_⟩
  · unfold rateFactor layoutFactor
    omega
  · intro H hh p s
    have hr := PrimeScale.rounded (by omega : 2 ≤ H)
    have ha_lo : 2 ≤ VerifierSize.wordSize H := by
      change 2 ≤ WordRead.wordWidth (PrimeScale.wordIndex H)
      omega
    have ha_hi : VerifierSize.wordSize H ≤ 16 * H := by
      change WordRead.wordWidth (PrimeScale.wordIndex H) ≤ 16 * H
      omega
    have hR : layoutFactor r c ≤ VerifierSize.rate (rateFactor r c) 1 H := by
      unfold VerifierSize.rate
      rw [pow_one]
      have hL : 1 ≤ H.log2 + 1 := by omega
      have hf : layoutFactor r c ≤ rateFactor r c := by unfold rateFactor; omega
      exact hf.trans (Nat.le_mul_of_pos_right _ hL)
    let M := machineAt p s rfl hh ha_hi hR _ _ _
      (preparedStep ha_lo p) (step_cost_le hh)
    exact ⟨M, fun Q D ↦ rfl⟩

end SuperlinearMcsp.ProgramRealization
