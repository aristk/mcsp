/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VerifierGraph
import SuperlinearMcsp.ProgramOps
import SuperlinearMcsp.StepSignals

/-!
# Turning prepared ISA signals into a verifier machine

The final bridge consumes preparations of the next state, memory address, and
new memory contents. The timestamp and old-content draw are handled inside
`StepSignals`; callers only account for the actual instruction outputs.
-/

noncomputable section

namespace SuperlinearMcsp.ProgramMachine

open ParityCost ProgramISA ProgramPins TickCost VerifierGraph ChoiceTape
open scoped Classical

variable {r c a H R : ℕ}

/-- Linear factor sufficient for the config/state encoding, when register words
have at most `16*H` bits. -/
def layoutFactor (r c : ℕ) := 64 * r + 4 * c + 16

theorem layout_bounds (hh : 4 ≤ H) (ha : a ≤ 16 * H) :
    (((c + r * a) + 1) + 1) ≤ layoutFactor r c * H ∧
    (c + r * a + 1) ≤ layoutFactor r c * H ∧
    (3 * (c + r * (a + 1) + 1) + 4) ≤ layoutFactor r c * H := by
  have hrA : r * a ≤ 16 * r * H := by
    calc
      r * a ≤ r * (16 * H) := Nat.mul_le_mul_left r ha
      _ = 16 * r * H := by ring
  have hH : 1 ≤ H := by omega
  have hc : c ≤ c * H := Nat.le_mul_of_pos_right c hH
  have hr : r ≤ r * H := Nat.le_mul_of_pos_right r hH
  constructor
  · unfold layoutFactor
    nlinarith
  constructor
  · unfold layoutFactor
    nlinarith
  · unfold layoutFactor
    nlinarith

/-- Component-level circuit evidence for the scheduled step of a finite-table
program. The output functions are those of the selected real instruction. -/
structure PreparedStep (p : Program r c a) (cnext caddr cafter : ℕ) where
  next : Prepares ((statePorts r c a).pair (TickCost.draw a)) (statePorts r c a)
    (fun u ↦ TickCost.nextSignal (ProgramISA.code p) a u) cnext
  address : Prepares ((statePorts r c a).pair (TickCost.draw a))
    (integer (2 ^ (a + 1)) (a + 1))
    (fun u ↦ (TickCost.rowSignals (ProgramISA.code p) a u).1) caddr
  after : Prepares ((statePorts r c a).pair (TickCost.draw a))
    (integer (2 ^ (a + 1)) (a + 1))
    (fun u ↦ (TickCost.rowSignals (ProgramISA.code p) a u).2.2.2) cafter

/-- Build the exact `VerifierGraph.Machine` interface from a finite-control
program and component-level preparations for its real step. -/
noncomputable def machineOfPreparedStep (p : Program r c a) (hword : a = VerifierSize.wordSize H)
    (hbits : ((c + r * a) + 1) + 1 ≤ R * H)
    (hdecode : c + r * a + 1 ≤ R * H)
    (hcompact : 3 * (c + r * (a + 1) + 1) + 4 ≤ R * H)
    (cnext caddr cafter : ℕ)
    (hs : PreparedStep (r := r) (c := c) (a := a) p cnext caddr cafter)
    (hstep : cnext + caddr + cafter + 4 ≤ R * H) :
    Machine H R := by
  letI : Fintype (Config r c a) :=
    Fintype.ofEquiv (Fin (2 ^ c) × Regs r a) (configEquiv r c a)
  have hlayout : Codec (statePorts r c a) (((c + r * a) + 1) + 1) (R * H) := by
    obtain ⟨g, hencode, hdecode₀⟩ :=
      ProgramPins.codec_state (r := r) (c := c) (a := a)
    exact ⟨g, hencode, hdecode₀.mono hdecode⟩
  have hstep₀ : InstructionCost (statePorts r c a) (ProgramISA.code p) a
      (cnext + caddr + cafter + 4) :=
    TickCost.instructionCost_of_signals (p := ProgramISA.code p) a cnext caddr cafter
      hs.next hs.address hs.after
  have hstep' : InstructionCost (statePorts r c a) (ProgramISA.code p)
      (VerifierSize.wordSize H) (R * H) := by
    rw [← hword]
    exact hstep₀.mono hstep
  refine ⟨Config r c a, ProgramISA.code p, ProgramISA.startState p,
    statePorts r c a, ((c + r * a) + 1) + 1, hbits, hlayout,
    (ProgramPins.compact_state (r := r) (c := c) (a := a)).mono hcompact, ?_⟩
  simpa [hword] using hstep'

/-- Convenient machine construction from the standard `16H` word-width
bound. The single factor `layoutFactor r c` pays for all state ports. -/
noncomputable def machineOfPreparedStep_sized (p : Program r c a)
    (hword : a = VerifierSize.wordSize H) (hh : 4 ≤ H) (ha : a ≤ 16 * H)
    (hR : layoutFactor r c ≤ R)
    (cnext caddr cafter : ℕ)
    (hs : PreparedStep (r := r) (c := c) (a := a) p cnext caddr cafter)
    (hstep : cnext + caddr + cafter + 4 ≤ R * H) :
    Machine H R := by
  obtain ⟨hb, hd, hc⟩ := layout_bounds (r := r) (c := c) hh ha
  have hscale : layoutFactor r c * H ≤ R * H := Nat.mul_le_mul_right H hR
  exact machineOfPreparedStep p hword (hb.trans hscale) (hd.trans hscale)
    (hc.trans hscale) cnext caddr cafter hs hstep

/-- The path count of the packaged machine is the direct interpreter count. -/
theorem machine_paths (p : Program r c a) (W n : ℕ)
    (s : Execution.State (Config r c a)) (m : Memory.Mem) :
    ProgramISA.evalPaths p W n s m =
      ChoiceTape.runPaths (ProgramISA.code p) W n s m :=
  ProgramISA.evalPaths_eq_runPaths p W n s m

end SuperlinearMcsp.ProgramMachine
