/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramISA
import SuperlinearMcsp.StatePins

/-!
# Encodings for finite-control, bounded-register programs

The live configuration pins are the program counter followed by the register
array. The state wrapper adds only the active and accepting flags, with a fixed
zero configuration as the payload of a halted state.
-/

noncomputable section

namespace SuperlinearMcsp.ProgramPins

open ParityCost ProgramISA StatePins
open Research.B2 Research.LookupBank Wires
open scoped Classical

variable {r c a : ℕ}

def configEquiv (r c a : ℕ) :
    (Fin (2 ^ c) × Regs r a) ≃ Config r c a where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.pc, x.regs)
  left_inv _ := rfl
  right_inv _ := rfl

def configFields (r c a : ℕ) :
    Ports (Fin (2 ^ c) × Regs r a) :=
  (integer (2 ^ c) c).pair ((integer (2 ^ a) a).family (Fin r))

def configPorts (r c a : ℕ) : Ports (Config r c a) where
  live A x := (configFields r c a).live A (fun b ↦ ((x b).pc, (x b).regs))
  more hx hs := (configFields r c a).more hx hs

def statePorts (r c a : ℕ) : Ports (Execution.State (Config r c a)) :=
  StatePins.ports (configPorts r c a) (zeroConfig r c a)

private theorem config_live_iff {n : ℕ} {A : Set (Table n)}
    (x : Bits n → Config r c a) :
    (configPorts r c a).live A x ↔
      (configFields r c a).live A (fun b ↦ ((x b).pc, (x b).regs)) := Iff.rfl

theorem codec_config :
    Codec (configPorts r c a) (c + r * a) 0 := by
  have hpc : Codec (integer (2 ^ c) c) c 0 := Codec.word c
  have hword : Codec (integer (2 ^ a) a) a 0 := Codec.word a
  have hregs : Codec ((integer (2 ^ a) a).family (Fin r)) (r * a) 0 :=
    StatePins.Codec.array hword r
  obtain ⟨g, henc, hdec⟩ := hpc.pair hregs
  let e := configEquiv r c a
  have he : Prepares (configFields r c a) (configPorts r c a) e 0 := by
    apply Prepares.free
    intro n A z hz
    change (configFields r c a).live A (fun b ↦ ((e (z b)).pc, (e (z b)).regs))
    exact hz
  refine ⟨g.map e, ?_, ?_⟩
  · intro n A x hx i
    have hx' : (configFields r c a).live A (fun b ↦ e.symm (x b)) := by
      simpa [config_live_iff, e, configEquiv, configPorts, configFields] using hx
    exact henc hx' i
  · exact hdec.then_do he

theorem compact_config :
    Compact (configPorts r c a) (c + r * (a + 1) + 1) := by
  have hpc : Compact (integer (2 ^ c) c) c := Compact.integer rfl
  have hword : Compact (integer (2 ^ a) a) a := Compact.integer rfl
  have hregs := hword.array r
  have hpair := hpc.pair hregs
  exact hpair.rewire (configEquiv r c a) (by
    intro n A x hx
    change (configFields r c a).live A
      (fun b ↦ (((configEquiv r c a) (x b)).pc, ((configEquiv r c a) (x b)).regs))
    exact hx)

theorem codec_state :
    Codec (statePorts r c a) (((c + r * a) + 1) + 1) (c + r * a + 1) := by
  simpa [statePorts, configPorts, Nat.add_assoc] using
    (StatePins.codec_state (codec_config (r := r) (c := c) (a := a))
      (zeroConfig r c a))

theorem compact_state :
    Compact (statePorts r c a) (3 * (c + r * (a + 1) + 1) + 4) :=
  StatePins.compact_state (compact_config (r := r) (c := c) (a := a))
    (zeroConfig r c a)

end SuperlinearMcsp.ProgramPins
