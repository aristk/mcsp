/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ProgramISA
import SuperlinearMcsp.SelfApplication

/-!
# The word interpreter and the clipped RAM have the same paths
-/

noncomputable section

namespace SuperlinearMcsp.ProgramISA

open Execution Memory
open scoped Classical

variable {r c a H k Q : ℕ}

theorem clip_code (p : Program r c a) :
    BoundedRam.clip a (a+1) (code p) = code p := by
  funext x
  have ha (j : Fin r) : (x.regs j).val % 2 ^ a = (x.regs j).val :=
    Nat.mod_eq_of_lt (x.regs j).isLt
  have hb (j : Fin r) : (x.regs j).val % 2 ^ (a+1) = (x.regs j).val :=
    Nat.mod_eq_of_lt ((x.regs j).isLt.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ a)))
  unfold BoundedRam.clip code
  cases p.instruction x.pc <;> simp only [compileInstruction,BoundedRam.clipOp,ha,hb]

theorem ram_paths (p : Program r c (WordRead.wordWidth k))
    (s : State (Config r c (WordRead.wordWidth k))) (D : WordRead.Bits) :
    SelfApplication.ram (code p) s H k Q D =
      evalPaths p (2^WordRead.wordWidth k) (Q * 2^H / 8) s (Initialization.startMem D) := by
  simp only [SelfApplication.ram,clip_code,evalPaths_eq_runPaths]

theorem extra_path (p : Program r c (WordRead.wordWidth k))
    (s : State (Config r c (WordRead.wordWidth k))) {D : WordRead.Bits}
    (hh : 4 ≤ H) (hQ : Q ≤ 2 ^ H) (hk : 2 * H ≤ WordRead.wordWidth k)
    (hd : D.length = Storage.capacity Q H) :
    SelfApplication.checked (code p) s H k Q D =
      1 + evalPaths p (2^WordRead.wordWidth k) (Q * 2^H / 8) s (Initialization.startMem D) := by
  rw [← ram_paths]
  exact RamScale.counted _ _ _ hh hQ hk hd

end SuperlinearMcsp.ProgramISA
