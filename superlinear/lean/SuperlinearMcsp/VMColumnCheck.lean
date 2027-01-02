/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMScoreRun
import SuperlinearMcsp.VMScoreFold
import SuperlinearMcsp.VMColumnScan

/-!
# Checking a layout by the packed vector of its comparisons
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Score

open Code Expr Fragment ProgramISA Slices
open scoped Classical

variable {a g k N U u : ℕ} {bits : WordRead.Bits} {ro s t : Data a}
    {code : Fin k → Bool → Fin N → Expr} {term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ}

theorem program_run (h : Hypotheses a g k N U u bits code term ro) (ht : Tape s u 16 bits) :
    (program g code).Runs ro s (programTicks g code) (fun v ↦
      Tape v u 16 bits ∧ (v (slot 10)).val = encode (scoreBit term)) :=
  program_of_steps h ht (scoreBit term)
    (fun c r m ↦ comparison_run code term h r c m)

end SuperlinearMcsp.WordBlock.VM.Score

namespace SuperlinearMcsp.WordBlock.VM.Columns.Producer

open Expr WordRead Router RegularNetwork Column LaterScale PrimeScale VerifierSize
open Family FinalLayer LayoutFit PreparedInput
open scoped Classical

variable {H₀ H c n : ℕ} {G : Repeated H₀ H} (B : Packed G c n)

variable {off : ℕ} (i : B.out.sums.Layout) {ro : Data (wordSize H)}
    {D : Bits} {z : Fin B.length → Bool}

theorem check_runs (b : Room H₀ H) (hn : Small H₀ H n)
    (hr : Tables.Loaded ro off (2^(H/2)) (bank B)) (z : Fin B.length → Bool)
    (s : Data (wordSize H))
    (ht₀ : Slices.Tape s (wordIndex H) Choices.origin (Columns.packed (B.z (B.cube.symm z)))) :
    (check B off i).Runs ro s (groups H₀ H * n^12)
      (fun t ↦ Slices.Tape t (wordIndex H) Choices.origin (Columns.packed (B.z (B.cube.symm z))) ∧
        (t (first (wordSize H)) ≠ 0 ↔ B.out.sums.which (B.cube.symm z) = i)) := by
  apply Fragment.Runs.weaken _ (score_time B (off := off) i b hn) (fun _ ↦ id)
  apply (VM.Score.program_run (score_inputs B i b hn hr z) ht₀).then_run
  intro t ht
  have ha := b.word
  have hl := b.large
  have hd := b.stack
  apply (decision B i).finish ht.1 _ (hn.single.trans hn.room) (by omega) (by omega)
    (right_loaded B i hr (.inr ()))
  rw [← (decision B i).answers (row_bits H₀ H)]
  exact ht.2

end SuperlinearMcsp.WordBlock.VM.Columns.Producer
