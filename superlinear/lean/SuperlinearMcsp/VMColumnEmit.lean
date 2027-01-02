/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMColumnAssembly
import SuperlinearMcsp.VMWriteRun

/-!
# Executing the selected layout and its frame stores
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns.Producer

open Expr WordRead Router RegularNetwork Column LaterScale PrimeScale VerifierSize
open Family FinalLayer LayoutFit PreparedInput
open scoped Classical

variable {H₀ H c n : ℕ} {G : Repeated H₀ H} (B : Packed G c n)

variable {off : ℕ} (i : B.out.sums.Layout) {ro : Data (wordSize H)}
    {D : Bits} {z : Fin B.length → Bool}


theorem emit_runs (b : Settings H₀ H (ports H₀) (c+ports H₀) 8) (hn : Small H₀ H n)
    (hi : B.out.sums.which (B.cube.symm z) = i) (hr : Tables.Loaded ro off (2^(H/2)) (bank B))
    (hD : Image.Input ro D) (he : D.length = inputSize H₀ H)
    (s : Data (wordSize H))
    (ht : Slices.Tape s (wordIndex H) Choices.origin (Columns.packed (B.z (B.cube.symm z)))) :
    (emit B off i).Runs ro s (groups H₀ H * n^12)
      (Records.Prepared H₀ H (ports H₀) (frames H₀ H) (B.binary.wiring D z)) := by
  obtain ⟨S⟩ := writer_spec B i b hn hi hr hD he
  have hg : upper H < wordSize H := by
    have := hn.upper_le
    have := hn.single.trans hn.room
    have := b.size.large
    have := b.size.word
    omega
  have w := Write.run_correct S (rows B off i hn) (stack_fit b.size hn)
    (Nat.pow_lt_pow_right (by decide) hg) (external_room B D z b.size) rfl ht
  apply w.weaken (writer_time B D z b.size hn)
  intro v hv
  exact Write.prepared_of_plan (le_trans (by decide) base_low)
    (limit b.size (Nat.succ_pos _) (hn.degree.trans hn.single)) hv.1 hv.2

end SuperlinearMcsp.WordBlock.VM.Columns.Producer
