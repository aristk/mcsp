/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDecisionTime

/-!
# The compiled score program reads each column of the selected table bank
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns.Producer

open Expr WordRead Router RegularNetwork Column LaterScale PrimeScale VerifierSize
open Family FinalLayer LayoutFit PreparedInput
open scoped Classical

variable {H₀ H c n : ℕ} {G : Repeated H₀ H} (B : Packed G c n)

variable {off : ℕ} (i : B.out.sums.Layout) {ro : Data (wordSize H)}
    {D : Bits} {z : Fin B.length → Bool}

theorem score_inputs (b : Room H₀ H) (hn : Small H₀ H n)
    (hr : Tables.Loaded ro off (2^(H/2)) (bank B)) (z : Fin B.length → Bool) :
    VM.Score.Hypotheses (wordSize H) (upper H) n (budget H₀ H).columns
      (n^4) (wordIndex H) (Columns.packed (B.z (B.cube.symm z)))
      ((decision B i).code (row_bits H₀ H) (right B off i) (wordIndex H))
      ((decision B i).term (row_bits H₀ H) (B.cube.symm z)) ro := by
  have hh := b.word
  have hl := b.large
  have hu := hn.upper_le
  have hp := hn.single.trans hn.room
  exact ⟨by have := b.localSpace;omega,by omega,by omega,stack_fit b hn,
    (decision B i).costs _ _ hn.large,
    (decision B i).rows _ _ _ (b.safe B hn) hn.choice (by omega) (right_loaded B i hr)
      (b.score hn),
    (decision B i).bound _ _ (b.score hn)⟩

theorem score_time (b : Room H₀ H) (hn : Small H₀ H n) :
    VM.Score.programTicks (upper H)
      ((decision B i).code (row_bits H₀ H) (right B off i) (wordIndex H)) + 7 ≤
      groups H₀ H * n^12 := by
  rw [← rows_exact]
  exact (decision B i).ticks _ _ hn.large ((Nat.two_pow_pos _).trans_le (col_count b.large))
    (Nat.mul_le_mul_left _ hn.dimension)

end SuperlinearMcsp.WordBlock.VM.Columns.Producer
