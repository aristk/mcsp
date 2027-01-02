/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMColumnScan
import SuperlinearMcsp.VMWriteSize

/-!
# Linking the score scans with the selected frame writer
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns.Producer

open Expr WordRead Router RegularNetwork Column LaterScale PrimeScale VerifierSize
open Family FinalLayer LayoutFit PreparedInput
open scoped Classical

variable {H₀ H c n : ℕ} {G : Repeated H₀ H} (B : Packed G c n)

variable {off : ℕ} {ro : Data (wordSize H)}

theorem emit_equal (i : B.out.sums.Layout) :
    (emit B off i).size = (emit B 0 i).size := by
  apply Write.run_size_congr
  · intro v
    rfl
  · intro v j'
    rfl
  · intro e
    rfl
  · intro v
    rfl
  · intro v
    exact Guide.equal _ _ _ _ _

theorem emit_size (b : Room H₀ H) (hn : Small H₀ H n) (i : B.out.sums.Layout) :
    (emit B off i).size ≤ columns H₀ H * n^12 := by
  have hm := (Nat.two_pow_pos _).trans_le (col_count (H₀ := H₀) b.large)
  have he := write_size hn.large hm hn.degree (vertices B) (edges B hn)
  exact (Write.run_size_bound _ _ _ _ _ _ _ _ _ _ _ (Nat.succ_pos _) (rows B off i hn)).trans
    (he.trans (scaled_restrict hn.large _ (by decide)))

theorem resolve : (program B off).size = (program B 0).size := by
  apply Cases.equal _ (emit_equal B)
  intro i
  exact (decision B i).equal _ _ _

theorem size (b : Room H₀ H) (hn : Small H₀ H n) :
    7*(program B off).size + (data B).length ≤ Rank.allowance H₀ H 8 :=
  total_size b hn B.layouts (fun i ↦ check_size B off i b hn) (emit_size B b hn) (bank B)

theorem load_bank (b : Settings H₀ H (ports H₀) (c+ports H₀) 8)
    (hn : Small H₀ H n)
    (hr : Image.Bank ro (Frontend.start H₀ H (ports H₀) (18+(program B off).size))
      (data B)) :
    Tables.Loaded ro (start B) (2^(H/2)) (bank B) := by
  rw [resolve] at hr
  have hw := b.location B.binary.kernel (size B (off := 0) b.size hn)
  rw [data,Tables.length] at hw
  exact ⟨hw,hr⟩

theorem runs (b : Room H₀ H) (hn : Small H₀ H n) (D : Bits)
    (z : Fin B.length → Bool)
    (hc : ∀ i s, Slices.Tape s (wordIndex H) Choices.origin
        (Columns.packed (B.z (B.cube.symm z))) →
      (check B off i).Runs ro s (groups H₀ H * n^12)
        (fun t ↦ Slices.Tape t (wordIndex H) Choices.origin (Columns.packed (B.z (B.cube.symm z))) ∧
          (t (first (wordSize H)) ≠ 0 ↔ B.out.sums.which (B.cube.symm z) = i)))
    (hw : ∀ s, Slices.Tape s (wordIndex H) Choices.origin
        (Columns.packed (B.z (B.cube.symm z))) →
      (emit B off (B.out.sums.which (B.cube.symm z))).Runs ro s (groups H₀ H * n^12)
        (Records.Prepared H₀ H (ports H₀) (frames H₀ H) (B.binary.wiring D z)))
    (s : Data (wordSize H)) (ht : Slices.Tape s (wordIndex H) Choices.origin (List.ofFn z)) :
    (program B off).Runs ro s (instructionLimit H₀ H / 8)
      (Records.Prepared H₀ H (ports H₀) (frames H₀ H) (B.binary.wiring D z)) := by
  rw [← match_bits B z] at ht
  exact (Cases.all_runs (emit := emit B off) hc hw ht).weaken
    (total_time b hn B.layouts) (fun _ ↦ id)

end SuperlinearMcsp.WordBlock.VM.Columns.Producer
