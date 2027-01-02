/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMSettings
import SuperlinearMcsp.VMWrite

/-!
# Lengths, padding and scratch regions for the short-record pass
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open WordRead LaterScale PrimeScale VerifierSize FinalLayer RegularNetwork.Family
open scoped Classical

variable {H₀ H c n : ℕ}

open Accounting LayoutFit

variable {a k p N g d q : ℕ} {w : Wiring} {f : Control.Format}

theorem blocks_le (k x : ℕ) : Timeout.blocks k x ≤ x := by
  have hh : 0 < wordWidth k := Nat.two_pow_pos _
  apply Nat.le_of_lt_succ
  rw [Timeout.blocks,Nat.div_lt_iff_lt_mul hh,Nat.succ_mul]
  have := Nat.le_mul_of_pos_right x hh
  omega

theorem external_eq (hf : w.external.length = N*2^g) :
    Write.externalBitTotal N g f w = w.externalBits f := by
  have he : List.ofFn (fun i : Fin (N*2^g) ↦ Write.externalBits w f i.val) =
      w.external.map (packetStream f.positions) := by
    refine List.ext_getElem (by simp [hf]) ?_
    intro i hi hj
    have hh : i < w.external.length := by simpa using hj
    simp only [Write.externalBits,List.getElem_ofFn,List.getElem_map,Wiring.packet,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh,Option.getD_some]
  rw [Wiring.externalBits,Wiring.externalStreams,← he,List.length_flatten,List.map_ofFn]
  rfl

theorem external_le (k : ℕ) (hf : w.external.length = N*2^g) :
    (List.ofFn fun i : Fin (N*2^g) ↦
      Timeout.blocks k (Write.externalBits w f i.val).length).sum ≤ w.externalBits f := by
  rw [← external_eq hf,Write.externalBitTotal,List.sum_ofFn,List.sum_ofFn]
  exact Finset.sum_le_sum fun _ _ ↦ blocks_le _ _

def frames (H₀ H : ℕ) := 16 + groups H₀ H
def capacity (H₀ H : ℕ) := 2*groups H₀ H
def base (H₀ H d : ℕ) :=
  frames H₀ H + 2^Rank.shift d * (groups H₀ H + 2) + groups H₀ H + capacity H₀ H

theorem gap (hq : N * 2^g ≤ groups H₀ H) :
    frames H₀ H + 2^Rank.shift d * (groups H₀ H+2) ≤
      Write.indirectBase (capacity H₀ H) N g (base H₀ H d) := by
  unfold base Write.indirectBase Write.groupCount
  omega

theorem field_bound (hq : N * 2^g ≤ groups H₀ H)
    (b : Fin N) (i : Fin (2^g)) (slot : ℕ) (hs : slot ≤ d) :
    Rank.field d (frames H₀ H) (i.val + 2^g*b.val + 1) slot <
      Write.indirectBase (capacity H₀ H) N g (base H₀ H d) := by
  have hi : i.val + 2^g*b.val < groups H₀ H :=
    (finProdFinEquiv (b,i)).isLt.trans_le hq
  have hh : d < 2^Rank.shift d := Nat.lt_log2_self
  apply lt_of_lt_of_le _ (gap hq)
  have he := Nat.mul_le_mul_left (2^Rank.shift d)
    (show i.val + 2^g*b.val+1 ≤ groups H₀ H+1 by omega)
  rw [show groups H₀ H+2=groups H₀ H+1+1 by omega,Nat.mul_succ]
  unfold Rank.field
  omega

theorem base_low : 10 ≤ base H₀ H d := by unfold base frames;omega

theorem base_upper (b : Room H₀ H) (hd : 1 ≤ d) (hu : d ≤ U H) :
    base H₀ H d ≤ 32*(groups H₀ H * U H) := by
  have hg := rows_pos (H₀ := H₀) b.large
  have hs : 2^Rank.shift d ≤ 2*U H := by
    rw [Rank.shift,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ ((Nat.log2_self_le (by omega)).trans hu)
  have hh := Nat.mul_le_mul hs (show groups H₀ H + 2 ≤ 3 * groups H₀ H by omega)
  rw [show 2*U H*(3*groups H₀ H) = 6*(groups H₀ H*U H) by ring] at hh
  have hp := Nat.le_mul_of_pos_right (groups H₀ H) (Nat.two_pow_pos (H.log2/16+1))
  change groups H₀ H ≤ groups H₀ H * U H at hp
  unfold base frames capacity
  omega

theorem preserve {bs : Bits} {s t : Data a}
    (ht : Slices.Tape s k 16 bs) (hp : 16+Timeout.blocks k bs.length ≤ p)
    (he : Write.RangeAgree 16 p s t) : Slices.Tape t k 16 bs := by
  refine ⟨ht.fits,?_⟩
  intro i hi
  have hf := ht.fits
  have hq : 16+i < half a :=
    (show 16+i < localSize a by omega).trans_le (localSize_le _)
  exact (he _ (by rw [word_val hq];omega) (by rw [word_val hq];omega)).symm.trans (ht.data i hi)

end SuperlinearMcsp.WordBlock.VM.Columns
