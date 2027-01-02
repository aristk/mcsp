/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRankTable

/-!
# VM test for one leaf of the ranked forest
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open Expr ProgramISA WordRead Packet Streams Evaluator RankedLeaves Slices
open Control (Format)
open scoped Classical

variable {a k i H n base C : ℕ} {f : Format} {ro s : Data a}
  {c r : Expr} {src : ℕ → Expr} {K : Weighted.Kernel 2}
  {short : Bits} {xs : List Input}

def leaf (f : Format) (H base : ℕ) (c r : Expr) (src : ℕ → Expr) :=
  let x := index f c r
  let z := gather src (params f H base x) f.d 0
  output f H base (pack H x z)

def leafCost (d C : ℕ) := 2*C+14 + d*(9*(2*C+6)+17)

theorem leaf_cost (f : Format) (H base : ℕ)
    (hc : c.cost ≤ C) (hr : r.cost ≤ C) (hs : ∀ i, (src i).cost ≤ C) :
    (leaf f H base c r src).cost ≤ leafCost f.d C := by
  let x := index f c r
  have hx : x.cost ≤ 2*C+3 := by rw [show x = index f c r from rfl,index_cost]; omega
  have hq (j : ℕ) (p : Param) : (params f H base x j p).cost ≤ 2*C+6 :=
    (params_cost f H base x j p).trans (by omega)
  have hz := gather_cost (src := src) (fun j ↦ (hs j).trans (by omega : C ≤ 2*C+6)) hq f.d 0
  change (output f H base (pack H x (gather src (params f H base x) f.d 0))).cost ≤ _
  rw [output,Tables.lookup_cost,pack_cost,leafCost]
  omega

theorem leaf_ok (hf : Fits f H k a) (hl : Loaded ro base K f H k)
    (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (hi : i < (leaves f H (group short xs)).length)
    (hc : Gives ro s c (cached f (group short xs))) (hr : Gives ro s r i)
    (ht : Sources ro s f k src xs 0) :
    Gives ro s (leaf f H base c r src)
      (Weighted.intervalProduct K short xs (atRank f H (group short xs) i)).val := by
  have hx := index_ok hf hg (hi.trans_le (bound f H _)) hc hr
  have hp := params_ok hf hl hg hs hi hx
  have hw : (xs.map (fragment (atRank f H (group short xs) i))).flatten.length ≤ a := by
    rw [payload_length (within hi).aligned]
    exact (RankedLeaves.fits hs hi).trans ((Nat.div_le_self _ _).trans hf.large)
  have hz := gather_result hf.width (within hi) hg.ports hw ht hp
  have hd : xs.length = f.d := by simpa [group] using hg.count
  rw [hd] at hz
  apply output_ok hf hl hg hs hi hx
  simp only [payload,offsets hg hi]
  exact hz

theorem zero_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  have h : v.val = 0 ∨ v.val = 1 := by have := ZMod.val_lt v;omega
  have he := ZMod.natCast_zmod_val v
  rcases h with h | h <;> rw [h] at he <;> simp only [Nat.cast_zero,Nat.cast_one] at * <;> tauto

theorem verify (hf : Fits f H k a) (hl : Loaded ro base K f H k)
    (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (hi : i < (leaves f H (group short xs)).length)
    (hc : Gives ro s c (cached f (group short xs))) (hr : Gives ro s r i)
    (ht : Sources ro s f k src xs 0)
    (hlen : (leaf f H base c r src).cost ≤ C) (hm : localSize a + C ≤ half a) :
    Effect (Effect.test a (leaf f H base c r src)) ro s (C+2) s
      (Weighted.intervalProduct K short xs (atRank f H (group short xs) i)) := by
  have hv := leaf_ok hf hl hg hs hi hc hr ht
  apply Effect.mono (T := (leaf f H base c r src).cost + 2) _ (by omega)
  apply Effect.check _ _ _ (by have := depth_le_cost (leaf f H base c r src); omega)
  generalize Weighted.intervalProduct K short xs (atRank f H (group short xs) i) = v at *
  rcases zero_one v with rfl | rfl
  · exact ⟨fun _ ↦ rfl,fun hn ↦ (hn hv.zero).elim⟩
  · exact ⟨fun he ↦ (hv.ne (by decide) he).elim,fun _ ↦ rfl⟩

end SuperlinearMcsp.WordBlock.VM.Rank
