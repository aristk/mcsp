/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRankKey
import SuperlinearMcsp.VMTable

/-!
# The rank table, expanded into fixed-stride banks for the VM
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open Expr ProgramISA WordRead Packet Streams Evaluator RankedLeaves Slices
open Control (Format Group)
open scoped Classical

variable {a k i H n base t : ℕ} {f : Format} {g : Group}
  {ro s : Data a} {c r z x : Expr} {K : Weighted.Kernel 2}
  {short : Bits} {xs : List Input}

inductive Field (d : ℕ) where
  | count
  | part (j : Fin d) (p : Param)
  | answer
  deriving DecidableEq, Fintype

def tables (K : Weighted.Kernel 2) (f : Format) (H k : ℕ) : Field f.d → ℕ → ℕ
  | .count, x => (leaves f H (recover f x)).length
  | .part j p, x => Slices.part k ((entry f H x).1.getD j.val ⟨0,0⟩) p
  | .answer, x => RankedLeaves.answer K f H x

def countExpr (f : Format) (H base : ℕ) (c : Expr) :=
  Tables.lookup base (2^(H/2)) (Field.count (d := f.d)) c

def params (f : Format) (H base : ℕ) (x : Expr) (j : ℕ) (p : Param) :=
  if h : j < f.d then
    Tables.lookup base (2^(H/2)) (Field.part ⟨j,h⟩ p) x
  else .const 0

def output (f : Format) (H base : ℕ) (x : Expr) :=
  Tables.lookup base (2^(H/2)) (Field.answer (d := f.d)) x

abbrev Loaded (ro : Data a) (base : ℕ) (K : Weighted.Kernel 2) (f : Format) (H k : ℕ) :=
  Tables.Loaded ro base (2^(H/2)) (tables K f H k)

theorem count_ok (hf : Fits f H k a) (hl : Loaded ro base K f H k)
    (hg : g.Valid f) (hc : Gives ro s c (cached f g)) :
    Gives ro s (countExpr f H base c) (leaves f H g).length := by
  apply Tables.read hl _ ((cached_lt hg).trans_le hf.cache) hc
  · simp [tables,recover_exact hg]
  · exact (bound f H g).trans_lt hf.small

theorem params_cost (f : Format) (H base : ℕ) (x : Expr) (j : ℕ) (p : Param) :
    (params f H base x j p).cost ≤ x.cost+3 := by
  unfold params
  split
  · rw [Tables.lookup_cost]
  · simp [cost]

theorem params_ok (hf : Fits f H k a) (hl : Loaded ro base K f H k)
    (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (hi : i < (leaves f H (group short xs)).length)
    (hx : Gives ro s x (key f (cached f (group short xs)) i)) :
    Parameters ro s k (params f H base x) (atRank f H (group short xs) i) xs 0 := by
  intro j hj p
  have hc : xs.length = f.d := by simpa [group] using hg.count
  have hj' : j < f.d := hj.trans_eq hc
  have hk := (key_fits hf.header hg (hi.trans_le (bound f H _))).trans_le hf.short
  let I := atRank f H (group short xs) i
  have ht := RankedLeaves.within hi
  have hu : (shape xs[j]).Valid f := hg.ports _ (List.mem_map_of_mem (List.getElem_mem hj))
  rw [zero_add,params,dite_eq_left hj']
  apply Tables.read hl _ (show key f (cached f (group short xs)) i < 2^(H/2) by omega) hx
  · simp only [tables,offsets hg hi]
    change Slices.part k (((xs.map shape).map (locate I)).getD j ⟨0,0⟩) p = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hj),
      Option.getD_some,List.getElem_map,List.getElem_map]
  · apply part_lt hf.width
    · exact (locate_bounds ht hu).1.trans_le
        ((Nat.pow_le_pow_right (by decide : 0 < 2) hf.field).trans
          (hf.short.trans hf.address))
    · have hlen : (locate I (shape xs[j])).len ≤
          ((xs.map shape).map (locate I) |>.map Span.len).sum := by
        apply List.le_sum_of_mem
        exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hj)))
      rw [sum_locations ht.aligned] at hlen
      exact hlen.trans ((RankedLeaves.fits hs hi).trans ((Nat.div_le_self _ _).trans hf.large))

theorem output_ok (hf : Fits f H k a) (hl : Loaded ro base K f H k)
    (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (hi : i < (leaves f H (group short xs)).length)
    (hx : Gives ro s x (key f (cached f (group short xs)) i))
    (hz : Gives ro s z (payload f H k short xs i)) :
    Gives ro s (output f H base (pack H x z))
      (Weighted.intervalProduct K short xs (atRank f H (group short xs) i)).val := by
  have hw : H/4 ≤ wordWidth k := ((Nat.div_le_self _ _).trans hf.large).trans_eq hf.width.symm
  have hu := (address_fits hf.header hg hs hw hi).2
  exact Tables.read hl Field.answer hu (pack_ok hf hx hz hu) (correct K hf.header hg hs hw hi)
    ((ZMod.val_lt _).trans_le hf.pos)

end SuperlinearMcsp.WordBlock.VM.Rank
