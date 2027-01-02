/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMFrame

/-!
# Evaluating a group by a single loop over its terminal intervals
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open Expr ProgramISA WordRead Packet Streams Evaluator RankedLeaves Slices Fragment
open Control (Format)
open scoped Classical

variable {a k i H n base bank d : ℕ} {f : Format} {ro s : Data a}
  {short : Bits} {xs : List Input} {K : Weighted.Kernel 2}

structure Work (a d : ℕ) : Prop where
  low : 10 ≤ localSize a
  space : localSize a + leafCost d 14 ≤ half a

theorem Work.headroom (h : Work a d) : localSize a + 20 ≤ half a := by
  have hh := h.space
  unfold leafCost at hh
  omega

def evaluateLeaf (f : Format) (a H bank base : ℕ) :=
  leaf f H bank (cacheExpr f.d base) (dec a (cell 9)) (source f.d base)

def inner (f : Format) (a H bank base : ℕ) :=
  Effect.test a (evaluateLeaf f a H bank base) ;;ᵥ Countdown.decrement a 9

def start (f : Format) (H bank base : ℕ) :=
  countExpr f H bank (cacheExpr f.d base)

def program (f : Format) (a H bank base : ℕ) :=
  assignCode a (.const 9) (start f H bank base) ;;ᵥ Countdown.loop 9 (inner f a H bank base)

def time (f : Format) (H : ℕ) (short : Bits) (xs : List Input) :=
  23 + (leaves f H (group short xs)).length * (leafCost f.d 14 + 17)

theorem start_cost (f : Format) (H bank base : ℕ) : (start f H bank base).cost = 14 := rfl

theorem bounded (f : Format) (a H bank base : ℕ) :
    (evaluateLeaf f a H bank base).cost ≤ leafCost f.d 14 :=
  leaf_cost f H bank (by rw [cache_cost];decide) (by decide : 6 ≤ 14)
    (fun j ↦ le_of_eq (source_cost _ _ j))

theorem size (f : Format) (a H bank base : ℕ) :
    (program f a H bank base).size ≤ leafCost f.d 14 + 35 := by
  change (assignCode a (.const 9) (start f H bank base)).size +
    (Countdown.loop 9 (inner f a H bank base)).size ≤ _
  rw [assign_size,start_cost,Countdown.size]
  have h := bounded f a H bank base
  change 1 + 14 + 3 + (5 + ((Effect.test a (evaluateLeaf f a H bank base)).size + 10)) ≤ _
  rw [Effect.test_size]
  omega

theorem body (hf : Fits f H k a) (hl : Loaded ro bank K f H k) (hm : Work a f.d)
    (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (ht : Frame s f k base n short xs) (hc : Countdown.Value s 8 n) (hn : 0 < n)
    (hi : i < (leaves f H (group short xs)).length) :
    Effect (inner f a H bank base) ro (Expr.set s 9 (i+1)) (leafCost f.d 14 + 12)
      (Expr.set s 9 i) (Weighted.intervalProduct K short xs (atRank f H (group short xs) i)) := by
  have hlow := hm.low
  have hsize := hm.headroom
  have hr := Countdown.other hc (i+1) (by omega) (by omega : 9 < localSize a) (by decide)
  have he := ht.keep ((Kept.refl s).write (by decide : 9 < 10) hlow (i+1))
  have hi' : i+1 < 2 ^ a := lt_of_le_of_lt (Nat.succ_le_of_lt (hi.trans_le (bound f H _))) hf.small
  have hh := Countdown.self s 9 hi'
  have test := verify hf hl hg hs hi (he.cached hm.low hr hn ro)
    (Countdown.read ro (by omega) hh).pred (he.sources hm.low hr hn ro)
    (bounded f a H bank base) hm.space
  have hd := Countdown.tick ro (by omega) hh (by omega)
  rw [Countdown.overwrite] at hd
  exact test.append hd

theorem product_range (K : Weighted.Kernel 2) (f : Format) (H : ℕ)
    (short : Bits) (xs : List Input) :
    let L := leaves f H (group short xs)
    ((List.range L.length).map (fun i ↦
        Weighted.intervalProduct K short xs (atRank f H (group short xs) i))).prod =
      ((List.range' 0 f.positions).map (Weighted.value K short xs)).prod := by
  dsimp only
  rw [← RankedLeaves.product K f H short xs]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,List.getElem_range,atRank_eq (by simpa using hj)]

theorem group_ok (hf : Fits f H k a) (hl : Loaded ro bank K f H k) (hm : Work a f.d)
    (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (ht : Frame s f k base n short xs) (hc : Countdown.Value s 8 n) (hn : 0 < n)
    (hz : Countdown.Value s 9 0) :
    Effect (program f a H bank base) ro s (time f H short xs) s
      (((List.range' 0 f.positions).map (Weighted.value K short xs)).prod) := by
  have hlow := hm.low
  have hsize := hm.headroom
  let L := leaves f H (group short xs)
  let factors := fun i ↦ Weighted.intervalProduct K short xs (atRank f H (group short xs) i)
  have hh := Countdown.constant (show 9 < localSize a by omega) (by omega) (n := L.length)
    (Expr.set s 9) factors
    (fun j hj ↦ Countdown.self s 9 ((hj.trans (bound f H _)).trans_lt hf.small))
    (fun _ hi ↦ body hf hl hm hg hs ht hc hn hi)
  have hv : Gives ro s (start f H bank base) L.length :=
    count_ok hf hl hg (ht.cached hlow hc hn ro)
  have hdep : assignDepth (.const 9) (start f H bank base) ≤ 20 := by
    have := depth_le_cost (start f H bank base)
    rw [start_cost] at this
    unfold assignDepth
    rw [depth]
    omega
  have hp := Expr.write (by omega : 9 < localSize a) hv (by omega)
  rw [start_cost] at hp
  have hb := hp.prepend hh
  rw [Countdown.restore hz] at hb
  have he : ((List.range L.length).map factors).prod =
      ((List.range' 0 f.positions).map (Weighted.value K short xs)).prod :=
    product_range K f H short xs
  rw [he] at hb
  apply hb.mono
  change _ ≤ 23 + L.length * (leafCost f.d 14 + 17)
  simp only [Nat.mul_add]
  omega

end SuperlinearMcsp.WordBlock.VM.Rank
