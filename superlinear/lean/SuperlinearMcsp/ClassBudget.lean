/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassAllowance
import SuperlinearMcsp.ClassDepth
import SuperlinearMcsp.ClassLengths
import SuperlinearMcsp.ClassLevels
import SuperlinearMcsp.ClassPlan
import SuperlinearMcsp.ClassPowers
import SuperlinearMcsp.ClassTally

/-!
# A single choice of widths meeting both the cost and depth bounds
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Shallow
open Claims (lam lam_pos)

set_option exponentiation.threshold 300

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem budget {n h r w F : ℕ} {c : ℝ} (hn : 2 ≤ n) (hl : 128*n.log2 ≤ n)
    (hl' : 2^277 ≤ n.log2) (he : h+r = n) (hgap : r ≤ 5*n.log2)
    (hw : n ≤ w) (hwidth : (w:ℝ) ≤ 2*n/lam)
    (hroom : 2^h*w+F+2^h*w ≤ 2^n) (hc : 0 < c)
    (ha : ((2^h*w+F : ℕ) : ℝ)+2*((2^h:ℕ):ℝ)*n+42*(n.log2:ℝ)*2^n/n ≤ c*2^n) :
    Nonempty (Plan n h r w F (limit n c) (lower n c)) := by
  obtain ⟨d,hd,hg,hlg,hgl,hdg⟩ := class_bits hl'
  have hg' : 32 ≤ 2^d := by omega
  obtain ⟨t,b,hh,hb,ht,htr,hr,htl,hth⟩ :=
    dictionary hl hn he hgap hw (by omega) hd hg' hlg hdg
  let a := dictionarySize d+b
  have hh' : h = a+d := hh.symm.trans (Nat.add_comm _ _)
  have hk : 2^h = 2^a*2^d := by rw [hh',pow_add]
  have hwide := enough_columns hwidth hg
  obtain ⟨L,U,A,B,hL,hL',hU,hU',hy,hf,hpair,hsingle,hJ⟩ :=
    lengths (by omega) hl (by omega) (by omega) htl w F (2^h)
  have hused : 2^h*w+F ≤ 2^n := (Nat.le_add_right _ _).trans hroom
  obtain ⟨hjoin,hcost⟩ := tally (by omega) hl hg' hk hw hwide hused hJ
  have hcover : w ≤ (A+B)*2^t :=
    hy.trans (Nat.mul_le_mul (Nat.le_add_right A B) hL')
  obtain ⟨s,hs',hs,hsj,hmin,hmax⟩ :=
    levels (by omega) he hth hw hcover hused hjoin
  have hprice := floor_cost hn ha (cost_bound (t := t) (by omega) hl hs (by omega) hcost)
  have hj : 2^a*(A+B) ≤ lower n c := by
    refine le_trans ?_ hprice
    unfold cost bankCost
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hdepth := depth_le hn hgl hth hsj hc hj
  have hlow : n ≤ 2^(t+s) := by
    rw [pow_add,mul_comm]
    exact (hw.trans hcover).trans (Nat.mul_le_mul_right _ hs)
  have hb' : b ≤ h := by unfold height at hh; omega
  exact ⟨⟨d,b,t,s,n-16*n.log2,L,U,A,B,hh,hb.trans (Nat.le_add_left _ _),
    by omega,ht,htr,hr,hL,hL',hU,hU',hy,hf,hpair,hsingle,hs,hs',hd,by omega,by omega,
    by omega,hdepth,hprice⟩⟩

end SuperlinearMcsp.RowClass
