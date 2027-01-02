/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RowPins
import SuperlinearMcsp.Mismatch

/-!
# The gate cost of the local factor of the parity recurrence

The product of relation values is a conjunction. The factor involving
the number of marks is one in characteristic two. Both flag counts,
the neighboring tags and the claim comparisons are charged separately.
-/

noncomputable section

namespace SuperlinearMcsp.RowPins

open ParityCost LookupRows BatchRows Records
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {m q n h w r d a g : ℕ} {hm : m = 2^r}

abbrev Relation (h w : ℕ) := Circuit (2^h*w+2^h*w)

def accepts (s : Layer h w m q) (R : Relation h w) (x : Data h w m q) :=
  Accepts (BinaryRelation.pairs R) s.e s.addr s.τ s.code (s.base x.1 x.2) (s.lists x.2)

def test (s : Layer h w m q) (R : Relation h w) (x : Data h w m q) :=
  s.checks x.1 x.2 ∧ accepts s R x

theorem weight (s : Layer h w m q) (R : Relation h w) (x : Data h w m q) :
    s.weight (BinaryRelation.asWeight R) x.1 x.2 = if accepts s R x then 1 else 0 := by
  have he : (-1 : ZMod 2) = 1 := by decide
  unfold Setup.weight
  rw [he,one_pow,mul_one]
  by_cases hx : accepts s R x
  · rw [ite_eq_left hx]
    have h := visits_iff.mpr hx
    apply Finset.prod_eq_one
    intro i _
    exact show val _ = 1 from by rw [BinaryRelation.mem_pairs.mp (h i)]; rfl
  · rw [ite_eq_right hx]
    exact not_ne_iff.mp (fun hh ↦ hx (nonzero_accepts (BinaryRelation.supported R) hh))

theorem factor (s : Layer h w m q) (R : Relation h w) (x : Data h w m q) :
    (s.plan (BinaryRelation.asWeight R)).factor x.1 x.2 = if test s R x then 1 else 0 := by
  simp only [Setup.plan,weight s R x,test]
  by_cases hc : s.checks x.1 x.2 <;> simp [hc]

theorem accept_gates (s : Layer h w m q) (R : Relation h w) (hm : m = 2^r)
    (d : ℕ) {hw : h ≤ w} (ha : s.addr = labels h w hw) (he : Encoder s.code g) :
    Checks (ports h w q d hm) (accepts s R) (queryBudget (2^h) (2^h*w) g R.cost) := by
  apply Checks.fixed
  intro n A x hc hx
  have ht := (provided s ha hc hx).check (supplied s hc hx) he s.e s.τ R
  rw [Fintype.card_fin] at ht
  exact ht

def countCost (m r : ℕ) := m*(2*(r+1))+4*(r+1)

theorem subset_gates (hm : m = 2^r) (b : ℕ) (hb : b ≤ m) :
    Checks (flags (Fin m)) (fun s ↦ s.card ≤ b) (countCost m r) := by
  have hi : m < 2^(r+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos r
    omega
  have ht := count_le (I := Fin m) (r+1) b (by simpa) (hb.trans_lt hi)
  rw [Fintype.card_fin] at ht
  exact ht

def costs (m q r d w a : ℕ) :=
  countCost m r + (countCost m r +
    (TracePins.localCost (q+q) d r + Mismatch.budget a q w + 1)+1)+1

theorem check_gates (s : Layer h w m q) (hm : m = 2^r) (hk : q+q = 2^d)
    (hb : 2^h / 2^20 ≤ m) (hp : Moves s.collect w a)
    {hw : h ≤ w} (ha : s.addr = labels h w hw) (hw' : 0 < w) :
    Checks (ports h w q d hm) (fun u ↦ s.checks u.1 u.2) (costs m q r d w a) := by
  let P := ports h w q d hm
  let S := fun u : Data h w m q ↦ s.marks u.2
  let T := fun u : Data h w m q ↦ u.2.2.2.1
  let Z := fun u : Data h w m q ↦ u.2.2.2.2
  have h₁ : Prepares P (flags (Fin m)) S 0 := Prepares.free (fun hx ↦ marks s hx)
  have h₂ : Prepares P (flags (Fin m)) T 0 := Prepares.free (fun hx ↦ hx.2.2.2.1)
  have h₃ : Prepares P (ChoicePorts.trace (q+q) d w hm) Z 0 :=
    Prepares.free (fun hx ↦ hx.2.2.2.2)
  have ht := Mismatch.build hp hw' (P := P) (s := S)
    (v := fun u ↦ s.saved u.1 u.2) (z := fun u ↦ (Z u).2.2)
    (fun hx ↦ marks s hx) (fun hc hx ↦ saved s ha hc hx) (fun hx ↦ hx.2.2.2.2.2.2)
  have hc := subset_gates hm _ hb
  have hu := (hc.free h₁).and ((hc.free h₂).and (((TracePins.checks w hm hk).free h₃).and ht))
  refine hu.congr ?_
  intro u
  simp only [Setup.checks,Fintype.card_fin,Function.comp_apply,S,T,Z]

theorem score (s : Layer h w m q) (R : Relation h w) (hm : m = 2^r) (hk : q+q = 2^d)
    (hb : 2^h / 2^20 ≤ m) (hp : Moves s.collect w a) (he : Encoder s.code g)
    {hw : h ≤ w} (ha : s.addr = labels h w hw) (hw' : 0 < w) :
    Checks (ports h w q d hm) (test s R)
      (costs m q r d w a + queryBudget (2^h) (2^h*w) g R.cost + 1) :=
  (check_gates s hm hk hb hp ha hw').and (accept_gates s R hm d ha he)

end SuperlinearMcsp.RowPins
