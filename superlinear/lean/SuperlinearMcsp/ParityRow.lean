/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PrivateFactors
import SuperlinearMcsp.ParityProbe
import SuperlinearMcsp.RowCompiler

/-!
# A parity probe at every visit of a recursive row

In characteristic two the signed weight is one. The 730 visits multiply
their values after summing each probe over a fresh set of private bits.
The private bits of the row itself are still shared by the child bundles.
-/

noncomputable section

namespace SuperlinearMcsp.ParityProbe

open ParityCost RowPins LookupRows BatchRows Records Disagreements
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {m q n h w r d a g C : ℕ}

def operandAt (s : Layer h w m q) (i : Visit) (v : Data h w m q) :=
  visits s.e s.addr s.τ s.code (s.base v.1 v.2) (s.lists v.2) i

theorem one_visit (s : Layer h w m q) (p : ParityProbe (2^h*w)) (hm : m = 2^r)
    (d : ℕ) {hw : h ≤ w} (ha : s.addr = labels h w hw) (he : Encoder s.code g) (i : Visit) :
    Computes (ports h w q d hm) (p.weight ∘ operandAt s i)
      (2*(2^h*g+2^h*w*3)+p.cost) := by
  let f (v : Data h w m q) (z : Fin p.guesses → Bool) :=
    p.circuit.eval (Fin.append (BinaryRelation.join (operandAt s i v)) z)
  let a := 2^h*g + 2^h*w*3
  refine ⟨p.guesses,a+(a+p.circuit.cost),f,by unfold a cost; omega,fun _ ↦ rfl,?_⟩
  intro n A x z hx hz
  apply with_constants
  intro B hAB hc
  have hb := (ports h w q d hm).more hx hAB
  have hu := (provided s ha hc hb).query (e := s.e) (τ := s.τ) (supplied s hc hb) he i
  rw [Fintype.card_fin,Fintype.card_fin] at hu
  exact p.copy hu (fun j ↦ hAB (hz j))

theorem all_visits (s : Layer h w m q) (p : ParityProbe (2^h*w)) (hm : m = 2^r)
    (d : ℕ) {hw : h ≤ w} (ha : s.addr = labels h w hw) (he : Encoder s.code g) :
    Computes (ports h w q d hm) (fun x ↦ s.weight p.weight x.1 x.2)
      (queryBudget (2^h) (2^h*w) g p.cost) := by
  have h := Computes.all (F := fun i ↦ p.weight ∘ operandAt s i) (one_visit s p hm d ha he)
  rw [visit_count] at h
  apply h.congr
  intro u
  have hu : (-1 : ZMod 2) = 1 := by decide
  simp only [Setup.weight,hu,one_pow,mul_one]
  rfl

theorem factor (s : Layer h w m q) (p : ParityProbe (2^h*w)) (hm : m = 2^r)
    (hk : q+q = 2^d) (hb : 2^h / 2^20 ≤ m) (hp : Moves s.collect w a) (he : Encoder s.code g)
    {hw : h ≤ w} (ha : s.addr = labels h w hw) (hw' : 0 < w) :
    Computes (ports h w q d hm) (fun x ↦ (s.plan p.weight).factor x.1 x.2)
      (costs m q r d w a + queryBudget (2^h) (2^h*w) g p.cost + 1) := by
  apply ((check_gates s hm hk hb hp ha hw').computes.mul (all_visits s p hm d ha he)).congr
  intro x
  by_cases h : s.checks x.1 x.2 <;> simp [Setup.plan,h]

theorem block (hh : 256 ≤ h) (hw : 2*h ≤ w) (s : LocalData h w)
    (p : ParityProbe (2^h*w)) (ha : s.addr = labels h w (by omega))
    (hi : s.idx = banks (2^h))
    (htag : s.tag = SlotBits.tag (rowCount h) w (short_bound hh hw))
    (hp : Moves s.collect w a) (he : Encoder s.code g)
    (hb : a ≤ C*(2^h*w)) (hg : g ≤ C*w) :
    BlockCost (BatchCost.input h w) (BatchCost.small h w) (s.plan p.weight)
      (coefficient C * (p.cost + 2^h*w)) := by
  have hL := lanes hh
  have hk : slotsPerBank h + slotsPerBank h ≤ 2^h := by omega
  have hm := length h
  have ht := BatchCost.short_length hh
  have hq : 2^h/2^20 ≤ rowCount h := by unfold rowCount; omega
  have h₀ := ChoicePorts.compact_row h w hm ht
  have h₁ := factor s p hm ht hq hp he ha (by omega)
  exact BlockCost.parity h₀ h₁ (front s ha hi htag hp) (rear h w)
    (row_bound rfl hk (by omega) (by omega) hb hg p.cost)

end SuperlinearMcsp.ParityProbe
