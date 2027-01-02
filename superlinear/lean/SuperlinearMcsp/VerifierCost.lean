/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VerifierPanel

/-!
# Realizing the local RAM computation by a bounded-degree repeated block

The parameters count the state encoding, decoding and legality checks,
one tick, one addition, one memory scan and the common routing test.
-/

noncomputable section

namespace SuperlinearMcsp.VerifierPanel

open Execution ChoiceTape BoundedRam Router XorNetwork
open ParityCost LocalVerifier ScheduledRam VerifierTotal
open scoped Classical

variable {σ : Type} {ℓ H a c k j l w g cap m : ℕ}

abbrev choices (P : Ports (State σ)) (ℓ H a : ℕ) :=
  SlotBits.boolean.pair (P.pair ((TickCost.draws a (ticks H)).pair
    (SortBlock.pins ℓ (blockSize H) (runs ℓ H) H (a+1))))

def witnessCharge (ℓ H a j : ℕ) :=
  1 + (j + (ticks H*(a+(a+1)+1+1) +
    SortBlock.cost ℓ (blockSize H) (runs ℓ H) H (a+1) + 1) + 1) + 1

variable {P : Ports (State σ)} {p : Code σ} {r : Check ℓ H a}

theorem compact (hj : Compact P j) (hh : 4 ≤ H) :
    Compact (choices P ℓ H a) (witnessCharge ℓ H a j) :=
  SlotBits.compact_boolean.pair (hj.pair ((TickCost.compact_draws _ _).pair
    (SortBlock.compact (doubled (by omega)))))

def serviceCharge (ℓ H c w : ℕ) := 2^H*(c+(ℓ+1)*w)+2*(ℓ*w)

abbrev external (P : Ports (State σ)) (ℓ H a : ℕ) :=
  (lines (Input ℓ H)).pair (choices P ℓ H a)

abbrev message (P : Ports (State σ)) (ℓ H a : ℕ) :=
  MemoryLink.pins P ℓ (blockSize H) (runs ℓ H) (a+1)

theorem index (ℓ H : ℕ) :
    Prepares (lines (Input ℓ H)) (TickCost.digits ℓ) label 0 := by
  apply Prepares.free
  intro n A x hx j
  have he (u : Entry ℓ H) : (label u).val.testBit j.val = u (Sum.inl j) :=
    (asBits_at (label u) j).symm.trans (congrFun ((asBits ℓ).apply_symm_apply _) j)
  simp only [Function.comp_apply,he]
  exact hx _

variable (hh : 4 ≤ H) (hp : TickCost.InstructionCost P p a c) (hw : TickCost.Addition (a+1) w)

include hp hw in
theorem prepare :
    Prepares (external P ℓ H a) (ports P ℓ (blockSize H) (runs ℓ H) H (a+1))
      (fun z ↦ compute p hh z.1 z.2) (serviceCharge ℓ H c w) := by
  let T := external P ℓ H a
  have hi := (index ℓ H).prior
    (Prepares.free (P := T) (f := Prod.fst) (fun hx ↦ hx.1))
  have hd : Prepares T (TickCost.line P a (given H) (ticks H)) (fun z ↦ data z.1 z.2) 0 :=
    Prepares.free (fun hx ↦ ⟨fun i ↦ hx.1 (.inr i),hx.2.2.1,hx.2.2.2.1⟩)
  have he := (TickCost.prepared hp hw hh).prior (hi.both hd)
  intro n A j x hx hA
  obtain ⟨B,hAB,hB,hout⟩ := he x hx hA
  have hl := T.more hx hAB
  have hidx : (TickCost.digits ℓ).live B (fun i ↦ label (x i).1) := by
    intro i
    have hu (z : Entry ℓ H) : (label z).val.testBit i.val = z (Sum.inl i) :=
      (asBits_at (label z) i).symm.trans (congrFun ((asBits ℓ).apply_symm_apply _) i)
    simp only [hu]
    exact hl.1 _
  exact ⟨B,hAB,hB,hidx,hl.2.1,hl.2.2.1,hout.1,hout.2,hl.2.2.2.2⟩

include hp hw in
theorem sender :
    Prepares (external P ℓ H a) (message P ℓ H a)
      (fun z ↦ send p hh z.1 z.2) (serviceCharge ℓ H c w) :=
  (prepare hh hp hw).after (LocalVerifier.sending P _ _ _ _ (nonzero hh))

def testCharge (ℓ H a k c w g cap : ℕ) :=
  serviceCharge ℓ H c w + LocalVerifier.cost ℓ (blockSize H) (runs ℓ H) H (a+1) k g cap

include hp hw in
theorem consumer (q : State σ) (hℓ : 2*ℓ+1 ≤ H) (hP : Codec P k l) (hr : ReplayCost r g)
    (test : TwoScales.Test H cap) (ha : a+1 ≤ 16*H) :
    Computes ((external P ℓ H a).pair (message P ℓ H a))
      (fun z ↦ factor p q hh hℓ r z.1.1 z.1.2 z.2) (testCharge ℓ H a k c w g cap) := by
  let T := (external P ℓ H a).pair (message P ℓ H a)
  have hx : Prepares T (external P ℓ H a) Prod.fst 0 := Prepares.free (fun hz ↦ hz.1)
  have hy : Prepares T (message P ℓ H a) Prod.snd 0 := Prepares.free (fun hz ↦ hz.2)
  have ht := LocalVerifier.test q (allocation hℓ) r hP hr test (doubled (by omega)) (by omega) ha
  exact ht.pre (((prepare hh hp hw).prior hx).both hy)

def connections (ℓ H a k : ℕ) :=
  MemoryLink.bits ℓ (blockSize H) (runs ℓ H) (a+1) k

def volumeBound (ℓ H a k l j c w g cap : ℕ) :=
  volume (ℓ+given H) (connections ℓ H a k) (serviceCharge ℓ H c w)
    (witnessCharge ℓ H a j) (testCharge ℓ H a k c w g cap)
    (MemoryLink.readCost ℓ (runs ℓ H) (a+1) l)

set_option synthInstance.maxSize 2048

include hp hw in
theorem realize [Fintype σ] (q : State σ) (hℓ : 2*ℓ+1 ≤ H)
    (hP : Codec P k l) (hj : Compact P j) (hr : ReplayCost r g)
    (test : TwoScales.Test H cap) (ha : a+1 ≤ 16*H)
    (room : volumeBound ℓ H a k l j c w g cap ≤ m) :
    Realized ℓ m (connections ℓ H a k)
      (aggregate (send p hh) (factor p q hh hℓ r) MemoryLink.exchange) := by
  obtain ⟨L⟩ := MemoryLink.link (ℓ := ℓ) (s := blockSize H) (t := runs ℓ H) (b := a+1) hP
  apply realize_typed L (send p hh) (factor p q hh hℓ r)
    (compact hj hh) (sender hh hp hw) (consumer hh hp hw q hℓ hP hr test ha)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact room

end SuperlinearMcsp.VerifierPanel
