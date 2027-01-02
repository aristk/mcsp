/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.StatePins
import SuperlinearMcsp.BitwisePrepares
import SuperlinearMcsp.ProgramBlock

/-!
# Composing prepared machine signals into one scheduled RAM step

A caller prepares the outgoing state and the three nonconstant record fields
(address, old contents and new contents). The timestamp is the constant zero.
The row codec then turns these four fields into the access key at no gate cost.
-/

noncomputable section

namespace SuperlinearMcsp.TickCost

open Execution ChoiceTape BoundedRam AccessKeys AccessPins ParityCost
open ScheduledRam Memory StatePins WordOps
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {σ : Type} {a b c n : ℕ} {P : Ports (State σ)}

/-- The four fixed-width fields of one access row. -/
abbrev RowFields (b : ℕ) := Fin (2 ^ b) × (Fin (2 ^ b) × (Fin (2 ^ b) × Fin (2 ^ b)))

/-- Circuit inputs for the address, time, old value and new value fields. -/
def rowFieldsPorts (b : ℕ) : Ports (RowFields b) :=
  (integer (2 ^ b) b).pair
    ((integer (2 ^ b) b).pair ((integer (2 ^ b) b).pair (integer (2 ^ b) b)))

/-- Reassemble the fields in the lexicographic shape of `AccessKeys.Key`. -/
def keyOfFields (b : ℕ) (x : RowFields b) : AccessKeys.Key b :=
  toLex (x.1, toLex (x.2.1, toLex (x.2.2.1, x.2.2.2)))

private theorem field_val (b : ℕ) (w : Fin (2 ^ b)) :
    AccessKeys.field b w.val = w := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt w.isLt

private theorem prepares_congr {U V : Type} {R : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (h : Prepares R Q f cost)
    (he : ∀ u, f u = g u) : Prepares R Q g cost := by
  intro n A j x hx hs
  obtain ⟨B, hAB, hB, hout⟩ := h x hx hs
  have hfun : f ∘ x = g ∘ x := by
    funext z
    exact he (x z)
  exact ⟨B, hAB, hB, hfun ▸ hout⟩

/-- Converting a row-field bundle to an access key only rearranges the
fields, so it requires no gates. -/
theorem keyOfFields_prepares (b : ℕ) :
    Prepares (rowFieldsPorts b) (key b) (keyOfFields b) 0 := by
  apply Prepares.free
  intro n A x hx
  change (integer (2 ^ b) b).live A (fun z ↦ (x z).1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (x z).2.1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (x z).2.2.1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (x z).2.2.2) at hx
  change (integer (2 ^ b) b).live A (fun z ↦ (keyOfFields b (x z)).1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (keyOfFields b (x z)).2.1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (keyOfFields b (x z)).2.2.1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (keyOfFields b (x z)).2.2.2)
  simpa [keyOfFields]

/-- A random choice word is usable on halt and ordinary instructions only
when it is zero; guess instructions use it as their branch. -/
def choiceValid (p : Code σ) (s : State σ) (d : ℕ) : Prop :=
  match s with
  | .halt _ => d = 0
  | .live r => match p r with
    | .guess _ => True
    | .ordinary _ => d = 0

def selectedOperation (p : Code σ) (a : ℕ) (s : State σ) (z : Words a) : Step σ :=
  ScheduledRam.select (BoundedRam.clip a (a + 1) p) s z.1.val

/-- A nonzero unused choice rejects through the internal halt continuation. -/
theorem select_invalid (p : Code σ) (a d : ℕ) (s : State σ)
    (h : ¬ choiceValid p s d) :
    ScheduledRam.select (BoundedRam.clip a (a + 1) p) s d = .internal (.halt false) := by
  cases s with
  | halt accepted =>
    have hd : d ≠ 0 := by
      intro he
      apply h
      simp [choiceValid, he]
    simp [ScheduledRam.select, hd]
  | live r =>
    cases he : p r with
    | guess next =>
      simp [choiceValid, he] at h
    | ordinary act =>
      have hd : d ≠ 0 := by
        intro heq
        apply h
        simp [choiceValid, he, heq]
      simp [ScheduledRam.select, BoundedRam.clip, he, hd]

/-- The actual next-state signal selected by the machine code. -/
def nextSignal (p : Code σ) (a : ℕ) (u : State σ × Words a) : State σ :=
  ScheduledRam.next u.2.2.val (selectedOperation p a u.1 u.2)

/-- The access-row signals of the actual selected operation. Address and data
are represented at width `a+1`, including the reserved dummy address. -/
def rowSignals (p : Code σ) (a : ℕ) (u : State σ × Words a) : RowFields (a + 1) :=
  let op := selectedOperation p a u.1 u.2
  (AccessKeys.field (a + 1) (ScheduledRam.addr (2 ^ a) op),
    (AccessKeys.field (a + 1) 0,
      (AccessKeys.field (a + 1) u.2.2.val,
        AccessKeys.field (a + 1) (ScheduledRam.after u.2.2.val op))))

/-- The explicit output tuple for one real instruction step. -/
def stepSignals (p : Code σ) (a : ℕ) (u : State σ × Words a) :
    State σ × RowFields (a + 1) :=
  (nextSignal p a u, rowSignals p a u)

/-- The signal tuple is exactly `TickCost.step`, followed by zero-gate row
reassembly. -/
theorem step_eq_signals (p : Code σ) (a : ℕ) (u : State σ × Words a) :
    step p 0 u.1 u.2 =
      ((stepSignals p a u).1, keyOfFields (a + 1) (stepSignals p a u).2) := by
  dsimp [step, stepSignals, nextSignal, rowSignals, selectedOperation,
    ScheduledRam.record, ScheduledRam.addr, ScheduledRam.after, keyOfFields,
    AccessKeys.pack]

/-- If the selected operation is internal, its record is a dummy at the
reserved address and has zero new contents. -/
theorem internal_padding (p : Code σ) (a : ℕ) (u : State σ × Words a)
    (s : State σ)
    (hop : selectedOperation p a u.1 u.2 = .internal s) :
    rowSignals p a u =
      (AccessKeys.field (a + 1) (2 ^ a),
        (AccessKeys.field (a + 1) 0,
          (AccessKeys.field (a + 1) u.2.2.val, AccessKeys.field (a + 1) 0))) := by
  simp [rowSignals, hop, ScheduledRam.addr, ScheduledRam.after]

/-- Consistency with a memory blank at the reserved address forces the unused
old-value draw of an internal step to zero. -/
theorem unused_draw_zero {m : Memory.Mem} (p : Code σ) (a : ℕ)
    (u : State σ × Words a) (s : State σ)
    (hblank : m (2 ^ a) = 0)
    (hop : selectedOperation p a u.1 u.2 = .internal s)
    (hconsistent : Memory.consistent m
      [ScheduledRam.record (2 ^ a) 0 u.2.2.val
        (selectedOperation p a u.1 u.2)]) : u.2.2.val = 0 := by
  have hhead := hconsistent.1
  have haddr : (ScheduledRam.record (2 ^ a) 0 u.2.2.val
      (selectedOperation p a u.1 u.2)).addr = 2 ^ a := by
    simp [ScheduledRam.record, ScheduledRam.addr, hop]
  rw [haddr] at hhead
  exact hhead.trans hblank

/-- The clipped operation always fits in the four fixed-width row fields. -/
theorem step_record_fits (p : Code σ) (a : ℕ) (u : State σ × Words a) :
    LogBuffer.Fits (a + 1)
      (ScheduledRam.record (2 ^ a) 0 u.2.2.val (selectedOperation p a u.1 u.2)) := by
  have hop := ScheduledRam.fits (BoundedRam.clip a (a + 1) p)
    (ScheduledRam.bounded a (a + 1) p) u.1 u.2.1.val
  have hbase : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hpow : 0 < 2 ^ a := Nat.two_pow_pos a
    omega
  exact ScheduledRam.record_fit hop hbase (by omega) u.2.2.isLt

/-- Fixed-width field rows always decode back to their complete four-field
record. -/
theorem step_record_read (p : Code σ) (a : ℕ) (u : State σ × Words a) :
    AccessKeys.read ((step p 0 u.1 u.2).2) =
      ScheduledRam.record (2 ^ a) 0 u.2.2.val (selectedOperation p a u.1 u.2) := by
  rw [step_eq_signals p a u]
  have hrow : keyOfFields (a + 1) (stepSignals p a u).2 =
      AccessKeys.pack (a + 1)
        (ScheduledRam.record (2 ^ a) 0 u.2.2.val (selectedOperation p a u.1 u.2)) := by
    simp [stepSignals, rowSignals, keyOfFields, ScheduledRam.record,
      ScheduledRam.addr, ScheduledRam.after, selectedOperation, AccessKeys.pack,
      AccessKeys.field]
  rw [hrow]
  exact AccessKeys.read_pack (step_record_fits p a u)

/-- `InstructionCost` can be assembled from the real continuation, address
and new-content circuits. The old-content field is a free projection of the
second draw; the timestamp is the constant zero. -/
theorem instructionCost_of_signals (p : Code σ) (a cnext caddr cafter : ℕ)
    (hnext : Prepares (P.pair (draw a)) P
      (fun u ↦ nextSignal p a u) cnext)
    (haddr : Prepares (P.pair (draw a)) (integer (2 ^ (a + 1)) (a + 1))
      (fun u ↦ (rowSignals p a u).1) caddr)
    (hafter : Prepares (P.pair (draw a)) (integer (2 ^ (a + 1)) (a + 1))
      (fun u ↦ (rowSignals p a u).2.2.2) cafter) :
    InstructionCost P p a (cnext + caddr + cafter + 4) := by
  let Input := P.pair (draw a)
  have htime : Prepares Input (integer (2 ^ (a + 1)) (a + 1))
      (fun _ ↦ AccessKeys.field (a + 1) 0) 0 := by
    apply Prepares.fixed
    intro n A x hconst hx i
    change (fun _ ↦ (AccessKeys.field (a + 1) 0).val.testBit i.val) ∈ A
    simpa [AccessKeys.field] using hconst false
  have hbefore₀ : Prepares Input (integer (2 ^ (a + 1)) (a + 1))
      (fun u ↦ u.2.2) 0 :=
    Prepares.free (fun hx ↦ hx.2.2)
  have hbefore : Prepares Input (integer (2 ^ (a + 1)) (a + 1))
      (fun u ↦ AccessKeys.field (a + 1) u.2.2.val) 0 :=
    prepares_congr hbefore₀ (fun u ↦ (field_val (a + 1) u.2.2).symm)
  have hrow := haddr.both (htime.both (hbefore.both hafter))
  have htuple := hnext.both hrow
  have hpack := (keyOfFields_prepares (a + 1)).lift P
  have hpacked := htuple.then_do hpack
  have heq : (fun u ↦
      ((stepSignals p a u).1, keyOfFields (a + 1) (stepSignals p a u).2)) =
      (fun u ↦ step p 0 u.1 u.2) := by
    funext u
    exact (step_eq_signals p a u).symm
  have hout := prepares_congr hpacked (fun u ↦ congrFun heq u)
  have hcost : cnext + (caddr + (0 + (0 + cafter))) + 0 ≤
      cnext + caddr + cafter + 4 := by omega
  exact hout.mono hcost

/-- The full step row is a valid width-`a+1` access key. -/
theorem step_key_fits (p : Code σ) (a : ℕ) (u : State σ × Words a) :
    LogBuffer.Fits (a + 1) (AccessKeys.read ((step p 0 u.1 u.2).2)) := by
  rw [step_record_read]
  exact step_record_fits p a u

end SuperlinearMcsp.TickCost
