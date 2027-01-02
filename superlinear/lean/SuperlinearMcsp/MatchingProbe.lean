/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingGuesses

/-!
# Charging the two full addresses and one payload in a tagged mask
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open Splice (Pair)
open ParityCost
open BatchRows (K W X)
open Research.LookupBank Research.B2 Research.WireBuild Wires
open scoped Classical

variable {h w n : ℕ} {A : Set (Table n)}

theorem append_ready {a b : ℕ} {u : Bundle n (Fin a)} {v : Bundle n (Fin b)}
    (hu : Ready A u) (hv : Ready A v) :
    Ready A (fun x ↦ Fin.append (u x) (v x)) := by
  intro i
  change (fun x ↦ bit (Fin.append (u x) (v x) i)) ∈ A
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]
    exact hu _
  · simp only [Fin.append_right]
    exact hv _

theorem pad_ready {I J : Type} (e : I ↪ J) {u : Bundle n I} (hc : Constants A)
    (hu : Ready A u) :
    Ready A (fun x ↦ Function.extend e (u x) (fun _ ↦ 0)) := by
  intro i
  change (fun x ↦ bit (Function.extend e (u x) (fun _ ↦ 0) i)) ∈ A
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    simp only [e.injective.extend_apply]
    exact hu j
  · simp only [Function.extend_apply' _ _ _ hi]
    exact hc (bit 0)

def codeCost (h w : ℕ) := 2^h * (65568 * (w+(h+h)))

theorem chunk_cost (D : Config h w) (hc : Constants A)
    (e : X h w ≃ K h × W w)
    (u : Bits n → K h → TaggedProbe.Label (K h) (W w))
    (hu : ∀ i, Ready A (fun x ↦ ConcreteProbe.join (u x i))) (r : Fin 9) :
    Wires.Cost A (fun x ↦ TaggedProbe.chunk e (ConcreteProbe.pack D.wire D.code) (u x) r)
      (codeCost h w) := by
  let v : Bundle n (K h × (Fin 8 × Fin (w + (h+h)))) :=
    fun x j ↦ D.code (ConcreteProbe.join (u x j.1)) j.2.1 j.2.2
  have hv : Wires.Cost A v (Fintype.card (K h) * (65568 * (w+(h+h)))) :=
    Wires.Cost.parallel (fun i ↦ (hu i).compute D.encode)
  rw [show Fintype.card (K h) = 2^h from Fintype.card_fin _] at hv
  refine (hv.follow (b := 0) ?_).mono (le_refl _)
  intro B hAB hb
  apply Ready.free
  intro j
  exact pad_ready D.wire (hc.more hAB) (hb.rewire (fun l ↦ ((e j).1,l))) (r,(e j).2)

abbrev Addresses (A : Set (Table n)) (a : Bits n → K h → K h) :=
  ∀ i, Ready A (fun x ↦ Records.address (2^h) h le_rfl (a x i))

variable (D : Config h w) (e : X h w ≃ K h × W w)
  {a p : Bits n → K h → K h} {z U V : Bits n → Pair (X h w)}

def maskCost (h w : ℕ) := 2^h*w + codeCost h w

theorem mask_cost (hc : Constants A) (ha : Addresses A a) (hp : Addresses A p)
    (hz : PairCost A z (2^h*w)) (i : DirectEvaluation.MaskId) :
    PairCost A (fun x ↦ DirectEvaluation.maskAt e D.τ (ConcreteProbe.pack D.wire D.code)
      (a x) (p x) (z x) i) (maskCost h w) := by
  have hle : 2^h*w ≤ maskCost h w := Nat.le_add_right _ _
  rcases i with _ | i | r
  · exact ⟨hz.l.mono hle,hz.r.mono hle⟩
  · exact ⟨(hz.l.rewire (Disagreements.inner e (D.τ i))).mono hle,
      (hz.r.rewire (Disagreements.inner e (D.τ i))).mono hle⟩
  · constructor
    · apply hz.l.follow
      intro B hAB hu
      apply chunk_cost D (hc.more hAB) e (fun x ↦ TaggedProbe.left e (a x) (z x))
      intro k
      exact append_ready (hu.rewire (fun j ↦ e.symm (k,j)))
        (append_ready ((hc.more hAB).fixed (Records.address (2^h) h le_rfl k))
          ((ha k).more hAB))
    · apply hz.r.follow
      intro B hAB hu
      apply chunk_cost D (hc.more hAB) e (fun x ↦ TaggedProbe.right e (p x) (z x))
      intro k
      exact append_ready (hu.rewire (fun j ↦ e.symm (k,j)))
        (append_ready ((hp k).more hAB)
          ((hc.more hAB).fixed (Records.address (2^h) h le_rfl k)))

def visitCost (h w : ℕ) := maskCost h w + 2^h*w*3

theorem probe_cost (hc : Constants A) (ha : Addresses A a) (hp : Addresses A p)
    (hz : PairCost A z (2^h*w)) (hu : Both A U) (hv : Both A V) (i : DirectEvaluation.Call) :
    PairCost A (fun x ↦ DirectEvaluation.probe e D.τ (ConcreteProbe.pack D.wire D.code)
      (a x) (p x) (z x) (U x) (V x) i) (visitCost h w) := by
  have hle : 2^h*w ≤ visitCost h w :=
    (Nat.le_add_right _ (codeCost h w)).trans (Nat.le_add_right _ _)
  have he : Fintype.card (X h w) = 2^h*w := Fintype.card_fin _
  rcases i with i | ⟨i,b⟩
  · fin_cases i
    · exact ⟨hz.l.mono hle,hz.r.mono hle⟩
    · exact hu.free _
    · exact hv.free _
    · exact hu.add hv (he.le.trans hle)
  · have hm := mask_cost D e hc ha hp hz i
    have H := hm.splice hu hv
    have H' := hm.splice hv hu
    rw [he] at H H'
    cases b
    · exact H'
    · exact H

abbrev Visit := Fin 5 × DirectEvaluation.Call

def operand (s : Data h w) (i : Visit) (v : Request h w) :=
  DirectEvaluation.visits s.e s.τ s.code (s.input v.1) (s.lists v.2) i

variable {x : Bits n → Request h w}

theorem supplied (s : Data h w) (hc : Constants A) (hx : (incoming h w).live A x) :
    Supplied A (fun b ↦ s.lists (x b).2) :=
  ⟨⟨hc.fixed s.fixed.1,hx.2.1.1⟩,⟨hc.fixed s.fixed.2.1,hx.2.1.2.1⟩,
    ⟨hx.2.1.2.2.1,hc.fixed s.fixed.2.2.1⟩,⟨hx.2.1.2.2.2,hc.fixed s.fixed.2.2.2⟩⟩

theorem visits (y : Records.Prescribed (X h w)) (hc : Constants A)
    (hx : (incoming h w).live A x) (i : Visit) :
    PairCost A (operand (D.layer y) i ∘ x) (visitCost h w) := by
  let s := D.layer y
  have ha : Addresses A (fun b ↦ (x b).1.a) := fun j ↦ hx.1.a j
  have hp : Addresses A (fun b ↦ (x b).1.p) := fun j ↦ hx.1.p j
  have hd : Both A (fun b ↦ (s.input (x b).1).data) :=
    ⟨fun i ↦ hx.1.x (s.e i).1 (s.e i).2,fun i ↦ hx.1.y (s.e i).1 (s.e i).2⟩
  have hl := supplied s hc hx
  have swapped {u : Bits n → Pair (X h w)} (hu : Both A u) :
      Both A (fun b ↦ (u b).swap) := ⟨hu.r,hu.l⟩
  rcases i with ⟨i,j⟩
  fin_cases i
  · exact probe_cost D s.e hc ha hp (hl.one.free _) hl.two hl.three j
  · exact probe_cost D s.e hc ha hp (hl.one.add hd (Fintype.card_fin _).le) hl.two hl.three j
  · exact probe_cost D s.e hc ha hp (hl.two.free _) hl.one hl.three j
  · have H := probe_cost D s.e hc hp ha ((swapped hl.three).free _)
      (swapped hl.four) (swapped hl.one) j
    exact ⟨H.r,H.l⟩
  · have H := probe_cost D s.e hc hp ha ((swapped hl.four).free _)
      (swapped hl.three) (swapped hl.one) j
    exact ⟨H.r,H.l⟩

section Probe

variable (y : Records.Prescribed (X h w)) (P : ParityProbe (2^h*w))

theorem one_visit (i : Visit) :
    Computes (incoming h w) (P.weight ∘ operand (D.layer y) i)
      (2*visitCost h w+P.cost) := by
  let f (v : Request h w) (z : Fin P.guesses → Bool) :=
    P.circuit.eval (Fin.append (BinaryRelation.join (operand (D.layer y) i v)) z)
  let a := visitCost h w
  refine ⟨P.guesses,a+(a+P.circuit.cost),f,by unfold a ParityProbe.cost; omega,
    fun _ ↦ rfl,?_⟩
  intro n A x z hx hz
  apply with_constants
  intro B hAB hc
  exact P.copy (visits D y hc ((incoming h w).more hx hAB) i) (fun j ↦ hAB (hz j))

theorem all_visits :
    Computes (incoming h w) (fun u ↦ (D.layer y).weight u.1 u.2 P.weight)
      (600*(2*visitCost h w+P.cost+1)) := by
  have H := Computes.all (F := fun i ↦ P.weight ∘ operand (D.layer y) i) (one_visit D y P)
  rw [DirectEvaluation.call_count] at H
  exact H

end Probe

end SuperlinearMcsp.MatchingBatch
