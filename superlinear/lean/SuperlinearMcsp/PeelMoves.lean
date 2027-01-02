/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MoveWords
import SuperlinearMcsp.PeelGates

/-!
# Word routing for deterministic graph peeling

The data path routes an already selected edge through its fixed right endpoint.
The selector scan is developed below.
-/

namespace SuperlinearMcsp.PeelMoves

open SuperlinearMcsp.ParityCost
open SuperlinearMcsp.PeelGates
open SuperlinearMcsp.Compaction
open SuperlinearMcsp.Peeling
open DenseMcsp
open scoped BigOperators Classical

abbrev EdgeSlot (a : ℕ) := Fin a × Fin 8

private theorem sc_zeroVec {I O : Type} :
    DenseMcsp.SC (fun _ : I → ZMod 2 => fun _ : O => 0) 0 := by
  intro n t A k hs ht
  let out : O → Research.B2.Table n := fun _ _ => false
  refine ⟨out, ?_, ?_⟩
  · intro x o
    rfl
  · have hc := hs.constant false
    have hsub : Set.range out ∪ A ⊆ insert (fun _ : Fin n → Bool => false) A := by
      intro y hy
      rcases hy with hy | hy
      · rcases hy with ⟨o, rfl⟩
        exact Or.inl rfl
      · exact Or.inr hy
    exact hc.keep hsub (by simp)

def routeFiber {a q w : ℕ} (E : EightEdgeGraph a q) (r : Fin q)
    (x : EdgeSlot a ⊕ (EdgeSlot a × Fin w) → ZMod 2) : Fin w → ZMod 2 :=
  fun j => ∑ p : PeelGates.EdgeFiber E r,
    x (Sum.inl p.val) * x (Sum.inr (p.val, j))

set_option linter.style.haveILetI false in
theorem routeFiber_sc {a q w : ℕ} (E : EightEdgeGraph a q) (r : Fin q) :
    DenseMcsp.SC (routeFiber (w := w) E r) (2 * PeelGates.edgeDegree E r * w) := by
  classical
  by_cases hd : 0 < PeelGates.edgeDegree E r
  · let σ : (PeelGates.EdgeFiber E r × Fin w) ⊕ (PeelGates.EdgeFiber E r × Fin w) →
        EdgeSlot a ⊕ (EdgeSlot a × Fin w) :=
      Sum.elim (fun p => Sum.inl p.1.val) (fun p => Sum.inr (p.1.val, p.2))
    haveI : Nonempty (PeelGates.EdgeFiber E r) := by
      apply Fintype.card_pos_iff.mp
      simpa [PeelGates.edgeDegree] using hd
    have ha := (DenseMcsp.SC.and_layer
      (I := PeelGates.EdgeFiber E r × Fin w)).reindex_in σ
    have hsum : DenseMcsp.SC
        (fun z : (PeelGates.EdgeFiber E r × Fin w) → ZMod 2 => fun j : Fin w =>
          ∑ p : PeelGates.EdgeFiber E r, z (p, j))
        ((PeelGates.edgeDegree E r - 1) * w) := by
      have h := DenseMcsp.SC.sumType
        (S := PeelGates.EdgeFiber E r) (O := Fin w)
        (F := fun p : PeelGates.EdgeFiber E r =>
          fun z : (PeelGates.EdgeFiber E r × Fin w) → ZMod 2 => fun j => z (p, j))
        (c := 0) (fun p => DenseMcsp.SC.wire (fun j => (p, j)))
      simpa [PeelGates.edgeDegree, Fintype.card_fin] using h
    have hc := ha.comp hsum
    have heq :
        (fun x j => ∑ p : PeelGates.EdgeFiber E r,
          (fun z : PeelGates.EdgeFiber E r × Fin w =>
            x (Sum.inl z.1.val) * x (Sum.inr (z.1.val, z.2))) (p, j)) =
          routeFiber (w := w) E r := by
      rfl
    have hc' := DenseMcsp.SC.congr hc heq
    have hrouteCost :
        DenseMcsp.SC (routeFiber (w := w) E r)
          (PeelGates.edgeDegree E r * w + (PeelGates.edgeDegree E r - 1) * w) := by
      simpa [Fintype.card_prod, Fintype.card_fin, PeelGates.edgeDegree] using hc'
    have hsub : (PeelGates.edgeDegree E r - 1) * w ≤ PeelGates.edgeDegree E r * w :=
      Nat.mul_le_mul_right w (Nat.sub_le _ _)
    have hbound : PeelGates.edgeDegree E r * w +
        (PeelGates.edgeDegree E r - 1) * w ≤ 2 * PeelGates.edgeDegree E r * w := by
      calc
        PeelGates.edgeDegree E r * w +
            (PeelGates.edgeDegree E r - 1) * w ≤
              PeelGates.edgeDegree E r * w + PeelGates.edgeDegree E r * w :=
          Nat.add_le_add_left hsub _
        _ = 2 * PeelGates.edgeDegree E r * w := by ring
    exact hrouteCost.mono hbound
  · have hEmpty : IsEmpty (PeelGates.EdgeFiber E r) := by
      refine ⟨fun p => ?_⟩
      have hp : 0 < Fintype.card (PeelGates.EdgeFiber E r) := Fintype.card_pos_iff.mpr ⟨p⟩
      exact (Nat.not_lt_of_ge (Nat.le_of_not_gt hd)) hp
    haveI : IsEmpty (PeelGates.EdgeFiber E r) := hEmpty
    have hconst := sc_zeroVec (I := EdgeSlot a ⊕ (EdgeSlot a × Fin w)) (O := Fin w)
    have hroute : DenseMcsp.SC (routeFiber (w := w) E r) 0 := by
      apply DenseMcsp.SC.congr hconst
      funext x j
      simp [routeFiber]
    have he : PeelGates.edgeDegree E r = 0 := by
      simp [PeelGates.edgeDegree, Fintype.card_eq_zero]
    simpa [he] using hroute

def routeAll {a q w : ℕ} (E : EightEdgeGraph a q)
    (x : EdgeSlot a ⊕ (EdgeSlot a × Fin w) → ZMod 2) : Fin q × Fin w → ZMod 2 :=
  fun p => routeFiber E p.1 x p.2

theorem routeAll_sc {a q w : ℕ} (E : EightEdgeGraph a q) :
    DenseMcsp.SC (routeAll (w := w) E) (16 * a * w) := by
  have hp := PeelGates.sc_parallel_fin q (fun r => routeFiber (w := w) E r)
    (fun r => 2 * PeelGates.edgeDegree E r * w) (fun r => routeFiber_sc E r)
  have hc : (∑ r : Fin q, 2 * PeelGates.edgeDegree E r * w) = 16 * a * w := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, PeelGates.edgeDegree_sum]
    ring
  have heq :
      (fun x (p : Fin q × Fin w) => routeFiber (w := w) E p.1 x p.2) =
        routeAll (w := w) E := rfl
  simpa [hc] using DenseMcsp.SC.congr hp heq

private theorem sc_oneVec {I O : Type} :
    DenseMcsp.SC (fun _ : I → ZMod 2 => fun _ : O => 1) 0 := by
  intro n t A k hs ht
  let out : O → Research.B2.Table n := fun _ _ => true
  refine ⟨out, ?_, ?_⟩
  · intro x o
    rfl
  · have hc := hs.constant true
    have hsub : Set.range out ∪ A ⊆ insert (fun _ : Fin n → Bool => true) A := by
      intro y hy
      rcases hy with hy | hy
      · rcases hy with ⟨o, rfl⟩
        exact Or.inl rfl
      · exact Or.inr hy
    exact hc.keep hsub (by simp)

private def prefixNoReport : (n : ℕ) → (Fin n → ZMod 2) →
    (Fin n ⊕ Fin 1 → ZMod 2)
  | 0, _ => fun x => Sum.elim Fin.elim0 (fun _ => 1) x
  | n + 1, r =>
      let old := prefixNoReport n (fun i => r i.castSucc)
      Sum.elim
        (fun j => Fin.lastCases (old (Sum.inr ⟨0, by omega⟩))
          (fun i => old (Sum.inl i)) j)
        (fun _ => old (Sum.inr ⟨0, by omega⟩) * (1 + r (Fin.last n)))

private def prefixExtend (n : ℕ)
    (x : (Fin n ⊕ Fin 1) ⊕ Fin 1 → ZMod 2) : Fin (n + 1) ⊕ Fin 1 → ZMod 2 :=
  Sum.elim
    (fun j => Fin.lastCases (x (Sum.inl (Sum.inr ⟨0, by omega⟩)))
      (fun i => x (Sum.inl (Sum.inl i))) j)
    (fun _ => x (Sum.inl (Sum.inr ⟨0, by omega⟩)) * (1 + x (Sum.inr ⟨0, by omega⟩)))

private theorem prefixExtend_sc (n : ℕ) :
    DenseMcsp.SC (prefixExtend n) 2 := by
  let σp : Fin (n + 1) → (Fin n ⊕ Fin 1) ⊕ Fin 1 := fun j =>
    Fin.lastCases (Sum.inl (Sum.inr ⟨0, by omega⟩))
      (fun i => Sum.inl (Sum.inl i)) j
  have hp : DenseMcsp.SC
      (fun x : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → ZMod 2 => fun j : Fin (n + 1) => x (σp j)) 0 :=
    DenseMcsp.SC.wire σp
  have hlast : DenseMcsp.SC
      (fun x : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → ZMod 2 =>
        fun _ : Fin 1 => 1 + x (Sum.inr ⟨0, by omega⟩)) 1 := by
    have hw : DenseMcsp.SC
        (fun x : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → ZMod 2 =>
          fun _ : Fin 1 => x (Sum.inr ⟨0, by omega⟩)) 0 :=
      DenseMcsp.SC.wire (fun _ : Fin 1 => (Sum.inr ⟨0, by omega⟩ : (Fin n ⊕ Fin 1) ⊕ Fin 1))
    have hc : DenseMcsp.SC
        (fun _ : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → ZMod 2 => fun _ : Fin 1 => 1) 0 :=
      sc_oneVec
    have hpair := DenseMcsp.SC.pair hw hc
    have h := hpair.comp (DenseMcsp.SC.xor_layer (I := Fin 1))
    apply DenseMcsp.SC.congr h
    funext x j
    exact add_comm (x (Sum.inr ⟨0, by omega⟩)) 1
  have htotalWire : DenseMcsp.SC
      (fun x : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → ZMod 2 =>
        fun _ : Fin 1 => x (Sum.inl (Sum.inr ⟨0, by omega⟩))) 0 :=
    DenseMcsp.SC.wire (fun _ : Fin 1 => (Sum.inl (Sum.inr ⟨0, by omega⟩) :
      (Fin n ⊕ Fin 1) ⊕ Fin 1))
  have hinputs := DenseMcsp.SC.pair htotalWire hlast
  have hm := DenseMcsp.SC.and_layer (I := Fin 1)
  have htotal : DenseMcsp.SC
      (fun x : ((Fin n ⊕ Fin 1) ⊕ Fin 1) → ZMod 2 =>
        fun _ : Fin 1 => x (Sum.inl (Sum.inr ⟨0, by omega⟩)) *
          (1 + x (Sum.inr ⟨0, by omega⟩))) 2 := by
    have h := hinputs.comp hm
    apply DenseMcsp.SC.congr h
    funext x j
    rfl
  have hfull := DenseMcsp.SC.pair hp htotal
  apply DenseMcsp.SC.congr hfull
  funext x j
  cases j with
  | inl j =>
      cases j using Fin.lastCases <;> simp [prefixExtend, σp]
  | inr j => rfl

private theorem prefixNoReport_sc (n : ℕ) :
    DenseMcsp.SC (prefixNoReport n) (2 * n) := by
  induction n with
  | zero =>
      have h := sc_oneVec (I := Fin 0) (O := Fin 0 ⊕ Fin 1)
      apply DenseMcsp.SC.congr h
      funext x j
      cases j with
      | inl j => exact Fin.elim0 j
      | inr j => rfl
  | succ n ih =>
      have hprev : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 => prefixNoReport n (fun i => x i.castSucc))
          (2 * n) := ih.reindex_in Fin.castSucc
      have hlast : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 => fun _ : Fin 1 => x (Fin.last n)) 0 :=
        DenseMcsp.SC.wire (fun _ : Fin 1 => (Fin.last n : Fin (n + 1)))
      have hp := DenseMcsp.SC.pair hprev hlast
      have hc := hp.comp (prefixExtend_sc n)
      apply DenseMcsp.SC.congr (hc.mono (by omega))
      funext x j
      cases j with
      | inl j =>
          simp [prefixNoReport, prefixExtend]
      | inr j =>
          simp [prefixNoReport, prefixExtend]

private def localTransition (x : Fin 8 ⊕ Fin 1 → ZMod 2) : Fin 8 ⊕ Fin 1 → ZMod 2 :=
  let pre := prefixNoReport 8 (fun e => x (Sum.inl e))
  Sum.elim
    (fun e => x (Sum.inr ⟨0, by omega⟩) * x (Sum.inl e) * pre (Sum.inl e))
    (fun _ => x (Sum.inr ⟨0, by omega⟩) * pre (Sum.inr ⟨0, by omega⟩))

private abbrev LocalPrepared := (Fin 8 ⊕ Fin 1) ⊕ (Fin 8 ⊕ Fin 1)

private def localFinish (x : LocalPrepared → ZMod 2) : Fin 8 ⊕ Fin 1 → ZMod 2 :=
  Sum.elim
    (fun e => x (Sum.inl (Sum.inl e)) * x (Sum.inr (Sum.inl e)) *
      x (Sum.inr (Sum.inr ⟨0, by omega⟩)))
    (fun _ => x (Sum.inl (Sum.inr ⟨0, by omega⟩)) *
      x (Sum.inr (Sum.inr ⟨0, by omega⟩)))

private theorem localFinish_sc : DenseMcsp.SC localFinish 17 := by
  let σ₁ : Fin 8 ⊕ Fin 8 → LocalPrepared :=
    Sum.elim (fun e => Sum.inl (Sum.inl e)) (fun e => Sum.inr (Sum.inl e))
  have hfirst := (DenseMcsp.SC.and_layer (I := Fin 8)).reindex_in σ₁
  have hactive : DenseMcsp.SC
      (fun x : LocalPrepared → ZMod 2 => fun e : Fin 8 =>
        x (Sum.inr (Sum.inr ⟨0, by omega⟩))) 0 :=
    DenseMcsp.SC.wire (fun _ : Fin 8 =>
      (Sum.inr (Sum.inr ⟨0, by omega⟩) : LocalPrepared))
  have hp := DenseMcsp.SC.pair hfirst hactive
  have hchosen : DenseMcsp.SC
      (fun x : LocalPrepared → ZMod 2 => fun e : Fin 8 =>
        x (Sum.inl (Sum.inl e)) * x (Sum.inr (Sum.inl e)) *
          x (Sum.inr (Sum.inr ⟨0, by omega⟩))) 16 := by
    have h := hp.comp (DenseMcsp.SC.and_layer (I := Fin 8))
    apply DenseMcsp.SC.congr h
    funext x e
    simp [σ₁]
  have htotalLeft : DenseMcsp.SC
      (fun x : LocalPrepared → ZMod 2 => fun _ : Fin 1 =>
        x (Sum.inl (Sum.inr ⟨0, by omega⟩))) 0 :=
    DenseMcsp.SC.wire (fun _ : Fin 1 =>
      (Sum.inl (Sum.inr ⟨0, by omega⟩) : LocalPrepared))
  have htotalRight : DenseMcsp.SC
      (fun x : LocalPrepared → ZMod 2 => fun _ : Fin 1 =>
        x (Sum.inr (Sum.inr ⟨0, by omega⟩))) 0 :=
    DenseMcsp.SC.wire (fun _ : Fin 1 =>
      (Sum.inr (Sum.inr ⟨0, by omega⟩) : LocalPrepared))
  have hnext : DenseMcsp.SC
      (fun x : LocalPrepared → ZMod 2 => fun _ : Fin 1 =>
        x (Sum.inl (Sum.inr ⟨0, by omega⟩)) *
          x (Sum.inr (Sum.inr ⟨0, by omega⟩))) 1 := by
    have h := (DenseMcsp.SC.pair htotalLeft htotalRight).comp
      (DenseMcsp.SC.and_layer (I := Fin 1))
    apply DenseMcsp.SC.congr h
    funext x j
    rfl
  have hpair := DenseMcsp.SC.pair hchosen hnext
  apply DenseMcsp.SC.congr hpair
  funext x z
  cases z with
  | inl e => rfl
  | inr j => rfl

private theorem localTransition_sc : DenseMcsp.SC localTransition 33 := by
  have hpre : DenseMcsp.SC
      (fun x : Fin 8 ⊕ Fin 1 → ZMod 2 => prefixNoReport 8 (fun e => x (Sum.inl e))) 16 := by
    exact (prefixNoReport_sc 8).reindex_in (fun e : Fin 8 => Sum.inl e)
  have hraw : DenseMcsp.SC
      (fun x : Fin 8 ⊕ Fin 1 → ZMod 2 =>
        Sum.elim (fun e : Fin 8 => x (Sum.inl e)) (fun j : Fin 1 => x (Sum.inr j))) 0 := by
    apply DenseMcsp.SC.congr (DenseMcsp.SC.wire id)
    funext x z
    cases z <;> rfl
  have hp := DenseMcsp.SC.pair hpre hraw
  have h := hp.comp localFinish_sc
  apply DenseMcsp.SC.congr h
  funext x z
  cases z with
  | inl e => simp [localTransition, localFinish]; ring
  | inr j => simp [localTransition, localFinish]; ring

private def noEarlier {n : ℕ} (r : Fin n → ZMod 2) (e : Fin n) : Prop :=
  ∀ d : Fin n, d.val < e.val → r d = 0

private def allZero {n : ℕ} (r : Fin n → ZMod 2) : Prop :=
  ∀ d : Fin n, r d = 0

private theorem noEarlier_castSucc {n : ℕ} (r : Fin (n + 1) → ZMod 2) (e : Fin n) :
    noEarlier r e.castSucc ↔ noEarlier (fun d : Fin n => r d.castSucc) e := by
  constructor
  · intro h d hd
    exact h d.castSucc (by simpa using hd)
  · intro h d hd
    have hdn : d.val < n := by omega
    let d' : Fin n := ⟨d.val, hdn⟩
    have heq : d = d'.castSucc := Fin.ext rfl
    rw [heq]
    exact h d' (by change d.val < e.val; simpa [d'] using hd)

private theorem noEarlier_last {n : ℕ} (r : Fin (n + 1) → ZMod 2) :
    noEarlier r (Fin.last n) ↔ allZero (fun d : Fin n => r d.castSucc) := by
  constructor
  · intro h d
    exact h d.castSucc (by change d.val < n; exact d.isLt)
  · intro h d hd
    have hdn : d.val < n := by omega
    let d' : Fin n := ⟨d.val, hdn⟩
    have heq : d = d'.castSucc := Fin.ext rfl
    rw [heq]
    exact h d'

private theorem allZero_castSucc {n : ℕ} (r : Fin (n + 1) → ZMod 2) :
    allZero r ↔ allZero (fun d : Fin n => r d.castSucc) ∧ r (Fin.last n) = 0 := by
  constructor
  · intro h
    exact ⟨fun d => h d.castSucc, h (Fin.last n)⟩
  · rintro ⟨h, hl⟩ d
    cases d using Fin.lastCases with
    | cast i => exact h i
    | last => exact hl

private theorem zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have hv0 : x.val ≠ 0 := fun h => hx (ZMod.val_injective 2 h)
    have hlt : x.val < 2 := x.val_lt
    have hv1 : x.val = 1 := by omega
    exact ZMod.val_injective 2 hv1

private theorem bit_mul_not_eq_one (a b : ZMod 2) :
    a * (1 + b) = 1 ↔ a = 1 ∧ b = 0 := by
  rcases zmod2_zero_or_one a with ha | ha <;>
    rcases zmod2_zero_or_one b with hb | hb <;> simp [ha, hb]

private theorem prefixNoReport_spec (n : ℕ) (r : Fin n → ZMod 2) :
    (∀ e : Fin n, prefixNoReport n r (Sum.inl e) = if noEarlier r e then 1 else 0) ∧
      prefixNoReport n r (Sum.inr ⟨0, by omega⟩) = if allZero r then 1 else 0 := by
  induction n with
  | zero =>
      constructor
      · intro e
        exact Fin.elim0 e
      · simp [prefixNoReport, allZero]
  | succ n ih =>
      have ih' := ih (fun i : Fin n => r i.castSucc)
      have htotalOld : prefixNoReport n (fun i : Fin n => r i.castSucc)
          (Sum.inr ⟨0, by omega⟩) =
            if allZero (fun i : Fin n => r i.castSucc) then 1 else 0 := by
        simpa using ih'.2
      constructor
      · intro e
        cases e using Fin.lastCases with
        | cast i =>
            simp [prefixNoReport, ih'.1 i, noEarlier_castSucc]
        | last =>
            simp only [prefixNoReport, Sum.elim_inl, Fin.lastCases_last]
            rw [noEarlier_last]
            exact htotalOld
      · change prefixNoReport n (fun d => r d.castSucc) (Sum.inr ⟨0, by omega⟩) *
          (1 + r (Fin.last n)) = if allZero r then 1 else 0
        rw [htotalOld, allZero_castSucc]
        by_cases hp : allZero (fun i : Fin n => r i.castSucc)
        · rcases zmod2_zero_or_one (r (Fin.last n)) with hz | ho
          · simp [hp, hz]
          · simp [hp, ho]
            calc
              (1 + 1 : ZMod 2) = 2 := by norm_num
              _ = 0 := ZMod.natCast_self 2
        · simp [hp]

def activeSet {a : ℕ} (active : Fin a → ZMod 2) : Finset (Fin a) :=
  Finset.univ.filter fun i => active i ≠ 0

private theorem active_eq_indicator {a : ℕ} (active : Fin a → ZMod 2) :
    active = fun i => if i ∈ activeSet active then 1 else 0 := by
  funext i
  by_cases hi : active i = 0
  · simp [activeSet, hi]
  · have hOne : active i = 1 := (zmod2_zero_or_one (active i)).resolve_left hi
    simp [activeSet, hOne]

private theorem rightReports_one_iff_singleton {a q : ℕ}
    (E : EightEdgeGraph a q) (active : Fin a → ZMod 2) (r : Fin q) :
    PeelGates.rightReports E active r = 1 ↔ r ∈ singletonOutputs E (activeSet active) := by
  have hrep : PeelGates.rightReports E active r =
      PeelGates.rightReports E (fun i => if i ∈ activeSet active then 1 else 0) r :=
    congrArg (fun f => PeelGates.rightReports E f r) (active_eq_indicator active)
  have h := PeelGates.rightReports_one_iff_singletonOutput E (activeSet active) r
  constructor
  · intro hr
    apply h.mp
    rw [← hrep]
    exact hr
  · intro hr
    rw [hrep]
    exact h.mpr hr

private theorem report_one_iff_eligible {a q : ℕ} (E : EightEdgeGraph a q)
    (S : Finset (Fin a)) {i : Fin a} (hi : i ∈ S) (e : Fin 8) :
    PeelGates.rightReports E (fun j => if j ∈ S then 1 else 0) (E i e) = 1 ↔
      e ∈ eligibleEdges E S i := by
  constructor
  · intro hr
    have hcard := (Finset.mem_filter.mp
      ((PeelGates.rightReports_one_iff_singletonOutput E S (E i e)).1 hr)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hi, hcard⟩⟩
  · intro he
    have hcard := (Finset.mem_filter.mp he).2.2
    have hneighbor : E i e ∈ neighbors E S := by
      rw [neighbors]
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩⟩
    exact (PeelGates.rightReports_one_iff_singletonOutput E S (E i e)).2
      (Finset.mem_filter.mpr ⟨hneighbor, hcard⟩)

private theorem bit_mul_eq_one (a b : ZMod 2) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases zmod2_zero_or_one a with ha | ha <;>
    rcases zmod2_zero_or_one b with hb | hb <;> simp [ha, hb]

private theorem active_one_iff_mem {a : ℕ} (active : Fin a → ZMod 2) (i : Fin a) :
    active i = 1 ↔ i ∈ activeSet active := by
  by_cases h : active i = 0
  · simp [activeSet, h]
  · have hOne : active i = 1 := (zmod2_zero_or_one (active i)).resolve_left h
    simp [activeSet, hOne]

private theorem report_one_iff_eligible_of_mem {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) {i : Fin a} (hi : i ∈ activeSet active) (e : Fin 8) :
    PeelGates.rightReports E active (E i e) = 1 ↔ e ∈ eligibleEdges E (activeSet active) i := by
  have hrep : PeelGates.rightReports E active (E i e) =
      PeelGates.rightReports E (fun j => if j ∈ activeSet active then 1 else 0) (E i e) :=
    congrArg (fun f => PeelGates.rightReports E f (E i e)) (active_eq_indicator active)
  rw [hrep]
  exact report_one_iff_eligible E (activeSet active) hi e

private theorem report_zero_iff_not_eligible {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) {i : Fin a} (hi : i ∈ activeSet active) (e : Fin 8) :
    PeelGates.rightReports E active (E i e) = 0 ↔
      e ∉ eligibleEdges E (activeSet active) i := by
  constructor
  · intro hz he
    have h1 := (report_one_iff_eligible_of_mem E active hi e).2 he
    rw [hz] at h1
    norm_num at h1
  · intro hne
    by_contra hz
    have h1 : PeelGates.rightReports E active (E i e) = 1 :=
      (zmod2_zero_or_one _).resolve_left hz
    exact hne ((report_one_iff_eligible_of_mem E active hi e).1 h1)

private theorem localTransition_first_iff {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) (i : Fin a) (e : Fin 8) :
    localTransition
      (Sum.elim (fun d => PeelGates.rightReports E active (E i d)) (fun _ => active i))
      (Sum.inl e) = 1 ↔
        i ∈ activeSet active ∧ e ∈ eligibleEdges E (activeSet active) i ∧
          ∀ d : Fin 8, d.val < e.val → d ∉ eligibleEdges E (activeSet active) i := by
  let rep : Fin 8 → ZMod 2 := fun d => PeelGates.rightReports E active (E i d)
  have hprefix := (prefixNoReport_spec 8 rep).1 e
  have hprefixOne : prefixNoReport 8 rep (Sum.inl e) = 1 ↔ noEarlier rep e := by
    rw [hprefix]
    by_cases h : noEarlier rep e <;> simp [h]
  change (active i * rep e * prefixNoReport 8 rep (Sum.inl e)) = 1 ↔ _
  rw [bit_mul_eq_one (active i * rep e) (prefixNoReport 8 rep (Sum.inl e))]
  rw [bit_mul_eq_one (active i) (rep e)]
  constructor
  · rintro ⟨⟨ha, hr⟩, hp⟩
    have hi := active_one_iff_mem active i |>.mp ha
    have he := (report_one_iff_eligible_of_mem E active hi e).1 hr
    have hno : ∀ d : Fin 8, d.val < e.val → d ∉ eligibleEdges (E := E) (activeSet active) i := by
      intro d hd
      have hr0 : rep d = 0 := hprefixOne.mp hp d hd
      exact (report_zero_iff_not_eligible E active hi d).1 hr0
    exact ⟨hi, he, hno⟩
  · rintro ⟨hi, he, hno⟩
    have ha := active_one_iff_mem active i |>.mpr hi
    have hr := (report_one_iff_eligible_of_mem E active hi e).2 he
    have hp : prefixNoReport 8 rep (Sum.inl e) = 1 := by
      apply hprefixOne.mpr
      intro d hd
      exact (report_zero_iff_not_eligible E active hi d).2 (hno d hd)
    exact ⟨⟨ha, hr⟩, hp⟩

private theorem localTransition_next_iff {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) (i : Fin a) :
    localTransition
      (Sum.elim (fun d => PeelGates.rightReports E active (E i d)) (fun _ => active i))
      (Sum.inr ⟨0, by omega⟩) = 1 ↔ i ∈ peelNext E (activeSet active) := by
  let rep : Fin 8 → ZMod 2 := fun d => PeelGates.rightReports E active (E i d)
  have hprefix := (prefixNoReport_spec 8 rep).2
  have hprefixOne : prefixNoReport 8 rep (Sum.inr ⟨0, by omega⟩) = 1 ↔ allZero rep := by
    rw [hprefix]
    by_cases h : allZero rep <;> simp [h]
  have hnoEligible (hi : i ∈ activeSet active) :
      allZero rep ↔ i ∉ singletonLefts E (activeSet active) := by
    constructor
    · intro hz hsingle
      obtain ⟨e, he⟩ :=
        (eligibleEdges_nonempty_iff E (activeSet active) i).2 hsingle
      have hreport := (report_one_iff_eligible_of_mem E active
        hi e).2 he
      change rep e = 1 at hreport
      rw [hz e] at hreport
      norm_num at hreport
    · intro hsingle e
      have he : e ∉ eligibleEdges E (activeSet active) i := by
        intro he
        exact hsingle ((eligibleEdges_nonempty_iff E (activeSet active) i).1 ⟨e, he⟩)
      exact (report_zero_iff_not_eligible E active hi e).2 he
  change (active i * prefixNoReport 8 rep (Sum.inr ⟨0, by omega⟩)) = 1 ↔ _
  rw [bit_mul_eq_one]
  constructor
  · rintro ⟨ha, hp⟩
    have hi := active_one_iff_mem active i |>.mp ha
    have hzero := hprefixOne.mp hp
    have hnot := (hnoEligible hi).mp hzero
    exact Finset.mem_sdiff.mpr ⟨hi, hnot⟩
  · intro hmem
    have hi : i ∈ activeSet active := (Finset.mem_sdiff.mp hmem).1
    have hnot : i ∉ singletonLefts E (activeSet active) := (Finset.mem_sdiff.mp hmem).2
    have ha := active_one_iff_mem active i |>.mpr hi
    have hp : prefixNoReport 8 rep (Sum.inr ⟨0, by omega⟩) = 1 :=
      hprefixOne.mpr ((hnoEligible hi).mpr hnot)
    exact ⟨ha, hp⟩

private theorem edgeFiber_pair_unique {a q : ℕ} (E : EightEdgeGraph a q)
    (S : Finset (Fin a)) (r : Fin q) {p p' : Fin a × Fin 8}
    (hc : (edgeFiber E S r).card = 1) (hp : p ∈ edgeFiber E S r)
    (hp' : p' ∈ edgeFiber E S r) : p = p' := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  rw [hz] at hp hp'
  exact (Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hp').symm

private theorem roundPlace_eq_iff_firstEligible {a q : ℕ} (E : EightEdgeGraph a q)
    (S : Finset (Fin a)) (i : Fin a) (e : Fin 8) :
    i ∈ S ∧ e ∈ eligibleEdges E S i ∧
        (∀ d : Fin 8, d.val < e.val → d ∉ eligibleEdges E S i) ↔
      roundPlace E S (E i e) = some i := by
  constructor
  · rintro ⟨hi, he, hfirst⟩
    have hnonempty : (eligibleEdges E S i).Nonempty := ⟨e, he⟩
    have hminMem := Finset.min'_mem (eligibleEdges E S i) hnonempty
    have hminLe : ((eligibleEdges E S i).min' hnonempty).val ≤ e.val :=
      Fin.le_iff_val_le_val.mp (Finset.min'_le (eligibleEdges E S i) e he)
    have hleMin : e.val ≤ ((eligibleEdges E S i).min' hnonempty).val := by
      by_contra hn
      have hlt : ((eligibleEdges E S i).min' hnonempty).val < e.val := by omega
      exact (hfirst _ hlt) hminMem
    have hminEq : (eligibleEdges E S i).min' hnonempty = e := Fin.ext (by omega)
    have hsingle : i ∈ singletonLefts E S :=
      (eligibleEdges_nonempty_iff E S i).1 hnonempty
    have hchosen : chosenOutput E S i = some (E i e) := by
      simp [chosenOutput, hsingle, hminEq]
    exact roundPlace_eq_some_of_chosen E S hi hchosen
  · intro hplace
    obtain ⟨hi, ⟨e₀, he₀, hcard⟩⟩ := roundPlace_edge E S hplace
    have he₀mem : e₀ ∈ eligibleEdges E S i := by
      simp [eligibleEdges, hi, hcard, he₀]
    have hne : (eligibleEdges E S i).Nonempty := ⟨e₀, he₀mem⟩
    have hsingle : i ∈ singletonLefts E S :=
      (eligibleEdges_nonempty_iff E S i).1 hne
    have hchosen := (roundPlace_data E S hplace).2
    have hminOut : E i ((eligibleEdges E S i).min' hne) = E i e := by
      unfold chosenOutput at hchosen
      simp only [hsingle, dite_true, Option.some.injEq] at hchosen
      exact hchosen
    have hminFiber : (i, (eligibleEdges E S i).min' hne) ∈ edgeFiber E S (E i e) := by
      simp [edgeFiber, activeEdges, hi, hminOut]
    have heFiber : (i, e) ∈ edgeFiber E S (E i e) := by
      simp [edgeFiber, activeEdges, hi]
    have hminEq := edgeFiber_pair_unique E S (E i e) hcard hminFiber heFiber
    have hminFin : (eligibleEdges E S i).min' hne = e := congrArg Prod.snd hminEq
    have he : e ∈ eligibleEdges E S i := by
      have hminMem := Finset.min'_mem (eligibleEdges E S i) hne
      rw [hminFin] at hminMem
      exact hminMem
    have hfirst : ∀ d : Fin 8, d.val < e.val → d ∉ eligibleEdges E S i := by
      intro d hd hdm
      have hminLe := Finset.min'_le (eligibleEdges E S i) d hdm
      rw [hminFin] at hminLe
      omega
    exact ⟨hi, he, hfirst⟩

private def localParallel {a q : ℕ} (E : EightEdgeGraph a q)
    (x : Fin a ⊕ Fin q → ZMod 2) : Fin a × (Fin 8 ⊕ Fin 1) → ZMod 2 :=
  fun z => localTransition (Sum.elim (fun e => x (Sum.inr (E z.1 e)))
    (fun _ => x (Sum.inl z.1))) z.2

theorem localParallel_sc {a q : ℕ} (E : EightEdgeGraph a q) :
    DenseMcsp.SC (localParallel E) (33 * a) := by
  have hp := PeelGates.sc_parallel_fin a
    (fun i => fun x z => localTransition (fun k =>
      x (Sum.elim (fun e => Sum.inr (E i e)) (fun _ => Sum.inl i) k)) z)
    (fun _ => 33) (fun i => by
      exact localTransition_sc.reindex_in
        (Sum.elim (fun e => Sum.inr (E i e)) (fun _ => Sum.inl i)))
  have heq :
      (fun x (p : Fin a × (Fin 8 ⊕ Fin 1)) =>
        localTransition (fun k =>
          x (Sum.elim (fun e => Sum.inr (E p.1 e)) (fun _ => Sum.inl p.1) k)) p.2) =
        localParallel E := rfl
  simpa [Nat.mul_comm] using DenseMcsp.SC.congr hp heq

noncomputable def roundTransition {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) : EdgeSlot a ⊕ Fin a → ZMod 2 :=
  let state := Sum.elim active (rightReports E active)
  let run := localParallel E state
  Sum.elim (fun p => run (p.1, Sum.inl p.2))
    (fun i => run (i, Sum.inr ⟨0, by omega⟩))

private theorem roundTransition_edge_iff {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) (i : Fin a) (e : Fin 8) :
    roundTransition E active (Sum.inl (i, e)) = 1 ↔
      i ∈ activeSet active ∧ e ∈ eligibleEdges E (activeSet active) i ∧
        ∀ d : Fin 8, d.val < e.val → d ∉ eligibleEdges E (activeSet active) i := by
  change localTransition
    (Sum.elim (fun d => PeelGates.rightReports E active (E i d)) (fun _ => active i))
    (Sum.inl e) = 1 ↔ _
  exact localTransition_first_iff E active i e

private theorem roundTransition_next_iff {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) (i : Fin a) :
    roundTransition E active (Sum.inr i) = 1 ↔ i ∈ peelNext E (activeSet active) := by
  change localTransition
    (Sum.elim (fun d => PeelGates.rightReports E active (E i d)) (fun _ => active i))
    (Sum.inr ⟨0, by omega⟩) = 1 ↔ _
  exact localTransition_next_iff E active i

private theorem roundTransition_next_support {a q : ℕ} (E : EightEdgeGraph a q)
    (active : Fin a → ZMod 2) :
    activeSet (fun i => roundTransition E active (Sum.inr i)) =
      peelNext E (activeSet active) := by
  ext i
  change (i ∈ Finset.univ.filter
      (fun j => roundTransition E active (Sum.inr j) ≠ 0)) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hone : roundTransition E active (Sum.inr i) = 1 :=
      (zmod2_zero_or_one _).resolve_left h
    exact (roundTransition_next_iff E active i).1 hone
  · intro h
    have hone := (roundTransition_next_iff E active i).2 h
    rw [hone]
    norm_num

theorem roundTransition_sc {a q : ℕ} (E : EightEdgeGraph a q) :
    DenseMcsp.SC (roundTransition E) (73 * a) := by
  have hactive : DenseMcsp.SC
      (fun x : Fin a → ZMod 2 => fun i : Fin a => x i) 0 := DenseMcsp.SC.wire id
  have hr := (rightReports_sc E).reindex_in (fun i : Fin a => i)
  have hp := DenseMcsp.SC.pair hactive hr
  have hc := hp.comp (localParallel_sc E)
  let σ : EdgeSlot a ⊕ Fin a → Fin a × (Fin 8 ⊕ Fin 1) :=
    Sum.elim (fun p => (p.1, Sum.inl p.2)) (fun i => (i, Sum.inr ⟨0, by omega⟩))
  have h := hc.reindex_out σ
  have heq : (fun x z => localParallel E
      (Sum.elim (fun i => x i) (rightReports E fun i => x i)) (σ z)) = roundTransition E := by
    funext x z
    cases z with
    | inl p => rfl
    | inr i => rfl
  have h' := DenseMcsp.SC.congr h heq
  have hcost : 40 * a + 33 * a = 73 * a := by omega
  simpa [hcost] using h'

noncomputable def peelChoices {a q : ℕ} (E : EightEdgeGraph a q) :
    ℕ → (Fin a → ZMod 2) → EdgeSlot a → ZMod 2
  | 0, _ => fun _ => 0
  | n + 1, active =>
      let state := roundTransition E active
      fun p => state (Sum.inl p) + peelChoices E n (fun i => state (Sum.inr i)) p

theorem peelChoices_sc {a q : ℕ} (E : EightEdgeGraph a q) (n : ℕ) :
    DenseMcsp.SC (peelChoices E n) (81 * a * n) := by
  induction n with
  | zero =>
      have h := sc_zeroVec (I := Fin a) (O := EdgeSlot a)
      simpa [peelChoices] using h
  | succ n ih =>
      have hfirst : DenseMcsp.SC
          (fun state : EdgeSlot a ⊕ Fin a → ZMod 2 =>
            fun p : EdgeSlot a => state (Sum.inl p)) 0 :=
        DenseMcsp.SC.wire (fun p : EdgeSlot a => (Sum.inl p : EdgeSlot a ⊕ Fin a))
      have htail : DenseMcsp.SC
          (fun state : EdgeSlot a ⊕ Fin a → ZMod 2 =>
            peelChoices E n (fun i => state (Sum.inr i))) (81 * a * n) :=
        ih.reindex_in (fun i : Fin a => Sum.inr i)
      have hpair := DenseMcsp.SC.pair hfirst htail
      have hcombine := hpair.comp (DenseMcsp.SC.xor_layer (I := EdgeSlot a))
      have hcombine' : DenseMcsp.SC
          (fun state : EdgeSlot a ⊕ Fin a → ZMod 2 => fun p : EdgeSlot a =>
            state (Sum.inl p) + peelChoices E n (fun i => state (Sum.inr i)) p)
          (81 * a * n + 8 * a) := by
        have heq : ((fun y : EdgeSlot a ⊕ EdgeSlot a → ZMod 2 => fun p : EdgeSlot a =>
            y (Sum.inl p) + y (Sum.inr p)) ∘
            fun x : EdgeSlot a ⊕ Fin a → ZMod 2 =>
              Sum.elim (fun p => x (Sum.inl p))
                (fun p => peelChoices E n (fun i => x (Sum.inr i)) p)) =
            (fun state : EdgeSlot a ⊕ Fin a → ZMod 2 => fun p : EdgeSlot a =>
              state (Sum.inl p) +
              peelChoices E n (fun i => state (Sum.inr i)) p) := by
          funext state p
          rfl
        simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
          DenseMcsp.SC.congr hcombine heq
      have htotal := (roundTransition_sc E).comp hcombine'
      have hcost : 73 * a + (81 * a * n + 8 * a) = 81 * a * (n + 1) := by ring
      have hbound := htotal.mono (by rw [hcost])
      apply DenseMcsp.SC.congr hbound
      funext x p
      rfl

private theorem placeRounds_succ_iff {a q : ℕ} (E : EightEdgeGraph a q)
    (S : Finset (Fin a)) (n : ℕ) (r : Fin q) (i : Fin a) :
    placeRounds E S (n + 1) r = some i ↔
      roundPlace E S r = some i ∨
        placeRounds E (peelNext E S) n r = some i := by
  cases hround : roundPlace E S r with
  | none => simp [placeRounds, hround]
  | some j =>
      constructor
      · intro h
        left
        simpa [placeRounds, hround] using h
      · intro h
        rcases h with hfirst | htail
        · simpa [placeRounds, hround] using hfirst
        · have hnone := roundPlace_excludes_tail E S n ⟨i, htail⟩
          rw [hround] at hnone
          cases hnone

private theorem bit_add_one_iff {a b : ZMod 2}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hdisj : ¬ (a = 1 ∧ b = 1)) :
    a + b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · subst a
    subst b
    exfalso
    exact hdisj ⟨rfl, rfl⟩

private theorem peelChoices_one_iff {a q : ℕ} (E : EightEdgeGraph a q)
    (n : ℕ) (active : Fin a → ZMod 2) (i : Fin a) (e : Fin 8) :
    peelChoices E n active (i, e) = 1 ↔
      placeRounds E (activeSet active) n (E i e) = some i := by
  induction n generalizing active with
  | zero => simp [peelChoices, placeRounds]
  | succ n ih =>
      let S := activeSet active
      let nextActive := fun j => roundTransition E active (Sum.inr j)
      have hnext : activeSet nextActive = peelNext E S := by
        simpa [S, nextActive] using roundTransition_next_support E active
      have hfirst : roundTransition E active (Sum.inl (i, e)) = 1 ↔
          roundPlace E (activeSet active) (E i e) = some i := by
        rw [roundTransition_edge_iff]
        exact roundPlace_eq_iff_firstEligible E (activeSet active) i e
      have htail := ih nextActive
      rw [hnext] at htail
      change roundTransition E active (Sum.inl (i, e)) +
        peelChoices E n nextActive (i, e) = 1 ↔
          placeRounds E S (n + 1) (E i e) = some i
      have hdisj : ¬ (roundTransition E active (Sum.inl (i, e)) = 1 ∧
          peelChoices E n nextActive (i, e) = 1) := by
        intro h
        exact Peeling.first_tail_disjoint E S n (hfirst.mp h.1) (htail.mp h.2)
      rw [bit_add_one_iff (zmod2_zero_or_one _) (zmod2_zero_or_one _) hdisj,
        hfirst, htail, placeRounds_succ_iff]

noncomputable def selectedState {a q w : ℕ} (E : EightEdgeGraph a q) (n : ℕ)
    (u : Source a w → ZMod 2) : EdgeSlot a ⊕ (EdgeSlot a × Fin w) → ZMod 2 :=
  Sum.elim (peelChoices E n (fun i => u (Sum.inl i)))
    (fun z => u (Sum.inr (z.1.1, z.2)))

theorem selectedState_sc {a q w : ℕ} (E : EightEdgeGraph a q) (n : ℕ) :
    DenseMcsp.SC (selectedState (w := w) E n) (81 * a * n) := by
  have hs : DenseMcsp.SC
      (fun u : Source a w → ZMod 2 => peelChoices E n (fun i => u (Sum.inl i)))
      (81 * a * n) := (peelChoices_sc E n).reindex_in Sum.inl
  have hd : DenseMcsp.SC
      (fun u : Source a w → ZMod 2 => fun z : EdgeSlot a × Fin w =>
        u (Sum.inr (z.1.1, z.2))) 0 :=
    DenseMcsp.SC.wire (fun z : EdgeSlot a × Fin w => Sum.inr (z.1.1, z.2))
  have hp := DenseMcsp.SC.pair hs hd
  apply DenseMcsp.SC.congr hp
  funext u z
  cases z with
  | inl p => rfl
  | inr p => rfl

noncomputable def collectorMove {a q w : ℕ} (E : EightEdgeGraph a q) (n : ℕ)
    (u : Source a w → ZMod 2) : Fin q × Fin w → ZMod 2 :=
  routeAll E (selectedState E n u)

theorem collectorMove_sc {a q w : ℕ} (E : EightEdgeGraph a q) (n : ℕ) :
    DenseMcsp.SC (collectorMove (w := w) E n) (81 * a * n + 16 * a * w) := by
  have hsel : DenseMcsp.SC (selectedState (w := w) E n) (81 * a * n) :=
    selectedState_sc (a := a) (q := q) (w := w) E n
  have hroute : DenseMcsp.SC (routeAll (w := w) E) (16 * a * w) :=
    routeAll_sc (w := w) E
  have h := hsel.comp hroute
  apply DenseMcsp.SC.congr h
  funext u z
  rfl

private theorem placeRounds_singleton {a q : ℕ} (E : EightEdgeGraph a q)
    (S : Finset (Fin a)) (n : ℕ) {r : Fin q} {i : Fin a}
    (h : placeRounds E S n r = some i) :
    ∃ T : Finset (Fin a), T ⊆ S ∧ i ∈ T ∧
      ∃ e : Fin 8, E i e = r ∧ (edgeFiber E T r).card = 1 := by
  induction n generalizing S with
  | zero => simp [placeRounds] at h
  | succ n ih =>
      cases hr : roundPlace E S r with
      | some j =>
          have hj : j = i := by
            simpa [placeRounds, hr] using h
          subst j
          obtain ⟨hi, ⟨e, he, hc⟩⟩ := roundPlace_edge E S hr
          exact ⟨S, Finset.Subset.rfl, hi, e, he, hc⟩
      | none =>
          have ht : placeRounds E (peelNext E S) n r = some i := by
            simpa [placeRounds, hr] using h
          obtain ⟨T, hTS, hi, e, he, hc⟩ := ih (peelNext E S) ht
          exact ⟨T, fun x hx => peelNext_subset E S (hTS hx), hi, e, he, hc⟩

private theorem collectorMove_eq_place {a q w : ℕ} (E : EightEdgeGraph a q)
    (n : ℕ) (u : Source a w → ZMod 2) (r : Fin q) (j : Fin w) :
    collectorMove E n u (r, j) =
      place (deterministicCollector E n)
        (activeSet (fun i => u (Sum.inl i))) (fun i k => u (Sum.inr (i, k))) (r, j) := by
  classical
  let S := activeSet (fun i => u (Sum.inl i))
  let z := selectedState E n u
  change routeFiber E r z j =
    match placeRounds E S n r with
    | none => 0
    | some i => u (Sum.inr (i, j))
  cases hp : placeRounds E S n r with
  | none =>
      change (∑ p : PeelGates.EdgeFiber E r,
        peelChoices E n (fun i => u (Sum.inl i)) p.1 *
          u (Sum.inr (p.1.1, j))) = 0
      apply Finset.sum_eq_zero
      intro p hpMem
      have hzero : peelChoices E n (fun i => u (Sum.inl i)) p.1 = 0 := by
        by_contra hnz
        have hone : peelChoices E n (fun i => u (Sum.inl i)) p.1 = 1 :=
          (zmod2_zero_or_one _).resolve_left hnz
        have hplace := (peelChoices_one_iff E n _ p.1.1 p.1.2).mp hone
        rw [p.2] at hplace
        rw [hp] at hplace
        cases hplace
      simp [hzero]
  | some i =>
      obtain ⟨T, hTS, hiT, e, he, hcard⟩ := placeRounds_singleton E S n hp
      subst r
      let chosen : PeelGates.EdgeFiber E (E i e) := ⟨(i, e), rfl⟩
      have hflag : peelChoices E n (fun k => u (Sum.inl k)) chosen.1 = 1 := by
        apply (peelChoices_one_iff E n _ i e).2
        simpa [chosen] using hp
      change (∑ p : PeelGates.EdgeFiber E (E i e),
        peelChoices E n (fun k => u (Sum.inl k)) p.1 *
          u (Sum.inr (p.1.1, j))) = u (Sum.inr (i, j))
      rw [Fintype.sum_eq_single chosen]
      · simp [hflag, chosen]
      · intro p hne
        have hflagZero : peelChoices E n (fun k => u (Sum.inl k)) p.1 = 0 := by
          by_contra hnz
          have hone : peelChoices E n (fun k => u (Sum.inl k)) p.1 = 1 :=
            (zmod2_zero_or_one _).resolve_left hnz
          have hplace : placeRounds E S n (E p.1.1 p.1.2) = some p.1.1 :=
            by simpa [S] using (peelChoices_one_iff E n _ p.1.1 p.1.2).mp hone
          rw [p.2] at hplace
          have hleft : p.1.1 = i := Option.some.inj (hplace.symm.trans hp)
          have hend : E i p.1.2 = E i e := by
            simpa [hleft] using p.2
          have hp' : p.1 ∈ edgeFiber E T (E i e) := by
            simp [edgeFiber, activeEdges, hleft, hend, hiT]
          have hpchosen : chosen.1 ∈ edgeFiber E T (E i e) := by
            simp [chosen, edgeFiber, activeEdges, hiT]
          have heq : p.1 = chosen.1 :=
            edgeFiber_pair_unique E T (E i e) hcard hp' hpchosen
          apply hne
          apply Subtype.ext
          exact heq
        simp [hflagZero]

private theorem collectorMove_eq_gather {a q w : ℕ} (E : EightEdgeGraph a q)
    (n : ℕ) :
    collectorMove E n = ParityCost.gather (deterministicCollector E n) w := by
  funext u z
  rcases z with ⟨r, j⟩
  simpa [ParityCost.gather, activeSet] using collectorMove_eq_place E n u r j

theorem deterministicCollector_moves {a q w : ℕ} (E : EightEdgeGraph a q)
    (n : ℕ) (hrounds : n ≤ 4 * w) :
    ParityCost.Moves (deterministicCollector E n) w (340 * a * w) := by
  have hsc : DenseMcsp.SC
      (ParityCost.gather (deterministicCollector E n) w)
      (81 * a * n + 16 * a * w) := by
    exact DenseMcsp.SC.congr (collectorMove_sc E n) (collectorMove_eq_gather E n)
  have hcost : 81 * a * n + 16 * a * w ≤ 340 * a * w := by
    have hs := Nat.mul_le_mul_left (81 * a) hrounds
    nlinarith [hs]
  exact ParityCost.Moves.of_sc (hsc.mono hcost)

end SuperlinearMcsp.PeelMoves
