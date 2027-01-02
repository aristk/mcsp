/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Peeling

/-!
# Gate-level primitives for peeling

This module isolates a fixed-size saturating counter update from the extensional
collector. It is intended to be composed once for each edge in the right-side
scan of a peeling round.
-/

namespace SuperlinearMcsp.PeelGates

private theorem sc_boolConstant {I O : Type} (b : Bool) :
    DenseMcsp.SC
      (fun _ : I → ZMod 2 => fun _ : O => Research.WireBuild.val b) 0 := by
  intro n t A k hs ht
  let out : O → Research.B2.Table n := fun _ _ => b
  refine ⟨out, ?_, ?_⟩
  · intro x o
    rfl
  · have hc := hs.constant b
    have hsub : Set.range out ∪ A ⊆ insert (fun _ : Fin n → Bool => b) A := by
      intro y hy
      rcases hy with hy | hy
      · rcases hy with ⟨o, rfl⟩
        exact Or.inl rfl
      · exact Or.inr hy
    exact hc.keep hsub (by simp)

private def notEdge (x : Fin 3 → ZMod 2) : Fin 1 → ZMod 2 :=
  fun _ => 1 + x ⟨2, by omega⟩

private def saturatedStep (x : Fin 3 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun j =>
    if j.val = 0 then x ⟨0, by omega⟩ * (1 + x ⟨2, by omega⟩)
    else x ⟨1, by omega⟩ * (1 + x ⟨2, by omega⟩) +
      x ⟨0, by omega⟩ * x ⟨2, by omega⟩

private def satProductIndex : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 1 :=
  Sum.elim
    (fun j => Sum.inl (if j.val = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩))
    (fun j => if j.val = 2 then Sum.inl ⟨2, by omega⟩ else Sum.inr ⟨0, by omega⟩)

private def satXorIndex : Fin 1 ⊕ Fin 1 → Fin 3 :=
  Sum.elim (fun _ => ⟨1, by omega⟩) (fun _ => ⟨2, by omega⟩)

private def satFinishIndex : Fin 2 → Fin 1 ⊕ Fin 1 :=
  fun j => if j.val = 0 then Sum.inl ⟨0, by omega⟩ else Sum.inr ⟨0, by omega⟩

private def satFinish (x : Fin 3 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun j => if j.val = 0 then x ⟨0, by omega⟩ else
    x ⟨1, by omega⟩ + x ⟨2, by omega⟩

private def satProduct (x : (Fin 3 ⊕ Fin 1) → ZMod 2) : Fin 3 → ZMod 2 :=
  fun j => x (satProductIndex (.inl j)) * x (satProductIndex (.inr j))

private theorem notEdge_sc : DenseMcsp.SC notEdge 1 := by
  have hw : DenseMcsp.SC
      (fun x : Fin 3 → ZMod 2 => fun _ : Fin 1 => x ⟨2, by omega⟩) 0 :=
    DenseMcsp.SC.wire (fun _ : Fin 1 => (⟨2, by omega⟩ : Fin 3))
  have hc : DenseMcsp.SC
      (fun _ : Fin 3 → ZMod 2 => fun _ : Fin 1 => Research.WireBuild.val true) 0 :=
    sc_boolConstant true
  have hp := DenseMcsp.SC.pair hw hc
  have hx := hp.comp (DenseMcsp.SC.xor_layer (I := Fin 1))
  apply DenseMcsp.SC.congr hx
  funext x j
  simp [notEdge, Research.WireBuild.val]; ring

theorem saturatedStep_sc : DenseMcsp.SC saturatedStep 5 := by
  have hp : DenseMcsp.SC
      (fun x : Fin 3 → ZMod 2 => Sum.elim x (notEdge x)) 1 :=
    DenseMcsp.SC.pair (DenseMcsp.SC.wire id) notEdge_sc
  have ha := (DenseMcsp.SC.and_layer (I := Fin 3)).reindex_in satProductIndex
  have hap : DenseMcsp.SC satProduct 3 :=
    DenseMcsp.SC.congr ha (by rfl)
  have hw0 : DenseMcsp.SC
      (fun x : Fin 3 → ZMod 2 => fun _ : Fin 1 => x ⟨0, by omega⟩) 0 :=
    DenseMcsp.SC.wire (fun _ : Fin 1 => (⟨0, by omega⟩ : Fin 3))
  have hx12 := (DenseMcsp.SC.xor_layer (I := Fin 1)).reindex_in satXorIndex
  have hx12' : DenseMcsp.SC
      (fun x : Fin 3 → ZMod 2 => fun _ : Fin 1 =>
        x ⟨1, by omega⟩ + x ⟨2, by omega⟩) 1 := by
    simpa [satXorIndex, Fintype.card_fin] using hx12
  have hf0 := DenseMcsp.SC.pair hw0 hx12'
  have hfinish : DenseMcsp.SC satFinish 1 := by
    apply DenseMcsp.SC.congr (hf0.reindex_out satFinishIndex)
    funext x j
    fin_cases j <;> simp [satFinish, satFinishIndex]
  have hcomp := (hp.comp hap).comp hfinish
  apply DenseMcsp.SC.congr hcomp
  funext x j
  fin_cases j <;> simp [saturatedStep, notEdge, satProductIndex,
    satProduct, satFinish]

private def satAssembleIndex : Fin 3 → Fin 2 ⊕ Fin 1 :=
  fun j => if j.val = 0 then Sum.inl ⟨0, by omega⟩
    else if j.val = 1 then Sum.inl ⟨1, by omega⟩ else Sum.inr ⟨0, by omega⟩

private def satAssemble (x : (Fin 2 ⊕ Fin 1) → ZMod 2) : Fin 3 → ZMod 2 :=
  fun j => x (satAssembleIndex j)

private def satEncode (c : ℕ) : Fin 2 → ZMod 2 :=
  fun j => if j.val = 0 then if c = 0 then 1 else 0 else if c = 1 then 1 else 0

private def satStepCount (c : ℕ) (b : ZMod 2) : ℕ :=
  min 2 (c + if b = 0 then 0 else 1)

private def satAssembleState (c : ℕ) (b : ZMod 2) : Fin 3 → ZMod 2 :=
  satAssemble (Sum.elim (satEncode c) (fun _ => b))

private def scanCount : (n : ℕ) → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n + 1, x => min 2
      (scanCount n (fun i => x i.castSucc) + if x (Fin.last n) = 0 then 0 else 1)

private def activeCount (n : ℕ) (x : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, if x i = 0 then 0 else 1

private def activeSupport (n : ℕ) (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0

private def satInitial : (Fin 0 → ZMod 2) → Fin 2 → ZMod 2 :=
  fun _ j => if j.val = 0 then 1 else 0

private def satScan : (n : ℕ) → (Fin n → ZMod 2) → Fin 2 → ZMod 2
  | 0, x => satInitial x
  | n + 1, x => saturatedStep (satAssemble (Sum.elim
      (satScan n (fun i => x i.castSucc)) (fun _ => x (Fin.last n))))

private theorem zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have hv0 : x.val ≠ 0 := by
      intro hz
      exact hx (ZMod.val_injective 2 hz)
    have hlt : x.val < 2 := x.val_lt
    have hv1 : x.val = 1 := by omega
    exact ZMod.val_injective 2 hv1

private theorem saturatedStep_correct (c : ℕ) (b : ZMod 2) :
    saturatedStep (satAssembleState c b) = satEncode (satStepCount c b) := by
  rcases zmod2_zero_or_one b with hb | hb
  · subst b
    cases c with
    | zero => funext j; fin_cases j <;> simp [saturatedStep, satAssembleState,
        satAssemble, satAssembleIndex, satEncode, satStepCount]
    | succ c =>
      cases c with
      | zero => funext j; fin_cases j <;> simp [saturatedStep, satAssembleState,
          satAssemble, satAssembleIndex, satEncode, satStepCount]
      | succ c =>
        have hc : 2 ≤ Nat.succ (Nat.succ c) := by omega
        funext j
        fin_cases j <;> simp [saturatedStep, satAssembleState, satAssemble,
          satAssembleIndex, satEncode, satStepCount, hc]
  · subst b
    cases c with
    | zero =>
      funext j
      fin_cases j
      · simp [saturatedStep, satAssembleState, satAssemble,
          satAssembleIndex, satEncode, satStepCount]
        calc
          (1 + 1 : ZMod 2) = 2 := by norm_num
          _ = 0 := ZMod.natCast_self 2
      · simp [saturatedStep, satAssembleState, satAssemble,
          satAssembleIndex, satEncode, satStepCount]
    | succ c =>
      cases c with
      | zero =>
        funext j
        fin_cases j
        · simp [saturatedStep, satAssembleState, satAssemble,
            satAssembleIndex, satEncode, satStepCount]
        · simp [saturatedStep, satAssembleState, satAssemble,
            satAssembleIndex, satEncode, satStepCount]
          calc
            (1 + 1 : ZMod 2) = 2 := by norm_num
            _ = 0 := ZMod.natCast_self 2
      | succ c =>
        have hc : 2 ≤ Nat.succ (Nat.succ c) := by omega
        funext j
        fin_cases j <;> simp [saturatedStep, satAssembleState, satAssemble,
          satAssembleIndex, satEncode, satStepCount]

private theorem scanCount_eq_min_activeCount (n : ℕ) (x : Fin n → ZMod 2) :
    scanCount n x = min 2 (activeCount n x) := by
  induction n with
  | zero => simp [scanCount, activeCount]
  | succ n ih =>
      rw [scanCount, activeCount, Fin.sum_univ_castSucc]
      rw [ih (fun i => x i.castSucc)]
      change min 2 (min 2 (activeCount n (fun i => x i.castSucc)) +
        (if x (Fin.last n) = 0 then 0 else 1)) =
        min 2 (activeCount n (fun i => x i.castSucc) +
          (if x (Fin.last n) = 0 then 0 else 1))
      omega

private theorem satScan_eq_encode (n : ℕ) (x : Fin n → ZMod 2) :
    satScan n x = satEncode (scanCount n x) := by
  induction n with
  | zero =>
      funext j
      fin_cases j <;> simp [satScan, satInitial, satEncode, scanCount]
  | succ n ih =>
      unfold satScan scanCount
      rw [ih]
      simpa [satAssembleState, satStepCount] using
        (saturatedStep_correct (scanCount n (fun i => x i.castSucc))
          (x (Fin.last n)))

private theorem activeCount_eq_support_card (n : ℕ) (x : Fin n → ZMod 2) :
    activeCount n x = (activeSupport n x).card := by
  simp [activeCount, activeSupport, Finset.card_filter]

theorem satScan_one_iff_activeSupport_card_one (n : ℕ) (x : Fin n → ZMod 2) :
    satScan n x ⟨1, by omega⟩ = 1 ↔ (activeSupport n x).card = 1 := by
  rw [satScan_eq_encode, scanCount_eq_min_activeCount, activeCount_eq_support_card]
  simp [satEncode]
  omega

private theorem satInitial_sc : DenseMcsp.SC satInitial 0 := by
  have ho : DenseMcsp.SC
      (fun _ : Fin 0 → ZMod 2 => fun _ : Fin 1 => Research.WireBuild.val true) 0 :=
    sc_boolConstant true
  have hz : DenseMcsp.SC
      (fun _ : Fin 0 → ZMod 2 => fun _ : Fin 1 => Research.WireBuild.val false) 0 :=
    sc_boolConstant false
  have hp := DenseMcsp.SC.pair ho hz
  apply DenseMcsp.SC.congr (hp.reindex_out satFinishIndex)
  funext x j
  fin_cases j <;> simp [satInitial, satFinishIndex, Research.WireBuild.val]

theorem satScan_sc (n : ℕ) : DenseMcsp.SC (satScan n) (5 * n) := by
  induction n with
  | zero => simpa [satScan] using satInitial_sc
  | succ n ih =>
      have hprev : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 => satScan n (fun i => x i.castSucc)) (5 * n) :=
        ih.reindex_in Fin.castSucc
      have hlast : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 => fun _ : Fin 1 => x (Fin.last n)) 0 :=
        DenseMcsp.SC.wire (fun _ : Fin 1 => (Fin.last n : Fin (n + 1)))
      have hp := DenseMcsp.SC.pair hprev hlast
      have hassemble : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 => satAssemble (Sum.elim
            (satScan n (fun i => x i.castSucc)) (fun _ => x (Fin.last n)))) (5 * n) := by
        apply DenseMcsp.SC.congr (hp.reindex_out satAssembleIndex)
        funext x j
        rfl
      have hc := hassemble.comp saturatedStep_sc
      have heq :
          (fun x : Fin (n + 1) → ZMod 2 =>
            saturatedStep (satAssemble (Sum.elim
              (satScan n (fun i => x i.castSucc)) (fun _ => x (Fin.last n))))) = satScan (n + 1) := rfl
      have hc' : DenseMcsp.SC (satScan (n + 1)) (5 * n + 5) := by
        apply DenseMcsp.SC.congr hc
        exact heq
      simpa [Nat.mul_succ] using hc'

theorem sc_parallel_fin {I O : Type} (n : ℕ)
    (F : Fin n → (I → ZMod 2) → O → ZMod 2) (c : Fin n → ℕ)
    (h : ∀ i, DenseMcsp.SC (F i) (c i)) :
    DenseMcsp.SC (fun (x : I → ZMod 2) (p : Fin n × O) => F p.1 x p.2) (∑ i, c i) := by
  induction n with
  | zero =>
      have hwire : DenseMcsp.SC
          (fun x : I → ZMod 2 => fun p : Fin 0 × O => x (Fin.elim0 p.1)) 0 :=
        DenseMcsp.SC.wire (fun p : Fin 0 × O => Fin.elim0 p.1)
      apply DenseMcsp.SC.congr hwire
      funext x p
      exact Fin.elim0 p.1
  | succ n ih =>
      have hprev : DenseMcsp.SC
          (fun x : I → ZMod 2 => fun p : Fin n × O => F (p.1.castSucc) x p.2)
          (∑ i : Fin n, c i.castSucc) :=
        ih (fun i => F i.castSucc) (fun i => c i.castSucc) (fun i => h i.castSucc)
      have hlast : DenseMcsp.SC (F (Fin.last n)) (c (Fin.last n)) := h (Fin.last n)
      let τ : Fin (n + 1) × O → (Fin n × O) ⊕ O := fun p =>
        Fin.lastCases (Sum.inr p.2) (fun i => Sum.inl (i, p.2)) p.1
      have hp := DenseMcsp.SC.pair hprev hlast
      have hout := hp.reindex_out τ
      have heq :
          (fun (x : I → ZMod 2) (p : Fin (n + 1) × O) =>
            Sum.elim (fun z : Fin n × O => F (z.1.castSucc) x z.2)
              (F (Fin.last n) x) (τ p)) =
            (fun x p => F p.1 x p.2) := by
        funext x p
        rcases p with ⟨i, o⟩
        cases i using Fin.lastCases <;> simp [τ]
      have hparallel := DenseMcsp.SC.congr hout heq
      simpa [Fin.sum_univ_castSucc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hparallel

def satScanOnEdges {a n : ℕ} (edges : Fin n → Fin a)
    (active : Fin a → ZMod 2) : Fin 2 → ZMod 2 :=
  satScan n (fun j => active (edges j))

theorem satScanOnEdges_sc {a n : ℕ} (edges : Fin n → Fin a) :
    DenseMcsp.SC (satScanOnEdges edges) (5 * n) := by
  exact DenseMcsp.SC.congr ((satScan_sc n).reindex_in edges) (by rfl)

abbrev EdgeFiber {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q)
    (r : Fin q) := {p : Fin a × Fin 8 // E p.1 p.2 = r}

def edgeDegree {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q)
    (r : Fin q) : ℕ := Fintype.card (EdgeFiber E r)

noncomputable def orderedFiber {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (r : Fin q) :
    Fin (edgeDegree E r) → EdgeFiber E r := (Fintype.equivFin (EdgeFiber E r)).symm

private noncomputable def orderedFiber_activeEquiv {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (S : Finset (Fin a))
    (r : Fin q) :
    {j : Fin (edgeDegree E r) // (orderedFiber E r j).val.1 ∈ S} ≃
      {p : EdgeFiber E r // p.val.1 ∈ S} where
  toFun j := ⟨orderedFiber E r j.1, j.2⟩
  invFun p := ⟨Fintype.equivFin (EdgeFiber E r) p.1, by
    simpa [orderedFiber] using p.2⟩
  left_inv j := by
    apply Subtype.ext
    exact (Fintype.equivFin (EdgeFiber E r)).apply_symm_apply j.1
  right_inv p := by
    apply Subtype.ext
    exact (Fintype.equivFin (EdgeFiber E r)).symm_apply_apply p.1

private def edgeFiber_activeEquiv {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (S : Finset (Fin a))
    (r : Fin q) :
    {p : Fin a × Fin 8 // p ∈ SuperlinearMcsp.Compaction.edgeFiber E S r} ≃
      {p : EdgeFiber E r // p.val.1 ∈ S} where
  toFun p := ⟨⟨p.1, by
    have hp := p.2
    simp only [SuperlinearMcsp.Compaction.edgeFiber,
      Finset.mem_filter, SuperlinearMcsp.Compaction.activeEdges,
      Finset.mem_product, Finset.mem_univ] at hp
    exact hp.2⟩, by
    have hp := p.2
    simp only [SuperlinearMcsp.Compaction.edgeFiber,
      Finset.mem_filter, SuperlinearMcsp.Compaction.activeEdges,
      Finset.mem_product, Finset.mem_univ] at hp
    exact hp.1.1⟩
  invFun p := ⟨p.1.1, by
    simp only [SuperlinearMcsp.Compaction.edgeFiber,
      Finset.mem_filter, SuperlinearMcsp.Compaction.activeEdges,
      Finset.mem_product, Finset.mem_univ]
    exact ⟨⟨p.2, trivial⟩, p.1.2⟩⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

private theorem orderedFiber_active_card {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (S : Finset (Fin a))
    (r : Fin q) :
    (Finset.univ.filter fun j : Fin (edgeDegree E r) =>
      (orderedFiber E r j).val.1 ∈ S).card =
        (SuperlinearMcsp.Compaction.edgeFiber E S r).card := by
  classical
  calc
    _ = Fintype.card {j : Fin (edgeDegree E r) // (orderedFiber E r j).val.1 ∈ S} := by
      rw [Fintype.card_subtype]
    _ = Fintype.card {p : EdgeFiber E r // p.val.1 ∈ S} :=
      Fintype.card_congr (orderedFiber_activeEquiv E S r)
    _ = Fintype.card {p : Fin a × Fin 8 // p ∈
        SuperlinearMcsp.Compaction.edgeFiber E S r} :=
      Fintype.card_congr (edgeFiber_activeEquiv E S r).symm
    _ = _ := by
      rw [Fintype.card_subtype]
      simp

noncomputable def rightCounter {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q)
    (r : Fin q) (active : Fin a → ZMod 2) : Fin 2 → ZMod 2 :=
  satScanOnEdges (fun j => (orderedFiber E r j).val.1) active

theorem rightCounter_sc {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q)
    (r : Fin q) : DenseMcsp.SC (rightCounter E r) (5 * edgeDegree E r) := by
  exact satScanOnEdges_sc (fun j => (orderedFiber E r j).val.1)

noncomputable def rightCounters {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q)
    (active : Fin a → ZMod 2) : Fin q × Fin 2 → ZMod 2 :=
  fun p => rightCounter E p.1 active p.2

theorem edgeDegree_sum {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) :
    (∑ r : Fin q, edgeDegree E r) = 8 * a := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin a × Fin 8)))
    (t := (Finset.univ : Finset (Fin q)))
    (f := fun p : Fin a × Fin 8 => E p.1 p.2)
    (fun p _ => Finset.mem_univ _)
  have hcard' : 8 * a =
      ∑ r : Fin q, ((Finset.univ : Finset (Fin a × Fin 8)).filter
        (fun p => E p.1 p.2 = r)).card := by
    simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using hcard
  calc
    ∑ r : Fin q, edgeDegree E r =
        ∑ r : Fin q, ((Finset.univ : Finset (Fin a × Fin 8)).filter
          (fun p => E p.1 p.2 = r)).card := by
            apply Finset.sum_congr rfl
            intro r _
            simp [edgeDegree, EdgeFiber, Fintype.card_subtype]
    _ = 8 * a := hcard'.symm

theorem rightCounters_sc {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) :
    DenseMcsp.SC (rightCounters E) (40 * a) := by
  have hp := sc_parallel_fin q (fun r => rightCounter E r)
    (fun r => 5 * edgeDegree E r) (fun r => rightCounter_sc E r)
  have hcost : (∑ r : Fin q, 5 * edgeDegree E r) = 40 * a := by
    rw [← Finset.mul_sum, edgeDegree_sum]
    ring
  have heq : (fun (x : Fin a → ZMod 2) (p : Fin q × Fin 2) =>
      rightCounter E p.1 x p.2) = rightCounters E := by
    rfl
  have htarget := DenseMcsp.SC.congr hp heq
  simpa [hcost] using htarget

noncomputable def rightReports {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q)
    (active : Fin a → ZMod 2) : Fin q → ZMod 2 :=
  fun r => rightCounter E r active ⟨1, by omega⟩

theorem rightReports_sc {a q : ℕ} (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) :
    DenseMcsp.SC (rightReports E) (40 * a) := by
  have h := (rightCounters_sc E).reindex_out (fun r : Fin q => (r, ⟨1, by omega⟩))
  exact DenseMcsp.SC.congr h (by rfl)

private theorem edgeFiber_card_eq_one_iff {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (S : Finset (Fin a))
    (r : Fin q) :
    (SuperlinearMcsp.Compaction.edgeFiber E S r).card = 1 ↔
      r ∈ SuperlinearMcsp.Compaction.singletonOutputs E S := by
  constructor
  · intro hcard
    have hpos : 0 < (SuperlinearMcsp.Compaction.edgeFiber E S r).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    have he' : e.1 ∈ S ∧ E e.1 e.2 = r := by
      simpa [SuperlinearMcsp.Compaction.edgeFiber,
        SuperlinearMcsp.Compaction.activeEdges] using he
    have hr : r ∈ SuperlinearMcsp.Compaction.neighbors E S := by
      rw [SuperlinearMcsp.Compaction.neighbors]
      refine Finset.mem_biUnion.mpr ⟨e.1, he'.1, ?_⟩
      exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, he'.2⟩
    simp [SuperlinearMcsp.Compaction.singletonOutputs, hr, hcard]
  · intro hr
    exact (Finset.mem_filter.mp hr).2

theorem rightReports_one_iff_singletonOutput {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (S : Finset (Fin a))
    (r : Fin q) :
    rightReports E (fun i => if i ∈ S then 1 else 0) r = 1 ↔
      r ∈ SuperlinearMcsp.Compaction.singletonOutputs E S := by
  change rightCounter E r (fun i => if i ∈ S then 1 else 0) ⟨1, by omega⟩ = 1 ↔ _
  rw [rightCounter, satScanOnEdges, satScan_one_iff_activeSupport_card_one]
  simp [activeSupport]
  rw [orderedFiber_active_card]
  exact edgeFiber_card_eq_one_iff E S r

theorem roundPlace_output_is_reported {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (S : Finset (Fin a))
    {r : Fin q} {i : Fin a} (h : SuperlinearMcsp.Peeling.roundPlace E S r = some i) :
    rightReports E (fun j => if j ∈ S then 1 else 0) r = 1 := by
  obtain ⟨_, ⟨_, _, hcard⟩⟩ := SuperlinearMcsp.Peeling.roundPlace_edge E S h
  apply (rightReports_one_iff_singletonOutput E S r).2
  apply (edgeFiber_card_eq_one_iff E S r).1
  exact hcard

theorem singletonLeft_round_output_reported {a q : ℕ}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph a q) (S : Finset (Fin a))
    {i : Fin a} (hi : i ∈ SuperlinearMcsp.Compaction.singletonLefts E S) :
    ∃ r, SuperlinearMcsp.Peeling.roundPlace E S r = some i ∧
      rightReports E (fun j => if j ∈ S then 1 else 0) r = 1 := by
  obtain ⟨r, hr⟩ := SuperlinearMcsp.Peeling.roundPlace_covers E S hi
  exact ⟨r, hr, roundPlace_output_is_reported E S hr⟩

end SuperlinearMcsp.PeelGates
