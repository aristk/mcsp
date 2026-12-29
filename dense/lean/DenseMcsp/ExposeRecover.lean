/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeAcyclic

set_option linter.unusedSectionVars false

/-!
# Recovering a source from a stored sum (seventh part of `expose`)

The tree of single-use XOR gates under a root `r` has the value `A.bit X`, and one of its
leaves `u` is the root plus a constant plus the sum of the other leaves `zs`. The rewrite
stores `r` as a source, recomputes `u` by a chain of `|zs|` gates, and removes the interior `D`
of the tree. It works on structures that are only bounded and acyclic, and keeps all old
node numbers, so that it can be applied twice and renumbered at the end.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nodes read only existing nodes. -/
def Plan.Bounded (P : Plan ι) : Prop :=
  (∀ j < P.len, ∀ i, (P.node j).Uses i → i < P.len) ∧ ∀ i, P.out.IsRef i → i < P.len

/-- Bounded, without cycles, and with a valuation at every input. -/
def Plan.Good (P : Plan ι) : Prop :=
  P.Bounded ∧ Acyclic P ∧ ∀ X : ι → Bool, ∃ v, P.Holds X v

/-- The sum of the first `i` values of the list. -/
def zpart (v : ℕ → Bool) (zs : List ℕ) (i : ℕ) : Bool :=
  (zs.take i).foldl (fun b z => xor b (v z)) false

theorem zpart_succ (v : ℕ → Bool) (zs : List ℕ) {i : ℕ} (h : i < zs.length) :
    zpart v zs (i + 1) = xor (zpart v zs i) (v (zs.getD i 0)) := by
  unfold zpart
  have hg : zs.getD i 0 = zs[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rw [List.take_add_one, List.getElem?_eq_getElem h, hg]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The node holding the `i`-th partial sum: the stored root, then the chain. -/
def chainNode (len r i : ℕ) : ℕ := if i = 0 then r else len + (i - 1)

/-- The chain gate `i`: the next partial sum. -/
def chainInstr (len r : ℕ) (zs : List ℕ) (i : ℕ) : Instr ι :=
  .gate (fun p q => xor p q) (.ref (chainNode len r i) false) (.ref (zs.getD i 0) false)

/-- The nodes whose instruction is replaced. -/
def recS (r u : ℕ) (D : Finset ℕ) : Finset ℕ := insert r (insert u D)

/-- The new instructions at the replaced nodes. -/
def recF (len r : ℕ) (D : Finset ℕ) (zs : List ℕ) (A : Form ι) (c : Bool) : ℕ → Instr ι :=
  fun j => if j = r then .source A else if j ∈ D then .lit (.const false)
    else .lit (.ref (chainNode len r zs.length) c)

/-- The rewritten structure; the chain gates are appended after the old nodes. -/
def recoverPlan (P : Plan ι) (r u : ℕ) (D : Finset ℕ) (zs : List ℕ) (A : Form ι) (c : Bool) :
    Plan ι :=
  { len := P.len + zs.length
    node := fun j => if P.len ≤ j then chainInstr P.len r zs (j - P.len)
      else (P.over (recS r u D) (recF P.len r D zs A c)).node j
    out := P.out }

/-- The hypotheses of the rewrite. -/
structure Recover (P : Plan ι) (r u : ℕ) (D : Finset ℕ) (zs : List ℕ) (A : Form ι)
    (c : Bool) : Prop where
  hr : r < P.len
  hu : u < P.len
  hur : u ≠ r
  hD : ∀ d ∈ D, d < P.len
  hrD : r ∉ D
  huD : u ∉ D
  hz : ∀ z ∈ zs, z < P.len ∧ z ∉ D ∧ z ≠ u ∧ ¬ Relation.TransGen (Feeds P) u z
  cr : (P.node r).cost = 1
  cu : (P.node u).cost = 6
  cD : ∀ d ∈ D, (P.node d).cost = 1
  hlen : zs.length ≤ D.card + 1
  hread : ∀ k < P.len, ∀ d ∈ D, (P.node k).Uses d → k ∈ D ∨ k = r
  hout : ∀ d ∈ D, ¬ P.out.IsRef d
  vr : ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → v r = A.bit X
  vu : ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v →
    v u = xor (xor (v r) c) (zpart v zs zs.length)


theorem rankOf_lt_K (Q : Plan ι) {x : ℕ} (hx : x < Q.len) :
    rankOf Q x < (Q.len + 1) * (Q.len + 1) := by
  classical
  have hd : depthOf Q x ≤ Q.len := by
    unfold depthOf
    calc _ ≤ (range Q.len).card := card_le_card (filter_subset _ _)
      _ = Q.len := card_range _
  unfold rankOf
  have : depthOf Q x * (Q.len + 1) + (Q.len + 1) ≤ (Q.len + 1) * (Q.len + 1) := by
    calc depthOf Q x * (Q.len + 1) + (Q.len + 1) = (depthOf Q x + 1) * (Q.len + 1) := by ring
      _ ≤ (Q.len + 1) * (Q.len + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `x` is `u` or depends on `u`. -/
def UU (P : Plan ι) (u x : ℕ) : Prop := x = u ∨ Relation.TransGen (Feeds P) u x

theorem UU.step {P : Plan ι} {u a b : ℕ} (h : UU P u a) (hab : Feeds P a b) : UU P u b := by
  right
  rcases h with rfl | h
  · exact Relation.TransGen.single hab
  · exact h.tail hab

open Classical in
/-- The rank used to show that the rewritten structure has no cycles: old nodes keep the
order of `rankOf`, the descendants of `u` are shifted above the chain, which sits above the
rest. -/
noncomputable def recRank (P : Plan ι) (r u t x : ℕ) : ℕ :=
  if P.len ≤ x then (P.len + 1) * (P.len + 1) + (x - P.len)
  else if x = r then rankOf P x
  else if UU P u x then rankOf P x + (P.len + 1) * (P.len + 1) + t
  else rankOf P x

section recrank

variable {P : Plan ι} {r u t x : ℕ}

theorem recRank_chain (h : P.len ≤ x) :
    recRank P r u t x = (P.len + 1) * (P.len + 1) + (x - P.len) := by
  simp [recRank, h]

theorem recRank_root (hx : x < P.len) (hr : x = r) : recRank P r u t x = rankOf P x := by
  subst hr
  have h1 : ¬ P.len ≤ x := not_le.2 hx
  simp only [recRank, h1, ↓reduceIte]

theorem recRank_shift (hx : x < P.len) (hr : x ≠ r) (hU : UU P u x) :
    recRank P r u t x = rankOf P x + (P.len + 1) * (P.len + 1) + t := by
  have h1 : ¬ P.len ≤ x := not_le.2 hx
  simp only [recRank, h1, hr, hU, ↓reduceIte]

theorem recRank_plain (hx : x < P.len) (hr : x ≠ r) (hU : ¬ UU P u x) :
    recRank P r u t x = rankOf P x := by
  have h1 : ¬ P.len ≤ x := not_le.2 hx
  simp only [recRank, h1, hr, hU, ↓reduceIte]

theorem le_recRank (hx : x < P.len) : rankOf P x ≤ recRank P r u t x := by
  by_cases hr : x = r
  · rw [recRank_root hx hr]
  · by_cases hU : UU P u x
    · rw [recRank_shift hx hr hU]; omega
    · rw [recRank_plain hx hr hU]

theorem recRank_lt_K (hx : x < P.len) (hz : x = r ∨ ¬ UU P u x) :
    recRank P r u t x < (P.len + 1) * (P.len + 1) := by
  have := rankOf_lt_K P hx
  by_cases hr : x = r
  · rw [recRank_root hx hr]; exact this
  · rw [recRank_plain hx hr (hz.resolve_left hr)]; exact this

end recrank

section rank

variable {P : Plan ι} {r u : ℕ} {D : Finset ℕ} {zs : List ℕ} {A : Form ι} {c : Bool}

theorem node_chain {j : ℕ} (hj : P.len ≤ j) :
    (recoverPlan P r u D zs A c).node j = chainInstr P.len r zs (j - P.len) := by
  simp [recoverPlan, hj]

theorem node_old {j : ℕ} (hj : j < P.len) :
    (recoverPlan P r u D zs A c).node j = (P.over (recS r u D) (recF P.len r D zs A c)).node j := by
  simp [recoverPlan, not_le.2 hj]

theorem node_root (h : Recover P r u D zs A c) :
    (recoverPlan P r u D zs A c).node r = .source A := by
  rw [node_old h.hr, Plan.over_node_of_mem _ (by simp [recS])]
  simp [recF]

theorem node_dead (h : Recover P r u D zs A c) {d : ℕ} (hd : d ∈ D) :
    (recoverPlan P r u D zs A c).node d = .lit (.const false) := by
  have hdr : d ≠ r := fun e => h.hrD (e ▸ hd)
  rw [node_old (h.hD d hd), Plan.over_node_of_mem _ (by simp [recS, hd])]
  simp [recF, hdr, hd]

theorem node_top (h : Recover P r u D zs A c) :
    (recoverPlan P r u D zs A c).node u = .lit (.ref (chainNode P.len r zs.length) c) := by
  rw [node_old h.hu, Plan.over_node_of_mem _ (by simp [recS])]
  simp [recF, h.hur, h.huD]

theorem node_plain {j : ℕ} (hj : j < P.len) (hr : j ≠ r) (hD : j ∉ D) (hu : j ≠ u) :
    (recoverPlan P r u D zs A c).node j = P.node j := by
  rw [node_old hj, Plan.over_node_of_not_mem _ (by simp [recS, hr, hD, hu])]

theorem chain_below {i : ℕ} (h : i < zs.length) (hz : ∀ z ∈ zs, z < P.len) (hr : r < P.len) :
    ∀ a, (chainInstr P.len r zs i : Instr ι).Uses a → a < P.len + zs.length := by
  intro a ha
  simp only [chainInstr, Instr.Uses, Lit.IsRef] at ha
  have hzi : zs.getD i 0 ∈ zs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
  rcases ha with ha | ha
  · subst ha
    unfold chainNode
    split_ifs with h0
    · omega
    · omega
  · subst ha; have := hz _ hzi; omega

/-- The rank grows along every reading step of the rewritten structure. -/
theorem Recover.rank_lt (hG : P.Good) (h : Recover P r u D zs A c) {a b : ℕ}
    (hab : Feeds (recoverPlan P r u D zs A c) a b) :
    recRank P r u zs.length a < recRank P r u zs.length b := by
  obtain ⟨hbl, hua⟩ := hab
  have hbl' : b < P.len + zs.length := hbl
  set K := (P.len + 1) * (P.len + 1) with hK
  by_cases hbc : P.len ≤ b
  · -- a chain gate
    rw [node_chain hbc] at hua
    have hi : b - P.len < zs.length := by omega
    rw [recRank_chain hbc]
    simp only [chainInstr, Instr.Uses, Lit.IsRef] at hua
    rcases hua with rfl | rfl
    · unfold chainNode
      by_cases h0 : b - P.len = 0
      · simp only [h0, ↓reduceIte]
        rw [recRank_root h.hr rfl]
        have := rankOf_lt_K P h.hr
        omega
      · simp only [h0, ↓reduceIte]
        rw [recRank_chain (by omega)]
        omega
    · have hzi : zs.getD (b - P.len) 0 ∈ zs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      obtain ⟨hz1, hz2, hz3, hz4⟩ := h.hz _ hzi
      have := recRank_lt_K (r := r) (u := u) (t := zs.length) hz1
        (Or.inr fun hU => hU.elim hz3 hz4)
      omega
  · have hbP : b < P.len := not_le.1 hbc
    have hbb : rankOf P b ≤ recRank P r u zs.length b := le_recRank hbP
    by_cases hbr : b = r
    · rw [hbr, node_root h] at hua; exact absurd hua (by simp [Instr.Uses])
    by_cases hbD : b ∈ D
    · rw [node_dead h hbD] at hua; exact absurd hua (by simp [Instr.Uses, Lit.IsRef])
    by_cases hbu : b = u
    · subst hbu
      rw [node_top h] at hua
      simp only [Instr.Uses, Lit.IsRef] at hua
      subst hua
      rw [recRank_shift hbP hbr (Or.inl rfl)]
      unfold chainNode
      by_cases h0 : zs.length = 0
      · simp only [h0, ↓reduceIte]
        rw [recRank_root h.hr rfl]
        have := rankOf_lt_K P h.hr
        omega
      · simp only [h0, ↓reduceIte]
        rw [recRank_chain (by omega)]
        omega
    · rw [node_plain hbP hbr hbD hbu] at hua
      have haP : a < P.len := hG.1.1 b hbP a hua
      have hf : Feeds P a b := ⟨hbP, hua⟩
      have hrk := rankOf_lt hG.2.1 hf haP
      by_cases har : a = r
      · rw [recRank_root haP har]; omega
      · have haD : a ∉ D := fun hd =>
          (h.hread b hbP a hd hua).elim hbD hbr
        by_cases hU : UU P u a
        · have hUb : UU P u b := hU.step hf
          rw [recRank_shift haP har hU, recRank_shift hbP hbr hUb]
          omega
        · rw [recRank_plain haP har hU]; omega

/-- A rank that increases along all reading steps gives acyclicity. -/
theorem acyclic_of_rank {Q : Plan ι} (ρ : ℕ → ℕ) (h : ∀ a b, Feeds Q a b → ρ a < ρ b) :
    Acyclic Q := by
  intro j hj
  have : ∀ a b, Relation.TransGen (Feeds Q) a b → ρ a < ρ b := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h1 ih => exact lt_trans ih (h _ _ h1)
  exact lt_irrefl _ (this j j hj)

/-- The valuation of the rewritten structure that comes from a valuation of `P`. -/
def recVal (P : Plan ι) (r : ℕ) (D : Finset ℕ) (zs : List ℕ) (w0 : ℕ → Bool) : ℕ → Bool :=
  fun j => if j ∈ D then false
    else if P.len ≤ j then xor (w0 r) (zpart w0 zs (j - P.len + 1)) else w0 j

theorem Recover.val_chainNode (h : Recover P r u D zs A c) (w0 : ℕ → Bool) {i : ℕ}
    (hi : i ≤ zs.length) :
    recVal P r D zs w0 (chainNode P.len r i) = xor (w0 r) (zpart w0 zs i) := by
  unfold chainNode
  by_cases h0 : i = 0
  · subst h0
    simp [recVal, h.hrD, not_le.2 h.hr, zpart]
  · have hnD : P.len + (i - 1) ∉ D := fun hd => by have := h.hD _ hd; omega
    simp only [h0, ↓reduceIte, recVal, hnD, le_add_iff_nonneg_right, Nat.zero_le,
      Nat.add_sub_cancel_left]
    congr 2
    omega

theorem Recover.val_old (_h : Recover P r u D zs A c) (w0 : ℕ → Bool) {j : ℕ} (hj : j < P.len)
    (hjD : j ∉ D) : recVal P r D zs w0 j = w0 j := by
  simp [recVal, hjD, not_le.2 hj]

theorem Recover.val_mem (h : Recover P r u D zs A c) (w0 : ℕ → Bool) {z : ℕ} (hz : z ∈ zs) :
    recVal P r D zs w0 z = w0 z :=
  h.val_old w0 (h.hz z hz).1 (h.hz z hz).2.1

theorem Recover.bounded (hG : P.Good) (h : Recover P r u D zs A c) :
    (recoverPlan P r u D zs A c).Bounded := by
  refine ⟨fun j hj i hi => ?_, fun i hi => ?_⟩
  · have hj' : j < P.len + zs.length := hj
    by_cases hjc : P.len ≤ j
    · rw [node_chain hjc] at hi
      exact chain_below (by omega) (fun z hz => (h.hz z hz).1) h.hr i hi
    · have hjP : j < P.len := not_le.1 hjc
      by_cases hjr : j = r
      · rw [hjr, node_root h] at hi; exact absurd hi (by simp [Instr.Uses])
      by_cases hjD : j ∈ D
      · rw [node_dead h hjD] at hi; exact absurd hi (by simp [Instr.Uses, Lit.IsRef])
      by_cases hju : j = u
      · subst hju
        rw [node_top h] at hi
        simp only [Instr.Uses, Lit.IsRef] at hi
        subst hi
        show chainNode P.len r zs.length < P.len + zs.length
        unfold chainNode
        by_cases h0 : zs.length = 0
        · simp only [h0, ↓reduceIte]; have := h.hr; omega
        · simp only [h0, ↓reduceIte]; omega
      · rw [node_plain hjP hjr hjD hju] at hi
        have := hG.1.1 j hjP i hi
        show i < P.len + zs.length
        omega
  · have := hG.1.2 i hi
    show i < P.len + zs.length
    omega

theorem Recover.acyclic (hG : P.Good) (h : Recover P r u D zs A c) :
    Acyclic (recoverPlan P r u D zs A c) :=
  acyclic_of_rank (recRank P r u zs.length) fun _ _ hab => h.rank_lt hG hab

theorem Recover.holds_val (hG : P.Good) (h : Recover P r u D zs A c) {X : ι → Bool}
    {w0 : ℕ → Bool} (hw : P.Holds X w0) :
    (recoverPlan P r u D zs A c).Holds X (recVal P r D zs w0) := by
  intro j hj
  have hj' : j < P.len + zs.length := hj
  by_cases hjc : P.len ≤ j
  · rw [node_chain hjc]
    have hi : j - P.len < zs.length := by omega
    have hjD : j ∉ D := fun hd => by have := h.hD _ hd; omega
    have hzi : zs.getD (j - P.len) 0 ∈ zs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have e1 : recVal P r D zs w0 j = xor (w0 r) (zpart w0 zs (j - P.len + 1)) := by
      simp [recVal, hjD, hjc]
    rw [e1, zpart_succ w0 zs hi]
    simp only [chainInstr, Instr.eval, Lit.eval, Bool.xor_false]
    rw [h.val_chainNode w0 hi.le, h.val_mem w0 hzi, Bool.xor_assoc]
  · have hjP : j < P.len := not_le.1 hjc
    by_cases hjr : j = r
    · subst hjr
      rw [node_root h, h.val_old w0 hjP h.hrD]
      exact h.vr X w0 hw
    by_cases hjD : j ∈ D
    · rw [node_dead h hjD]
      simp [recVal, hjD, Instr.eval, Lit.eval]
    by_cases hju : j = u
    · subst hju
      rw [node_top h, h.val_old w0 hjP hjD]
      simp only [Instr.eval, Lit.eval]
      rw [h.val_chainNode w0 le_rfl, h.vu X w0 hw]
      cases w0 r <;> cases c <;> cases zpart w0 zs zs.length <;> rfl
    · rw [node_plain hjP hjr hjD hju, h.val_old w0 hjP hjD, hw j hjP]
      exact Instr.eval_congr_uses fun i hi => by
        have hiP := hG.1.1 j hjP i hi
        have hiD : i ∉ D := fun hd => (h.hread j hjP i hd hi).elim hjD hjr
        exact (h.val_old w0 hiP hiD).symm

/-- A valuation of the rewritten structure comes from a valuation of `P`. -/
theorem Recover.transport (hG : P.Good) (h : Recover P r u D zs A c) {X : ι → Bool}
    {v : ℕ → Bool} (hv : (recoverPlan P r u D zs A c).Holds X v) :
    ∃ w0, P.Holds X w0 ∧ ∀ j < P.len, j ∉ D → v j = w0 j := by
  obtain ⟨w0, hw⟩ := hG.2.2 X
  refine ⟨w0, hw, fun j hj hjD => ?_⟩
  have hb := h.bounded hG
  have key := holds_unique_rank (recoverPlan P r u D zs A c) (recRank P r u zs.length)
    (fun j hj i hi => ⟨hb.1 j hj i hi, h.rank_lt hG ⟨hj, hi⟩⟩) hv (h.holds_val hG hw)
  rw [key j (by show j < P.len + zs.length; omega), h.val_old w0 hj hjD]

theorem Recover.good (hG : P.Good) (h : Recover P r u D zs A c) :
    (recoverPlan P r u D zs A c).Good :=
  ⟨h.bounded hG, h.acyclic hG, fun X => by
    obtain ⟨w0, hw⟩ := hG.2.2 X
    exact ⟨_, h.holds_val hG hw⟩⟩

/-- Whatever `P` computes on a cell, the rewritten structure computes. -/
theorem Recover.computes (hG : P.Good) (h : Recover P r u D zs A c) {E : System ι}
    {φ : (ι → Bool) → Bool} (hc : P.Computes E φ) :
    ∀ X, InCell E X → ∀ v, (recoverPlan P r u D zs A c).Holds X v →
      (recoverPlan P r u D zs A c).out.eval v = φ X := by
  intro X hX v hv
  obtain ⟨w0, hw, hag⟩ := h.transport hG hv
  have := hc X hX w0 hw
  show P.out.eval v = φ X
  rw [← this]
  exact Lit.eval_congr_ref fun i hi =>
    hag i (hG.1.2 i hi) (fun hd => h.hout i hd hi)

theorem tot_recover (g : Instr ι → ℕ) (P : Plan ι) (r u : ℕ) (D : Finset ℕ) (zs : List ℕ)
    (A : Form ι) (c : Bool) :
    (recoverPlan P r u D zs A c).tot g =
      (P.over (recS r u D) (recF P.len r D zs A c)).tot g +
        ∑ i ∈ range zs.length, g (chainInstr P.len r zs i : Instr ι) := by
  unfold Plan.tot
  show ∑ j ∈ range (P.len + zs.length), g ((recoverPlan P r u D zs A c).node j) = _
  rw [Finset.sum_range_add]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj' : j < P.len := mem_range.1 hj
    rw [node_old (r := r) (u := u) (D := D) (zs := zs) (A := A) (c := c) hj']
  · refine sum_congr rfl fun i _ => ?_
    rw [node_chain (by omega)]
    simp

theorem Recover.price_le (h : Recover P r u D zs A c) :
    (recoverPlan P r u D zs A c).price ≤ P.price := by
  have hS : recS r u D ⊆ range P.len := by
    intro k hk
    simp only [recS, mem_insert] at hk
    rcases hk with rfl | rfl | hk
    · exact mem_range.2 h.hr
    · exact mem_range.2 h.hu
    · exact mem_range.2 (h.hD k hk)
  have ho := Plan.tot_over Instr.cost P hS (recF P.len r D zs A c)
  have hru : r ∉ insert u D := by
    simp only [mem_insert, not_or]; exact ⟨fun e => h.hur e.symm, h.hrD⟩
  have e1 : ∑ k ∈ recS r u D, (P.node k).cost = 1 + (6 + D.card) := by
    unfold recS
    rw [sum_insert hru, sum_insert h.huD, h.cr, h.cu, sum_congr rfl h.cD]
    simp
  have e2 : ∑ k ∈ recS r u D, (recF P.len r D zs A c k).cost = 6 := by
    unfold recS
    rw [sum_insert hru, sum_insert h.huD]
    have hF : ∀ d ∈ D, (recF P.len r D zs A c d).cost = 0 := fun d hd => by
      have : d ≠ r := fun e => h.hrD (e ▸ hd)
      simp [recF, this, hd, Instr.cost]
    rw [sum_congr rfl hF]
    simp [recF, h.hur, h.huD, Instr.cost]
  have hc : ∑ i ∈ range zs.length, (chainInstr P.len r zs i : Instr ι).cost = zs.length := by
    simp [chainInstr, Instr.cost]
  rw [Plan.price_eq, Plan.price_eq]
  have := tot_recover Instr.cost P r u D zs A c
  have := h.hlen
  omega

theorem Recover.nPriv_le (h : Recover P r u D zs A c) :
    (recoverPlan P r u D zs A c).nPriv ≤ P.nPriv := by
  have hS : recS r u D ⊆ range P.len := by
    intro k hk
    simp only [recS, mem_insert] at hk
    rcases hk with rfl | rfl | hk
    · exact mem_range.2 h.hr
    · exact mem_range.2 h.hu
    · exact mem_range.2 (h.hD k hk)
  have ho := Plan.tot_over Instr.isPriv P hS (recF P.len r D zs A c)
  have e2 : ∑ k ∈ recS r u D, (recF P.len r D zs A c k).isPriv = 0 := by
    refine sum_eq_zero fun k hk => ?_
    unfold recF
    split_ifs <;> rfl
  have hc : ∑ i ∈ range zs.length, (chainInstr P.len r zs i : Instr ι).isPriv = 0 := by
    simp [chainInstr, Instr.isPriv]
  have := tot_recover Instr.isPriv P r u D zs A c
  unfold Plan.nPriv
  omega

end rank

end DenseMcsp
