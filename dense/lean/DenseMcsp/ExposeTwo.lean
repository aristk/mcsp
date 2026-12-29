/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeInstance

set_option linter.unusedSectionVars false

/-!
# Two rewrites in a row (ninth part of `expose`)

The chosen gate may have two stored arguments, each the root of a tree. After recovering a
source `u₂` of the second tree, the rewrite for the first tree is applied to the rewritten
structure. Its hypotheses are transported back to the original plan.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zpart_congr {v w : ℕ → Bool} {zs : List ℕ} (h : ∀ z ∈ zs, v z = w z) (i : ℕ) :
    zpart v zs i = zpart w zs i := by
  unfold zpart
  have key : ∀ (l : List ℕ), (∀ z ∈ l, v z = w z) → ∀ a : Bool,
      l.foldl (fun b z => xor b (v z)) a = l.foldl (fun b z => xor b (w z)) a := by
    intro l
    induction l with
    | nil => intro _ a; rfl
    | cons z l ih =>
      intro hl a
      simp only [List.foldl_cons]
      rw [hl z List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
  exact key _ (fun z hz => h z (List.mem_of_mem_take hz)) false

section two

variable {P : Plan ι} {r u : ℕ} {D : Finset ℕ} {zs : List ℕ} {A : Form ι} {c : Bool}

/-- A source of `P` that is not replaced is still a source of the rewritten structure. -/
theorem Recover.node_src (_h : Recover P r u D zs A c) {z : ℕ} (hz : IsSrc P z)
    (hzl : z < P.len) (hzr : z ≠ r) (hzD : z ∉ D) (hzu : z ≠ u) :
    IsSrc (recoverPlan P r u D zs A c) z := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨a, by rw [node_plain hzl hzr hzD hzu, ha]⟩

theorem no_feeder_of_src {Q : Plan ι} {z : ℕ} (hz : IsSrc Q z) (y : ℕ) : ¬ Feeds Q y z := by
  obtain ⟨a, ha⟩ := hz
  intro h1
  have h2 := h1.2
  rw [ha] at h2
  exact absurd h2 (by simp [Instr.Uses])

/-- Everything that reaches the top of the chain, or a chain gate, is the stored root, a chain
gate or one of the summed nodes. -/
theorem Recover.ancestors (h : Recover P r u D zs A c) (hsrc : ∀ z ∈ zs, IsSrc P z)
    (hrg : ¬ IsSrc P r) {a b : ℕ} (hab : Relation.TransGen (Feeds (recoverPlan P r u D zs A c)) a b)
    (hb : b = u ∨ P.len ≤ b) : P.len ≤ a ∨ a = r ∨ a ∈ zs := by
  have step : ∀ {a b : ℕ}, Feeds (recoverPlan P r u D zs A c) a b → (b = u ∨ P.len ≤ b) →
      P.len ≤ a ∨ a = r ∨ a ∈ zs := by
    intro a b hf hb
    obtain ⟨hbl, hua⟩ := hf
    have hbl' : b < P.len + zs.length := hbl
    rcases hb with rfl | hb
    · rw [node_top h] at hua
      simp only [Instr.Uses, Lit.IsRef] at hua
      subst hua
      unfold chainNode
      by_cases h0 : zs.length = 0
      · simp only [h0, ↓reduceIte]; simp
      · simp only [h0, ↓reduceIte]; exact Or.inl (by omega)
    · rw [node_chain hb] at hua
      have hi : b - P.len < zs.length := by omega
      simp only [chainInstr, Instr.Uses, Lit.IsRef] at hua
      rcases hua with rfl | rfl
      · unfold chainNode
        by_cases h0 : b - P.len = 0
        · simp only [h0, ↓reduceIte]; simp
        · simp only [h0, ↓reduceIte]; exact Or.inl (by omega)
      · refine Or.inr (Or.inr ?_)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
  induction hab with
  | single h1 => exact step h1 hb
  | @tail b' c' hab' h1 ih =>
    have hS := step h1 hb
    rcases hS with hS | hS | hS
    · exact ih (Or.inr hS)
    · exfalso
      have hsr : IsSrc (recoverPlan P r u D zs A c) b' := by
        subst hS
        exact ⟨A, node_root h⟩
      cases hab' with
      | single h2 => exact no_feeder_of_src hsr _ h2
      | tail _ h2 => exact no_feeder_of_src hsr _ h2
    · exfalso
      have hz := h.hz b' hS
      have hsr := h.node_src (hsrc b' hS) hz.1
        (fun e => hrg (e ▸ hsrc b' hS)) hz.2.1 hz.2.2.1
      cases hab' with
      | single h2 => exact no_feeder_of_src hsr _ h2
      | tail _ h2 => exact no_feeder_of_src hsr _ h2

/-- The hypotheses of a second rewrite, on the structure produced by the first one, follow from
those on the original plan when the two trees are disjoint. -/
theorem Recover.lift {r₁ u₁ r₂ u₂ : ℕ} {D₁ D₂ : Finset ℕ} {zs₁ zs₂ : List ℕ} {A₁ A₂ : Form ι}
    {c₁ c₂ : Bool} (hG : P.Good) (h₂ : Recover P r₂ u₂ D₂ zs₂ A₂ c₂)
    (h₁ : Recover P r₁ u₁ D₁ zs₁ A₁ c₁)
    (hsrc₁ : ∀ z ∈ zs₁, IsSrc P z) (hsrc₂ : ∀ z ∈ zs₂, IsSrc P z)
    (hu₁ : IsSrc P u₁) (hu₂ : IsSrc P u₂) (hr₁ : ¬ IsSrc P r₁) (hr₂ : ¬ IsSrc P r₂)
    (hD₁ : ∀ d ∈ D₁, ¬ IsSrc P d) (hD₂ : ∀ d ∈ D₂, ¬ IsSrc P d)
    (hdisj : ∀ d ∈ D₁, d ∉ D₂) (hr₁D₂ : r₁ ∉ D₂) (hr₂D₁ : r₂ ∉ D₁) (hrr : r₁ ≠ r₂)
    (huz : u₁ ∉ zs₂) (huu : u₁ ≠ u₂) :
    Recover (recoverPlan P r₂ u₂ D₂ zs₂ A₂ c₂) r₁ u₁ D₁ zs₁ A₁ c₁ := by
  have hlen : P.len ≤ (recoverPlan P r₂ u₂ D₂ zs₂ A₂ c₂).len := by
    show P.len ≤ P.len + zs₂.length; omega
  have hr₁u₂ : r₁ ≠ u₂ := fun e => hr₁ (e ▸ hu₂)
  have hu₁r₂ : u₁ ≠ r₂ := fun e => hr₂ (e ▸ hu₁)
  have hu₁D₂ : u₁ ∉ D₂ := fun hd => hD₂ u₁ hd hu₁
  have hz₂ : ∀ z ∈ zs₁, z ∉ D₂ := fun z hz hd => hD₂ z hd (hsrc₁ z hz)
  have hzr₂ : ∀ z ∈ zs₁, z ≠ r₂ := fun z hz e => hr₂ (e ▸ hsrc₁ z hz)
  have hd₂ : ∀ d ∈ D₁, d ≠ r₂ := fun d hd e => hr₂D₁ (e ▸ hd)
  have hdu₂ : ∀ d ∈ D₁, d ≠ u₂ := fun d hd e => hD₁ d hd (e ▸ hu₂)
  have hUses : ∀ k < (recoverPlan P r₂ u₂ D₂ zs₂ A₂ c₂).len, ∀ d ∈ D₁,
      ((recoverPlan P r₂ u₂ D₂ zs₂ A₂ c₂).node k).Uses d → k ∈ D₁ ∨ k = r₁ := by
    intro k hk d hd hkd
    have hdl := h₁.hD d hd
    by_cases hkc : P.len ≤ k
    · exfalso
      rw [node_chain hkc] at hkd
      simp only [chainInstr, Instr.Uses, Lit.IsRef] at hkd
      have hi : k - P.len < zs₂.length := by
        have : k < P.len + zs₂.length := hk
        omega
      rcases hkd with rfl | rfl
      · unfold chainNode at *
        by_cases h0 : k - P.len = 0
        · simp only [h0, ↓reduceIte] at hd; exact hr₂D₁ hd
        · simp only [h0, ↓reduceIte] at hdl; omega
      · have hmem : zs₂.getD (k - P.len) 0 ∈ zs₂ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          exact List.getElem_mem hi
        exact hD₁ _ hd (hsrc₂ _ hmem)
    · have hkP : k < P.len := not_le.1 hkc
      by_cases hk2 : k = r₂
      · subst hk2; rw [node_root h₂] at hkd; exact absurd hkd (by simp [Instr.Uses])
      by_cases hkD : k ∈ D₂
      · rw [node_dead h₂ hkD] at hkd; exact absurd hkd (by simp [Instr.Uses, Lit.IsRef])
      by_cases hku : k = u₂
      · subst hku
        rw [node_top h₂] at hkd
        simp only [Instr.Uses, Lit.IsRef] at hkd
        exfalso
        subst hkd
        unfold chainNode at *
        by_cases h0 : zs₂.length = 0
        · simp only [h0, ↓reduceIte] at hd; exact hr₂D₁ hd
        · simp only [h0, ↓reduceIte] at hdl; omega
      · rw [node_plain hkP hk2 hkD hku] at hkd
        exact h₁.hread k hkP d hd hkd
  refine ⟨lt_of_lt_of_le h₁.hr hlen, lt_of_lt_of_le h₁.hu hlen, h₁.hur,
    fun d hd => lt_of_lt_of_le (h₁.hD d hd) hlen, h₁.hrD, h₁.huD, ?_, ?_, ?_, ?_, h₁.hlen,
    hUses, h₁.hout, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz1, hz3, hz4, hz5⟩ := h₁.hz z hz
    refine ⟨lt_of_lt_of_le hz1 hlen, hz3, hz4, ?_⟩
    intro hdep
    by_cases hzu : z = u₂
    · subst hzu
      rcases h₂.ancestors hsrc₂ hr₂ hdep (Or.inl rfl) with h3 | h3 | h3
      · have := h₁.hu; omega
      · exact hu₁r₂ h3
      · exact huz h3
    · have hsr := h₂.node_src (hsrc₁ z hz) hz1 (hzr₂ z hz) (hz₂ z hz) hzu
      cases hdep with
      | single h2 => exact no_feeder_of_src hsr _ h2
      | tail _ h2 => exact no_feeder_of_src hsr _ h2
  · rw [node_plain h₁.hr hrr hr₁D₂ hr₁u₂]; exact h₁.cr
  · rw [node_plain h₁.hu hu₁r₂ hu₁D₂ huu]; exact h₁.cu
  · intro d hd
    rw [node_plain (h₁.hD d hd) (hd₂ d hd) (hdisj d hd) (hdu₂ d hd)]
    exact h₁.cD d hd
  · intro X v hv
    obtain ⟨w0, hw, hag⟩ := h₂.transport hG hv
    rw [hag r₁ h₁.hr hr₁D₂]
    exact h₁.vr X w0 hw
  · intro X v hv
    obtain ⟨w0, hw, hag⟩ := h₂.transport hG hv
    rw [hag u₁ h₁.hu hu₁D₂, hag r₁ h₁.hr hr₁D₂,
      zpart_congr (fun z hz => hag z (h₁.hz z hz).1 (hz₂ z hz)) zs₁.length]
    exact h₁.vu X w0 hw

end two

section final

variable {P : Plan ι} {r₁ u₁ r₂ u₂ : ℕ} {D₁ D₂ : Finset ℕ} {zs₁ zs₂ : List ℕ} {A₁ A₂ : Form ι}
  {c₁ c₂ : Bool}

/-- Two sources are exposed: the roots of both trees become sources, at no larger price and
number of private gates, and the plan is renumbered into a valid one. Every node that is not
touched keeps its instruction up to the renumbering `pos`. -/
theorem expose_two (hG : P.Good) (h₂ : Recover P r₂ u₂ D₂ zs₂ A₂ c₂)
    (h₁ : Recover P r₁ u₁ D₁ zs₁ A₁ c₁)
    (hsrc₁ : ∀ z ∈ zs₁, IsSrc P z) (hsrc₂ : ∀ z ∈ zs₂, IsSrc P z)
    (hu₁ : IsSrc P u₁) (hu₂ : IsSrc P u₂) (hr₁ : ¬ IsSrc P r₁) (hr₂ : ¬ IsSrc P r₂)
    (hD₁ : ∀ d ∈ D₁, ¬ IsSrc P d) (hD₂ : ∀ d ∈ D₂, ¬ IsSrc P d)
    (hdisj : ∀ d ∈ D₁, d ∉ D₂) (hr₁D₂ : r₁ ∉ D₂) (hr₂D₁ : r₂ ∉ D₁) (hrr : r₁ ≠ r₂)
    (huz : u₁ ∉ zs₂) (huu : u₁ ≠ u₂) :
    ∃ (Q : Plan ι) (pos : ℕ → ℕ), Q.Valid ∧ Q.price ≤ P.price ∧ Q.nPriv ≤ P.nPriv ∧
      Q.node (pos r₁) = .source A₁ ∧ Q.node (pos r₂) = .source A₂ ∧
      (∀ j < P.len, j ≠ r₁ → j ≠ r₂ → j ∉ D₁ → j ∉ D₂ → j ≠ u₁ → j ≠ u₂ →
        Q.node (pos j) = (P.node j).mapLit (Lit.mapRef pos)) ∧
      Q.out = P.out.mapRef pos ∧ (∀ j < P.len, pos j < Q.len) ∧
      (∀ i < P.len, ∀ j < P.len, pos i = pos j → i = j) ∧
      ∀ (E : System ι) (φ : (ι → Bool) → Bool), P.Computes E φ → Q.Computes E φ := by
  have h1 := Recover.lift hG h₂ h₁ hsrc₁ hsrc₂ hu₁ hu₂ hr₁ hr₂ hD₁ hD₂ hdisj hr₁D₂ hr₂D₁ hrr
    huz huu
  have hG1 := h₂.good hG
  have hG2 := h1.good hG1
  set Q1 := recoverPlan P r₂ u₂ D₂ zs₂ A₂ c₂ with hQ1
  set Q2 := recoverPlan Q1 r₁ u₁ D₁ zs₁ A₁ c₁ with hQ2
  obtain ⟨Q, pos, hv, hl, hp, hn, hpl, hpi, hpn, hpo, hc⟩ :=
    Plan.reorder_acyclic Q2 hG2.2.1 hG2.1.1 hG2.1.2
  have hr₁l := h₁.hr
  have hr₂l := h₂.hr
  have hl1 : Q1.len = P.len + zs₂.length := rfl
  have hl2 : Q2.len = Q1.len + zs₁.length := rfl
  have hr₁u₂ : r₁ ≠ u₂ := fun e => hr₁ (e ▸ hu₂)
  have hu₁r₂ : u₁ ≠ r₂ := fun e => hr₂ (e ▸ hu₁)
  refine ⟨Q, pos, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; exact le_trans h1.price_le h₂.price_le
  · rw [hn]; exact le_trans h1.nPriv_le h₂.nPriv_le
  · rw [hpn r₁ (by omega), node_root h1]; simp [Instr.mapLit]
  · have hr2l : r₂ < Q2.len := by omega
    rw [hpn r₂ hr2l]
    have : Q2.node r₂ = .source A₂ := by
      rw [node_plain (by omega : r₂ < Q1.len) (fun e => hrr e.symm)
        (fun hd => hr₂D₁ hd) (fun e => hu₁r₂ e.symm)]
      exact node_root h₂
    rw [this]; simp [Instr.mapLit]
  · intro j hj hj1 hj2 hjD1 hjD2 hju1 hju2
    have hjl : j < Q2.len := by omega
    rw [hpn j hjl]
    congr 1
    rw [node_plain (by omega : j < Q1.len) hj1 hjD1 hju1, node_plain hj hj2 hjD2 hju2]
  · rw [hpo]; rfl
  · intro j hj; rw [hl]; exact hpl j (by omega)
  · intro i hi j hj e; exact hpi i (by omega) j (by omega) e
  · intro E φ hc0
    have hc1 : Q1.Computes E φ := fun X hX v hv' => h₂.computes hG hc0 X hX v hv'
    have hc2 : Q2.Computes E φ := fun X hX v hv' => h1.computes hG1 hc1 X hX v hv'
    exact hc E φ (fun X hX v hv' => hc2 X hX v hv')

/-- One source is exposed: the root of the tree becomes a source (the case of one stored
argument). -/
theorem expose_one (hG : P.Good) (h : Recover P r₁ u₁ D₁ zs₁ A₁ c₁) :
    ∃ (Q : Plan ι) (pos : ℕ → ℕ), Q.Valid ∧ Q.price ≤ P.price ∧ Q.nPriv ≤ P.nPriv ∧
      Q.node (pos r₁) = .source A₁ ∧
      (∀ j < P.len, j ≠ r₁ → j ∉ D₁ → j ≠ u₁ →
        Q.node (pos j) = (P.node j).mapLit (Lit.mapRef pos)) ∧
      Q.out = P.out.mapRef pos ∧ (∀ j < P.len, pos j < Q.len) ∧
      (∀ i < P.len, ∀ j < P.len, pos i = pos j → i = j) ∧
      ∀ (E : System ι) (φ : (ι → Bool) → Bool), P.Computes E φ → Q.Computes E φ := by
  have hG1 := h.good hG
  set Q1 := recoverPlan P r₁ u₁ D₁ zs₁ A₁ c₁ with hQ1
  obtain ⟨Q, pos, hv, hl, hp, hn, hpl, hpi, hpn, hpo, hc⟩ :=
    Plan.reorder_acyclic Q1 hG1.2.1 hG1.1.1 hG1.1.2
  have hl1 : Q1.len = P.len + zs₁.length := rfl
  have hr₁l := h.hr
  refine ⟨Q, pos, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; exact h.price_le
  · rw [hn]; exact h.nPriv_le
  · rw [hpn r₁ (by omega), node_root h]; simp [Instr.mapLit]
  · intro j hj hj1 hjD hju
    rw [hpn j (by omega)]
    congr 1
    exact node_plain hj hj1 hjD hju
  · rw [hpo]; rfl
  · intro j hj; rw [hl]; exact hpl j (by omega)
  · intro i hi j hj e; exact hpi i (by omega) j (by omega) e
  · intro E φ hc0
    have hc1 : Q1.Computes E φ := fun X hX v hv' => h.computes hG hc0 X hX v hv'
    exact hc E φ (fun X hX v hv' => hc1 X hX v hv')

end final

end DenseMcsp
