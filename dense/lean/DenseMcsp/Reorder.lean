/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Affine

set_option linter.unusedSectionVars false

/-!
# Renumbering a plan along a rank function

A rewrite of a plan may create nodes whose readers are not numbered after them. If the new
dependencies are acyclic, witnessed by an injective rank `rk` that increases along every
reference, the nodes can be renumbered by their rank. The renumbered plan is valid, has the
same length, price and number of private gates, and computes the same function.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Renumber the reference of a literal. -/
def Lit.mapRef (f : ℕ → ℕ) : Lit → Lit
  | .const b => .const b
  | .ref j s => .ref (f j) s

theorem Lit.eval_mapRef (f : ℕ → ℕ) (l : Lit) (v : ℕ → Bool) :
    (l.mapRef f).eval v = l.eval (fun i => v (f i)) := by
  cases l <;> rfl

theorem Instr.eval_mapRef (f : ℕ → ℕ) (I : Instr ι) (X : ι → Bool) (v : ℕ → Bool) :
    (I.mapLit (Lit.mapRef f)).eval X v = I.eval X (fun i => v (f i)) := by
  cases I <;> simp [Instr.mapLit, Instr.eval, Lit.eval_mapRef]

theorem Lit.below_mapRef {f : ℕ → ℕ} {k : ℕ} {l : Lit} (h : ∀ i, l.IsRef i → f i < k) :
    (l.mapRef f).Below k := by
  cases l with
  | const b => trivial
  | ref j s => exact h j rfl

theorem Instr.below_mapRef {f : ℕ → ℕ} {k : ℕ} {I : Instr ι} (h : ∀ i, I.Uses i → f i < k) :
    (I.mapLit (Lit.mapRef f)).Below k := by
  cases I with
  | source a => trivial
  | gate o u w =>
    exact ⟨Lit.below_mapRef fun i hi => h i (Or.inl hi),
      Lit.below_mapRef fun i hi => h i (Or.inr hi)⟩
  | priv o u a => exact Lit.below_mapRef fun i hi => h i hi
  | lit u => exact Lit.below_mapRef fun i hi => h i hi

/-- The position of `j` in the order of ranks. -/
def rankPos (n : ℕ) (rk : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((range n).filter (fun i => rk i < rk j)).card

section rank

variable {n i j : ℕ} {rk : ℕ → ℕ}

theorem rankPos_lt (hj : j < n) : rankPos n rk j < n := by
  unfold rankPos
  have h : (range n).filter (fun i => rk i < rk j) ⊆ (range n).erase j := by
    intro i hi
    rw [mem_filter] at hi
    rw [mem_erase]
    exact ⟨fun h => by subst h; exact lt_irrefl _ hi.2, hi.1⟩
  have := card_le_card h
  rw [card_erase_of_mem (mem_range.2 hj), card_range] at this
  omega

theorem rankPos_mono (hi : i < n) (hr : rk i < rk j) : rankPos n rk i < rankPos n rk j := by
  unfold rankPos
  refine card_lt_card ⟨?_, ?_⟩
  · intro m hm
    rw [mem_filter] at hm ⊢
    exact ⟨hm.1, lt_trans hm.2 hr⟩
  · intro h
    have := h (show i ∈ (range n).filter (fun m => rk m < rk j) from
      mem_filter.2 ⟨mem_range.2 hi, hr⟩)
    rw [mem_filter] at this
    exact lt_irrefl _ this.2

theorem rankPos_inj (hinj : ∀ i < n, ∀ j < n, rk i = rk j → i = j) {i j : ℕ} (hi : i < n)
    (hj : j < n) (h : rankPos n rk i = rankPos n rk j) : i = j := by
  rcases lt_trichotomy (rk i) (rk j) with hr | hr | hr
  · have := rankPos_mono hi hr
    omega
  · exact hinj i hi j hj hr
  · have := rankPos_mono hj hr
    omega

theorem rankPos_surj (hinj : ∀ i < n, ∀ j < n, rk i = rk j → i = j) {k : ℕ} (hk : k < n) :
    ∃ j < n, rankPos n rk j = k := by
  have hsub : (range n).image (rankPos n rk) ⊆ range n := by
    intro m hm
    rw [mem_image] at hm
    obtain ⟨j, hj, rfl⟩ := hm
    exact mem_range.2 (rankPos_lt (mem_range.1 hj))
  have hcard : ((range n).image (rankPos n rk)).card = (range n).card := by
    refine card_image_of_injOn fun i hi j hj h => ?_
    exact rankPos_inj hinj (mem_range.1 hi) (mem_range.1 hj) h
  have heq := eq_of_subset_of_card_le hsub (by rw [hcard])
  have hk' : k ∈ (range n).image (rankPos n rk) := by
    rw [heq]; exact mem_range.2 hk
  rw [mem_image] at hk'
  obtain ⟨j, hj, hjk⟩ := hk'
  exact ⟨j, mem_range.1 hj, hjk⟩

end rank

/-- Renumber the nodes of a plan along an injective rank that increases along references.
The renumbering `pos` is part of the result: node `j` of `Q` becomes node `pos j` of `Q'`,
with its references renumbered. -/
theorem Plan.reorder_pos (Q : Plan ι) (rk : ℕ → ℕ)
    (hinj : ∀ i < Q.len, ∀ j < Q.len, rk i = rk j → i = j)
    (hacy : ∀ j < Q.len, ∀ i, (Q.node j).Uses i → i < Q.len ∧ rk i < rk j)
    (hout : ∀ i, Q.out.IsRef i → i < Q.len) :
    ∃ (Q' : Plan ι) (pos : ℕ → ℕ), Q'.Valid ∧ Q'.len = Q.len ∧ Q'.price = Q.price ∧
      Q'.nPriv = Q.nPriv ∧ (∀ j < Q.len, pos j < Q.len) ∧
      (∀ i < Q.len, ∀ j < Q.len, pos i = pos j → i = j) ∧
      (∀ j < Q.len, Q'.node (pos j) = (Q.node j).mapLit (Lit.mapRef pos)) ∧
      Q'.out = Q.out.mapRef pos ∧
      ∀ (E : System ι) (φ : (ι → Bool) → Bool),
        (∀ X, InCell E X → ∀ v : ℕ → Bool, (∀ j < Q.len, v j = (Q.node j).eval X v) →
          Q.out.eval v = φ X) → Q'.Computes E φ := by
  classical
  set n := Q.len with hn
  let pos : ℕ → ℕ := rankPos n rk
  have hsurj : ∀ k, ∃ j, k < n → (j < n ∧ pos j = k) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨j, hj, hjk⟩ := rankPos_surj hinj hk
      exact ⟨j, fun _ => ⟨hj, hjk⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose inv hinv using hsurj
  have hinv_pos : ∀ j < n, inv (pos j) = j := by
    intro j hj
    obtain ⟨h1, h2⟩ := hinv (pos j) (rankPos_lt hj)
    exact rankPos_inj hinj h1 hj h2
  let Q' : Plan ι :=
    { len := n, node := fun k => (Q.node (inv k)).mapLit (Lit.mapRef pos),
      out := Q.out.mapRef pos }
  have hsum : ∀ g : ℕ → ℕ, ∑ k ∈ range n, g (inv k) = ∑ j ∈ range n, g j := by
    intro g
    refine sum_nbij' inv pos (fun k hk => mem_range.2 (hinv k (mem_range.1 hk)).1)
      (fun j hj => mem_range.2 (rankPos_lt (mem_range.1 hj))) (fun k hk => ?_)
      (fun j hj => hinv_pos j (mem_range.1 hj)) (fun _ _ => rfl)
    exact (hinv k (mem_range.1 hk)).2
  refine ⟨Q', pos, ⟨fun k hk => ?_, ?_⟩, rfl, ?_, ?_, fun j hj => rankPos_lt hj, ?_, ?_, rfl, ?_⟩
  · have hk' : k < n := hk
    obtain ⟨hj, hjk⟩ := hinv k hk'
    show ((Q.node (inv k)).mapLit (Lit.mapRef pos)).Below k
    refine Instr.below_mapRef fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := hacy (inv k) hj i hi
    rw [← hjk]
    exact rankPos_mono hi1 hi2
  · exact Lit.below_mapRef fun i hi => rankPos_lt (hout i hi)
  · show ∑ k ∈ range n, ((Q.node (inv k)).mapLit (Lit.mapRef pos)).cost = _
    simp only [Instr.cost_mapLit]
    exact hsum (fun j => (Q.node j).cost)
  · show ∑ k ∈ range n, ((Q.node (inv k)).mapLit (Lit.mapRef pos)).isPriv = _
    simp only [Instr.isPriv_mapLit]
    exact hsum (fun j => (Q.node j).isPriv)
  · intro i hi j hj h
    exact rankPos_inj hinj hi hj h
  · intro j hj
    show (Q.node (inv (pos j))).mapLit (Lit.mapRef pos) = _
    rw [hinv_pos j hj]
  · intro E φ hc X hX v' hv'
    have hH : ∀ j < n, (fun i => v' (pos i)) j = (Q.node j).eval X (fun i => v' (pos i)) := by
      intro j hj
      have h1 := hv' (pos j) (rankPos_lt hj)
      have h2 : (Q'.node (pos j)) = (Q.node j).mapLit (Lit.mapRef pos) := by
        show (Q.node (inv (pos j))).mapLit (Lit.mapRef pos) = _
        rw [hinv_pos j hj]
      rw [h2, Instr.eval_mapRef] at h1
      exact h1
    have := hc X hX (fun i => v' (pos i)) hH
    show (Q.out.mapRef pos).eval v' = φ X
    rw [Lit.eval_mapRef]
    exact this

/-- Renumber the nodes of a plan along an injective rank that increases along references. -/
theorem Plan.reorder (Q : Plan ι) (rk : ℕ → ℕ)
    (hinj : ∀ i < Q.len, ∀ j < Q.len, rk i = rk j → i = j)
    (hacy : ∀ j < Q.len, ∀ i, (Q.node j).Uses i → i < Q.len ∧ rk i < rk j)
    (hout : ∀ i, Q.out.IsRef i → i < Q.len) :
    ∃ Q' : Plan ι, Q'.Valid ∧ Q'.len = Q.len ∧ Q'.price = Q.price ∧ Q'.nPriv = Q.nPriv ∧
      ∀ (E : System ι) (φ : (ι → Bool) → Bool),
        (∀ X, InCell E X → ∀ v : ℕ → Bool, (∀ j < Q.len, v j = (Q.node j).eval X v) →
          Q.out.eval v = φ X) → Q'.Computes E φ := by
  obtain ⟨Q', pos, hv, hl, hp, hn, -, -, -, -, hc⟩ := Plan.reorder_pos Q rk hinj hacy hout
  exact ⟨Q', hv, hl, hp, hn, hc⟩

end DenseMcsp
