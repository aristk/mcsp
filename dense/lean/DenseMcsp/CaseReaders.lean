/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseDistinctAnd

set_option linter.unusedSectionVars false

/-!
# A source with at least three ordinary readers (§3.3)

"An argument having at least three ordinary readers yields `6 + 3 = 9` on either answer when
queried." Ask the source `x`. On either answer `x` becomes a constant and each ordinary reader
becomes a literal: the saving is `6 + |R| ≥ 9`. Credits `9, 9`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem case_source_readers {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X) {x : ℕ} {a : Form ι} (R : Finset ℕ)
    (hx : P.node x = .source a) (hxl : x < P.len) (hRl : ∀ m ∈ R, m < P.len)
    (hR : ∀ m ∈ R, ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool),
      P.node m = .gate o u w ∧ (u = .ref x t ∨ w = .ref x t))
    (hcard : 3 ≤ R.card) : Frag φ P E 0 := by
  classical
  have hcostx : (P.node x).cost = 6 := by rw [hx]; rfl
  have hxR : x ∉ R := fun h => by
    obtain ⟨o, u, w, t, hn, -⟩ := hR x h
    rw [hx] at hn
    simp at hn
  have hvar : Varies E a := by
    by_contra hnv
    obtain ⟨X0, hX0⟩ := hne
    refine hM.improve hxl (.lit (.const (a.bit X0))) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hcostx]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hxl _ ?_
    intro X hX v _
    rw [hx]
    exact const_of_not_varies hnv hX hX0
  have hRc : ∑ m ∈ R, (P.node m).cost = R.card := by
    rw [Finset.card_eq_sum_ones]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨o, u, w, t, hn, -⟩ := hR m hm
    rw [hn]
    rfl
  have branch : ∀ β : Bool, ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a, β) :: E) φ ∧
      Q.price + 6 + R.card = P.price := by
    intro β
    have hlit : ∀ m, ∃ l : Lit, m ∈ R → (l.Below m ∧
        ∀ (X : ι → Bool) (v : ℕ → Bool), v x = β → (P.node m).eval X v = l.eval v) := by
      intro m
      by_cases hm : m ∈ R
      · obtain ⟨o, u, w, t, hn, hxu⟩ := hR m hm
        have hB : (Instr.gate o u w : Instr ι).Below m := by
          have := hM.1.1 m (hRl m hm)
          rwa [hn] at this
        obtain ⟨l, hlB, -, hl⟩ := gate_fix_simp2 (ι := ι) β t hB hxu
        exact ⟨l, fun _ => ⟨hlB, fun X v hv => by rw [hn]; exact hl X v hv⟩⟩
      · exact ⟨.const false, fun h => absurd h hm⟩
    choose lf hlf using hlit
    let S : Finset ℕ := insert x R
    let g : ℕ → Instr ι := fun m => if m = x then .lit (.const β) else .lit (lf m)
    have gx : g x = .lit (.const β) := by simp [g]
    have gR : ∀ m ∈ R, g m = .lit (lf m) := by
      intro m hm
      have : m ≠ x := fun h => hxR (h ▸ hm)
      simp [g, this]
    have hS : S ⊆ range P.len := by
      intro m hm
      rw [mem_range]
      rcases mem_insert.1 hm with h | h
      · rw [h]; exact hxl
      · exact hRl m h
    refine ⟨P.over S g, ?_, ?_, ?_⟩
    · refine Plan.valid_over hM.1 fun m hm => ?_
      rcases mem_insert.1 hm with h | h
      · rw [h, gx]; simp [Instr.Below, Lit.Below]
      · rw [gR m h]; exact (hlf m h).1
    · refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : a.bit X = β := ((inCell_cons _ _ _ _).1 hX).1
      have hvx : v x = β := by
        have := hv x hxl
        rw [Plan.over_node_of_mem _ (mem_insert_self x R), gx] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases mem_insert.1 hm with h | h
      · rw [h, gx, hx]
        exact hXb
      · rw [gR m h]
        exact (hlf m h).2 X v hvx
    · have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ S, (P.node m).cost = (P.node x).cost + ∑ m ∈ R, (P.node m).cost := by
        simp only [S]
        rw [sum_insert hxR]
      have e2 : ∑ m ∈ S, (g m).cost = (g x).cost + ∑ m ∈ R, (g m).cost := by
        simp only [S]
        rw [sum_insert hxR]
      have e3 : ∑ m ∈ R, (g m).cost = 0 := by
        refine sum_eq_zero fun m hm => ?_
        rw [gR m hm]
        rfl
      have d1 : (g x).cost = 0 := by rw [gx]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over S g)
      rw [e1, e2] at h
      omega
  obtain ⟨Q0, hQ0v, hQ0c, hQ0p⟩ := branch false
  obtain ⟨Q1, hQ1v, hQ1c, hQ1p⟩ := branch true
  exact frag_split a hvar false (Frag.stop (by norm_num) Q0 hQ0v hQ0c (by omega))
    (Frag.stop (by norm_num) Q1 hQ1v hQ1c (by omega))

end DenseMcsp
