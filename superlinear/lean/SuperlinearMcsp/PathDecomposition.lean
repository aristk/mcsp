/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Routes
import SuperlinearMcsp.DualFlow

/-!
# Decomposing an acyclic flow into finite path amounts

Remove a positive edge whose source has maximum potential. No positive
incoming edge reaches that source. Advance the edge's mass to its destination,
recurse and split the departing paths there to recover the removed edge.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

universe u v
variable {V : Type u} {E : Type v} {g : Graph V E} {a b : V → ℝ} {w : E → ℝ}
  [Fintype E]

theorem divergence_erase (g : Graph V E) (w : E → ℝ) (e : E) (i : V) :
    divergence g (erase w e) i = divergence g w i -
      (if i = g.src e then w e else 0) + (if i = g.dst e then w e else 0) := by
  have he (f : E → V) :
      (∑ j, if f j = i then erase w e j else 0) =
      (∑ j, if f j = i then w j else 0) - (if i = f e then w e else 0) := by
    have hh := erase_sum w (fun j ↦ if f j = i then 1 else 0) e
    simpa [mul_ite, eq_comm] using hh
  rw [divergence, divergence, he, he]
  ring

theorem at_source (hw : ∀ j, 0 ≤ w j) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, divergence g w i = a i - b i)
    {z : V → ℝ} (hz : ∀ e, 0 < w e → z (g.dst e) < z (g.src e))
    {e : E} (hm : ∀ j ∈ support w, z (g.src j) ≤ z (g.src e)) :
    w e ≤ a (g.src e) := by
  have hzero (j : E) : (if g.dst j = g.src e then w j else 0) = 0 := by
    split
    next hj =>
      apply le_antisymm _ (hw j)
      by_contra h
      have hh := hz j (not_le.mp h)
      rw [hj] at hh
      exact not_lt.mpr (hm j ((mem_support _ _).mpr (not_le.mp h))) hh
    next => rfl
  have hu : w e ≤ ∑ j, if g.src j = g.src e then w j else 0 := by
    have hh := single_le_sum (f := fun j ↦ if g.src j = g.src e then w j else 0)
      (fun j _ ↦ by split <;> first | exact hw _ | exact le_rfl) (mem_univ e)
    simpa using hh
  have h := hd (g.src e)
  simp only [divergence, hzero, sum_const_zero, sub_zero] at h
  exact hu.trans (h.le.trans (sub_le_self _ (hb _)))

variable [Fintype V]

theorem decompose (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ i, divergence g w i = a i - b i)
    {z : V → ℝ} (hz : ∀ e, 0 < w e → z (g.dst e) < z (g.src e)) :
    ∃ (I : Type u) (_ : Fintype I) (P : Routes g I), Supplies P a b w := by
  induction h : (support w).card using Nat.strong_induction_on generalizing w a with
  | ind n ih =>
    by_cases hn : (support w).Nonempty
    · obtain ⟨e, he, hmax⟩ := exists_max_image (support w) (fun j ↦ z (g.src j)) hn
      have hp := (mem_support _ _).mp he
      have hcap := at_source hw hb hd hz hmax
      have hdiff : g.dst e ≠ g.src e := fun h ↦ (hz e hp).ne (congrArg z h)
      have ha' (i : V) : 0 ≤ advance g a w e i := by
        unfold advance
        by_cases hi : i = g.src e
        · subst i
          simp [Ne.symm hdiff, sub_nonneg.mpr hcap]
        · simp only [ite_eq_right hi, sub_zero]
          exact add_nonneg (ha i) (by split <;> first | exact hw _ | exact le_rfl)
      have hd' (i : V) : divergence g (erase w e) i = advance g a w e i - b i := by
        rw [divergence_erase, hd, advance]
        ring
      have hw' (j : E) : 0 ≤ erase w e j := by
        unfold erase
        split <;> first | exact hw _ | exact le_rfl
      have hsub (j : E) (hj : 0 < erase w e j) : 0 < w j := by
        by_cases ht : j = e <;> simp [erase, ht] at hj
        exact hj
      have hz' (j : E) (hj : 0 < erase w e j) := hz j (hsub j hj)
      have hl : support (erase w e) ⊂ support w := by
        constructor
        · exact fun j hj ↦ (mem_support _ _).mpr (hsub j ((mem_support _ _).mp hj))
        · intro hh
          have := (mem_support _ _).mp (hh he)
          simp [erase] at this
      have hl' : (support (erase w e)).card < n := (card_lt_card hl).trans_eq h
      obtain ⟨I, fint, P, hs⟩ := ih _ hl' ha' hw' hd' hz' rfl
      let d := advance g a w e (g.dst e)
      have hdw : w e ≤ d := by
        simp [d, advance, hdiff, ha]
      have hdp := hp.trans_le hdw
      have ht := div_nonneg hp.le hdp.le
      have hu := (div_le_one hdp).mpr hdw
      exact ⟨I × Bool, inferInstance, extend P e ht hu,
        supplies_extend hs ht hu (mul_div_cancel₀ _ hdp.ne')⟩
    · have hzero : w = fun _ ↦ 0 := by
        funext j
        exact le_antisymm (not_lt.mp fun hj ↦ hn ⟨j, (mem_support _ _).mpr hj⟩) (hw j)
      subst w
      have heq : a = b := by
        funext i
        have hdi := hd i
        simp [divergence] at hdi
        exact sub_eq_zero.mp hdi.symm
      subst b
      exact ⟨V, inferInstance, unitPaths g a ha, stationary_routes g a ha⟩

end SuperlinearMcsp.Flow
