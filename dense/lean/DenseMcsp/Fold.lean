/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseProduct

set_option linter.unusedSectionVars false

/-!
# Folding a source into its only reader (§3.1, item 3)

If a source `y` with form `b` is read by one ordinary gate `r` only (and not by the output),
we drop the stored `y` and let `r` use the form `b` privately. The price goes from `7` to `6`
(`fold_plan`). `Uses` makes "read by" precise.

Also here: `frag_bp`, a question with one blocking answer paying `9 + e` and one passing
answer paying `9 - e`, and `gate_fix_simp2`, a version of `gate_fix_simp` that tracks which
nodes the new literal refers to.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal refers to node `y`. -/
def Lit.IsRef (y : ℕ) : Lit → Prop
  | .const _ => False
  | .ref j _ => j = y

/-- The instruction reads node `y`. -/
def Instr.Uses (y : ℕ) : Instr ι → Prop
  | .source _ => False
  | .gate _ u w => u.IsRef y ∨ w.IsRef y
  | .priv _ u _ => u.IsRef y
  | .lit u => u.IsRef y

theorem Lit.eval_update {y : ℕ} {l : Lit} (h : ¬ l.IsRef y) (v : ℕ → Bool) (c : Bool) :
    l.eval (Function.update v y c) = l.eval v := by
  cases l with
  | const b => rfl
  | ref j n =>
    have : j ≠ y := h
    simp [Lit.eval, Function.update_of_ne this]

theorem Instr.eval_update {y : ℕ} {I : Instr ι} (h : ¬ I.Uses y) (X : ι → Bool)
    (v : ℕ → Bool) (c : Bool) : I.eval X (Function.update v y c) = I.eval X v := by
  cases I with
  | source a => rfl
  | gate o u w =>
    have hu : ¬ u.IsRef y := fun h' => h (Or.inl h')
    have hw : ¬ w.IsRef y := fun h' => h (Or.inr h')
    simp [Instr.eval, Lit.eval_update hu, Lit.eval_update hw]
  | priv o u a =>
    simp [Instr.eval, Lit.eval_update (show ¬ u.IsRef y from h)]
  | lit u =>
    simp [Instr.eval, Lit.eval_update (show ¬ u.IsRef y from h)]

theorem Lit.isRef_neg {l : Lit} {z : ℕ} (c : Bool) : (l.neg c).IsRef z ↔ l.IsRef z := by
  cases l <;> simp [Lit.neg, Lit.IsRef]

/-- `gate_fix_simp`, remembering that the new literal refers only to arguments of the gate. -/
theorem gate_fix_simp2 {r j : ℕ} {o : Research.B2.Gate} {u w : Lit} (bj t : Bool)
    (hB : (Instr.gate o u w : Instr ι).Below r) (h : u = .ref j t ∨ w = .ref j t) :
    ∃ l : Lit, l.Below r ∧ (∀ z, l.IsRef z → u.IsRef z ∨ w.IsRef z) ∧
      ∀ (X : ι → Bool) (v : ℕ → Bool), v j = bj →
        (Instr.gate o u w : Instr ι).eval X v = l.eval v := by
  rcases h with rfl | rfl
  · have hw : w.Below r := hB.2
    rcases gate_fix_left o (xor bj t) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨.const k, trivial, fun z hz => absurd hz (by simp [Lit.IsRef]), fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
    · refine ⟨w.neg k, Lit.below_neg hw k, fun z hz => Or.inr ((Lit.isRef_neg k).1 hz),
        fun X v hv => ?_⟩
      rw [Lit.eval_neg]
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
  · have hu : u.Below r := hB.1
    rcases gate_fix_right o (xor bj t) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨.const k, trivial, fun z hz => absurd hz (by simp [Lit.IsRef]), fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
    · refine ⟨u.neg k, Lit.below_neg hu k, fun z hz => Or.inl ((Lit.isRef_neg k).1 hz),
        fun X v hv => ?_⟩
      rw [Lit.eval_neg]
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _

/-! ### A question with a blocking and a passing answer -/

theorem frag_bp {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι} {a : Form ι} {bb : Bool}
    (e : ℤ) (he0 : 0 ≤ e) (he3 : e ≤ 3) (hvar : Varies E a) (Qb Qp : Plan ι)
    (hQb : Qb.Valid) (hQp : Qp.Valid)
    (cb : Qb.Computes ((a, bb) :: E) φ) (cp : Qp.Computes ((a, !bb) :: E) φ)
    (pb : (Qb.price : ℤ) + (9 + e) ≤ P.price) (pp : (Qp.price : ℤ) + (9 - e) ≤ P.price) :
    Frag φ P E 0 := by
  cases bb
  · exact Frag.ask a (-e) (by rw [abs_le]; constructor <;> linarith) hvar
      (Frag.stop (by linarith) Qb hQb cb (by linarith))
      (Frag.stop (by linarith) Qp hQp cp (by linarith))
  · exact Frag.ask a e (by rw [abs_le]; constructor <;> linarith) hvar
      (Frag.stop (by linarith) Qp hQp cp (by linarith))
      (Frag.stop (by linarith) Qb hQb cb (by linarith))

/-! ### Folding -/

theorem fold_exists {r y : ℕ} {o : Research.B2.Gate} {u w : Lit} {t : Bool} (b : Form ι)
    (hB : (Instr.gate o u w : Instr ι).Below r)
    (h : (u = .ref y t ∧ ¬ w.IsRef y) ∨ (w = .ref y t ∧ ¬ u.IsRef y)) :
    ∃ I : Instr ι, I.Below r ∧ I.cost = 6 ∧ ∀ (X : ι → Bool) (v : ℕ → Bool),
      (Instr.gate o u w : Instr ι).eval X (Function.update v y (b.bit X)) = I.eval X v := by
  rcases h with ⟨rfl, hw⟩ | ⟨rfl, hu⟩
  · refine ⟨.priv (fun p q => o q p) w (b.addConst t), hB.2, rfl, fun X v => ?_⟩
    have e := Lit.eval_update hw v (b.bit X)
    simp only [Instr.eval]
    rw [e]
    simp [Lit.eval, Form.bit_addConst]
  · refine ⟨.priv o u (b.addConst t), hB.1, rfl, fun X v => ?_⟩
    have e := Lit.eval_update hu v (b.bit X)
    simp only [Instr.eval]
    rw [e]
    simp [Lit.eval, Form.bit_addConst]

theorem fold_plan {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hP : P.Valid) (hc : P.Computes E φ) {y r : ℕ} {b : Form ι}
    (hy : P.node y = .source b) (hyr : y ≠ r) (hyl : y < P.len) (hr : r < P.len)
    {o : Research.B2.Gate} {u w : Lit} {t : Bool} (hn : P.node r = .gate o u w)
    (h : (u = .ref y t ∧ ¬ w.IsRef y) ∨ (w = .ref y t ∧ ¬ u.IsRef y))
    (huses : ∀ m < P.len, m ≠ r → ¬ (P.node m).Uses y) (hout : ¬ P.out.IsRef y) :
    ∃ Q : Plan ι, Q.Valid ∧ Q.Computes E φ ∧ Q.price + 1 = P.price := by
  have hB : (Instr.gate o u w : Instr ι).Below r := by
    have := hP.1 r hr
    rwa [hn] at this
  obtain ⟨I, hIB, hIc, hI⟩ := fold_exists (ι := ι) b hB h
  let g : ℕ → Instr ι := fun m => if m = y then .lit (.const false) else I
  have gy : g y = .lit (.const false) := by simp [g]
  have gr : g r = I := by simp [g, Ne.symm hyr]
  have hS : ({y, r} : Finset ℕ) ⊆ range P.len := by
    intro m hm
    simp only [mem_insert, mem_singleton] at hm
    rw [mem_range]
    rcases hm with rfl | rfl <;> assumption
  have hmem : ∀ m, m ∈ ({y, r} : Finset ℕ) ↔ (m = y ∨ m = r) := by
    intro m
    simp
  refine ⟨P.over {y, r} g, ?_, ?_, ?_⟩
  · refine Plan.valid_over hP fun m hm => ?_
    rcases (hmem m).1 hm with h | h
    · rw [h, gy]; simp [Instr.Below, Lit.Below]
    · rw [h, gr]; exact hIB
  · intro X hX v hv
    have hH : P.Holds X (Function.update v y (b.bit X)) := by
      intro m hm
      by_cases hmy : m = y
      · subst hmy
        rw [Function.update_self, hy]
        rfl
      · rw [Function.update_of_ne hmy]
        by_cases hmr : m = r
        · subst hmr
          have := hv m hm
          rw [Plan.over_node_of_mem _ ((hmem m).2 (Or.inr rfl)), gr] at this
          rw [this, hn, ← hI X v, ← hn]
        · have := hv m hm
          rw [Plan.over_node_of_not_mem _ (by simp [hmy, hmr])] at this
          rw [this, Instr.eval_update (huses m hm hmr)]
    have := hc X hX _ hH
    rw [Lit.eval_update hout] at this
    exact this
  · have h1 := Plan.tot_over Instr.cost P hS g
    rw [sum_pair hyr, sum_pair hyr] at h1
    have c1 : (P.node y).cost = 6 := by rw [hy]; rfl
    have c2 : (P.node r).cost = 1 := by rw [hn]; rfl
    have d1 : (g y).cost = 0 := by rw [gy]; rfl
    have d2 : (g r).cost = 6 := by rw [gr]; exact hIc
    have p1 := Plan.price_eq P
    have p2 := Plan.price_eq (P.over {y, r} g)
    omega

end DenseMcsp
