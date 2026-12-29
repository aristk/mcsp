/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Over

set_option linter.unusedSectionVars false

/-!
# Steps built on an XOR of two sources (§3.3)

The chosen gate `F` is an XOR of two sources `x < y` with forms `a` and `b`. Ask the form
`a + b`. On either answer `F` is a constant, `y` is a literal of `x`, and every node `r` that
reads `F`, or reads only `x` and `y`, is a literal. `case_sum_abstract` takes two such
ordinary nodes `r1`, `r2` and gives the step with credits `9, 9`: the savings are
`y` (6), `F` (1), `r1` (1), `r2` (1). The two instances are

* `case_shared_sum`: two ordinary readers of `F` (the case "a shared affine sum");
* `case_product_xor`: one ordinary reader of `F` and one gate `G` of `x` and `y` (case (i)
  of "a product of sources" when the common second reader is an XOR).
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bool_aux1 (p q β : Bool) (h : xor p q = β) : q = xor p β := by
  cases p <;> cases q <;> cases β <;> simp_all

theorem bool_aux2 (vx β s1 s2 c : Bool) :
    xor (xor (xor vx s1) (xor (xor vx β) s2)) c = xor (xor (xor β s1) s2) c := by
  cases vx <;> cases β <;> cases s1 <;> cases s2 <;> cases c <;> rfl

theorem bool_aux3 (p q s1 s2 c : Bool) :
    xor (xor (xor p s1) (xor q s2)) c = xor (xor (xor (xor p q) s1) s2) c := by
  cases p <;> cases q <;> cases s1 <;> cases s2 <;> cases c <;> rfl

set_option maxRecDepth 100000 in
theorem gate_two : ∀ (o : Research.B2.Gate) (su sw : Bool),
    (∃ k, ∀ p, o (xor p su) (xor p sw) = k) ∨
      (∃ k, ∀ p, o (xor p su) (xor p sw) = xor p k) := by
  decide

/-- A gate of the two literals `x` and `y`, where `y = x + β`, is a literal of `x`. -/
theorem gate_xy_simp {r x y : ℕ} {o : Research.B2.Gate} {u w : Lit} (hxr : x < r)
    (β : Bool) (hu : ∃ s, u = .ref x s ∨ u = .ref y s)
    (hw : ∃ s, w = .ref x s ∨ w = .ref y s) :
    ∃ l : Lit, l.Below r ∧ ∀ (X : ι → Bool) (v : ℕ → Bool), v y = xor (v x) β →
      (Instr.gate o u w : Instr ι).eval X v = l.eval v := by
  have key : ∀ z : Lit, (∃ s, z = .ref x s ∨ z = .ref y s) →
      ∃ s, ∀ v : ℕ → Bool, v y = xor (v x) β → z.eval v = xor (v x) s := by
    intro z ⟨s, h⟩
    rcases h with h | h
    · exact ⟨s, fun v _ => by rw [h]; rfl⟩
    · exact ⟨xor β s, fun v hv => by rw [h]; simp [Lit.eval, hv]⟩
  obtain ⟨su, hsu⟩ := key u hu
  obtain ⟨sw, hsw⟩ := key w hw
  rcases gate_two o su sw with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨.const k, trivial, fun X v hv => ?_⟩
    simp only [Instr.eval, hsu v hv, hsw v hv]
    exact hk _
  · refine ⟨.ref x k, hxr, fun X v hv => ?_⟩
    simp only [Instr.eval, hsu v hv, hsw v hv]
    exact hk _

/-- Node `r` of the plan becomes a literal on both answers to the question `a + b`. -/
def SimplAt (P : Plan ι) (x y j : ℕ) (s1 s2 c : Bool) (r : ℕ) : Prop :=
  ∀ β : Bool, ∃ l : Lit, l.Below r ∧ ∀ (X : ι → Bool) (v : ℕ → Bool),
    v y = xor (v x) β → v j = xor (xor (xor β s1) s2) c →
      (P.node r).eval X v = l.eval v

/-- An ordinary gate reading `F`. -/
theorem simplAt_reader {P : Plan ι} (hP : P.Valid) {x y j r : ℕ} {s1 s2 c : Bool}
    (hr : r < P.len) {o : Research.B2.Gate} {u w : Lit} {t : Bool}
    (hn : P.node r = .gate o u w) (hu : u = .ref j t ∨ w = .ref j t) :
    SimplAt P x y j s1 s2 c r := by
  intro β
  have hB : (Instr.gate o u w : Instr ι).Below r := by
    have := hP.1 r hr
    rwa [hn] at this
  obtain ⟨l, hlB, hl⟩ := gate_fix_simp (ι := ι) (xor (xor (xor β s1) s2) c) t hB hu
  exact ⟨l, hlB, fun X v _ hj => by rw [hn]; exact hl X v hj⟩

/-- An ordinary gate reading only `x` and `y`. -/
theorem simplAt_xy {P : Plan ι} {x y j r : ℕ} {s1 s2 c : Bool} (hxr : x < r)
    {o : Research.B2.Gate} {u w : Lit} (hn : P.node r = .gate o u w)
    (hu : ∃ s, u = .ref x s ∨ u = .ref y s) (hw : ∃ s, w = .ref x s ∨ w = .ref y s) :
    SimplAt P x y j s1 s2 c r := by
  intro β
  obtain ⟨l, hlB, hl⟩ := gate_xy_simp (ι := ι) (o := o) hxr β hu hw
  exact ⟨l, hlB, fun X v hy _ => by rw [hn]; exact hl X v hy⟩

theorem case_sum_abstract {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y j r1 r2 : ℕ} {a b : Form ι} {op : Research.B2.Gate} {s1 s2 c : Bool}
    (hx : P.node x = .source a) (hy : P.node y = .source b) (hxy : x < y)
    (hF : P.node j = .gate op (.ref x s1) (.ref y s2)) (hyj : y < j) (hjl : j < P.len)
    (hc : ∀ p q, op p q = xor (xor p q) c)
    (hyr1 : y < r1) (hr1 : r1 < P.len) (hyr2 : y < r2) (hr2 : r2 < P.len)
    (hj1 : r1 ≠ j) (hj2 : r2 ≠ j) (h12 : r1 ≠ r2)
    (hc1 : (P.node r1).cost = 1) (hc2 : (P.node r2).cost = 1)
    (hS1 : SimplAt P x y j s1 s2 c r1) (hS2 : SimplAt P x y j s1 s2 c r2) :
    Frag φ P E 0 := by
  have hyl : y < P.len := lt_trans hyj hjl
  have hxl : x < P.len := lt_trans hxy hyl
  have hcost : (P.node y).cost = 6 := by rw [hy]; rfl
  have hcostj : (P.node j).cost = 1 := by rw [hF]; rfl
  -- the value of the gate on the cell
  have hFval : ∀ (X : ι → Bool) (v : ℕ → Bool), v x = a.bit X → v y = b.bit X →
      (P.node j).eval X v = xor (xor (xor ((a.add b).bit X) s1) s2) c := by
    intro X v h1 h2
    rw [hF]
    simp only [Instr.eval, Lit.eval, hc, h1, h2, Form.bit_add]
    exact bool_aux3 _ _ _ _ _
  -- it varies
  have hvar : Varies E (a.add b) := by
    by_contra hnv
    obtain ⟨X0, hX0⟩ := hne
    refine hM.improve hjl (.lit (.const (xor (xor (xor ((a.add b).bit X0) s1) s2) c)))
      (by simp [Instr.Below, Lit.Below]) ?_ (Or.inl (by rw [hcostj]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hjl _ ?_
    intro X hX v hv
    have e1 : v x = a.bit X := by
      have := hv x hxl
      rw [Plan.set_node_ne _ (by omega), hx] at this
      exact this
    have e2 : v y = b.bit X := by
      have := hv y hyl
      rw [Plan.set_node_ne _ (by omega), hy] at this
      exact this
    rw [hFval X v e1 e2, const_of_not_varies hnv hX hX0]
    rfl
  -- the two answers
  have branch : ∀ β : Bool, ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a.add b, β) :: E) φ ∧
      Q.price + 9 = P.price := by
    intro β
    let k : Bool := xor (xor (xor β s1) s2) c
    obtain ⟨l1, hl1B, hl1⟩ := hS1 β
    obtain ⟨l2, hl2B, hl2⟩ := hS2 β
    let g : ℕ → Instr ι := fun m =>
      if m = y then .lit (.ref x β) else if m = j then .lit (.const k)
      else if m = r1 then .lit l1 else .lit l2
    have gy : g y = .lit (.ref x β) := by simp [g]
    have gj : g j = .lit (.const k) := by simp [g, show j ≠ y by omega]
    have g1 : g r1 = .lit l1 := by
      simp [g, show r1 ≠ y by omega, hj1]
    have g2 : g r2 = .lit l2 := by
      simp [g, show r2 ≠ y by omega, hj2, show r2 ≠ r1 by omega]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ ({y, j, r1, r2} : Finset ℕ), h m =
        h y + (h j + (h r1 + h r2)) := by
      intro h
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_pair (by omega)]
    have hS : ({y, j, r1, r2} : Finset ℕ) ⊆ range P.len := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have hmem : ∀ m, m ∈ ({y, j, r1, r2} : Finset ℕ) ↔ (m = y ∨ m = j ∨ m = r1 ∨ m = r2) := by
      intro m
      simp
    refine ⟨P.over {y, j, r1, r2} g, ?_, ?_, ?_⟩
    · refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h | h
      · rw [h, gy]; simp [Instr.Below, Lit.Below]; omega
      · rw [h, gj]; simp [Instr.Below, Lit.Below]
      · rw [h, g1]; exact hl1B
      · rw [h, g2]; exact hl2B
    · refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : (a.add b).bit X = β := ((inCell_cons _ _ _ _).1 hX).1
      have hxv : v x = a.bit X := by
        have := hv x hxl
        rw [Plan.over_node_of_not_mem _ (by simp; omega), hx] at this
        exact this
      have hyv : v y = xor (v x) β := by
        have := hv y hyl
        rw [Plan.over_node_of_mem _ ((hmem y).2 (Or.inl rfl)), gy] at this
        simpa [Instr.eval, Lit.eval] using this
      have hjv : v j = k := by
        have := hv j hjl
        rw [Plan.over_node_of_mem _ ((hmem j).2 (Or.inr (Or.inl rfl))), gj] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases (hmem m).1 hm with h | h | h | h
      · rw [h, gy, hy]
        have e := bool_aux1 (a.bit X) (b.bit X) β ((Form.bit_add a b X).symm.trans hXb)
        simp only [Instr.eval, Lit.eval, hxv, e]
      · rw [h, gj, hF]
        simp only [Instr.eval, Lit.eval, hc, hyv]
        exact bool_aux2 _ _ _ _ _
      · rw [h, g1, hl1 X v hyv hjv]
        rfl
      · rw [h, g2, hl2 X v hyv hjv]
        rfl
    · have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({y, j, r1, r2} : Finset ℕ), (P.node m).cost =
          (P.node y).cost + ((P.node j).cost + ((P.node r1).cost + (P.node r2).cost)) := hsum _
      have e2 : ∑ m ∈ ({y, j, r1, r2} : Finset ℕ), (g m).cost =
          (g y).cost + ((g j).cost + ((g r1).cost + (g r2).cost)) := hsum _
      have d1 : (g y).cost = 0 := by rw [gy]; rfl
      have d2 : (g j).cost = 0 := by rw [gj]; rfl
      have d3 : (g r1).cost = 0 := by rw [g1]; rfl
      have d4 : (g r2).cost = 0 := by rw [g2]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {y, j, r1, r2} g)
      rw [e1, e2] at h
      omega
  obtain ⟨Q0, hQ0v, hQ0c, hQ0p⟩ := branch false
  obtain ⟨Q1, hQ1v, hQ1c, hQ1p⟩ := branch true
  exact Frag.ask (a.add b) 0 (by norm_num) hvar
    (Frag.stop (by norm_num) Q0 hQ0v hQ0c (by omega))
    (Frag.stop (by norm_num) Q1 hQ1v hQ1c (by omega))

/-- A shared affine sum with two ordinary readers. -/
theorem case_shared_sum {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y j r1 r2 : ℕ} {a b : Form ι} {op : Research.B2.Gate} {s1 s2 c : Bool}
    (hx : P.node x = .source a) (hy : P.node y = .source b) (hxy : x < y)
    (hF : P.node j = .gate op (.ref x s1) (.ref y s2)) (hyj : y < j)
    (hc : ∀ p q, op p q = xor (xor p q) c)
    (hj1 : j < r1) (hr1 : r1 < P.len) (hj2 : j < r2) (hr2 : r2 < P.len) (h12 : r1 ≠ r2)
    (hR1 : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node r1 = .gate o u w ∧
      (u = .ref j t ∨ w = .ref j t))
    (hR2 : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node r2 = .gate o u w ∧
      (u = .ref j t ∨ w = .ref j t)) : Frag φ P E 0 := by
  obtain ⟨o1, u1, w1, t1, hn1, hu1⟩ := hR1
  obtain ⟨o2, u2, w2, t2, hn2, hu2⟩ := hR2
  exact case_sum_abstract hM hne hx hy hxy hF hyj (lt_trans hj1 hr1) hc (by omega) hr1
    (by omega) hr2 (by omega) (by omega) h12 (by rw [hn1]; rfl) (by rw [hn2]; rfl)
    (simplAt_reader hM.1 hr1 hn1 hu1) (simplAt_reader hM.1 hr2 hn2 hu2)

/-- Case (i) of "a product of sources" when the common second reader is an XOR: the
    XOR `F` of `x` and `y` has an ordinary reader, and `G` is a gate of `x` and `y`. -/
theorem case_product_xor {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y j r g : ℕ} {a b : Form ι} {op : Research.B2.Gate} {s1 s2 c : Bool}
    (hx : P.node x = .source a) (hy : P.node y = .source b) (hxy : x < y)
    (hF : P.node j = .gate op (.ref x s1) (.ref y s2)) (hyj : y < j)
    (hc : ∀ p q, op p q = xor (xor p q) c)
    (hjr : j < r) (hrl : r < P.len) (hgl : g < P.len) (hyg : y < g) (hgj : g ≠ j)
    (hgr : g ≠ r)
    (hR : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node r = .gate o u w ∧
      (u = .ref j t ∨ w = .ref j t))
    (hG : ∃ (o : Research.B2.Gate) (u w : Lit), P.node g = .gate o u w ∧
      (∃ s, u = .ref x s ∨ u = .ref y s) ∧ (∃ s, w = .ref x s ∨ w = .ref y s)) :
    Frag φ P E 0 := by
  obtain ⟨o1, u1, w1, t1, hn1, hu1⟩ := hR
  obtain ⟨o2, u2, w2, hn2, hu2, hw2⟩ := hG
  exact case_sum_abstract hM hne hx hy hxy hF hyj (lt_trans hjr hrl) hc (by omega) hrl hyg hgl
    (by omega) hgj (Ne.symm hgr) (by rw [hn1]; rfl) (by rw [hn2]; rfl)
    (simplAt_reader hM.1 hrl hn1 hu1) (simplAt_xy (lt_trans hxy hyg) hn2 hu2 hw2)

end DenseMcsp
