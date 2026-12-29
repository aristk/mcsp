/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseSum

set_option linter.unusedSectionVars false

/-!
# A shared affine sum with a private reader (§3.3)

`priv_is_and`: a private gate that reads a node whose value is an affine form `A` on the cell
is an AND up to complements, since every other binary function can be replaced by a constant,
a literal or a source, which lowers the pair (price, private gates).

`case_sum_priv`: the XOR `F` of two sources has a private reader `P`. Ask `a + b`. On
either answer `F` becomes a constant and `y` a literal of `x`, saving 7. On the answer that
blocks `P`, the reader becomes a constant (6 more), on the other it becomes a source. The
credits are `12, 6`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bool_aux4 (p q s1 s2 c : Bool) :
    xor (xor (xor p s1) (xor q s2)) c = xor (xor p q) (xor (xor s1 s2) c) := by
  cases p <;> cases q <;> cases s1 <;> cases s2 <;> cases c <;> rfl

theorem bool_aux5 (A a s c : Bool) :
    xor (xor (xor A s) a) c = xor (xor A a) (xor s c) := by
  cases A <;> cases a <;> cases s <;> cases c <;> rfl

theorem priv_is_and {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) {j k : ℕ} {opP : Research.B2.Gate} {s : Bool} {a' A : Form ι}
    (hk : k < P.len) (hn : P.node k = .priv opP (.ref j s) a') (hjk : j < k)
    (hlab : ∀ X, InCell E X → ∀ v : ℕ → Bool, (∀ m < k, v m = (P.node m).eval X v) →
      v j = A.bit X) :
    ∃ p0 q0 r, ∀ p q, opP p q = xor (decide (p = p0 ∧ q = q0)) r := by
  have hev : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node k).eval X v = opP (xor (v j) s) (a'.bit X) := by
    intro X v
    rw [hn]
    rfl
  have hbel : ∀ (I : Instr ι) (X : ι → Bool) (v : ℕ → Bool), (P.set k I).Holds X v →
      ∀ m < k, v m = (P.node m).eval X v := by
    intro I X v hv m hm
    have := hv m (lt_trans hm hk)
    rwa [Plan.set_node_ne _ (by omega)] at this
  have hcost : (P.node k).cost = 6 := by rw [hn]; rfl
  have hpriv : (P.node k).isPriv = 1 := by rw [hn]; rfl
  rcases op_class opP with ⟨c, hc⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨c, hc⟩ | ⟨p₀, q₀, r, hr⟩
  · exfalso
    refine hM.improve hk (.lit (.const c)) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hev, hc]
    rfl
  · exfalso
    refine hM.improve hk (.lit (.ref j (xor s r))) hjk ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hev, hr]
    simp [Instr.eval, Lit.eval]
  · exfalso
    refine hM.improve hk (.source (a'.addConst r)) (by simp [Instr.Below]) ?_
      (Or.inr ⟨by rw [hcost]; simp [Instr.cost], by rw [hpriv]; simp [Instr.isPriv]⟩)
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hev, hr]
    simp [Instr.eval, Form.bit_addConst]
  · exfalso
    refine hM.improve hk (.source ((A.add a').addConst (xor s c))) (by simp [Instr.Below]) ?_
      (Or.inr ⟨by rw [hcost]; simp [Instr.cost], by rw [hpriv]; simp [Instr.isPriv]⟩)
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v hv
    have hj := hlab X hX v (hbel _ X v hv)
    rw [hev, hc, hj]
    simp only [Instr.eval, Form.bit_addConst, Form.bit_add]
    exact bool_aux5 _ _ _ _
  · exact ⟨p₀, q₀, r, hr⟩

theorem case_sum_priv {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y j rp : ℕ} {a b a' : Form ι} {op opP : Research.B2.Gate} {s1 s2 c t : Bool}
    (hx : P.node x = .source a) (hy : P.node y = .source b) (hxy : x < y)
    (hF : P.node j = .gate op (.ref x s1) (.ref y s2)) (hyj : y < j) (hjl : j < P.len)
    (hc : ∀ p q, op p q = xor (xor p q) c)
    (hjr : j < rp) (hrl : rp < P.len) (hP : P.node rp = .priv opP (.ref j t) a') :
    Frag φ P E 0 := by
  have hyl : y < P.len := lt_trans hyj hjl
  have hxl : x < P.len := lt_trans hxy hyl
  have hcost : (P.node y).cost = 6 := by rw [hy]; rfl
  have hcostj : (P.node j).cost = 1 := by rw [hF]; rfl
  have hcostp : (P.node rp).cost = 6 := by rw [hP]; rfl
  have hFval : ∀ (X : ι → Bool) (v : ℕ → Bool), v x = a.bit X → v y = b.bit X →
      (P.node j).eval X v = xor (xor (xor ((a.add b).bit X) s1) s2) c := by
    intro X v h1 h2
    rw [hF]
    simp only [Instr.eval, Lit.eval, hc, h1, h2, Form.bit_add]
    exact bool_aux3 _ _ _ _ _
  -- the label of `F` below `rp`
  have hlab : ∀ X, InCell E X → ∀ v : ℕ → Bool,
      (∀ m < rp, v m = (P.node m).eval X v) →
      v j = (((a.add b).addConst (xor (xor s1 s2) c)) : Form ι).bit X := by
    intro X _ v hv
    have e1 : v x = a.bit X := by
      have := hv x (by omega)
      rw [hx] at this
      exact this
    have e2 : v y = b.bit X := by
      have := hv y (by omega)
      rw [hy] at this
      exact this
    have e3 := hv j hjr
    rw [e3, hF]
    simp only [Instr.eval, Lit.eval, hc, e1, e2, Form.bit_addConst, Form.bit_add]
    exact bool_aux4 _ _ _ _ _
  obtain ⟨p0, q0, r, hAND⟩ := priv_is_and hM hrl hP hjr hlab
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
      (xor (xor (xor (xor β s1) s2) c) t = p0 → Q.price + 7 = P.price) ∧
      (xor (xor (xor (xor β s1) s2) c) t ≠ p0 → Q.price + 13 = P.price) := by
    intro β
    let k : Bool := xor (xor (xor β s1) s2) c
    let Ip : Instr ι := if xor k t = p0 then .source (a'.addConst (xor (!q0) r))
      else .lit (.const r)
    let g : ℕ → Instr ι := fun m =>
      if m = y then .lit (.ref x β) else if m = j then .lit (.const k) else Ip
    have gy : g y = .lit (.ref x β) := by simp [g]
    have gj : g j = .lit (.const k) := by simp [g, show j ≠ y by omega]
    have gp : g rp = Ip := by simp [g, show rp ≠ y by omega, show rp ≠ j by omega]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ ({y, j, rp} : Finset ℕ), h m = h y + (h j + h rp) := by
      intro h
      rw [sum_insert (by simp; omega), sum_pair (by omega)]
    have hS : ({y, j, rp} : Finset ℕ) ⊆ range P.len := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have hmem : ∀ m, m ∈ ({y, j, rp} : Finset ℕ) ↔ (m = y ∨ m = j ∨ m = rp) := by
      intro m
      simp
    refine ⟨P.over {y, j, rp} g, ?_, ?_, ?_, ?_⟩
    · refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gy]; simp [Instr.Below, Lit.Below]; omega
      · rw [h, gj]; simp [Instr.Below, Lit.Below]
      · rw [h, gp]
        by_cases hb : xor k t = p0
        · simp [Ip, hb, Instr.Below]
        · simp [Ip, hb, Instr.Below, Lit.Below]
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
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gy, hy]
        have e := bool_aux1 (a.bit X) (b.bit X) β ((Form.bit_add a b X).symm.trans hXb)
        simp only [Instr.eval, Lit.eval, hxv, e]
      · rw [h, gj, hF]
        simp only [Instr.eval, Lit.eval, hc, hyv]
        exact bool_aux2 _ _ _ _ _
      · rw [h, gp, hP]
        simp only [Instr.eval, Lit.eval, hjv, hAND]
        by_cases hb : xor k t = p0
        · simp only [Ip, hb, ite_true, Form.bit_addConst, true_and]
          generalize a'.bit X = y'
          cases p0 <;> cases q0 <;> cases r <;> cases y' <;> simp_all
        · simp only [Ip, hb, ite_false]
          simp
    · intro hb
      have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({y, j, rp} : Finset ℕ), (P.node m).cost =
          (P.node y).cost + ((P.node j).cost + (P.node rp).cost) := hsum _
      have e2 : ∑ m ∈ ({y, j, rp} : Finset ℕ), (g m).cost =
          (g y).cost + ((g j).cost + (g rp).cost) := hsum _
      have d1 : (g y).cost = 0 := by rw [gy]; rfl
      have d2 : (g j).cost = 0 := by rw [gj]; rfl
      have hb' : xor k t = p0 := hb
      have d3 : (g rp).cost = 6 := by rw [gp]; simp [Ip, hb', Instr.cost]
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {y, j, rp} g)
      rw [e1, e2] at h
      omega
    · intro hb
      have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({y, j, rp} : Finset ℕ), (P.node m).cost =
          (P.node y).cost + ((P.node j).cost + (P.node rp).cost) := hsum _
      have e2 : ∑ m ∈ ({y, j, rp} : Finset ℕ), (g m).cost =
          (g y).cost + ((g j).cost + (g rp).cost) := hsum _
      have d1 : (g y).cost = 0 := by rw [gy]; rfl
      have d2 : (g j).cost = 0 := by rw [gj]; rfl
      have hb' : ¬ xor k t = p0 := hb
      have d3 : (g rp).cost = 0 := by rw [gp]; simp [Ip, hb', Instr.cost]
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {y, j, rp} g)
      rw [e1, e2] at h
      omega
  -- the blocking answer
  let bb : Bool := xor (!p0) (xor (xor (xor s1 s2) c) t)
  have hbb : xor (xor (xor (xor bb s1) s2) c) t ≠ p0 := by
    cases p0 <;> cases s1 <;> cases s2 <;> cases c <;> cases t <;> decide
  have hpp : xor (xor (xor (xor (!bb) s1) s2) c) t = p0 := by
    cases p0 <;> cases s1 <;> cases s2 <;> cases c <;> cases t <;> decide
  obtain ⟨Qb, hQbv, hQbc, -, hQbp⟩ := branch bb
  obtain ⟨Qp, hQpv, hQpc, hQpp, -⟩ := branch (!bb)
  exact frag_block_pass hvar bb Qb Qp hQbv hQpv hQbc hQpc
    (by have := hQbp hbb; omega) (by have := hQpp hpp; omega)

end DenseMcsp
