/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseReaders

set_option linter.unusedSectionVars false

/-!
# Inlining copy nodes

Plans keep `lit` nodes (free copies of a literal) where a signal was removed. A dispatcher must
count the readers of a signal, so it works on a plan in which no instruction reads a copy node.
`Plan.inl` resolves every literal through the copy nodes. It keeps the length, the price and the
number of private gates, and computes the same function on every cell.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The instruction is a copy of a literal. -/
def Instr.isLit : Instr ι → Bool
  | .lit _ => true
  | _ => false

/-- Apply `f` to every literal of an instruction. -/
def Instr.mapLit (f : Lit → Lit) : Instr ι → Instr ι
  | .source a => .source a
  | .gate o u w => .gate o (f u) (f w)
  | .priv o u a => .priv o (f u) a
  | .lit u => .lit (f u)

omit [Fintype ι] [DecidableEq ι] in
theorem Instr.cost_mapLit (f : Lit → Lit) (I : Instr ι) : (I.mapLit f).cost = I.cost := by
  cases I <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem Instr.isPriv_mapLit (f : Lit → Lit) (I : Instr ι) :
    (I.mapLit f).isPriv = I.isPriv := by
  cases I <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem Instr.isLit_mapLit (f : Lit → Lit) (I : Instr ι) :
    (I.mapLit f).isLit = I.isLit := by
  cases I <;> rfl

/-- Resolve a literal through copy nodes, with fuel. -/
def Plan.res (P : Plan ι) : ℕ → Lit → Lit
  | 0, l => l
  | _ + 1, .const b => .const b
  | n + 1, .ref j c =>
    match P.node j with
    | .lit l => (P.res n l).neg c
    | _ => .ref j c

section res

variable {P : Plan ι}

theorem res_below (hP : P.Valid) {k : ℕ} (hk : k ≤ P.len) :
    ∀ (n : ℕ) (l : Lit), l.Below k → (P.res n l).Below k := by
  intro n
  induction n with
  | zero => intro l hl; exact hl
  | succ n ih =>
    intro l hl
    cases l with
    | const b => exact trivial
    | ref j c =>
      have hjk : j < k := hl
      have hnode := hP.1 j (by omega)
      simp only [Plan.res]
      split
      · rename_i l' hl'
        rw [hl'] at hnode
        exact Lit.below_neg (ih l' (hnode.mono hjk.le)) c
      · exact hl

theorem res_eval {X : ι → Bool} {v : ℕ → Bool} (hP : P.Valid) :
    ∀ (n k : ℕ), k ≤ P.len → (∀ i < k, v i = (P.node i).eval X v) →
      ∀ l : Lit, l.Below k → (P.res n l).eval v = l.eval v := by
  intro n
  induction n with
  | zero => intro k _ _ l _; rfl
  | succ n ih =>
    intro k hk hH l hl
    cases l with
    | const b => rfl
    | ref j c =>
      have hjk : j < k := hl
      have hnode := hP.1 j (by omega)
      simp only [Plan.res]
      split
      · rename_i l' hl'
        have hv := hH j hjk
        rw [hl'] at hv hnode
        have hv' : v j = l'.eval v := by simpa [Instr.eval] using hv
        rw [Lit.eval_neg, ih j (by omega) (fun i hi => hH i (by omega)) l' hnode]
        simp only [Lit.eval, hv']
      · rfl

theorem res_settled (hP : P.Valid) :
    ∀ (n k : ℕ), k ≤ n → k ≤ P.len → ∀ l : Lit, l.Below k →
      ∀ z, (P.res n l).IsRef z → (P.node z).isLit = false := by
  intro n
  induction n with
  | zero =>
    intro k hk _ l hl z hz
    cases l with
    | const b => exact absurd hz (by simp [Plan.res, Lit.IsRef])
    | ref j c =>
      have hjk : j < k := hl
      omega
  | succ n ih =>
    intro k hk hkl l hl z hz
    cases l with
    | const b => exact absurd hz (by simp [Plan.res, Lit.IsRef])
    | ref j c =>
      have hjk : j < k := hl
      have hnode := hP.1 j (by omega)
      simp only [Plan.res] at hz
      split at hz
      · rename_i l' hl'
        rw [hl'] at hnode
        exact ih j (by omega) (by omega) l' hnode z ((Lit.isRef_neg c).1 hz)
      · rename_i hne
        have hzj : j = z := hz
        subst hzj
        revert hne
        cases hnn : P.node j <;> simp [Instr.isLit]

end res

/-- Every literal of every instruction resolved through the copy nodes. -/
def Plan.inl (P : Plan ι) : Plan ι :=
  { len := P.len, node := fun k => (P.node k).mapLit (P.res P.len), out := P.res P.len P.out }

section inl

variable {P : Plan ι}

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem inl_len : P.inl.len = P.len := rfl

omit [DecidableEq ι] in
theorem inl_price : P.inl.price = P.price := by
  unfold Plan.price
  refine sum_congr rfl fun k _ => ?_
  exact Instr.cost_mapLit _ _

omit [DecidableEq ι] in
theorem inl_nPriv : P.inl.nPriv = P.nPriv := by
  unfold Plan.nPriv Plan.tot
  refine sum_congr rfl fun k _ => ?_
  exact Instr.isPriv_mapLit _ _

theorem inl_valid (hP : P.Valid) : P.inl.Valid := by
  refine ⟨fun k hk => ?_, res_below hP le_rfl _ _ hP.2⟩
  have hk' : k < P.len := hk
  have hB := hP.1 k hk'
  have hr : ∀ l : Lit, l.Below k → (P.res P.len l).Below k :=
    fun l hl => res_below hP (by omega) _ l hl
  show ((P.node k).mapLit (P.res P.len)).Below k
  cases hn : P.node k with
  | source a => trivial
  | gate o u w =>
    rw [hn] at hB
    exact ⟨hr u hB.1, hr w hB.2⟩
  | priv o u a =>
    rw [hn] at hB
    exact hr u hB
  | lit u =>
    rw [hn] at hB
    exact hr u hB

theorem inl_computes {E : System ι} {φ : (ι → Bool) → Bool} (hP : P.Valid)
    (hc : P.Computes E φ) : P.inl.Computes E φ := by
  intro X hX v hv
  have hH : ∀ j < P.len, v j = (P.node j).eval X v := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h1 : v j = (P.inl.node j).eval X v := hv j hj
      rw [h1]
      have hB := hP.1 j hj
      have hr : ∀ l : Lit, l.Below j → (P.res P.len l).eval v = l.eval v :=
        fun l hl => res_eval hP P.len j (by omega) (fun i hi => ih i hi (by omega)) l hl
      show ((P.node j).mapLit (P.res P.len)).eval X v = (P.node j).eval X v
      cases hn : P.node j with
      | source a => rfl
      | gate o u w =>
        rw [hn] at hB
        simp only [Instr.mapLit, Instr.eval, hr u hB.1, hr w hB.2]
      | priv o u a =>
        rw [hn] at hB
        simp only [Instr.mapLit, Instr.eval, hr u hB]
      | lit u =>
        rw [hn] at hB
        simp only [Instr.mapLit, Instr.eval, hr u hB]
  have := hc X hX v hH
  show (P.res P.len P.out).eval v = φ X
  rw [res_eval hP P.len P.len le_rfl hH P.out hP.2]
  exact this

/-- No instruction of `P.inl` reads a copy node. -/
theorem inl_no_lit_reader (hP : P.Valid) {k : ℕ} (hk : k < P.len) {z : ℕ}
    (hu : (P.inl.node k).Uses z) : (P.inl.node z).isLit = false := by
  have hB := hP.1 k hk
  have hs : ∀ l : Lit, l.Below k → (P.res P.len l).IsRef z → (P.node z).isLit = false :=
    fun l hl => res_settled hP P.len k (by omega) (by omega) l hl z
  have hz : (P.node z).isLit = false := by
    have hu' : ((P.node k).mapLit (P.res P.len)).Uses z := hu
    cases hn : P.node k with
    | source a => rw [hn] at hu'; exact absurd hu' (by simp [Instr.mapLit, Instr.Uses])
    | gate o u w =>
      rw [hn] at hB hu'
      simp only [Instr.mapLit, Instr.Uses] at hu'
      rcases hu' with h | h
      · exact hs u hB.1 h
      · exact hs w hB.2 h
    | priv o u a =>
      rw [hn] at hB hu'
      exact hs u hB hu'
    | lit u =>
      rw [hn] at hB hu'
      exact hs u hB hu'
  show ((P.node z).mapLit (P.res P.len)).isLit = false
  rw [Instr.isLit_mapLit]
  exact hz

theorem inl_minimal {E : System ι} {φ : (ι → Bool) → Bool} (hM : Minimal E φ P) :
    Minimal E φ P.inl := by
  refine ⟨inl_valid hM.1, inl_computes hM.1 hM.2.1, fun Q hQ hc => ?_⟩
  rw [inl_price, inl_nPriv]
  exact hM.2.2 Q hQ hc

/-- A fragment for `P.inl` is a fragment for `P`: only the price of the original plan counts. -/
theorem Frag.of_inl {φ : (ι → Bool) → Bool} {E : System ι} {c : ℤ}
    (h : Frag φ P.inl E c) : Frag φ P E c := by
  induction h with
  | stop hc P' hv hcomp hp =>
    refine Frag.stop hc P' hv hcomp ?_
    rw [inl_price] at hp
    exact hp
  | ask a d hd hvar h0 h1 ih0 ih1 => exact Frag.ask a d hd hvar ih0 ih1

end inl

end DenseMcsp
