/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeScan

set_option linter.unusedSectionVars false

/-!
# Constants and twins from minimality (eleventh part of `expose`)

A node of positive price whose value on the cell is a constant, or a constant plus another
earlier node, can be replaced by a free copy. In a minimal plan this does not happen. These are
the facts behind "each `R_i` is nonempty" and "the two sets differ" in the paper.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replacing a node by an instruction that has the same value on the cell at every valuation
of the plan. -/
theorem Plan.set_computes_ident {P : Plan ι} {E : System ι} {f : (ι → Bool) → Bool}
    (hP : P.Valid) (hc : P.Computes E f) {j : ℕ} (hj : j < P.len) (I : Instr ι)
    (hI : I.Below j)
    (hid : ∀ X, InCell E X → ∀ w, P.Holds X w → w j = I.eval X w) :
    (P.set j I).Computes E f := by
  intro X hX v hv
  obtain ⟨w, hw⟩ := Plan.exists_holds hP X
  have hwset : (P.set j I).Holds X w := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj
      rw [Plan.set_node_self]
      exact hid X hX w hw
    · rw [Plan.set_node_ne _ hkj]
      exact hw k hk
  have hvw := Plan.holds_unique (Plan.set_valid hP hj hI) hv hwset
  have hout : (P.set j I).out.eval v = P.out.eval w := by
    rw [Plan.set_out]
    exact Lit.eval_congr_ref fun i hi => hvw i (Lit.lt_of_isRef hP.2 hi)
  rw [hout]
  exact hc X hX w hw

section minimal

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

/-- In a minimal plan no node of positive price is constant on the cell. -/
theorem Minimal.not_const (hM : Minimal E φ P) {j : ℕ} (hj : j < P.len)
    (hc : 0 < (P.node j).cost) (b : Bool)
    (hid : ∀ X, InCell E X → ∀ w, P.Holds X w → w j = b) : False :=
  hM.improve hj (.lit (.const b)) (by simp [Instr.Below, Lit.Below])
    (Plan.set_computes_ident hM.1 hM.2.1 hj _ (by simp [Instr.Below, Lit.Below])
      fun X hX w hw => by simpa [Instr.eval, Lit.eval] using hid X hX w hw)
    (Or.inl (by simpa [Instr.cost] using hc))

/-- In a minimal plan no node of positive price equals an earlier node up to a complement on
the cell. -/
theorem Minimal.not_twin (hM : Minimal E φ P) {i j : ℕ} (hij : i < j) (hj : j < P.len)
    (hc : 0 < (P.node j).cost) (b : Bool)
    (hid : ∀ X, InCell E X → ∀ w, P.Holds X w → w j = xor (w i) b) : False :=
  hM.improve hj (.lit (.ref i b)) (by simpa [Instr.Below, Lit.Below] using hij)
    (Plan.set_computes_ident hM.1 hM.2.1 hj _ (by simpa [Instr.Below, Lit.Below] using hij)
      fun X hX w hw => by simpa [Instr.eval, Lit.eval] using hid X hX w hw)
    (Or.inl (by simpa [Instr.cost] using hc))

end minimal

theorem lsum_perm (lab : ℕ → Form ι) (X : ι → Bool) {L L' : List ℕ} (h : L.Perm L') :
    lsum lab X L = lsum lab X L' := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    show xor ((lab a).bit X) (lsum lab X _) = xor ((lab a).bit X) (lsum lab X _)
    rw [ih]
  | swap a b l =>
    show xor ((lab b).bit X) (xor ((lab a).bit X) (lsum lab X l)) =
      xor ((lab a).bit X) (xor ((lab b).bit X) (lsum lab X l))
    cases (lab a).bit X <;> cases (lab b).bit X <;> cases lsum lab X l <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Repetition-free lists with the same members have the same sum. -/
theorem lsum_eq_of_members (lab : ℕ → Form ι) (X : ι → Bool) {L L' : List ℕ} (h : L.Nodup)
    (h' : L'.Nodup) (hm : ∀ z, z ∈ L ↔ z ∈ L') : lsum lab X L = lsum lab X L' :=
  lsum_perm lab X ((List.perm_ext_iff_of_nodup h h').2 hm)

end DenseMcsp
