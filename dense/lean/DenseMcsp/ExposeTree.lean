/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Reorder
import DenseMcsp.Affine

set_option linter.unusedSectionVars false

/-!
# XOR trees (first part of `expose`)

A tree of ordinary XOR gates over labelled leaves. The value of the root is a constant plus the
sum of the labels of the leaves, listed with multiplicity. Everything is stated for a general
set of leaves, because after one step of `expose` a leaf may be a recovery gate whose value is
still known.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `k` is the root of a tree of XOR gates over the leaves `leaf`; `L` lists the leaf
occurrences and `I` the gates of the tree. -/
inductive XTree (P : Plan ι) (leaf : ℕ → Prop) : ℕ → List ℕ → List ℕ → Prop
  | leaf {k : ℕ} : leaf k → XTree P leaf k [k] []
  | node {k p q : ℕ} {op : Research.B2.Gate} {s t : Bool} {Lp Lq Ip Iq : List ℕ} :
      P.node k = .gate op (.ref p s) (.ref q t) → XorOp op →
      XTree P leaf p Lp Ip → XTree P leaf q Lq Iq →
      XTree P leaf k (Lp ++ Lq) (k :: (Ip ++ Iq))

/-- The sum of the labels of the leaves in `L` at the input `X`. -/
def lsum (lab : ℕ → Form ι) (X : ι → Bool) (L : List ℕ) : Bool :=
  L.foldr (fun z acc => xor ((lab z).bit X) acc) false

theorem lsum_append (lab : ℕ → Form ι) (X : ι → Bool) (L1 L2 : List ℕ) :
    lsum lab X (L1 ++ L2) = xor (lsum lab X L1) (lsum lab X L2) := by
  induction L1 with
  | nil => simp [lsum]
  | cons z L1 ih =>
    simp only [List.cons_append]
    show xor _ (lsum lab X (L1 ++ L2)) = xor (xor _ (lsum lab X L1)) (lsum lab X L2)
    rw [ih, Bool.xor_assoc]

/-- The sum of the labels is again an affine form. -/
theorem lsum_form (lab : ℕ → Form ι) (L : List ℕ) :
    ∃ a : Form ι, ∀ X, a.bit X = lsum lab X L := by
  induction L with
  | nil => exact ⟨Form.constF false, fun X => by simp [lsum, Form.constF_bit]⟩
  | cons z L ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨(lab z).add a, fun X => by simp [lsum, Form.bit_add, ha X]⟩

theorem bool_aux9 (a b cp cq s t c0 : Bool) :
    xor (xor (xor (xor cp a) s) (xor (xor cq b) t)) c0 =
      xor (xor (xor (xor cp s) (xor cq t)) c0) (xor a b) := by
  cases a <;> cases b <;> cases cp <;> cases cq <;> cases s <;> cases t <;> cases c0 <;> rfl

/-- The value of the root of a tree is a constant plus the sum of the leaf labels. -/
theorem XTree.value {P : Plan ι} (hP : P.Valid) {leaf : ℕ → Prop} {lab : ℕ → Form ι}
    {k : ℕ} {L I : List ℕ} (hT : XTree P leaf k L I) (hk : k < P.len) :
    ∃ c : Bool, ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v →
      (∀ z ∈ L, v z = (lab z).bit X) → v k = xor c (lsum lab X L) := by
  revert hk
  induction hT with
  | @leaf k hl =>
    intro _
    exact ⟨false, fun X v _ hz => by
      have := hz k (by simp)
      simp [lsum, this]⟩
  | @node k p q op s t Lp Lq Ip Iq hn hx hp hq ihp ihq =>
    intro hkl
    obtain ⟨c0, hc0⟩ := hx
    have hB := hP.1 k hkl
    rw [hn] at hB
    have hpk : p < k := hB.1
    have hqk : q < k := hB.2
    obtain ⟨cp, hcp⟩ := ihp (by omega)
    obtain ⟨cq, hcq⟩ := ihq (by omega)
    refine ⟨xor (xor (xor cp s) (xor cq t)) c0, fun X v hv hz => ?_⟩
    have hz1 : ∀ z ∈ Lp, v z = (lab z).bit X := fun z hz' => hz z (List.mem_append_left _ hz')
    have hz2 : ∀ z ∈ Lq, v z = (lab z).bit X := fun z hz' => hz z (List.mem_append_right _ hz')
    rw [hv k hkl, hn]
    simp only [Instr.eval, Lit.eval, hc0, hcp X v hv hz1, hcq X v hv hz2, lsum_append]
    exact bool_aux9 _ _ _ _ _ _ _

/-- The gates of a tree are not leaves... (the leaf list is nonempty). -/
theorem XTree.leaves_ne_nil {P : Plan ι} {leaf : ℕ → Prop} {k : ℕ} {L I : List ℕ}
    (hT : XTree P leaf k L I) : L ≠ [] := by
  induction hT with
  | leaf _ => simp
  | node _ _ _ _ ihp _ => simp [ihp]

/-- A tree with `|L|` leaf occurrences has `|L| - 1` gates. -/
theorem XTree.length_gates {P : Plan ι} {leaf : ℕ → Prop} {k : ℕ} {L I : List ℕ}
    (hT : XTree P leaf k L I) : I.length + 1 = L.length := by
  induction hT with
  | leaf _ => simp
  | node _ _ _ _ ihp ihq => simp only [List.length_cons, List.length_append]; omega

end DenseMcsp
