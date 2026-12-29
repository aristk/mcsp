/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Reorder
import DenseMcsp.ExposeTree
import DenseMcsp.ExposeList
import DenseMcsp.ExposeSwap
import DenseMcsp.ExposeRank
import DenseMcsp.ExposeRoot
import DenseMcsp.Affine

set_option linter.unusedSectionVars false

/-!
# Reversing the path from the root of a XOR tree to a leaf (sixth part of `expose`)

`XPath P k u` says that `u` is a leaf of the XOR tree rooted at `k`, reached by a path of XOR
gates; the other argument of every gate on the path is again a XOR tree. `PathData` is the
replacement of the nodes of the path: the root becomes a source, every other node of the path
is recomputed from its former parent and the sibling subtree. Values and price are preserved.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A leaf of the trees: a source node. -/
def IsSrc (P : Plan ι) (z : ℕ) : Prop := ∃ a, P.node z = .source a

/-- The label of a source node. -/
noncomputable def srcLab (P : Plan ι) (z : ℕ) : Form ι :=
  match P.node z with
  | .source a => a
  | _ => Form.constF false

theorem srcLab_spec {P : Plan ι} {z : ℕ} (h : IsSrc P z) {X : ι → Bool} {v : ℕ → Bool}
    (hv : P.Holds X v) (hz : z < P.len) : v z = ((srcLab P z).bit X) := by
  obtain ⟨a, ha⟩ := h
  rw [hv z hz, ha]
  simp [srcLab, ha, Instr.eval]

/-- A path in the XOR tree `(L, I)` from the root `k` to the leaf `u`. -/
inductive XPath (P : Plan ι) : ℕ → ℕ → List ℕ → List ℕ → Prop
  | here {k : ℕ} : IsSrc P k → XPath P k k [k] []
  | left {k p q u : ℕ} {op : Research.B2.Gate} {s t : Bool} {Lp Ip Lq Iq : List ℕ} :
      P.node k = .gate op (.ref p s) (.ref q t) → XorOp op → XPath P p u Lp Ip →
      XTree P (IsSrc P) q Lq Iq → XPath P k u (Lp ++ Lq) (k :: (Ip ++ Iq))
  | right {k p q u : ℕ} {op : Research.B2.Gate} {s t : Bool} {Lp Ip Lq Iq : List ℕ} :
      P.node k = .gate op (.ref q t) (.ref p s) → XorOp op → XPath P p u Lp Ip →
      XTree P (IsSrc P) q Lq Iq → XPath P k u (Lq ++ Lp) (k :: (Iq ++ Ip))

/-- Every path lies in its XOR tree. -/
theorem XPath.tree {P : Plan ι} {k u : ℕ} {L I : List ℕ} (h : XPath P k u L I) :
    XTree P (IsSrc P) k L I := by
  induction h with
  | here hs => exact XTree.leaf hs
  | left hn hx _ hq ih => exact XTree.node hn hx ih hq
  | right hn hx _ hq ih => exact XTree.node hn hx hq ih

/-- The leaves of a tree are not above its root. -/
theorem XTree.leaf_le {P : Plan ι} (hP : P.Valid) {leaf : ℕ → Prop} {k : ℕ} {L I : List ℕ}
    (hk : k < P.len) (hT : XTree P leaf k L I) : ∀ z ∈ L, z ≤ k := by
  revert hk
  induction hT with
  | leaf _ => intro _ z hz; simp at hz; omega
  | @node k p q op s t Lp Lq Ip Iq hn hx hp hq ihp ihq =>
    intro hkl z hz
    have hB := hP.1 k hkl
    rw [hn] at hB
    have hp1 : p < k := hB.1
    have hq1 : q < k := hB.2
    rcases List.mem_append.1 hz with h | h
    · exact le_of_lt (lt_of_le_of_lt (ihp (by omega) z h) hp1)
    · exact le_of_lt (lt_of_le_of_lt (ihq (by omega) z h) hq1)

/-- Every leaf occurrence satisfies the leaf predicate. -/
theorem XTree.leaf_prop {P : Plan ι} {leaf : ℕ → Prop} {k : ℕ} {L I : List ℕ}
    (hT : XTree P leaf k L I) : ∀ z ∈ L, leaf z := by
  induction hT with
  | leaf h => intro z hz; simp at hz; subst hz; exact h
  | node _ _ _ _ ihp ihq =>
    intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact ihp z h
    · exact ihq z h

/-- The value of the root of a tree is an affine form of the inputs. -/
theorem XTree.value_form {P : Plan ι} (hP : P.Valid) {k : ℕ} {L I : List ℕ}
    (hk : k < P.len) (hT : XTree P (IsSrc P) k L I) :
    ∃ A : Form ι, ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → v k = A.bit X := by
  obtain ⟨c, hc⟩ := XTree.value (lab := srcLab P) hP hT hk
  obtain ⟨a, ha⟩ := lsum_form (srcLab P) L
  refine ⟨a.add (Form.constF c), fun X v hv => ?_⟩
  have hL := XTree.leaf_le hP hk hT
  have hsrc : ∀ z ∈ L, v z = (srcLab P z).bit X := by
    intro z hz
    have hzl : z < P.len := lt_of_le_of_lt (hL z hz) hk
    exact srcLab_spec (XTree.leaf_prop hT z hz) hv hzl
  rw [hc X v hv hsrc, Form.bit_add, Form.constF_bit, ha X]
  cases c <;> cases lsum (srcLab P) X L <;> rfl

/-- The replacement of the nodes of a path: nodes `S`, new instructions `g`. -/
def PathData (P : Plan ι) (k : ℕ) (S : Finset ℕ) (g : ℕ → Instr ι) : Prop :=
  k ∈ S ∧ (∀ j ∈ S, j ≤ k) ∧ (∃ A : Form ι, g k = .source A) ∧
  (∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → ∀ j ∈ S, (g j).eval X v = v j) ∧
  ∑ j ∈ S, (g j).cost = ∑ j ∈ S, (P.node j).cost ∧
  (∀ j ∈ S, (g j).isPriv = 0 ∧ (P.node j).isPriv = 0)

/-- The new instructions after one step. -/
def stepG (gp : ℕ → Instr ι) (k p : ℕ) (w : Instr ι) (A : Form ι) : ℕ → Instr ι :=
  fun j => if j = k then .source A else if j = p then w else gp j

/-- One step: the root `k` becomes a source, its child `p` is recomputed by `w`. -/
theorem pathData_step {P : Plan ι} {k p : ℕ} {Sp : Finset ℕ} {gp : ℕ → Instr ι}
    (hd : PathData P p Sp gp) (hpk : p < k) (w : Instr ι) (hwc : w.cost = 1)
    (hwp : w.isPriv = 0)
    (hwv : ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → w.eval X v = v p)
    (A : Form ι) (hA : ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → v k = A.bit X)
    (hkc : (P.node k).cost = 1) (hkp : (P.node k).isPriv = 0) :
    PathData P k (insert k Sp) (stepG gp k p w A) := by
  obtain ⟨hpS, hle, ⟨Ap, hgp⟩, hval, hsum, hpriv⟩ := hd
  have hkS : k ∉ Sp := fun h => by have := hle k h; omega
  set g : ℕ → Instr ι := stepG gp k p w A with hgdef
  have hgk : g k = .source A := by simp [hgdef, stepG]
  have hgp' : g p = w := by simp [hgdef, stepG, Nat.ne_of_lt hpk]
  have hgj : ∀ j ∈ Sp, j ≠ p → g j = gp j := by
    intro j hj hjp
    have : j ≠ k := fun h => hkS (h ▸ hj)
    simp [hgdef, stepG, this, hjp]
  refine ⟨Finset.mem_insert_self _ _, ?_, ⟨A, hgk⟩, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.1 hj with h | h
    · omega
    · have := hle j h; omega
  · intro X v hv j hj
    rcases Finset.mem_insert.1 hj with h | h
    · subst h
      rw [hgk]
      exact (hA X v hv).symm
    · by_cases hjp : j = p
      · subst hjp; rw [hgp']; exact hwv X v hv
      · rw [hgj j h hjp]; exact hval X v hv j h
  · rw [Finset.sum_insert hkS, Finset.sum_insert hkS, hgk]
    have h1 := Finset.add_sum_erase Sp (fun j => (g j).cost) hpS
    have h2 := Finset.add_sum_erase Sp (fun j => (gp j).cost) hpS
    have h3 : ∑ j ∈ Sp.erase p, (g j).cost = ∑ j ∈ Sp.erase p, (gp j).cost :=
      Finset.sum_congr rfl fun j hj => by
        rw [hgj j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)]
    have c1 : (gp p).cost = 6 := by rw [hgp]; rfl
    have c2 : (Instr.source A : Instr ι).cost = 6 := rfl
    rw [hgp', hwc] at h1
    rw [c1] at h2
    rw [c2, hkc]
    omega
  · intro j hj
    rcases Finset.mem_insert.1 hj with h | h
    · subst h; exact ⟨by rw [hgk]; rfl, hkp⟩
    · by_cases hjp : j = p
      · subst hjp; exact ⟨by rw [hgp']; exact hwp, (hpriv j h).2⟩
      · rw [hgj j h hjp]; exact hpriv j h

/-- Reversing a path from the root of a XOR tree to a leaf. -/
theorem XPath.pathData {P : Plan ι} (hP : P.Valid) {k u : ℕ} {L I : List ℕ}
    (h : XPath P k u L I) (hk : k < P.len) : ∃ (S : Finset ℕ) (g : ℕ → Instr ι), PathData P k S g := by
  induction h with
  | @here k hs =>
    obtain ⟨a, ha⟩ := hs
    refine ⟨{k}, fun _ => P.node k, by simp, by simp, ⟨a, ha⟩, ?_, by simp, ?_⟩
    · intro X v hv j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      exact (hv j hk).symm
    · intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      simp [ha, Instr.isPriv]
  | @left k p q u op s t Lp Ip Lq Iq hn hx hpu hq ih =>
    have hB := hP.1 k hk
    rw [hn] at hB
    have hpk : p < k := hB.1
    obtain ⟨S, g, hd⟩ := ih (by omega)
    have hTp := hpu.tree
    obtain ⟨A, hA⟩ := XTree.value_form hP hk (XTree.node hn hx hTp hq)
    refine ⟨_, _, pathData_step hd hpk (swapGate op k q s t) rfl rfl ?_ A hA ?_ ?_⟩
    · intro X v hv
      refine swapGate_eval hx ?_
      have := hv k hk
      rw [hn] at this
      exact this
    · rw [hn]; rfl
    · rw [hn]; rfl
  | @right k p q u op s t Lp Ip Lq Iq hn hx hpu hq ih =>
    have hB := hP.1 k hk
    rw [hn] at hB
    have hpk : p < k := hB.2
    obtain ⟨S, g, hd⟩ := ih (by omega)
    have hTp := hpu.tree
    obtain ⟨A, hA⟩ := XTree.value_form hP hk (XTree.node hn hx hq hTp)
    refine ⟨_, _, pathData_step hd hpk (swapGate op k q s t) rfl rfl ?_ A hA ?_ ?_⟩
    · intro X v hv
      refine swapGate_eval' hx ?_
      have := hv k hk
      rw [hn] at this
      exact this
    · rw [hn]; rfl
    · rw [hn]; rfl

end DenseMcsp
