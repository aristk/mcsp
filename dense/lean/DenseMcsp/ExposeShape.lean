/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposePath

set_option linter.unusedSectionVars false

/-!
# The shape of a reversed path (seventh part of `expose`)

For the acyclicity of the reversed plan one needs to know how the new nodes read their
arguments: every node of the path except the root is recomputed from its former parent (on the
path) and from a sibling subtree that avoids the path and the leaf `u`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `j` depends on `u` through one or more reading steps. -/
def Dep (P : Plan ι) (u j : ℕ) : Prop :=
  Relation.TransGen (fun a b => (P.node b).Uses a) u j

/-- A source node reads nothing. -/
theorem IsSrc.not_uses {P : Plan ι} {z a : ℕ} (h : IsSrc P z) : ¬ (P.node z).Uses a := by
  obtain ⟨b, hb⟩ := h
  rw [hb]
  exact id

/-- A gate is not a source. -/
theorem not_isSrc_of_gate {P : Plan ι} {k : ℕ} {op : Research.B2.Gate} {a b : Lit}
    (h : P.node k = .gate op a b) : ¬ IsSrc P k := by
  rintro ⟨c, hc⟩
  rw [h] at hc
  cases hc

/-- If a source `u` is, or feeds, the root of a tree, it is one of its leaves. -/
theorem XTree.mem_of_dep {P : Plan ι} {u : ℕ} (hu : IsSrc P u) {q : ℕ} {L I : List ℕ}
    (hT : XTree P (IsSrc P) q L I) : (u = q ∨ Dep P u q) → u ∈ L := by
  induction hT with
  | @leaf q hq =>
    intro h
    rcases h with h | h
    · rw [h]; exact List.mem_singleton_self q
    · exfalso
      cases h with
      | single h1 => exact hq.not_uses h1
      | tail _ h2 => exact hq.not_uses h2
  | @node k p q op s t Lp Lq Ip Iq hn hx hp hq ihp ihq =>
    intro h
    have step : ∀ b, (P.node k).Uses b → (u = b ∨ Dep P u b) → u ∈ Lp ++ Lq := by
      intro b hb hub
      rw [hn] at hb
      rcases hb with hb | hb
      · have hbp : p = b := hb
        rw [← hbp] at hub
        exact List.mem_append_left _ (ihp hub)
      · have hbq : q = b := hb
        rw [← hbq] at hub
        exact List.mem_append_right _ (ihq hub)
    rcases h with h | h
    · have hk : IsSrc P k := by rw [← h]; exact hu
      exact absurd hk (not_isSrc_of_gate hn)
    · cases h with
      | single h1 => exact step u h1 (Or.inl rfl)
      | tail h1 h2 => exact step _ h2 (Or.inr h1)

/-- A tree root is a leaf or an internal node. -/
theorem XTree.root_cases {P : Plan ι} {leaf : ℕ → Prop} {k : ℕ} {L I : List ℕ}
    (hT : XTree P leaf k L I) : leaf k ∨ k ∈ I := by
  cases hT with
  | leaf h => exact Or.inl h
  | node _ _ _ _ => exact Or.inr (List.mem_cons_self)

/-- The internal nodes of a tree are gates. -/
theorem XTree.internal_gate {P : Plan ι} {leaf : ℕ → Prop} {k : ℕ} {L I : List ℕ}
    (hT : XTree P leaf k L I) : ∀ i ∈ I, ∃ op a b, P.node i = .gate op a b := by
  induction hT with
  | leaf _ => intro i hi; simp at hi
  | @node k p q op s t Lp Lq Ip Iq hn hx hp hq ihp ihq =>
    intro i hi
    rcases List.mem_cons.1 hi with h | h
    · subst h; exact ⟨op, _, _, hn⟩
    · rcases List.mem_append.1 h with h | h
      · exact ihp i h
      · exact ihq i h

/-- How the nodes of a reversed path read their arguments. -/
def PathShape (P : Plan ι) (u k : ℕ) (S : Finset ℕ) (g : ℕ → Instr ι) (I : List ℕ) : Prop :=
  u ∈ S ∧ (∀ j ∈ S, j ∈ I ∨ j = u) ∧
  ∀ j ∈ S, j ≠ k → ∃ par ∈ S, ∃ (sib : ℕ) (op : Research.B2.Gate) (f : Bool),
    j < par ∧ (P.node par).Uses j ∧ sib < par ∧ sib ∉ S ∧ ¬ (u = sib ∨ Dep P u sib) ∧
    g j = .gate op (.ref par false) (.ref sib f)

theorem shape_step {P : Plan ι} {u k p q : ℕ} {Sp : Finset ℕ} {gp : ℕ → Instr ι}
    {Ip I' : List ℕ} {op : Research.B2.Gate} {f : Bool} {A : Form ι}
    (hsh : PathShape P u p Sp gp Ip) (hpS : p ∈ Sp) (hle : ∀ j ∈ Sp, j ≤ p) (hpk : p < k)
    (hqk : q < k) (hqS : q ∉ Sp) (hqu : ¬ (u = q ∨ Dep P u q)) (huse : (P.node k).Uses p)
    (hk : k ∈ I') (hI : ∀ j ∈ Ip, j ∈ I') :
    PathShape P u k (insert k Sp)
      (stepG gp k p (.gate op (.ref k false) (.ref q f)) A) I' := by
  obtain ⟨hu, hIs, hpar⟩ := hsh
  refine ⟨Finset.mem_insert_of_mem hu, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.1 hj with h | h
    · exact Or.inl (h ▸ hk)
    · rcases hIs j h with h1 | h1
      · exact Or.inl (hI j h1)
      · exact Or.inr h1
  · intro j hj hjk
    have hjS : j ∈ Sp := by
      rcases Finset.mem_insert.1 hj with h | h
      · exact absurd h hjk
      · exact h
    by_cases hjp : j = p
    · have hjp' : j = p := hjp
      subst hjp'
      refine ⟨k, Finset.mem_insert_self _ _, q, op, f, hpk, huse, hqk, ?_, hqu, ?_⟩
      · intro hq
        rcases Finset.mem_insert.1 hq with h | h
        · omega
        · exact hqS h
      · simp [stepG, Nat.ne_of_lt hpk]
    · obtain ⟨par, hparS, sib, op', f', hjpar, huse', hsibp, hsibS, hsibu, hg⟩ :=
        hpar j hjS hjp
      have hparle := hle par hparS
      refine ⟨par, Finset.mem_insert_of_mem hparS, sib, op', f', hjpar, huse', hsibp, ?_,
        hsibu, ?_⟩
      · intro hs
        rcases Finset.mem_insert.1 hs with h | h
        · omega
        · exact hsibS h
      · simp [stepG, hjk, hjp, hg]

theorem XPath.u_mem {P : Plan ι} {k u : ℕ} {L I : List ℕ} (h : XPath P k u L I) : u ∈ L := by
  induction h with
  | here _ => simp
  | left _ _ _ _ ih => exact List.mem_append_left _ ih
  | right _ _ _ _ ih => exact List.mem_append_right _ ih

/-- The reversal of a path together with the shape of the new nodes. -/
theorem XPath.rooted {P : Plan ι} (hP : P.Valid) {k u : ℕ} {L I : List ℕ}
    (h : XPath P k u L I) (hsrc : IsSrc P u) (hk : k < P.len) (hone : L.count u = 1)
    (hnd : I.Nodup) :
    ∃ (S : Finset ℕ) (g : ℕ → Instr ι), PathData P k S g ∧ PathShape P u k S g I := by
  induction h with
  | @here k hs =>
    obtain ⟨a, ha⟩ := hs
    refine ⟨{k}, fun _ => P.node k, ⟨by simp, by simp, ⟨a, ha⟩, ?_, by simp, ?_⟩, ?_⟩
    · intro X v hv j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      exact (hv j hk).symm
    · intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      simp [ha, Instr.isPriv]
    · refine ⟨by simp, fun j hj => ?_, fun j hj hjk => ?_⟩
      · rw [Finset.mem_singleton] at hj
        exact Or.inr hj
      · rw [Finset.mem_singleton] at hj
        exact absurd hj hjk
  | @left k p q u op s t Lp Ip Lq Iq hn hx hpu hq ih =>
    have hB := hP.1 k hk
    rw [hn] at hB
    have hpk : p < k := hB.1
    have hqk : q < k := hB.2
    have hu1 : u ∈ Lp := hpu.u_mem
    have hcount : Lp.count u + Lq.count u = 1 := by
      rw [← List.count_append]; exact hone
    have hpos : 0 < Lp.count u := List.count_pos_iff.2 hu1
    have hLp1 : Lp.count u = 1 := by omega
    have huLq : u ∉ Lq := List.count_eq_zero.1 (by omega)
    have hnd' := List.nodup_cons.1 hnd
    have hnd2 := List.nodup_append.1 hnd'.2
    obtain ⟨S, g, hd, hsh⟩ := ih hsrc (by omega) hLp1 hnd2.1
    have hTp := hpu.tree
    obtain ⟨A, hA⟩ := XTree.value_form hP hk (XTree.node hn hx hTp hq)
    have hqu : ¬ (u = q ∨ Dep P u q) := fun h => huLq (XTree.mem_of_dep hsrc hq h)
    have hqS : q ∉ S := by
      intro hqS
      rcases hsh.2.1 q hqS with h1 | h1
      · rcases XTree.root_cases hq with h2 | h2
        · obtain ⟨op', a', b', hg⟩ := XTree.internal_gate hTp q h1
          exact not_isSrc_of_gate hg h2
        · exact hnd2.2.2 q h1 q h2 rfl
      · exact hqu (Or.inl h1.symm)
    refine ⟨insert k S, stepG g k p (swapGate op k q s t) A, ?_, ?_⟩
    · refine pathData_step hd hpk (swapGate op k q s t) rfl rfl ?_ A hA ?_ ?_
      · intro X v hv
        refine swapGate_eval hx ?_
        have := hv k hk
        rw [hn] at this
        exact this
      · rw [hn]; rfl
      · rw [hn]; rfl
    · exact shape_step (op := op) (f := xor s t) hsh hd.1 hd.2.1 hpk hqk hqS hqu
        (by rw [hn]; exact Or.inl rfl) (List.mem_cons_self)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_append_left _ hj))
  | @right k p q u op s t Lp Ip Lq Iq hn hx hpu hq ih =>
    have hB := hP.1 k hk
    rw [hn] at hB
    have hpk : p < k := hB.2
    have hqk : q < k := hB.1
    have hu1 : u ∈ Lp := hpu.u_mem
    have hcount : Lq.count u + Lp.count u = 1 := by
      rw [← List.count_append]; exact hone
    have hpos : 0 < Lp.count u := List.count_pos_iff.2 hu1
    have hLp1 : Lp.count u = 1 := by omega
    have huLq : u ∉ Lq := List.count_eq_zero.1 (by omega)
    have hnd' := List.nodup_cons.1 hnd
    have hnd2 := List.nodup_append.1 hnd'.2
    obtain ⟨S, g, hd, hsh⟩ := ih hsrc (by omega) hLp1 hnd2.2.1
    have hTp := hpu.tree
    obtain ⟨A, hA⟩ := XTree.value_form hP hk (XTree.node hn hx hq hTp)
    have hqu : ¬ (u = q ∨ Dep P u q) := fun h => huLq (XTree.mem_of_dep hsrc hq h)
    have hqS : q ∉ S := by
      intro hqS
      rcases hsh.2.1 q hqS with h1 | h1
      · rcases XTree.root_cases hq with h2 | h2
        · obtain ⟨op', a', b', hg⟩ := XTree.internal_gate hTp q h1
          exact not_isSrc_of_gate hg h2
        · exact hnd2.2.2 q h2 q h1 rfl
      · exact hqu (Or.inl h1.symm)
    refine ⟨insert k S, stepG g k p (swapGate op k q s t) A, ?_, ?_⟩
    · refine pathData_step hd hpk (swapGate op k q s t) rfl rfl ?_ A hA ?_ ?_
      · intro X v hv
        refine swapGate_eval' hx ?_
        have := hv k hk
        rw [hn] at this
        exact this
      · rw [hn]; rfl
      · rw [hn]; rfl
    · exact shape_step (op := op) (f := xor s t) hsh hd.1 hd.2.1 hpk hqk hqS hqu
        (by rw [hn]; exact Or.inr rfl) (List.mem_cons_self)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_append_right _ hj))

end DenseMcsp
