/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeRecover
import DenseMcsp.ExposeShape

set_option linter.unusedSectionVars false

/-!
# The rewrite for one XOR tree (eighth part of `expose`)

A tree of single-use XOR gates over sources, with root `r` and leaf occurrences `L`, gives the
data of `Recover`: the interior is dead once `r` is a source, and any source `u` that occurs an
odd number of times is the root plus a constant plus the sum of the other odd leaves.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Lit.lt_of_isRef {l : Lit} {k i : ℕ} (hB : l.Below k) (h : l.IsRef i) : i < k := by
  cases l with
  | const b => exact absurd h (by simp [Lit.IsRef])
  | ref j n => simp only [Lit.IsRef] at h; subst h; exact hB

theorem Instr.lt_of_uses {I : Instr ι} {k i : ℕ} (hB : I.Below k) (h : I.Uses i) : i < k := by
  cases I with
  | source a => exact absurd h (by simp [Instr.Uses])
  | gate op a b =>
    rcases h with h | h
    · exact Lit.lt_of_isRef hB.1 h
    · exact Lit.lt_of_isRef hB.2 h
  | priv op a f => exact Lit.lt_of_isRef hB h
  | lit a => exact Lit.lt_of_isRef hB h

/-- A valid plan is bounded, acyclic and has a valuation at every input. -/
theorem Plan.Valid.good {P : Plan ι} (hP : P.Valid) : P.Good := by
  refine ⟨⟨fun j hj i hi => ?_, fun i hi => ?_⟩, ?_, fun X => Plan.exists_holds hP X⟩
  · exact lt_trans (Instr.lt_of_uses (hP.1 j hj) hi) hj
  · exact Lit.lt_of_isRef hP.2 hi
  · exact acyclic_of_rank (fun x => x) fun a b hab => Instr.lt_of_uses (hP.1 b hab.1) hab.2

/-- The interior nodes of a tree are not above its root. -/
theorem XTree.interior_le {P : Plan ι} (hP : P.Valid) {leaf : ℕ → Prop} {k : ℕ} {L I : List ℕ}
    (hT : XTree P leaf k L I) (hk : k < P.len) : ∀ d ∈ I, d ≤ k := by
  revert hk
  induction hT with
  | leaf _ => intro _ d hd; simp at hd
  | @node k p q op s t Lp Lq Ip Iq hn hx hp hq ihp ihq =>
    intro hkl d hd
    have hB := hP.1 k hkl
    rw [hn] at hB
    have hp1 : p < k := hB.1
    have hq1 : q < k := hB.2
    rcases List.mem_cons.1 hd with h | h
    · exact le_of_eq h
    · rcases List.mem_append.1 h with h | h
      · exact le_of_lt (lt_of_le_of_lt (ihp (by omega) d h) hp1)
      · exact le_of_lt (lt_of_le_of_lt (ihq (by omega) d h) hq1)

theorem zpart_eq_lsum (lab : ℕ → Form ι) (X : ι → Bool) (v : ℕ → Bool) (zs : List ℕ)
    (h : ∀ z ∈ zs, v z = (lab z).bit X) : zpart v zs zs.length = lsum lab X zs := by
  have key : ∀ (zs : List ℕ), (∀ z ∈ zs, v z = (lab z).bit X) → ∀ a : Bool,
      zs.foldl (fun b z => xor b (v z)) a = xor a (lsum lab X zs) := by
    intro zs
    induction zs with
    | nil => intro _ a; simp [lsum]
    | cons z zs ih =>
      intro hz a
      have h1 := hz z (List.mem_cons_self)
      have h2 := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)) (xor a (v z))
      show zs.foldl (fun b z => xor b (v z)) (xor a (v z)) = xor a (xor ((lab z).bit X) (lsum lab X zs))
      rw [h2, h1]
      cases a <;> cases (lab z).bit X <;> cases lsum lab X zs <;> rfl
  unfold zpart
  rw [List.take_length, key zs h false]
  simp

/-- A tree of single-use XOR gates over sources gives the data of the rewrite. -/
theorem Recover.of_tree {P : Plan ι} (hP : P.Valid) {r : ℕ} {L I : List ℕ}
    (hT : XTree P (IsSrc P) r L I) (hr : r < P.len) (hrg : ¬ IsSrc P r) (hnd : I.Nodup)
    (hsingle : ∀ d ∈ I, d ≠ r → ∀ k < P.len, (P.node k).Uses d → k ∈ I)
    (hout : ∀ d ∈ I, d ≠ r → ¬ P.out.IsRef d)
    {R : List ℕ} (hRnd : R.Nodup) (hRpar : ∀ z, z ∈ R ↔ ¬ Even (L.count z))
    (hRsum : ∀ X, lsum (srcLab P) X R = lsum (srcLab P) X L) {u : ℕ} (hu : u ∈ R) :
    ∃ (A : Form ι) (c : Bool), Recover P r u (I.toFinset.erase r) (R.erase u) A c := by
  have hrI : r ∈ I := (XTree.root_cases hT).resolve_left hrg
  have hgate := XTree.internal_gate hT
  have hle := XTree.interior_le hP hT hr
  have hleaf := XTree.leaf_le hP hr hT
  have hprop := XTree.leaf_prop hT
  have huL : u ∈ L := reduced_mem hRpar hu
  have hu_src : IsSrc P u := hprop u huL
  have hu_le : u ≤ r := hleaf u huL
  have hurne : u ≠ r := fun e => hrg (e ▸ hu_src)
  have hsrc_nD : ∀ z, IsSrc P z → z ∉ I := fun z hz hzI => by
    obtain ⟨op, a, b, hg⟩ := hgate z hzI
    exact not_isSrc_of_gate hg hz
  -- the value of the root
  obtain ⟨c0, hc0⟩ := XTree.value (lab := srcLab P) hP hT hr
  obtain ⟨A, hA⟩ := XTree.value_form hP hr hT
  refine ⟨A, c0, ?_⟩
  have hsrcval : ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → ∀ z ∈ L,
      v z = (srcLab P z).bit X := by
    intro X v hv z hz
    have hzl : z < P.len := lt_of_le_of_lt (hleaf z hz) hr
    exact srcLab_spec (hprop z hz) hv hzl
  have hcard : (I.toFinset.erase r).card = I.length - 1 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.2 hrI), List.toFinset_card_of_nodup hnd]
  have hRL := reduced_length_le hRnd hRpar
  have hgates := hT.length_gates
  have hRpos : 0 < R.length := List.length_pos_of_mem hu
  refine ⟨hr, lt_of_le_of_lt hu_le hr, hurne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA, ?_⟩
  · intro d hd
    have hdI := List.mem_toFinset.1 (Finset.mem_of_mem_erase hd)
    exact lt_of_le_of_lt (hle d hdI) hr
  · simp
  · intro hd
    exact hsrc_nD u hu_src (List.mem_toFinset.1 (Finset.mem_of_mem_erase hd))
  · intro z hz
    have hzR : z ∈ R := List.mem_of_mem_erase hz
    have hzu : z ≠ u := fun e => (List.Nodup.mem_erase_iff hRnd).1 hz |>.1 e
    have hzL := reduced_mem hRpar hzR
    have hzs := hprop z hzL
    refine ⟨lt_of_le_of_lt (hleaf z hzL) hr, fun hd =>
      hsrc_nD z hzs (List.mem_toFinset.1 (Finset.mem_of_mem_erase hd)), hzu, ?_⟩
    intro hdep
    obtain ⟨a, ha⟩ := hzs
    have hno : ∀ y, ¬ Feeds P y z := fun y h1 => by
      have h2 := h1.2
      rw [ha] at h2
      exact absurd h2 (by simp [Instr.Uses])
    cases hdep with
    | single h1 => exact hno _ h1
    | tail _ h1 => exact hno _ h1
  · obtain ⟨op, a, b, hg⟩ := hgate r hrI
    rw [hg]; rfl
  · obtain ⟨a, ha⟩ := hu_src
    rw [ha]; rfl
  · intro d hd
    have hdI := List.mem_toFinset.1 (Finset.mem_of_mem_erase hd)
    obtain ⟨op, a, b, hg⟩ := hgate d hdI
    rw [hg]; rfl
  · rw [List.length_erase_of_mem hu, hcard]
    omega
  · intro k hk d hd hkd
    have hdI := List.mem_toFinset.1 (Finset.mem_of_mem_erase hd)
    have hdr := Finset.ne_of_mem_erase hd
    have hkI := hsingle d hdI hdr k hk hkd
    by_cases hkr : k = r
    · exact Or.inr hkr
    · exact Or.inl (Finset.mem_erase.2 ⟨hkr, List.mem_toFinset.2 hkI⟩)
  · intro d hd
    exact hout d (List.mem_toFinset.1 (Finset.mem_of_mem_erase hd)) (Finset.ne_of_mem_erase hd)
  · intro X v hv
    have h1 := hc0 X v hv (hsrcval X v hv)
    have h2 := hsrcval X v hv u huL
    have hzs : ∀ z ∈ R.erase u, v z = (srcLab P z).bit X := fun z hz =>
      hsrcval X v hv z (reduced_mem hRpar (List.mem_of_mem_erase hz))
    rw [zpart_eq_lsum (srcLab P) X v _ hzs, h2, h1, ← hRsum X,
      lsum_erase (srcLab P) X hRnd hu]
    cases c0 <;> cases (srcLab P u).bit X <;> cases lsum (srcLab P) X (R.erase u) <;> rfl

end DenseMcsp
