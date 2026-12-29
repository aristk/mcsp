/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeChosen

set_option linter.unusedSectionVars false

/-!
# From the trees to the rewrite (fourteenth part of `expose`)

For a tree under a stored argument of the chosen gate, the odd leaves `R` form a nonempty
repetition-free list whose sum, plus a constant, is the value of the root. Two such roots
cannot have the same set of odd leaves: they would be twins.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section bridge

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

/-- The root of a tree that is not a source is a gate of the tree. -/
theorem TreeInv.root_mem {m : ℕ} {L I : List ℕ} (hT : TreeInv P m L I) (hmg : ¬ IsSrc P m) :
    m ∈ I := (XTree.root_cases hT.1).resolve_left hmg

/-- The data of a tree: the odd leaves and the value of the root. -/
theorem tree_data (hM : Minimal E φ P) {m : ℕ} {L I : List ℕ} (hT : TreeInv P m L I)
    (hmg : ¬ IsSrc P m) (hm : m < P.len) :
    ∃ (R : List ℕ) (c : Bool), R.Nodup ∧ (∀ z, z ∈ R ↔ ¬ Even (L.count z)) ∧
      (∀ X, lsum (srcLab P) X R = lsum (srcLab P) X L) ∧ R ≠ [] ∧
      ∀ (X : ι → Bool) (w : ℕ → Bool), P.Holds X w → w m = xor c (lsum (srcLab P) X R) := by
  obtain ⟨R, hRnd, hRpar, hRsum⟩ := exists_reduced (srcLab P) L
  have hleaf := XTree.leaf_le hM.1 hm hT.1
  have hprop := XTree.leaf_prop hT.1
  obtain ⟨c0, hc0⟩ := XTree.value (lab := srcLab P) hM.1 hT.1 hm
  have hsrcval : ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → ∀ z ∈ L,
      v z = (srcLab P z).bit X := by
    intro X v hv z hz
    have hzl : z < P.len := lt_of_le_of_lt (hleaf z hz) hm
    exact srcLab_spec (hprop z hz) hv hzl
  have hval : ∀ (X : ι → Bool) (w : ℕ → Bool), P.Holds X w →
      w m = xor c0 (lsum (srcLab P) X R) := by
    intro X w hw
    rw [hc0 X w hw (hsrcval X w hw), hRsum X]
  have hI := hT.2.2.1 m (hT.root_mem hmg)
  have hcost : 0 < (P.node m).cost := by
    obtain ⟨⟨op, p, q, s, t, hn, _⟩, _⟩ := hI
    rw [hn]; simp [Instr.cost]
  refine ⟨R, c0, hRnd, hRpar, hRsum, ?_, hval⟩
  intro hR
  subst hR
  exact hM.not_const hm hcost c0 fun X _ w hw => by
    rw [hval X w hw]; simp [lsum]

/-- Two roots that are gates have different sets of odd leaves. -/
theorem trees_differ (hM : Minimal E φ P) {m n : ℕ} (hmn : m ≠ n) (hm : m < P.len)
    (hn : n < P.len) {Rm Rn : List ℕ} {cm cn : Bool} (hRm : Rm.Nodup) (hRn : Rn.Nodup)
    (hvm : ∀ (X : ι → Bool) (w : ℕ → Bool), P.Holds X w →
      w m = xor cm (lsum (srcLab P) X Rm))
    (hvn : ∀ (X : ι → Bool) (w : ℕ → Bool), P.Holds X w →
      w n = xor cn (lsum (srcLab P) X Rn))
    (hcm : 0 < (P.node m).cost) (hcn : 0 < (P.node n).cost) :
    (∃ z ∈ Rm, z ∉ Rn) ∨ ∃ z ∈ Rn, z ∉ Rm := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ z, z ∈ Rm ↔ z ∈ Rn := fun z => ⟨hcon.1 z, hcon.2 z⟩
  have hsum : ∀ X, lsum (srcLab P) X Rm = lsum (srcLab P) X Rn :=
    fun X => lsum_eq_of_members _ X hRm hRn hmem
  rcases lt_or_gt_of_ne hmn with h | h
  · refine hM.not_twin h hn hcn (xor cn cm) fun X _ w hw => ?_
    rw [hvn X w hw, hvm X w hw, hsum X]
    cases cn <;> cases cm <;> cases lsum (srcLab P) X Rn <;> rfl
  · refine hM.not_twin h hm hcm (xor cm cn) fun X _ w hw => ?_
    rw [hvn X w hw, hvm X w hw, hsum X]
    cases cn <;> cases cm <;> cases lsum (srcLab P) X Rn <;> rfl

/-- The result of exposing the stored arguments `args` of the node `k`: a valid plan, no more
expensive, computing what the old plan computed, in which the images of `args` are sources and
all nodes outside a set `T` of nodes below `k` are kept, up to the renumbering `pos`. -/
def Exposure (P Q : Plan ι) (pos : ℕ → ℕ) (k : ℕ) (args : List ℕ) : Prop :=
  Q.Valid ∧ Q.price ≤ P.price ∧ Q.nPriv ≤ P.nPriv ∧
  (∀ (E : System ι) (φ : (ι → Bool) → Bool), P.Computes E φ → Q.Computes E φ) ∧
  (∀ a ∈ args, IsSrc Q (pos a)) ∧ Q.out = P.out.mapRef pos ∧ (∀ j < P.len, pos j < Q.len) ∧
  (∀ i < P.len, ∀ j < P.len, pos i = pos j → i = j) ∧
  ∃ T : Finset ℕ, (∀ j ∈ T, j < k) ∧
    ∀ j < P.len, j ∉ T → Q.node (pos j) = (P.node j).mapLit (Lit.mapRef pos)

theorem Lit.mapRef_id (l : Lit) : l.mapRef id = l := by cases l <;> rfl

theorem Instr.mapLit_id (I : Instr ι) : I.mapLit (Lit.mapRef id) = I := by
  cases I <;> simp [Instr.mapLit, Lit.mapRef_id]

/-- Nothing to expose. -/
theorem Exposure.refl (hP : P.Valid) (k : ℕ) (args : List ℕ) (hargs : ∀ a ∈ args, IsSrc P a) :
    Exposure P P id k args :=
  ⟨hP, le_rfl, le_rfl, fun _ _ h => h, hargs, (Lit.mapRef_id _).symm, fun j hj => hj,
    fun _ _ _ _ h => h, ∅, by simp, fun j _ _ => (Instr.mapLit_id _).symm⟩

/-- The trees below the stored arguments give the data of the rewrite for one argument; the
second argument `a` is either the root itself or a source that stays a source. -/
theorem expose_arg (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false)
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j)
    {p : ℕ} (hpk : p < k) (hpl : (P.node p).isLit = false) (hpg : ¬ IsSrc P p)
    {a : ℕ} (hA : a = p ∨ (IsSrc P a ∧ a < P.len)) :
    ∃ Q pos, Exposure P Q pos k [p, a] := by
  obtain ⟨L, I, hT⟩ := trees_below_chosen hM hz hnr hk hs hmin p hpk hpl
  obtain ⟨R, c, hRnd, hRpar, hRsum, hRne, hval⟩ := tree_data hM hT hpg (lt_trans hpk hk)
  have hleaf := XTree.leaf_le hM.1 (lt_trans hpk hk) hT.1
  have hle := XTree.interior_le hM.1 hT.1 (lt_trans hpk hk)
  have hprop := XTree.leaf_prop hT.1
  have hcost : 0 < (P.node p).cost := by
    obtain ⟨⟨op, p', q, s', t, hn, _⟩, _⟩ := hT.2.2.1 p (hT.root_mem hpg)
    rw [hn]; simp [Instr.cost]
  have hu : ∃ u ∈ R, u ≠ a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil R hRne
    rcases hA with rfl | ⟨hAs, hAl⟩
    · exact hpg (hcon u0 hu0 ▸ hprop u0 (reduced_mem hRpar hu0))
    · have hperm : R.Perm [a] := (List.perm_ext_iff_of_nodup hRnd (List.nodup_singleton a)).2
        fun z => ⟨fun h => by simp [hcon z h], fun h => by
          rw [List.mem_singleton.1 h]; exact hcon u0 hu0 ▸ hu0⟩
      have hpa : p ≠ a := fun e => hpg (e ▸ hAs)
      have hid : ∀ (X : ι → Bool) (w : ℕ → Bool), P.Holds X w →
          w p = xor c ((srcLab P a).bit X) := by
        intro X w hw
        rw [hval X w hw, lsum_perm (srcLab P) X hperm]
        simp [lsum]
      have hwa : ∀ (X : ι → Bool) (w : ℕ → Bool), P.Holds X w → w a = (srcLab P a).bit X :=
        fun X w hw => srcLab_spec hAs hw hAl
      rcases lt_or_gt_of_ne hpa with h | h
      · refine hM.not_twin h hAl (by obtain ⟨b, hb⟩ := hAs; rw [hb]; simp [Instr.cost]) c
          fun X _ w hw => ?_
        rw [hwa X w hw, hid X w hw]
        cases c <;> cases (srcLab P a).bit X <;> rfl
      · refine hM.not_twin h (lt_trans hpk hk) hcost c fun X _ w hw => ?_
        rw [hwa X w hw, hid X w hw]
        cases c <;> cases (srcLab P a).bit X <;> rfl
  obtain ⟨u, hu, hua⟩ := hu
  obtain ⟨A, c', hRec⟩ := Recover.of_tree hM.1 hT.1 (lt_trans hpk hk) hpg hT.2.1 hT.2.2.2.1
    (fun d hd _ hi => (hT.2.2.1 d hd).2.2 d hi rfl) hRnd hRpar hRsum hu
  obtain ⟨Q, pos, hv, hpr, hnp, hroot, hplain, hout, hlt, hinj, hc⟩ := expose_one hM.1.good hRec
  have hTmem : ∀ j, j ∈ insert p (insert u (I.toFinset.erase p)) →
      j = p ∨ j = u ∨ (j ∈ I ∧ j ≠ p) := by
    intro j hj
    simp only [mem_insert] at hj
    rcases hj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨List.mem_toFinset.1 (mem_of_mem_erase h), ne_of_mem_erase h⟩)
  refine ⟨Q, pos, hv, hpr, hnp, hc, ?_, hout, hlt, hinj, ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨A, hroot⟩
    · rcases hA with rfl | ⟨hAs, hAl⟩
      · exact ⟨A, hroot⟩
      · obtain ⟨b', hb'⟩ := hAs
        have hap : b ≠ p := fun e => hpg (e ▸ ⟨b', hb'⟩)
        have hnD : b ∉ I.toFinset.erase p := fun h => by
          obtain ⟨op, x, y, hg⟩ := XTree.internal_gate hT.1 b (List.mem_toFinset.1 (mem_of_mem_erase h))
          rw [hb'] at hg; cases hg
        have := hplain b hAl hap hnD (Ne.symm hua)
        exact ⟨b', by rw [this, hb']; rfl⟩
  · refine ⟨insert p (insert u (I.toFinset.erase p)), ?_, ?_⟩
    · intro j hj
      rcases hTmem j hj with rfl | rfl | ⟨hjI, _⟩
      · exact hpk
      · exact lt_of_le_of_lt (hleaf _ (reduced_mem hRpar hu)) hpk
      · exact lt_of_le_of_lt (hle j hjI) hpk
    · intro j hj hjT
      simp only [mem_insert, not_or] at hjT
      exact hplain j hj hjT.1 hjT.2.2 hjT.2.1

theorem Exposure.args_iff {P Q : Plan ι} {pos : ℕ → ℕ} {k : ℕ} {args args' : List ℕ}
    (h : Exposure P Q pos k args) (hm : ∀ a, a ∈ args' → a ∈ args) :
    Exposure P Q pos k args' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, fun a ha => h5 a (hm a ha), h6, h7, h8, h9⟩

/-- Two gate arguments of the chosen gate, with `u₁` an odd leaf of the first tree that is not
an odd leaf of the second. -/
theorem expose_pair_aux (hM : Minimal E φ P) {k : ℕ} (hk : k < P.len) {p q : ℕ} (hpk : p < k)
    (hqk : q < k) (hpg : ¬ IsSrc P p) (hqg : ¬ IsSrc P q) (hpq : p ≠ q)
    (hkp : (P.node k).Uses p) (hkq : (P.node k).Uses q)
    {L₁ I₁ L₂ I₂ : List ℕ} (hT₁ : TreeInv P p L₁ I₁) (hT₂ : TreeInv P q L₂ I₂)
    {R₁ R₂ : List ℕ} (hn₁ : R₁.Nodup) (hp₁ : ∀ z, z ∈ R₁ ↔ ¬ Even (L₁.count z))
    (hs₁ : ∀ X, lsum (srcLab P) X R₁ = lsum (srcLab P) X L₁)
    (hn₂ : R₂.Nodup) (hp₂ : ∀ z, z ∈ R₂ ↔ ¬ Even (L₂.count z))
    (hs₂ : ∀ X, lsum (srcLab P) X R₂ = lsum (srcLab P) X L₂)
    {u₁ u₂ : ℕ} (hu₁ : u₁ ∈ R₁) (hu₁n : u₁ ∉ R₂) (hu₂ : u₂ ∈ R₂) :
    ∃ Q pos, Exposure P Q pos k [p, q] := by
  have hpl : p < P.len := lt_trans hpk hk
  have hql : q < P.len := lt_trans hqk hk
  obtain ⟨A₁, c₁, h₁⟩ := Recover.of_tree hM.1 hT₁.1 hpl hpg hT₁.2.1 hT₁.2.2.2.1
    (fun d hd _ hi => (hT₁.2.2.1 d hd).2.2 d hi rfl) hn₁ hp₁ hs₁ hu₁
  obtain ⟨A₂, c₂, h₂⟩ := Recover.of_tree hM.1 hT₂.1 hql hqg hT₂.2.1 hT₂.2.2.2.1
    (fun d hd _ hi => (hT₂.2.2.1 d hd).2.2 d hi rfl) hn₂ hp₂ hs₂ hu₂
  have hprop₁ := XTree.leaf_prop hT₁.1
  have hprop₂ := XTree.leaf_prop hT₂.1
  have hleaf₁ := XTree.leaf_le hM.1 hpl hT₁.1
  have hleaf₂ := XTree.leaf_le hM.1 hql hT₂.1
  have hle₁ := XTree.interior_le hM.1 hT₁.1 hpl
  have hle₂ := XTree.interior_le hM.1 hT₂.1 hql
  have hd₁₂ := treeInv_disjoint hM.1 hk hpq hkp hkq hpk hqk hT₁ hT₂
  have hd₂₁ := treeInv_disjoint hM.1 hk (Ne.symm hpq) hkq hkp hqk hpk hT₂ hT₁
  have hnsrc : ∀ {I : List ℕ} {m : ℕ} {L : List ℕ}, XTree P (IsSrc P) m L I → ∀ d ∈ I,
      ¬ IsSrc P d := by
    intro I m L hT d hd ⟨a, ha⟩
    obtain ⟨op, x, y, hg⟩ := XTree.internal_gate hT d hd
    rw [ha] at hg; cases hg
  obtain ⟨Q, pos, hv, hpr, hnp, hr₁, hr₂, hplain, hout, hlt, hinj, hc⟩ :=
    expose_two hM.1.good h₂ h₁
      (fun z hz => hprop₁ z (reduced_mem hp₁ (List.mem_of_mem_erase hz)))
      (fun z hz => hprop₂ z (reduced_mem hp₂ (List.mem_of_mem_erase hz)))
      (hprop₁ u₁ (reduced_mem hp₁ hu₁)) (hprop₂ u₂ (reduced_mem hp₂ hu₂)) hpg hqg
      (fun d hd => hnsrc hT₁.1 d (List.mem_toFinset.1 (mem_of_mem_erase hd)))
      (fun d hd => hnsrc hT₂.1 d (List.mem_toFinset.1 (mem_of_mem_erase hd)))
      (fun d hd hd' => hd₁₂ d (List.mem_toFinset.1 (mem_of_mem_erase hd))
        (List.mem_toFinset.1 (mem_of_mem_erase hd')))
      (fun h => hd₁₂ p (hT₁.root_mem hpg) (List.mem_toFinset.1 (mem_of_mem_erase h)))
      (fun h => hd₂₁ q (hT₂.root_mem hqg) (List.mem_toFinset.1 (mem_of_mem_erase h)))
      hpq (fun h => hu₁n (List.mem_of_mem_erase h))
      (fun h => hu₁n (h ▸ hu₂))
  refine ⟨Q, pos, hv, hpr, hnp, hc, ?_, hout, hlt, hinj, ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨A₁, hr₁⟩
    · exact ⟨A₂, hr₂⟩
  · refine ⟨insert p (insert u₁ (I₁.toFinset.erase p)) ∪
      insert q (insert u₂ (I₂.toFinset.erase q)), ?_, ?_⟩
    · intro j hj
      simp only [mem_union, mem_insert] at hj
      rcases hj with (rfl | rfl | hj) | (rfl | rfl | hj)
      · exact hpk
      · exact lt_of_le_of_lt (hleaf₁ _ (reduced_mem hp₁ hu₁)) hpk
      · exact lt_of_le_of_lt (hle₁ j (List.mem_toFinset.1 (mem_of_mem_erase hj))) hpk
      · exact hqk
      · exact lt_of_le_of_lt (hleaf₂ _ (reduced_mem hp₂ hu₂)) hqk
      · exact lt_of_le_of_lt (hle₂ j (List.mem_toFinset.1 (mem_of_mem_erase hj))) hqk
    · intro j hj hjT
      simp only [mem_union, mem_insert, not_or] at hjT
      exact hplain j hj hjT.1.1 hjT.2.1 hjT.1.2.2 hjT.2.2.2 hjT.1.2.1 hjT.2.2.1


/-- Both arguments of the chosen gate are gates: expose both. -/
theorem expose_pair (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false)
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j)
    {p q : ℕ} (hpk : p < k) (hqk : q < k) (hpg : ¬ IsSrc P p) (hqg : ¬ IsSrc P q)
    (hpq : p ≠ q) (hkp : (P.node k).Uses p) (hkq : (P.node k).Uses q) :
    ∃ Q pos, Exposure P Q pos k [p, q] := by
  have hpl : p < P.len := lt_trans hpk hk
  have hql : q < P.len := lt_trans hqk hk
  obtain ⟨L₁, I₁, hT₁⟩ := trees_below_chosen hM hz hnr hk hs hmin p hpk (hnr k hk p hkp)
  obtain ⟨L₂, I₂, hT₂⟩ := trees_below_chosen hM hz hnr hk hs hmin q hqk (hnr k hk q hkq)
  obtain ⟨R₁, c₁, hn₁, hp₁, hs₁, hne₁, hv₁⟩ := tree_data hM hT₁ hpg hpl
  obtain ⟨R₂, c₂, hn₂, hp₂, hs₂, hne₂, hv₂⟩ := tree_data hM hT₂ hqg hql
  have hcost : ∀ {m L I}, TreeInv P m L I → ¬ IsSrc P m → 0 < (P.node m).cost := by
    intro m L I hT hg
    obtain ⟨⟨op, p', q', s', t, hn, _⟩, _⟩ := hT.2.2.1 m (hT.root_mem hg)
    rw [hn]; simp [Instr.cost]
  rcases trees_differ hM hpq hpl hql hn₁ hn₂ hv₁ hv₂ (hcost hT₁ hpg) (hcost hT₂ hqg) with
    ⟨u, hu, hun⟩ | ⟨u, hu, hun⟩
  · obtain ⟨u₂, hu₂⟩ := List.exists_mem_of_ne_nil R₂ hne₂
    exact expose_pair_aux hM hk hpk hqk hpg hqg hpq hkp hkq hT₁ hT₂ hn₁ hp₁ hs₁ hn₂ hp₂ hs₂
      hu hun hu₂
  · obtain ⟨u₂, hu₂⟩ := List.exists_mem_of_ne_nil R₁ hne₁
    obtain ⟨Q, pos, h⟩ := expose_pair_aux hM hk hqk hpk hqg hpg (Ne.symm hpq) hkq hkp hT₂ hT₁
      hn₂ hp₂ hs₂ hn₁ hp₁ hs₁ hu hun hu₂
    exact ⟨Q, pos, h.args_iff fun a ha => by simp at ha ⊢; tauto⟩


end bridge

end DenseMcsp
