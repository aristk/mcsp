/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeTwo

set_option linter.unusedSectionVars false

/-!
# Trees below the chosen gate (tenth part of `expose`)

All gates before the chosen one are single-use ordinary XOR gates. Such a gate has exactly one
reader and is not the output. This file shows that under every stored argument of the chosen
gate there is a tree in the sense of `XTree`, whose interior nodes are pairwise distinct and are
read only inside the tree.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The node `d` has at most one reader. -/
def AtMostOneReader (P : Plan ι) (d : ℕ) : Prop :=
  ∀ j₁ < P.len, ∀ j₂ < P.len, (P.node j₁).Uses d → (P.node j₂).Uses d → j₁ = j₂

/-- A single-use ordinary XOR gate with two distinct stored arguments. -/
def SingleXor (P : Plan ι) (d : ℕ) : Prop :=
  (∃ (op : Research.B2.Gate) (p q : ℕ) (s t : Bool),
    P.node d = .gate op (.ref p s) (.ref q t) ∧ XorOp op ∧ p ≠ q) ∧
  AtMostOneReader P d ∧ ∀ i, P.out.IsRef i → i ≠ d

/-- The invariant of the trees built below the chosen gate. -/
def TreeInv (P : Plan ι) (m : ℕ) (L I : List ℕ) : Prop :=
  XTree P (IsSrc P) m L I ∧ I.Nodup ∧ (∀ d ∈ I, SingleXor P d) ∧
  (∀ d ∈ I, d ≠ m → ∀ j < P.len, (P.node j).Uses d → j ∈ I) ∧
  (∀ d ∈ I, d ≠ m → ∃ j ∈ I, (P.node j).Uses d)

theorem treeInv_disjoint {P : Plan ι} (hP : P.Valid) {m a b : ℕ} {La Lb Ia Ib : List ℕ}
    (hm : m < P.len) (hab : a ≠ b) (hma : (P.node m).Uses a) (hmb : (P.node m).Uses b)
    (ham : a < m) (hbm : b < m)
    (hA : TreeInv P a La Ia) (hB : TreeInv P b Lb Ib) : ∀ d, d ∈ Ia → d ∉ Ib := by
  classical
  intro d0 hd0a hd0b
  have hleA := XTree.interior_le hP hA.1 (by omega)
  have hleB := XTree.interior_le hP hB.1 (by omega)
  let S : Finset ℕ := Ia.toFinset ∩ Ib.toFinset
  have hS : S.Nonempty := ⟨d0, by simp [S, hd0a, hd0b]⟩
  obtain ⟨d, hdS, hmax⟩ := S.exists_max_image id hS
  have hda : d ∈ Ia := by have := (Finset.mem_inter.1 hdS).1; simpa using this
  have hdb : d ∈ Ib := by have := (Finset.mem_inter.1 hdS).2; simpa using this
  have hdlt : d < m := lt_of_le_of_lt (hleA d hda) ham
  have hsd := hA.2.2.1 d hda
  have hmem_m : m ∉ Ia := fun h => by have := hleA m h; omega
  have hmem_m' : m ∉ Ib := fun h => by have := hleB m h; omega
  by_cases hda' : d = a
  · -- `a` is also an interior node of the `b` tree, hence has a reader there
    subst hda'
    have hdb' : d ≠ b := hab
    obtain ⟨j, hj, hju⟩ := hB.2.2.2.2 d hdb hdb'
    have hjl : j < P.len := lt_of_le_of_lt (hleB j hj) (by omega)
    have := hsd.2.1 j hjl m hm hju hma
    exact hmem_m' (this ▸ hj)
  by_cases hdb' : d = b
  · subst hdb'
    obtain ⟨j, hj, hju⟩ := hA.2.2.2.2 d hda hda'
    have hjl : j < P.len := lt_of_le_of_lt (hleA j hj) (by omega)
    have := hsd.2.1 j hjl m hm hju hmb
    exact hmem_m (this ▸ hj)
  · obtain ⟨j₁, hj₁, hu₁⟩ := hA.2.2.2.2 d hda hda'
    obtain ⟨j₂, hj₂, hu₂⟩ := hB.2.2.2.2 d hdb hdb'
    have hl₁ : j₁ < P.len := lt_of_le_of_lt (hleA j₁ hj₁) (by omega)
    have hl₂ : j₂ < P.len := lt_of_le_of_lt (hleB j₂ hj₂) (by omega)
    have heq := hsd.2.1 j₁ hl₁ j₂ hl₂ hu₁ hu₂
    subst heq
    have hjS : j₁ ∈ S := by simp [S, hj₁, hj₂]
    have hle := hmax j₁ hjS
    have hlt : d < j₁ := Instr.lt_of_uses (hP.1 j₁ hl₁) hu₁
    simp only [id] at hle
    omega

/-- Under every node before `k` there is a tree. -/
theorem exists_tree {P : Plan ι} (hP : P.Valid) {k : ℕ}
    (hk : ∀ j < k, (P.node j).isLit = false → IsSrc P j ∨ SingleXor P j) (hkl : k ≤ P.len)
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false) :
    ∀ m < k, (P.node m).isLit = false → ∃ L I, TreeInv P m L I := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmk hnl
    have hml : m < P.len := lt_of_lt_of_le hmk hkl
    rcases hk m hmk hnl with hs | hs
    · exact ⟨[m], [], XTree.leaf hs, List.nodup_nil, by simp, by simp, by simp⟩
    · obtain ⟨⟨op, p, q, s, t, hn, hx, hpq⟩, h1, h2⟩ := hs
      have hB := hP.1 m hml
      rw [hn] at hB
      have hpm : p < m := hB.1
      have hqm : q < m := hB.2
      have hmp : (P.node m).Uses p := by rw [hn]; exact Or.inl rfl
      have hmq : (P.node m).Uses q := by rw [hn]; exact Or.inr rfl
      obtain ⟨Lp, Ip, hp⟩ := ih p hpm (by omega) (hnr m hml p hmp)
      obtain ⟨Lq, Iq, hq⟩ := ih q hqm (by omega) (hnr m hml q hmq)
      have hdis := treeInv_disjoint hP hml hpq hmp hmq hpm hqm hp hq
      have hlep := XTree.interior_le hP hp.1 (by omega)
      have hleq := XTree.interior_le hP hq.1 (by omega)
      refine ⟨Lp ++ Lq, m :: (Ip ++ Iq), XTree.node hn hx hp.1 hq.1, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hp.2.1, hq.2.1, ?_⟩⟩
        · intro hm'
          rcases List.mem_append.1 hm' with h | h
          · have := hlep m h; omega
          · have := hleq m h; omega
        · intro x hx1 y hy1 hxy
          subst hxy
          exact hdis x hx1 hy1
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨⟨op, p, q, s, t, hn, hx, hpq⟩, h1, h2⟩
        · rcases List.mem_append.1 hd with h | h
          · exact hp.2.2.1 d h
          · exact hq.2.2.1 d h
      · intro d hd hdm j hj hju
        rcases List.mem_cons.1 hd with h | hd
        · exact absurd h hdm
        · rcases List.mem_append.1 hd with h | h
          · by_cases hdp : d = p
            · subst hdp
              have hsp := hp.2.2.1 d h
              have := hsp.2.1 j hj m hml hju hmp
              exact this ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hp.2.2.2.1 d h hdp j hj hju))
          · by_cases hdq : d = q
            · subst hdq
              have hsq := hq.2.2.1 d h
              have := hsq.2.1 j hj m hml hju hmq
              exact this ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hq.2.2.2.1 d h hdq j hj hju))
      · intro d hd hdm
        rcases List.mem_cons.1 hd with h | hd
        · exact absurd h hdm
        · rcases List.mem_append.1 hd with h | h
          · by_cases hdp : d = p
            · subst hdp; exact ⟨m, List.mem_cons_self, hmp⟩
            · obtain ⟨j, hj, hju⟩ := hp.2.2.2.2 d h hdp
              exact ⟨j, List.mem_cons_of_mem _ (List.mem_append_left _ hj), hju⟩
          · by_cases hdq : d = q
            · subst hdq; exact ⟨m, List.mem_cons_self, hmq⟩
            · obtain ⟨j, hj, hju⟩ := hq.2.2.2.2 d h hdq
              exact ⟨j, List.mem_cons_of_mem _ (List.mem_append_right _ hj), hju⟩

end DenseMcsp
