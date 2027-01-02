/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassRead
import SuperlinearMcsp.ClassIndicators

/-!
# Total size and depth of one bank of shared column groups
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open ColumnLayout (address redirect columns)
open scoped Classical

variable {h a d r w F A B L U t v s b : ℕ}

def bankCost (a A B t v : ℕ) :=
  (A+B)*2^v*2^(t+6) + 2^a*(A+B)

theorem Book.compute (C : Book h a d r) (π : Equiv.Perm (Fin (2^a)))
    (data : Fin (columns (2^h) w F) → Fin (2^h) → Bool)
    (hi : Intervals (fun f ↦ (f,0) ∈ pins (h+r)) (column h r) t)
    (ht : t ≤ r) (hl : 0 < L) (hl' : L ≤ 2^t) (hu : 0 < U) (hu' : U ≤ 2^t)
    (hy : w ≤ A*L) (hf : F / 2^h + 1 ≤ B*U)
    (hL : (2^d+1)*L ≤ v) (hU : 2^d*U ≤ v) (hs : A+B ≤ 2^s) :
    ∃ G : Fin (2^a) → Table (h+r),
      Bank (family G (t+s+6) ∪ pins (h+r)) (bankCost a A B t v) ∧
        ∀ x, G (C.owner π w x) x = lookup r (w := w) (F := F) (perm C.rows π) data x := by
  let Y : Choice d L U A B → Table (h+r) := C.output w
  let Z := family Y (t+6) ∪ pins (h+r)
  have he (i) : Make (pins (h+r)) (Y i) (t+6) (2^(t+6)) :=
    (C.output_ready hi ht hl hl' hu hu' w i).make
  have hz : Bank Z ((A+B)*2^v*2^(t+6)) := by
    refine ((Bank.start (h+r)).many Y he).weaken (Set.Subset.refl _) ?_
    rw [zero_add]
    exact Nat.mul_le_mul_right _ (choice_card hL hU)
  choose ch hch using fun i ↦ C.choices π data i hl hu hy hf
  let G := fun i x ↦ decide (∃ j, Y (ch i j) x = true)
  have mk (i : Fin (2^a)) : Make Z (G i) (t+s+6) (A+B) := by
    have hu (j) : Make Z (Y (ch i j)) (t+6) 0 :=
      Make.input (Or.inl (mem_family _ _ _))
    exact (Make.any_of_card _ (by simpa using hs : Fintype.card (Fin A ⊕ Fin B) ≤ 2^s)
      hu).mono (by omega) (by simp)
  have hh := hz.many G mk
  refine ⟨G,hh.weaken (Set.union_subset_union_right _ Set.subset_union_right)
    (by simp [bankCost]),?_⟩
  intro x
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hch _ x rfl))

def cost (a A B t v : ℕ) := bankCost a A B t v + 2^(t+4) + 9*2^a

theorem assemble (π : Equiv.Perm (Fin (2^(dictionarySize d+b))))
    (data : Fin (columns (2^(height d b)) w F) → Fin (2^(height d b)) → Bool)
    (hi : Intervals (fun f ↦ (f,0) ∈ pins (height d b+r)) (column (height d b) r) t)
    (ht : t ≤ r) (hl : 0 < L) (hl' : L ≤ 2^t) (hu : 0 < U) (hu' : U ≤ 2^t)
    (hy : w ≤ A*L) (hf : F / 2^(height d b) + 1 ≤ B*U)
    (hL : (2^d+1)*L ≤ v) (hU : 2^d*U ≤ v) (hs : A+B ≤ 2^s)
    (hs' : 1 ≤ s) (hd : 1 ≤ d) (hr : 2*d+1+2^d ≤ t+s)
    (hb : 2*(t+s)+4 ≤ b) (hb' : b ≤ 2^(t+s)) :
    small (lookup r (w := w) (F := F) (perm (split d b) π) data)
      (t+s+7+(dictionarySize d+b)) (cost (dictionarySize d+b) A B t v) := by
  let h := height d b
  let C := book d b r
  let a := dictionarySize d+b
  obtain ⟨G,hG,hread⟩ := C.compute π data hi ht hl hl' hu hu' hy hf hL hU hs
  let flag := fun x ↦ decide (redirect w (column h r x))
  let Z := insert (flag,t+4) (family G (t+s+6) ∪ pins (h+r))
  let Z' := family (indexBit d b r) (t+s+2) ∪ Z
  have ready : Ready (fun f ↦ (f,0) ∈ pins (h+r)) flag (t+4) := hi w (w+w)
  have hz : Bank Z (bankCost a A B t v + 2^(t+4)) :=
    ready.make Set.subset_union_right hG
  have hz' := indicators hz
    (Set.subset_union_right.trans (Set.subset_insert _ _)) hd hr hb hb'
  have hf' : Make Z' flag (t+s-1+4) 0 :=
    (Make.input (show (flag,t+4) ∈ Z' from Or.inr (Set.mem_insert _ _))).mono (by omega) le_rfl
  have hidx (i : Fin (2^a)) : Make Z'
      (fun x ↦ decide ((place d b r x).1 = i)) (t+s-1+4) 0 :=
    (Make.input (show (indexBit d b r i,t+s+2) ∈ Z' from Or.inl (mem_family _ _ _))).mono
      (by omega) le_rfl
  have hd' (i) : (G i,t+s-1+7) ∈ Z' :=
    by
      rw [show t+s-1+7 = t+s+6 by omega]
      exact Or.inr (Set.mem_insert_of_mem _ (Or.inl (mem_family _ _ _)))
  obtain ⟨D,hD,hdep,hcost⟩ := hz'.read_selected π (fun x ↦ (place d b r x).1) flag G
    hf' hidx hd'
  rw [show t+s-1+8 = t+s+7 by omega] at hdep
  refine ⟨D,?_,hdep,?_⟩
  · rw [hD]
    funext x
    refine Eq.trans ?_ (hread x)
    simp only [flag,Book.owner,decide_eq_true_eq]
    rfl
  · change D.cost ≤ cost a A B t v
    unfold cost
    change D.cost ≤ bankCost a A B t v + 2^(t+4) + 4*2^a + 5*2^a at hcost
    omega

end SuperlinearMcsp.RowClass
