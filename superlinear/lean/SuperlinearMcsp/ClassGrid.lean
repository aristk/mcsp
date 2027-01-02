/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassDictionary

/-!
# Regrouping both lists without moving the filler or changing its count
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open scoped Classical

variable {h a d r w F n D b q N : ℕ}

def wordIndex (e : Split h a d) (w : ℕ) :
    Fin (2^h*w) ≃ Fin (2^a*(2^d*w)) :=
  let g := e.trans ((Equiv.refl _).prodCongr (Shallow.code d))
  (finProdFinEquiv.symm.trans (g.prodCongr (Equiv.refl _))).trans
    ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr finProdFinEquiv).trans
      finProdFinEquiv))

def reindex (e : Split h a d) (w : ℕ) :
    Fin (2^h*w+2^h*w) ≃ Fin (2^a*(2^d*w)+2^a*(2^d*w)) :=
  (finSumFinEquiv.symm.trans ((wordIndex e w).sumCongr (wordIndex e w))).trans finSumFinEquiv

private theorem index_eq (e : Split h a d) (i : Fin (2^h)) (j : Fin w) :
    wordIndex e w (finProdFinEquiv (i,j)) =
      finProdFinEquiv ((e i).1,finProdFinEquiv (Shallow.code d (e i).2,j)) := by
  simp only [wordIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem translate (e : Split h a d)
    (x : Bits (2^a*(2^d*w)+2^a*(2^d*w))) (hx : Permuted (2^a) (2^d*w) x) :
    ∃ π : Equiv.Perm (Fin (2^a)), ∀ (i : Fin (2^h)) (j : Fin w),
      (x ∘ reindex e w) (Fin.castAdd (2^h*w) (finProdFinEquiv (i,j))) =
      (x ∘ reindex e w) (Fin.natAdd (2^h*w) (finProdFinEquiv (perm e π i,j))) := by
  obtain ⟨π,hπ⟩ := hx
  refine ⟨π,fun i j ↦ ?_⟩
  rw [← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
  simp only [Function.comp_apply,reindex,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,index_eq,perm_apply]
  rw [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  exact hπ _ _

/-- Only the class permutation must be realizable. Every resulting table
also belongs to the original family of permuted lists. -/
theorem regroup (e : Split h a d) {cost : ℕ} (hn : h+r = n)
    (hc : 2^h*w+F+2^h*w ≤ 2^n)
    (hs : ∀ (π : Equiv.Perm (Fin (2^a)))
      (data : Fin (ColumnLayout.columns (2^h) w F) → Fin (2^h) → Bool),
      small (lookup r (w := w) (F := F) (perm e π) data) D cost) :
    ∃ idx : Fin (2^n) ≃ Bits n, ∀ (f : Bits F) (x : Bits (2^a*(2^d*w)+2^a*(2^d*w))),
      let X := table idx (2^h*w) f (x ∘ reindex e w)
      ZeroAfter (2^h*w+2^h*w+F) X ∧
        (Permuted (2^a) (2^d*w) x → small X D cost ∧ Lists (2^h) w F X) := by
  subst n
  rw [pow_add] at hc ⊢
  let g := grid h r
  have room : ColumnLayout.Capacity (2^h) (2^r) w F := hc
  let idx := (g.trans (ColumnLayout.equiv (Nat.two_pow_pos _) room)).symm
  refine ⟨idx,?_⟩
  intro f x X
  constructor
  · intro y hy
    rw [code_grid] at hy
    have ht : 2^h*w+F+2^h*w ≤ (idx.symm y).val :=
      raw_suffix (g y).1 (g y).2.val hy
    simpa only [X,Equiv.apply_symm_apply] using
      suffix idx f (x ∘ reindex e w) (idx.symm y) ht
  intro hp
  obtain ⟨π,hπ⟩ := translate e x hp
  have he : X = lookup r (w := w) (F := F) (perm e π)
      (ColumnLayout.column f (x ∘ reindex e w)) := by
    funext y
    exact ColumnLayout.read_pin (Nat.two_pow_pos _) room f _ (perm e π) hπ (g y).1 (g y).2
  rw [he]
  exact ⟨hs π _,lists_lookup _ _ _⟩

end SuperlinearMcsp.RowClass
