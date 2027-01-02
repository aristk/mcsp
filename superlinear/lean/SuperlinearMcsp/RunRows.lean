/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Padding
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Filling the front of a run and numbering the blanks
-/

noncomputable section

namespace SuperlinearMcsp.Padding

open Finset

variable {α : Type*} {n s : ℕ} {x y : Row n α} {m : Maps n}

theorem Links.same (h : Links x y m) : Same x y := by
  intro t _
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨m.a i,(h.1.back i).2⟩
  · rintro ⟨i,rfl⟩
    exact ⟨m.p i,(h.1 i).2⟩

theorem Links.once (h : Links x y m) (hx : Once x) : Once y := by
  intro i j he hn
  have he' := (h.1 i).2.trans (he.trans (h.1 j).2.symm)
  exact (h.1 i).1.symm.trans ((congrArg m.a (hx he' (by rwa [(h.1 i).2]))).trans (h.1 j).1)

def pad (u : Fin s → α) : Row (s+s) α :=
  (Sum.elim (fun j ↦ (u j : WithTop α)) (fun _ ↦ ⊤)) ∘ finSumFinEquiv.symm

theorem pad_once {u : Fin s → α} (hu : Function.Injective u) : Once (pad u) := by
  intro i j
  obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := s) (n := s)).surjective i
  obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := s) (n := s)).surjective j
  simp only [pad,Function.comp_apply, Equiv.symm_apply_apply]
  cases a <;> cases b <;> simp [hu.eq_iff]

theorem pad_mem (u : Fin s → α) (a : α) :
    (∃ i, pad u i = ↑a) ↔ ∃ j, u j = a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := s) (n := s)).surjective i
    simp only [pad, Function.comp_apply, Equiv.symm_apply_apply] at hi
    cases z with
    | inl j => exact ⟨j,by simpa using hi⟩
    | inr j => exact (WithTop.top_ne_coe hi).elim
  · rintro ⟨j,rfl⟩
    exact ⟨finSumFinEquiv (.inl j), by simp [pad]⟩

variable [LinearOrder α]

def fill (n : ℕ) (A : Finset α) : Row n α := fun i ↦
  if h : i.val < A.card then ↑(A.orderEmbOfFin rfl ⟨i.val,h⟩) else ⊤

theorem fill_order (n : ℕ) (A : Finset α) : Monotone (fill n A) := by
  intro i j hij
  unfold fill
  split
  · split
    · exact WithTop.coe_le_coe.mpr ((A.orderEmbOfFin rfl).monotone hij)
    · exact le_top
  · split
    · omega
    · exact le_rfl

theorem fill_once (n : ℕ) (A : Finset α) : Once (fill n A) := by
  intro i j he hn
  unfold fill at he
  split at he
  · split at he
    · exact Fin.ext (congrArg (fun z : Fin A.card ↦ z.val) ((A.orderEmbOfFin rfl).injective (WithTop.coe_inj.mp he)))
    · exact (WithTop.coe_ne_top he).elim
  · rename_i h
    simp [fill,h] at hn

theorem fill_mem {A : Finset α} (h : A.card ≤ n) (a : α) :
    (∃ i, fill n A i = ↑a) ↔ a ∈ A := by
  constructor
  · rintro ⟨i,hi⟩
    unfold fill at hi
    split at hi
    · exact (WithTop.coe_inj.mp hi) ▸ A.orderEmbOfFin_mem rfl _
    · exact (WithTop.top_ne_coe hi).elim
  · intro ha
    let j := (A.orderIsoOfFin rfl).symm ⟨a,ha⟩
    refine ⟨⟨j.val,j.isLt.trans_le h⟩,?_⟩
    rw [fill, dite_eq_left (show j.val < A.card from j.isLt)]
    exact congrArg (fun z : A ↦ (z.val : WithTop α))
      ((A.orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩)

end SuperlinearMcsp.Padding
