/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RowScan
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Flags and compacted requests

The argument uses only the guarantee of deterministic compaction. It
does not depend on the order in which the occupied slots are filled.
The additional address flags are forced by the requests, even when
several of them ask for the same row.
-/

noncomputable section

namespace SuperlinearMcsp.LookupRows

open Finset Slot
open scoped Classical

variable {m q b : ℕ}

abbrev Places (m q : ℕ) := Fin q → Option (Fin m)
abbrev Collector (m q : ℕ) := Finset (Fin m) → Places m q

structure Collects (b : ℕ) (p : Collector m q) : Prop where
  covers : ∀ s, s.card ≤ b → ∀ i, (∃ j, p s j = some i) ↔ i ∈ s
  once : ∀ s, s.card ≤ b → ∀ j k i, p s j = some i → p s k = some i → j = k

def inOrder (m q : ℕ) : Collector m q :=
  fun s j ↦ if h : j.val < s.card then some (s.orderEmbOfFin rfl ⟨j.val,h⟩) else none

/-- An extensional example. The gate bound for compaction is separate. -/
theorem collects_inOrder (m : ℕ) (h : b ≤ q) : Collects b (inOrder m q) := by
  constructor
  · intro s hs i
    constructor
    · rintro ⟨j,hj⟩
      unfold inOrder at hj
      split at hj
      · exact Option.some.inj hj ▸ s.orderEmbOfFin_mem rfl _
      · contradiction
    · intro hi
      let l := (s.orderIsoOfFin rfl).symm ⟨i,hi⟩
      let j : Fin q := ⟨l.val,lt_of_lt_of_le l.isLt (hs.trans h)⟩
      refine ⟨j,?_⟩
      rw [inOrder,dite_eq_left (show j.val < s.card from l.isLt)]
      exact congrArg some (congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i,hi⟩))
  · intro s _ j k i hj hk
    unfold inOrder at hj hk
    split at hj <;> try contradiction
    split at hk <;> try contradiction
    exact Fin.ext (congrArg (fun z : Fin s.card ↦ z.val) ((s.orderEmbOfFin rfl).injective
      ((Option.some.inj hj).trans (Option.some.inj hk).symm)))

def request (d : Fin m → Fin m) : Option (Fin m) → Slot m
  | none => blank
  | some i => ask (d i)

def entry : Option (Fin m) → Slot m
  | none => blank
  | some i => table i

def halves (q : ℕ) : Fin q ⊕ Fin q ≃ Fin (q+q) := finSumFinEquiv

def slots (d : Fin m → Fin m) (r t : Places m q) (i : Fin (q+q)) : Slot m :=
  Sum.elim (request d ∘ r) (entry ∘ t) ((halves q).symm i)

variable {d : Fin m → Fin m} {p : Collector m q} {J T : Finset (Fin m)}

theorem rows_mem (r t : Places m q) (a : Fin m) :
    (∃ i, slots d r t i = table a) ↔ ∃ j, t j = some a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := (halves q).surjective i
    rcases j with j | j
    · cases h : r j <;> simp [slots,h,request] at hi
    · exact ⟨j,by cases h : t j <;> simp [slots,h,entry] at hi ⊢; exact hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨(halves q) (.inr j),by simp [slots,hj,entry]⟩

theorem asks_mem (r t : Places m q) (a : Fin m) :
    (∃ i, slots d r t i = ask a) ↔ ∃ j i, r j = some i ∧ d i = a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := (halves q).surjective i
    rcases j with j | j
    · cases h : r j with
      | none => simp [slots,h,request] at hi
      | some z => exact ⟨j,z,h,by simpa [slots,h,request] using hi⟩
    · cases h : t j <;> simp [slots,h,entry] at hi
  · rintro ⟨j,i,hj,rfl⟩
    exact ⟨(halves q) (.inl j),by simp [slots,hj,request]⟩

theorem row_origin (r t : Places m q) {i : Fin (q+q)} {a : Fin m}
    (hi : slots d r t i = table a) :
    ∃ j, i = (halves q) (.inr j) ∧ t j = some a := by
  obtain ⟨j,rfl⟩ := (halves q).surjective i
  rcases j with j | j
  · cases h : r j <;> simp [slots,h,request] at hi
  · exact ⟨j,rfl,by cases h : t j <;> simp [slots,h,entry] at hi ⊢; exact hi⟩

theorem Collects.unique (h : Collects b p) (hT : T.card ≤ b) (r : Places m q) :
    UniqueRows (slots d r (p T)) := by
  intro i j a hi hj
  obtain ⟨k,rfl,hk⟩ := row_origin _ _ hi
  obtain ⟨l,rfl,hl⟩ := row_origin _ _ hj
  rw [h.once T hT k l a hk hl]

theorem Collects.forced (h : Collects b p) (hJ : J.card ≤ b) (hT : T.card ≤ b) :
    Matched (slots d (p J) (p T)) ↔ T = J.image d := by
  have he (a : Fin m) : (∃ i, slots d (p J) (p T) i = ask a) ↔ a ∈ J.image d := by
    rw [asks_mem,mem_image]
    constructor
    · rintro ⟨j,i,hj,hi⟩
      exact ⟨i,(h.covers J hJ i).mp ⟨j,hj⟩,hi⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := (h.covers J hJ i).mpr hi
      exact ⟨j,i,hj,rfl⟩
  simp only [Matched,he,rows_mem,h.covers T hT, Finset.ext_iff]

end SuperlinearMcsp.LookupRows
