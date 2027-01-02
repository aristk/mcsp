/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ExactLookup
import SuperlinearMcsp.Subcalls

/-!
# Six forward and five backward field transfers

Each direction is padded to eight calls. Their conjunction, together
with the local checks, is the exact relation used in the lookup sum.
-/

noncomputable section

namespace SuperlinearMcsp.LookupRows

open Subcalls Stable Slot
open scoped Classical

variable {V : Type} [Zero V] {m n : ℕ}

abbrev Five (V : Type) := Fin 5 → V
abbrev Trace (m n : ℕ) (V : Type) := Transcript m n (Five V)

def field (a p : Fin n → Fin n) (x y : Fin n → Five V) (j : Fin 5) : Call (Fin n) V :=
  ⟨a,p,fun i ↦ x i j,fun i ↦ y i j⟩

def ahead (tag : Slot m ↪ V) (x : Fin n → Slot m) (B : Fin m → Five V) (z : Trace m n V)
    (j : Fin 8) : Call (Fin n) V :=
  if h : j.val < 5 then field z.1.a z.1.p (send B ∘ x) z.2.1 ⟨j.val,h⟩
  else if j.val = 5 then ⟨z.1.a,z.1.p,tag ∘ x,tag ∘ z.1.rows⟩ else pad _ 0

def back (z : Trace m n V) (j : Fin 8) : Call (Fin n) V :=
  if h : j.val < 5 then field z.1.p z.1.a (result z.1.rows z.2.1) z.2.2 ⟨j.val,h⟩
  else pad _ 0

def Forward (x : Fin n → Slot m) (B : Fin m → Five V) (z : Trace m n V) :=
  Transfer z.1.a z.1.p x z.1.rows ∧ Transfer z.1.a z.1.p (send B ∘ x) z.2.1

def Local (z : Trace m n V) :=
  Adjacent (key ∘ z.1.rows) z.1.p ∧ Groups z.1.rows

theorem ahead_iff (tag : Slot m ↪ V) (x : Fin n → Slot m) (B : Fin m → Five V)
    (z : Trace m n V) : BundleOK (ahead tag x B z) ↔ Forward x B z := by
  constructor
  · intro h
    refine ⟨(one_field tag).mp (h 5), fields.mp ?_⟩
    intro i
    have hh := h ⟨i.val,by omega⟩
    simp only [ahead, dite_eq_left i.isLt] at hh
    exact hh
  · rintro ⟨hx,hy⟩ j
    unfold ahead
    split
    · exact fields.mpr hy _
    · split
      · exact (one_field tag).mpr hx
      · exact good_pad _ _

theorem back_iff (z : Trace m n V) : BundleOK (back z) ↔
    Transfer z.1.p z.1.a (result z.1.rows z.2.1) z.2.2 := by
  constructor
  · intro h
    apply fields.mp
    intro i
    have hh := h ⟨i.val,by omega⟩
    simp only [back, dite_eq_left i.isLt] at hh
    exact hh
  · intro h j
    unfold back
    split
    · exact fields.mpr h _
    · exact good_pad _ _

theorem check_calls (tag : Slot m ↪ V) (x : Fin n → Slot m) (B : Fin m → Five V)
    (z : Trace m n V) :
    Check x B z ↔ Local z ∧ BundleOK (ahead tag x B z) ∧ BundleOK (back z) := by
  rw [ahead_iff, back_iff, Check, Local, Forward, valid]
  tauto

variable {L : Finset V} {tag : Slot m ↪ V} {x : Fin n → Slot m}
    {B : Fin m → Five V} {z : Trace m n V}

def Alphabet (L : Finset V) (B : Fin m → Five V) := ∀ i j, B i j ∈ L

theorem sent (h₀ : 0 ∈ L) (hb : Alphabet L B) (s : Slot m) (j : Fin 5) : send B s j ∈ L := by
  cases s
  · exact hb _ _
  · exact h₀
  · exact h₀

theorem ahead_within (h₀ : 0 ∈ L) (ht : ∀ s, tag s ∈ L) (hb : Alphabet L B) :
    Within L (ahead tag x B z) := by
  intro j i
  unfold ahead
  split
  · exact sent h₀ hb _ _
  · split
    · exact ht _
    · exact h₀

theorem carry_within (h₀ : 0 ∈ L) (y : Fin n → Slot m) (s : Fin n → Five V)
    (hs : ∀ i j, s i j ∈ L) (k : ℕ) (j : Fin 5) : carry y s k j ∈ L := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rw [carry]
    split
    · rename_i h
      cases y ⟨k,h⟩
      · exact hs _ _
      · exact ih
      · exact h₀
    · exact h₀

theorem back_within (h₀ : 0 ∈ L) (hb : Alphabet L B) (h : BundleOK (ahead tag x B z)) :
    Within L (back z) := by
  have hf := ((ahead_iff tag x B z).mp h).2
  have hs (i : Fin n) (j : Fin 5) : z.2.1 i j ∈ L := by
    rw [← (hf i).2]
    exact sent h₀ hb _ _
  intro j i
  unfold back
  split
  · rename_i hlt
    change result z.1.rows z.2.1 i ⟨j.val,hlt⟩ ∈ L
    unfold result
    cases z.1.rows i
    · exact h₀
    · exact carry_within h₀ z.1.rows _ hs _ _
    · exact h₀
  · exact h₀

end SuperlinearMcsp.LookupRows
