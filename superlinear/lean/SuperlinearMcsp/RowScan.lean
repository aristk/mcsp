/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.LookupRows

/-!
# Forward and backward transfers of table payloads

A request carries only its address on the forward leg. The scan fills
every request in that address group from the single table entry. The
backward transfer constrains *all* original positions, including blanks.
-/

noncomputable section

namespace SuperlinearMcsp.LookupRows

open Slot Stable

variable {m n : ℕ} {V : Type*} [Zero V]

def send (B : Fin m → V) : Slot m → V
  | table a => B a
  | _ => 0

def reply (B : Fin m → V) : Slot m → V
  | ask a => B a
  | _ => 0

def carry (y : Fin n → Slot m) (data : Fin n → V) : ℕ → V
  | 0 => 0
  | i+1 =>
    if h : i < n then
      match y ⟨i,h⟩ with
      | table _ => data ⟨i,h⟩
      | ask _ => carry y data i
      | blank => 0
    else 0

def result (y : Fin n → Slot m) (data : Fin n → V) (i : Fin n) : V :=
  match y i with
  | ask _ => carry y data i.val
  | _ => 0

variable {x y : Fin n → Slot m}

theorem Groups.answer (h : Groups y) (B : Fin m → V) (i : Fin n)
    (a : Fin m) (hi : y i = ask a) :
    carry y (send B ∘ y) i.val = B a := by
  obtain ⟨j,hj,hprev⟩ := (h i a).2 hi
  rw [← hj, carry, dite_eq_left j.isLt]
  rcases hprev with hprev | hprev
  · simp [hprev,send]
  · simpa [hprev] using h.answer B j a hprev
termination_by i.val
decreasing_by omega

theorem Groups.scanned (h : Groups y) (B : Fin m → V) :
    result y (send B ∘ y) = reply B ∘ y := by
  funext i
  cases he : y i with
  | ask a => simp [result, reply, he, h.answer B i a he]
  | table a => simp [result, reply, he]
  | blank => simp [result, reply, he]

abbrev Transcript (m n : ℕ) (V : Type*) :=
  Certificate n (Slot m) × (Fin n → V) × (Fin n → V)

def Check (x : Fin n → Slot m) (B : Fin m → V) (z : Transcript m n V) :=
  valid key x z.1 ∧ Groups z.1.rows ∧
  Transfer z.1.a z.1.p (send B ∘ x) z.2.1 ∧
  Transfer z.1.p z.1.a (result z.1.rows z.2.1) z.2.2

def truth (x : Fin n → Slot m) (B : Fin m → V) : Transcript m n V :=
  let c := canonical key x
  (c,send B ∘ c.rows,reply B ∘ x)

theorem check_iff (hx : UniqueRows x) (B : Fin m → V) (z : Transcript m n V) :
    Check x B z ↔ Matched x ∧ z = truth x B := by
  constructor
  · rcases z with ⟨c,s,t⟩
    change valid key x c ∧ Groups c.rows ∧ Transfer c.a c.p (send B ∘ x) s ∧
      Transfer c.p c.a (result c.rows s) t → _
    rintro ⟨hv,hg,hs,ht⟩
    have hc := valid_iff.mp hv
    have he : s = send B ∘ c.rows := funext fun j ↦
      (hs j).2.symm.trans (congrArg (send B) (hv.1 j).2)
    rw [he, hg.scanned] at ht
    have he' : t = reply B ∘ x := funext fun j ↦
      (ht j).2.symm.trans (congrArg (reply B) (hv.1.back j).2)
    rw [he,he',hc]
    rw [hc] at hg
    exact ⟨(sorted_groups hx).mp hg, rfl⟩
  · rintro ⟨hm,rfl⟩
    let c := canonical key x
    have hv : valid key x c := valid_iff.mpr rfl
    have hg : Groups c.rows := (sorted_groups hx).mpr hm
    refine ⟨hv, hg, hv.1.map (send B), ?_⟩
    change Transfer c.p c.a (result c.rows (send B ∘ c.rows)) (reply B ∘ x)
    rw [hg.scanned]
    exact hv.1.back.map (reply B)

end SuperlinearMcsp.LookupRows
