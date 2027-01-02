/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Stable

/-!
# Grouping table rows with repeated requests

After a stable sort only two neighbor checks are required. Each table
row must be followed by a request at that address. Each request must
be preceded by its table row or another such request. This is equivalent
to equality of the two address sets whenever table flags are unique.
-/

noncomputable section

namespace SuperlinearMcsp.LookupRows

variable {m n : ℕ}

inductive Slot (m : ℕ) where
  | table (a : Fin m)
  | ask (a : Fin m)
  | blank

open Slot

def key : Slot m → ℕ
  | table a => 2*a.val
  | ask a => 2*a.val + 1
  | blank => 2*m

def Matched (y : Fin n → Slot m) := ∀ a,
  (∃ i, y i = table a) ↔ ∃ i, y i = ask a

def UniqueRows (y : Fin n → Slot m) := ∀ i j a,
  y i = table a → y j = table a → i = j

def Groups (y : Fin n → Slot m) := ∀ i a,
  (y i = table a → ∃ j, i.val + 1 = j.val ∧ y j = ask a) ∧
  (y i = ask a → ∃ j, j.val + 1 = i.val ∧ (y j = table a ∨ y j = ask a))

variable {x y : Fin n → Slot m}

theorem Groups.has_row (h : Groups y) (i : Fin n) (a : Fin m) (hi : y i = ask a) :
    ∃ j, y j = table a := by
  obtain ⟨j,hj,he⟩ := (h i a).2 hi
  rcases he with he | he
  · exact ⟨j,he⟩
  · exact h.has_row j a he
termination_by i.val
decreasing_by omega

theorem Groups.matched (h : Groups y) : Matched y := by
  intro a
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := (h i a).1 hi
    exact ⟨j,hj⟩
  · rintro ⟨i,hi⟩
    exact h.has_row i a hi

theorem only_two {p : Slot m} {a : Fin m}
    (lo : key (table a) ≤ key p) (hi : key p ≤ key (ask a)) :
    p = table a ∨ p = ask a := by
  cases p <;> simp only [key, table.injEq, ask.injEq, Fin.ext_iff] at *
  · left
    omega
  · right
    omega
  · omega

theorem separated (h : Monotone (key ∘ y)) {i j : Fin n} {a : Fin m}
    (hi : y i = table a) (hj : y j = ask a) : i < j := by
  by_contra! hji
  have hh := h hji
  simp [hi,hj,key] at hh
  omega

theorem Matched.groups (h : Matched y) (hs : Monotone (key ∘ y))
    (hu : UniqueRows y) : Groups y := by
  intro i a
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := (h a).mp ⟨i,hi⟩
    have hij := separated hs hi hj
    let l : Fin n := ⟨i.val+1,by omega⟩
    have hil : i < l := Nat.lt_succ_self _
    have hlj : l ≤ j := hij
    have hl := only_two (p := y l) (a := a)
      (by rw [← hi]; exact hs hil.le) (by rw [← hj]; exact hs hlj)
    exact ⟨l,rfl,hl.resolve_left fun he ↦ hil.ne (hu i l a hi he)⟩
  · intro hi
    obtain ⟨j,hj⟩ := (h a).mpr ⟨i,hi⟩
    have hji := separated hs hj hi
    let l : Fin n := ⟨i.val-1,by omega⟩
    have hli : l.val + 1 = i.val := by dsimp [l]; omega
    exact ⟨l,hli,only_two (by rw [← hj]; exact hs (by omega : j ≤ l))
      (by rw [← hi]; exact hs (by omega : l ≤ i))⟩

theorem under_perm (x : Fin n → Slot m) (p : Equiv.Perm (Fin n)) :
    Matched (x ∘ p) ↔ Matched x := by
  have he (v : Slot m) : (∃ i, (x ∘ p) i = v) ↔ ∃ i, x i = v := by
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨p i,hi⟩, fun ⟨i,hi⟩ ↦ ⟨p.symm i,by simp [hi]⟩⟩
  simp only [Matched,he]

theorem sorted_groups (h : UniqueRows x) :
    Groups (Stable.canonical key x).rows ↔ Matched x := by
  let p := Tuple.sort (key ∘ x)
  change Groups (x ∘ p) ↔ _
  rw [← under_perm x p]
  exact ⟨Groups.matched,fun hm ↦ hm.groups (Tuple.monotone_sort (key ∘ x))
    (fun i j a hi hj ↦ p.injective (h (p i) (p j) a hi hj))⟩

end SuperlinearMcsp.LookupRows
