/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Signed two-wire identity

The sign of a wire is the parity of the number of set elements preceding it.
The two possible ways of repairing a transposition have opposite signs.
-/

namespace SuperlinearMcsp.SignedWire

variable {α R : Type*} [LinearOrder α] [DecidableEq α] [CommRing R]

def rank (x : α) (S : Finset α) : Nat := (S.filter fun y ↦ y < x).card

def sign (x : α) (S : Finset α) : R := (-1 : R) ^ rank x S

def removed (x z : α) (S T : Finset α) : Prop :=
  x ∈ S ∧ z ∈ T ∧ S.erase x = T.erase z

def inserted (x z : α) (S T : Finset α) : Prop :=
  z ∉ S ∧ x ∉ T ∧ insert z S = insert x T

noncomputable def indicator (x z : α) (S T : Finset α) : R := by
  classical
  exact if x = z ∧ S = T then 1 else 0

noncomputable def positiveTerm (x z : α) (S T : Finset α) : R := by
  classical
  exact if removed x z S T then sign x S * sign z T else 0

noncomputable def negativeTerm (x z : α) (S T : Finset α) : R := by
  classical
  exact if inserted x z S T then sign z S * sign x T else 0

theorem rank_insert_of_not_mem (x y : α) (S : Finset α) (hy : y ∉ S) :
    rank x (insert y S) = rank x S + if y < x then 1 else 0 := by
  classical
  unfold rank
  by_cases hyx : y < x
  · have hfilter : y ∉ S.filter fun z ↦ z < x := by simp [hy, hyx]
    simp [Finset.filter_insert, hyx, hfilter]
  · simp [Finset.filter_insert, hyx]

theorem sign_insert_factor (x y : α) (S : Finset α) (hy : y ∉ S) :
    sign (R := R) x (insert y S) =
      sign (R := R) x S * (if y < x then (-1 : R) else 1) := by
  unfold sign
  rw [rank_insert_of_not_mem x y S hy]
  by_cases hyx : y < x
  · simp [hyx, pow_succ]
  · simp [hyx]

omit [DecidableEq α] in
theorem sign_mul_self (x : α) (S : Finset α) :
    sign (R := R) x S * sign (R := R) x S = (1 : R) := by
  unfold sign
  rw [← pow_add]
  have heq : rank x S + rank x S = 2 * rank x S := by omega
  rw [heq, pow_mul]
  simp

omit [LinearOrder α] in
theorem removed_iff_inserted_of_ne (x z : α) (S T : Finset α) (hxz : x ≠ z) :
    removed x z S T ↔ inserted x z S T := by
  constructor
  · rintro ⟨hxS, hzT, hErase⟩
    have hzS : z ∉ S := by
      intro hz
      have h : z ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxz, hz⟩
      rw [hErase] at h
      simp at h
    have hxT : x ∉ T := by
      intro hx
      have h : x ∈ T.erase z := Finset.mem_erase.mpr ⟨hxz, hx⟩
      rw [← hErase] at h
      simp at h
    refine ⟨hzS, hxT, ?_⟩
    calc
      insert z S = insert z (insert x (S.erase x)) := by rw [Finset.insert_erase hxS]
      _ = insert x (insert z (S.erase x)) := Finset.insert_comm z x (S.erase x)
      _ = insert x (insert z (T.erase z)) := by rw [hErase]
      _ = insert x T := by rw [Finset.insert_erase hzT]
  · rintro ⟨hzS, hxT, hInsert⟩
    have hxS : x ∈ S := by
      have h : x ∈ insert x T := by simp
      rw [← hInsert] at h
      rcases Finset.mem_insert.mp h with h | h
      · exact False.elim (hxz h)
      · exact h
    have hzT : z ∈ T := by
      have h : z ∈ insert z S := by simp
      rw [hInsert] at h
      rcases Finset.mem_insert.mp h with h | h
      · exact False.elim (hxz h.symm)
      · exact h
    have hEraseX := congrArg (fun U : Finset α ↦ U.erase x) hInsert
    have hAux : insert z (S.erase x) = T := by
      simpa [Finset.erase_insert_of_ne (Ne.symm hxz), Finset.erase_insert hxT] using hEraseX
    have hEraseZ := congrArg (fun U : Finset α ↦ U.erase z) hAux
    have hzA : z ∉ S.erase x := by simp [hzS]
    have hErase : S.erase x = T.erase z := by
      simpa [Finset.erase_insert hzA] using hEraseZ
    exact ⟨hxS, hzT, hErase⟩

theorem rank_exchange_sum (x z : α) (S T : Finset α) (hxz : x ≠ z)
    (h : removed x z S T) :
    rank z S + rank x T = rank x S + rank z T + 1 := by
  rcases h with ⟨hxS, hzT, hErase⟩
  let A := S.erase x
  have hxA : x ∉ A := by simp [A]
  have hzA : z ∉ A := by
    rw [show A = T.erase z from hErase]
    simp
  have hS : S = insert x A := (Finset.insert_erase hxS).symm
  have hT : T = insert z A := by
    calc
      T = insert z (T.erase z) := (Finset.insert_erase hzT).symm
      _ = insert z (S.erase x) := congrArg (insert z) hErase.symm
  have r1 : rank x S = rank x A + if x < x then 1 else 0 := by
    rw [hS]
    exact rank_insert_of_not_mem x x A hxA
  have r2 : rank z T = rank z A + if z < z then 1 else 0 := by
    rw [hT]
    exact rank_insert_of_not_mem z z A hzA
  have r3 : rank z S = rank z A + if x < z then 1 else 0 := by
    rw [hS]
    exact rank_insert_of_not_mem z x A hxA
  have r4 : rank x T = rank x A + if z < x then 1 else 0 := by
    rw [hT]
    exact rank_insert_of_not_mem x z A hzA
  have hcompare : x < z ∨ z < x := lt_or_gt_of_ne hxz
  rw [r1, r2, r3, r4]
  rcases hcompare with hlt | hgt
  · have hnot : ¬ z < x := not_lt_of_ge (le_of_lt hlt)
    simp [hlt, hnot, Nat.add_comm, Nat.add_left_comm]
  · have hnot : ¬ x < z := not_lt_of_ge (le_of_lt hgt)
    simp [hnot, hgt, Nat.add_comm, Nat.add_assoc]

theorem sign_exchange_cancel (x z : α) (S T : Finset α) (hxz : x ≠ z)
    (h : removed x z S T) :
    sign (R := R) x S * sign (R := R) z T +
      sign (R := R) z S * sign (R := R) x T = (0 : R) := by
  have hsum := rank_exchange_sum x z S T hxz h
  unfold sign
  calc
    (-1 : R) ^ rank x S * (-1 : R) ^ rank z T +
        (-1 : R) ^ rank z S * (-1 : R) ^ rank x T =
        (-1 : R) ^ (rank x S + rank z T) +
        (-1 : R) ^ (rank z S + rank x T) := by rw [← pow_add, ← pow_add]
    _ = (-1 : R) ^ (rank x S + rank z T) +
        ((-1 : R) ^ (rank x S + rank z T) * (-1 : R)) := by
          rw [hsum, pow_succ]
    _ = 0 := by ring

theorem signed_two_wire_identity (x z : α) (S T : Finset α) :
    indicator (R := R) x z S T = positiveTerm (R := R) x z S T +
      negativeTerm (R := R) x z S T := by
  classical
  by_cases hxz : x = z
  · subst z
    by_cases hST : S = T
    · subst T
      by_cases hxS : x ∈ S
      · simp [indicator, positiveTerm, negativeTerm, removed, inserted, hxS, sign_mul_self]
      · simp [indicator, positiveTerm, negativeTerm, removed, inserted, hxS, sign_mul_self]
    · have hP : ¬ removed x x S T := by
        rintro ⟨hxS, hxT, hErase⟩
        apply hST
        calc
          S = insert x (S.erase x) := (Finset.insert_erase hxS).symm
          _ = insert x (T.erase x) := congrArg (insert x) hErase
          _ = T := Finset.insert_erase hxT
      have hQ : ¬ inserted x x S T := by
        rintro ⟨hxS, hxT, hInsert⟩
        have hErase := congrArg (fun U : Finset α ↦ U.erase x) hInsert
        have : S = T := by
          simpa [Finset.erase_insert hxS, Finset.erase_insert hxT] using hErase
        exact hST this
      simp [indicator, positiveTerm, negativeTerm, hST, hP, hQ]
  · have hPred : removed x z S T ↔ inserted x z S T :=
      removed_iff_inserted_of_ne x z S T hxz
    by_cases hP : removed x z S T
    · have hQ : inserted x z S T := hPred.mp hP
      have hCancel := sign_exchange_cancel (R := R) x z S T hxz hP
      simp [indicator, positiveTerm, negativeTerm, hxz, hP, hQ, hCancel]
    · have hQ : ¬ inserted x z S T := fun h ↦ hP (hPred.mpr h)
      simp [indicator, positiveTerm, negativeTerm, hxz, hP, hQ]

end SuperlinearMcsp.SignedWire
