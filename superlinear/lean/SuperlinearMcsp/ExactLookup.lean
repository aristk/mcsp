/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Collected
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An exact marked-lookup certificate with no ambiguity from duplicates

Both transfers are tested with the same maps in opposite directions.
After summing over the certificate and table flags, the result is the
indicator that every marked record fails, over any semiring.
-/

noncomputable section

namespace SuperlinearMcsp.LookupRows

open Finset
open scoped Classical

deriving instance Fintype for Slot
deriving instance Fintype for Stable.Certificate

variable {m q b : ℕ} {V : Type*} [Zero V]

abbrev Guess (m q : ℕ) (V : Type*) := Finset (Fin m) × Transcript m (q+q) V

def failed (B : Fin m → V) (d : Fin m → Fin m) (C : Fin m → V) :=
  univ.filter (fun i ↦ B (d i) ≠ C i)

def compares (r : Places m q) (C : Fin m → V) (z : Fin (q+q) → V) :=
  ∀ j i, r j = some i → z (halves q (.inl j)) ≠ C i

def verifies (b : ℕ) (p : Collector m q) (B : Fin m → V) (d : Fin m → Fin m)
    (C : Fin m → V) (J : Finset (Fin m)) (g : Guess m q V) :=
  J.card ≤ b ∧ g.1.card ≤ b ∧ Check (slots d (p J) (p g.1)) B g.2 ∧
  compares (p J) C g.2.2.2

def forcedGuess (p : Collector m q) (B : Fin m → V) (d : Fin m → Fin m)
    (J : Finset (Fin m)) : Guess m q V :=
  (J.image d, truth (slots d (p J) (p (J.image d))) B)

variable {p : Collector m q} {J : Finset (Fin m)}

theorem compares_iff (hp : Collects b p) (hJ : J.card ≤ b) (B : Fin m → V)
    (d : Fin m → Fin m) (C : Fin m → V) (t : Places m q) :
    compares (p J) C (reply B ∘ slots d (p J) t) ↔ J ⊆ failed B d C := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := (hp.covers J hJ i).mpr hi
    exact mem_filter.mpr ⟨mem_univ _, by simpa [slots,hj,request,reply] using h j i hj⟩
  · intro h j i hj
    have hi := (hp.covers J hJ i).mp ⟨j,hj⟩
    simpa [slots,hj,request,reply] using (mem_filter.mp (h hi)).2

theorem verifies_iff (hp : Collects b p) (B : Fin m → V)
    (d : Fin m → Fin m) (C : Fin m → V) (J : Finset (Fin m)) (g : Guess m q V) :
    verifies b p B d C J g ↔ J.card ≤ b ∧ J ⊆ failed B d C ∧ g = forcedGuess p B d J := by
  constructor
  · rcases g with ⟨T,z⟩
    rintro ⟨hJ,hT,hc,he⟩
    obtain ⟨hm,hz⟩ := (check_iff (hp.unique hT (p J)) B z).mp hc
    have ht : T = J.image d := (hp.forced hJ hT).mp hm
    change z = truth (slots d (p J) (p T)) B at hz
    subst T z
    exact ⟨hJ,(compares_iff hp hJ B d C _).mp he,rfl⟩
  · rintro ⟨hJ,h,rfl⟩
    have ht : (J.image d).card ≤ b := card_image_le.trans hJ
    exact ⟨hJ,ht,(check_iff (hp.unique ht (p J)) B _).mpr
      ⟨(hp.forced hJ ht).mpr rfl,rfl⟩,(compares_iff hp hJ B d C _).mpr h⟩

theorem lookup_sum [Fintype V] (R : Type*) [Semiring R] (hp : Collects b p)
    (B : Fin m → V) (d : Fin m → Fin m) (C : Fin m → V) (J : Finset (Fin m)) :
    (∑ g : Guess m q V, if verifies b p B d C J g then (1 : R) else 0) =
      if J.card ≤ b ∧ J ⊆ failed B d C then 1 else 0 := by
  simp_rw [verifies_iff hp]
  by_cases hj : J.card ≤ b
  · by_cases hs : J ⊆ failed B d C <;> simp [hj,hs]
  · simp [hj]

end SuperlinearMcsp.LookupRows
