/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Slots
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Assigning individual bits to repeated integer routes

An occurrence carries one bit. Its label records the two endpoints,
the complete route chosen for them, and a number below the repeated
multiplicity. Each appearance on an ordinary path has a separate index.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset PaddedRouting
open scoped Classical

variable {B I A : Type*}

abbrev Copies (q : B → Option I → ℕ) (n : ℕ) (b : B) :=
  Σ i : Option I, Fin (q b i * n)

abbrev Channel (q : B → Option I → ℕ) (n : ℕ) := Σ b, Copies q n b

def frequency [Fintype I] (f : I → A) (a : A) :=
  ∑ i, if f i = a then 1 else 0

theorem frequency_eq [Fintype I] (f : I → A) (a : A) :
    frequency f a = Fintype.card {i // f i = a} := by
  rw [Fintype.card_subtype, card_filter]
  rfl

theorem port_embedding [Fintype I] {f : I → A} {a : A} {n : ℕ} (h : frequency f a ≤ n) :
    Nonempty ({i // f i = a} ↪ Fin n) :=
  Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← frequency_eq]; exact h)

variable [Fintype I] {q : B → Option I → ℕ} {n : ℕ}

theorem copies_card (q : B → Option I → ℕ) (n : ℕ) (b : B) :
    Fintype.card (Copies q n b) = (∑ i, q b i) * n := by
  simp only [Copies, Fintype.card_sigma, Fintype.card_fin, sum_mul]

theorem boundary_embedding {d : B → ℕ} (h : ∀ b, d b ≤ (∑ i, q b i) * n) :
    ∃ r : (Σ b, Fin (d b)) ↪ Channel q n, ∀ t, (r t).1 = t.1 := by
  have hh (b : B) : Nonempty (Fin (d b) ↪ Copies q n b) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, copies_card]; exact h b)
  let r := fun b ↦ Classical.choice (hh b)
  exact ⟨Function.Embedding.sigmaMap (Function.Embedding.refl B) r, fun _ ↦ rfl⟩

theorem channel_sum [Fintype B] (q : B → Option I → ℕ) (n : ℕ) (c : B → Option I → ℕ) :
    (∑ p : Channel q n, c p.1 p.2.1) = (∑ b, ∑ i, c b i * q b i) * n := by
  simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_mul]
  simp only [Nat.mul_left_comm, Nat.mul_comm]

variable {V E L R U : Type*} {g h : Graph V E}

theorem list_visits (e : E) (es : List E) :
    (∑ t : Fin es.length, if es.get t = e then 1 else 0) = es.count e := by
  induction es with
  | nil => simp
  | cons a es ih =>
    change (∑ t : Fin (es.length + 1), if (a :: es).get t = e then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    change (if a = e then 1 else 0) +
      (∑ t : Fin es.length, if es.get t = e then 1 else 0) = _
    rw [ih]
    by_cases h : a = e <;> simp [h, Nat.add_comm]

variable {P : Routes g L} {Q : Routes h R}

/-- A physical occurrence identifies both the channel and a particular
step in that channel. Paths may revisit an edge. -/
abbrev Passage (p : I → Path g) := Σ i, Fin (p i).edges.length

def edgeOf (p : I → Path g) (j : Passage p) : E := (p j.1).edges.get j.2

theorem edge_frequency (p : I → Path g) (e : E) :
    frequency (edgeOf p) e = ∑ i, visits (p i) e := by
  rw [frequency, Fintype.sum_sigma]
  exact sum_congr rfl fun i _ ↦ list_visits e _

variable [Fintype V] [Fintype L] [Fintype R]
  (P : Routes g L) (Q : Routes h R) (q : V × V → Option (Label L R V) → ℕ) (n : ℕ)

def itinerary (c : Channel q n) := via P Q c.1 c.2.1

variable [Nonempty V]

theorem consumption (e : Slot E U) (j : V × V) :
    (∑ c : Channel q n, uses (itinerary P Q q n c) e j) ≤
      bits (incidence U P Q) e q * n := by
  exact (channel_sum q n (incidence U P Q e j)).le.trans
    (Nat.mul_le_mul_right _ (padded _ _ _ _))

theorem left_fits (U : Type*) (e : E) :
    frequency (edgeOf (fun c ↦ (itinerary P Q q n c).left)) e ≤
      bits (incidence U P Q) (.inl (.inl e)) q * n := by
  rw [edge_frequency]
  exact consumption (U := U) P Q q n (.inl (.inl e)) (Classical.arbitrary (V × V))

theorem right_fits (U : Type*) (e : E) :
    frequency (edgeOf (fun c ↦ (itinerary P Q q n c).right)) e ≤
      bits (incidence U P Q) (.inl (.inr e)) q * n := by
  rw [edge_frequency]
  exact consumption (U := U) P Q q n (.inl (.inr e)) (Classical.arbitrary (V × V))

end SuperlinearMcsp.Flow
