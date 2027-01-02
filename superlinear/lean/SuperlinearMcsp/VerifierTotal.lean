/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockControl

/-! # Counting the local witnesses with only the entry state of each block guessed. -/

noncomputable section

namespace SuperlinearMcsp.VerifierTotal

open ScheduledRam ChoiceTape Execution Router BlockControl BoundedRam AccessKeys
open ThreeStage (Input Witness Slots)
open scoped Classical

variable {σ : Type} {ℓ H a : ℕ}

abbrev Values (σ : Type) (ℓ : ℕ) := Word ℓ → State σ
abbrev Observations (ℓ H a : ℕ) := Input ℓ (blockSize H) (Key (a+1))
abbrev Certificate (ℓ H a : ℕ) :=
  Witness ℓ (blockSize H) (runs ℓ H) (Key (a+1))

def allocation (hℓ : 2*ℓ+1 ≤ H) : Slots ℓ (blockSize H) (runs ℓ H) :=
  slots (by omega) (by omega)

variable (p : Code σ) (q : State σ) (x : Fin (2^ℓ * given H) → Bool)
  (z : Guesses H (2^ℓ) a) (hH : 4 ≤ H) (hℓ : 2*ℓ+1 ≤ H)

def exits (u : Values σ ℓ) :=
  leave (2^a) (clip a (a+1) p) 1 (rowOf z) u

def states (u : Values σ ℓ) :=
  finish u (exits p z u (last ℓ))

def observations (u : Values σ ℓ) := keys p x z hH (states p z u)

def predicate (f : Word ℓ → Bool) (u : Values σ ℓ)
    (v : Observations ℓ H a) (w : Certificate ℓ H a) :=
  (sparse f ∧ linked (branch q (f 0)) u (exits p z u) ∧
    accepting (exits p z u (last ℓ)) = true) ∧
    verified (allocation hℓ) (observations p x z hH u) v w

def bit (A : Prop) : ℕ := if A then 1 else 0

set_option synthInstance.maxSize 1024

theorem certificate_sum (f : Word ℓ → Bool) (u : Values σ ℓ) :
    (∑ v, ∑ w, bit (predicate p q x z hH hℓ f u v w)) =
      if sparse f then
        if linked (branch q (f 0)) u (exits p z u) then
          internal p x z hH hℓ (states p z u) else 0
      else 0 := by
  by_cases hf : sparse f
  · by_cases hu : linked (branch q (f 0)) u (exits p z u)
    · rw [ite_eq_left hf,ite_eq_left hu]
      unfold internal value
      apply Fintype.sum_congr
      intro v
      apply Fintype.sum_congr
      intro w
      have he : states p z u (Fin.last _) = exits p z u (last ℓ) := finish_last ..
      rw [he]
      cases ha : accepting (exits p z u (last ℓ)) <;>
        simp [predicate, bit, hf, hu, ha, observations,allocation]
    · simp [predicate,bit,hf,hu]
  · simp [predicate,bit,hf]

variable [Fintype σ]

theorem state_sum (ha : 2*H ≤ a) :
    (∑ u, if linked q u (exits p z u) then internal p x z hH hℓ (states p z u) else 0) =
      contribution p q x z hH hℓ := by
  have hQ : 2^ℓ ≤ 2^H := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨u,hu,uniq⟩ := BlockControl.unique (clip a (a+1) p) (rowOf z) q (2^a) 1
  have hr : Aligned (2^a) (clip a (a+1) p) 1 q (rowOf z) (states p z u) :=
    (aligned_iff _ _ _ _ _).mpr ⟨hu,rfl⟩
  change linked q u (exits p z u) at hu
  rw [Finset.sum_eq_single u,ite_eq_left hu,one_block_sum _ _ _ _ _ _ hQ ha]
  · exact internal_correct p q x z hH hℓ hQ ha hr
  · intro j _ hj
    exact ite_eq_right (fun h ↦ hj (uniq j h))
  · simp

theorem choices (ha : 2*H ≤ a) :
    (∑ f, ∑ u, ∑ v, ∑ w, bit (predicate p q x z hH hℓ f u v w)) =
      contribution p (.halt true) x z hH hℓ + contribution p q x z hH hℓ := by
  have he (f : Word ℓ → Bool) :
      (∑ u, ∑ v, ∑ w, bit (predicate p q x z hH hℓ f u v w)) =
      if sparse f then contribution p (branch q (f 0)) x z hH hℓ else 0 := by
    simp only [certificate_sum]
    by_cases hf : sparse f
    · simp only [ite_eq_left hf]
      exact state_sum p _ x z hH hℓ ha
    · simp [hf]
  simp only [he]
  exact sum_choices (ℓ := ℓ) (fun b ↦ contribution p (branch q b) x z hH hℓ)

theorem value_sum {k : ℕ} (ha : 2*H ≤ WordRead.wordWidth k) :
    (∑ u : Guesses H (2^ℓ) (WordRead.wordWidth k), ∑ f, ∑ y, ∑ v, ∑ w,
      bit (predicate p q x u hH hℓ f y v w)) =
      SelfApplication.checked p q H k (2^ℓ) (List.ofFn x) := by
  simp only [choices p q x _ hH hℓ ha,Finset.sum_add_distrib]
  exact verifier p q x hH hℓ ha

end SuperlinearMcsp.VerifierTotal
