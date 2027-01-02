/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlockRows

/-!
# Counting the block verifier for a finite-register RAM (§8.2–3)

This is the semantic specification of the local circuit. Every proposed
step and state copy is counted, as are all three sorts and their address
maps. Additional circuit constructions must realize these predicates at
the required cost.
-/

noncomputable section

namespace SuperlinearMcsp.ScheduledRam

open Execution ChoiceTape BoundedRam WordRead ThreeStage
open scoped Classical

variable {σ : Type} [Fintype σ] {H ℓ a : ℕ}

set_option synthInstance.maxSize 1024

variable (p : Code σ) (s : State σ) (x : Fin (2^ℓ * given H) → Bool)
  (z : Guesses H (2^ℓ) a) (hH : 4 ≤ H) (hℓ : 2*ℓ+1 ≤ H)

def internal (r : Starts (2^ℓ) σ) :=
  value (slots (H := H) (ℓ := ℓ) (by omega) (by omega)) (keys p x z hH r)
    (accepting (r (Fin.last _)))

def contribution :=
  ∑ r : Starts (2^ℓ) σ, ∑ c : Copies ℓ (State σ),
    if Wiring (2^a) (clip a (a+1) p) 1 s (rowOf z) r c then
      internal p x z hH hℓ r else 0

omit [Fintype σ] in
theorem internal_correct (hQ : 2^ℓ ≤ 2^H) (ha : 2*H ≤ a)
    {r : Starts (2^ℓ) σ} (hr : Aligned (2^a) (clip a (a+1) p) 1 s (rowOf z) r) :
    internal p x z hH hℓ r = replay (format H (2^ℓ) a) (List.ofFn x) (path p z s) := by
  have he : (path p z s).final = r (Fin.last _) := congrArg Log.final (by_blocks hr)
  have hc := (path_fields p x z hH hQ ha s).1
  unfold internal
  rw [← he]
  exact ScheduledRam.exact _ _ _ (slotRoom hℓ).1 (slotRoom hℓ).2 hc
    (keys_perm p x z hH hQ ha hr)

theorem one_block_sum (hQ : 2^ℓ ≤ 2^H) (ha : 2*H ≤ a) :
    contribution p s x z hH hℓ =
      replay (format H (2^ℓ) a) (List.ofFn x) (path p z s) := by
  have hh (r : Starts (2^ℓ) σ) :
      (∑ c, if Wiring (2^a) (clip a (a+1) p) 1 s (rowOf z) r c then
        internal p x z hH hℓ r else 0) =
      if Aligned (2^a) (clip a (a+1) p) 1 s (rowOf z) r then internal p x z hH hℓ r else 0 := by
    have hu := congrArg (· * internal p x z hH hℓ r)
      (wiring_sum (2^a) (clip a (a+1) p) 1 s (rowOf z) r)
    simpa only [Finset.sum_mul, ite_mul, one_mul, zero_mul] using hu
  unfold contribution
  simp only [hh]
  obtain ⟨r,hr,hu⟩ := unique_states (2^a) (clip a (a+1) p) 1 s (rowOf z)
  rw [Finset.sum_eq_single r,ite_eq_left hr]
  · exact internal_correct p s x z hH hℓ hQ ha hr
  · intro j _ hj
    exact ite_eq_right fun e ↦ hj (hu j e)
  · simp

def total (a : ℕ) := ∑ u : Guesses H (2^ℓ) a, contribution p s x u hH hℓ

theorem total_eq (ha : 2*H ≤ a) :
    total p s x hH hℓ a = count p s H (2^ℓ) a (List.ofFn x) := by
  have hQ : 2^ℓ ≤ 2^H := Nat.pow_le_pow_right (by decide) (by omega)
  unfold total
  simp only [one_block_sum p s x _ hH hℓ hQ ha]
  let f (n : ℕ) := ∑ u : Tape (2^a) (2^(a+1)) n,
    replay (format H (2^ℓ) a) (List.ofFn x) (walk (2^a) (clip a (a+1) p) n 1 s u)
  exact congrArg f (clock _ hH).symm

/-- Two start choices suffice, even when the real start state is itself a halt. -/
theorem verifier {k : ℕ} (hk : 2*H ≤ wordWidth k) :
    total p (.halt true) x hH hℓ (wordWidth k) + total p s x hH hℓ (wordWidth k) =
      SelfApplication.checked p s H k (2^ℓ) (List.ofFn x) := by
  rw [total_eq _ _ _ _ _ hk,total_eq _ _ _ _ _ hk]
  exact complement p s hH (Nat.pow_le_pow_right (by decide) (by omega)) hk List.length_ofFn

end SuperlinearMcsp.ScheduledRam
