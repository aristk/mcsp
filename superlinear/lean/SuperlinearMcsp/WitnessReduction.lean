/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassResult
import SuperlinearMcsp.WitnessCircuit
import SuperlinearMcsp.WitnessSupport
import SuperlinearMcsp.WitnessSubsets

/-!
# From counts modulo powers of two to parity, including unread witness bits
-/

noncomputable section

namespace SuperlinearMcsp.Witness

open Research.B2 Filler
open scoped Classical

variable {N q : ℕ}

/-- The bound includes both the auxiliary pins and the binary gates.
It is independent of the original witness length. -/
theorem reduce (V : Circuit (N+q)) (r : ℕ) :
    ∃ (t : ℕ) (W : Circuit (N+t)), t+W.cost ≤ 17*(2^r*(V.cost+1)) ∧
      ∀ x : Bits N, Shallow.parity W x =
        if (accepted V x).card % 2^r ≠ 0 then 1 else 0 := by
  obtain ⟨s,u,U,_,hs,hu,he⟩ := trim V
  by_cases hr : r ≤ u
  · refine ⟨0,.output (.const false),Nat.zero_le _,?_⟩
    intro x
    have hz : (accepted V x).card % 2^r = 0 := by
      rw [he]
      exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hr).trans (dvd_mul_right _ _))
    simp [hz,Shallow.parity_zero,TestField.value,Circuit.eval,Wire.eval]
  have hru : 1 ≤ r-u := by omega
  have hp : 2 ≤ 2^(r-u) := Nat.le_self_pow (by omega) _
  let k := 2^(r-u)-2
  have hk : k+2 = 2^(r-u) := by dsimp [k]; omega
  obtain ⟨t,W,hw,hres⟩ := compile U k
  refine ⟨t,W,hw.trans ?_,?_⟩
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le r u)
    calc
      _ ≤ 2^r * (17*(V.cost+1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  intro x
  have hpow : 2^r = 2^u*2^(r-u) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [hres,certificate_count,hk,Nat.cast_sum,AppB.nonempty_subsets_parity _ hru,he,hpow,
    Nat.mul_mod_mul_left]
  simp

/-- Conditions outside the two promises are unrestricted. -/
theorem as_parity {n a D : ℕ} (V : Circuit (2^n+q)) (r : ℕ)
    (idx : Fin (2^n) ≃ Bits n) (P Q R : Table n → Prop)
    (yes : ∀ X : Table n, Shallow.small X D a → P X →
      (accepted V (fun i ↦ X (idx i))).card % 2^r ≠ 0)
    (no : ∀ X : Table n, Q X → ¬ R X →
      (accepted V (fun i ↦ X (idx i))).card % 2^r = 0) :
    ∃ (t : ℕ) (W : Circuit (2^n+t)), t+W.cost ≤ 17*(2^r*(V.cost+1)) ∧
      RowClass.Accepts idx W D a P Q R := by
  obtain ⟨t,W,hw,he⟩ := reduce V r
  refine ⟨t,W,hw,fun X ↦ ?_⟩
  rw [he]
  constructor
  · intro hs hP
    exact ite_eq_left (yes X hs hP)
  · intro hQ hn
    by_contra hb
    exact hn (ite_eq_right (not_not.mpr (no X hQ hb)))

end SuperlinearMcsp.Witness
