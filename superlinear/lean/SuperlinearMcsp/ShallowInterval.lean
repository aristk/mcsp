/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowFormula

/-!
# Shallow interval tests on binary coded input wires
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open scoped Classical

/-- The usual low-bit-first binary encoding of a Boolean vector. -/
def code : (r : ℕ) → (Fin r → Bool) ≃ Fin (2^r)
  | 0 => (Equiv.ofUnique _ Unit).trans finOneEquiv.symm
  | r+1 =>
    (Fin.snocEquiv (fun _ : Fin (r+1) ↦ Bool)).symm.trans
      ((Equiv.prodCongr finTwoEquiv.symm (code r)).trans
      (finProdFinEquiv.trans (finCongr (by rw [Nat.pow_succ]; ring))) )

@[simp] theorem code_snoc (r : ℕ) (f : Fin r → Bool) (b : Bool) :
    code (r+1) (Fin.snoc f b) =
      finCongr (by rw [Nat.pow_succ]; ring)
        (finProdFinEquiv (finTwoEquiv.symm b, code r f)) := by
  simp [code, Equiv.trans_apply]

theorem code_snoc_val (r : ℕ) (f : Fin r → Bool) (b : Bool) :
    (code (r+1) (Fin.snoc f b)).val = (code r f).val + 2^r * b.toNat := by
  simp [code_snoc, finProdFinEquiv, finTwoEquiv]
  cases b <;> rfl

theorem code_succ_val (r : ℕ) (f : Fin (r+1) → Bool) :
    (code (r+1) f).val = (code r (fun i ↦ f i.castSucc)).val +
      2^r * (f (Fin.last r)).toNat := by
  have hs : f = Fin.snoc (fun i ↦ f i.castSucc) (f (Fin.last r)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  calc
    (code (r+1) f).val =
        (code (r+1) (Fin.snoc (fun i ↦ f i.castSucc) (f (Fin.last r)))).val := by
      exact congrArg Fin.val (congrArg (code (r+1)) hs)
    _ = (code r (fun i ↦ f i.castSucc)).val + 2^r * (f (Fin.last r)).toNat :=
      code_snoc_val r (fun i ↦ f i.castSucc) (f (Fin.last r))

theorem code_low_mod (r t : ℕ) (htr : t ≤ r) (f : Fin r → Bool) :
    (code r f).val % 2^t = (code t (fun i ↦ f (Fin.castLE htr i))).val := by
  induction r with
  | zero =>
      have ht : t = 0 := by omega
      subst t
      simp [code]
  | succ r ih =>
      by_cases h : t ≤ r
      · rw [code_succ_val]
        have hcast : (fun i : Fin t ↦ f (Fin.castLE htr i)) =
            (fun i ↦ f (Fin.castLE h i).castSucc) := by
          funext i
          congr 1
        have hdiv : 2^t ∣ 2^r := Nat.pow_dvd_pow _ h
        have hzero : (2^r * (f (Fin.last r)).toNat) % 2^t = 0 := by
          apply Nat.mod_eq_zero_of_dvd
          exact dvd_mul_of_dvd_left hdiv _
        rw [Nat.add_mod, hzero, Nat.add_zero]
        simpa [hcast] using ih h (fun i ↦ f i.castSucc)
      · have ht : t = r+1 := by omega
        subst t
        have hlt : (code (r+1) f).val < 2^(r+1) := (code (r+1) f).isLt
        have hcast : (fun i : Fin (r+1) ↦ f (Fin.castLE htr i)) = f := by
          funext i
          congr 1
        simp [Nat.mod_eq_of_lt hlt]

end SuperlinearMcsp.Shallow
