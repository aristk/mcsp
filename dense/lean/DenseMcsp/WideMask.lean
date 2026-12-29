/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WidePhi

set_option linter.unusedSectionVars false

/-!
# Masks and XOR words

Arist Kojevnikov adapted the inductions in `Research.LookupBank.Store.words` and
`Research.LookupBank.Store.bulk` to XOR words with an offset and non-uniform costs.
The original proofs are from James W. E. Kavanagh's *Randomized Circuit Lower Bounds
for Dense MCSP*, v1.0.0 (copyright 2026 James W. E. Kavanagh, Apache 2.0, see NOTICE).

* `Store.liftMask`: once all row indicators exist, any union of rows costs at most `2^a` gates.
* `xorW`, `Store.xorWords`: all `K ⊕ ⊕_{o : u o} M o` for `u ∈ {0,1}^len` cost `2^len` gates.
* `Store.bulk_nu`: a family of constructions with non-uniform costs.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

/-- Non-uniform bulk: family `i` costs `c i` once the earlier ones exist. -/
theorem Store.bulk_nu {n k : ℕ} {A : Set (Table n)} {I : Type} [Fintype I] (h : Store A k)
    (S : I → Set (Table n)) (c : I → ℕ)
    (one : ∀ i B j, A ⊆ B → Store B j → Store (S i ∪ B) (j + c i)) :
    Store ((⋃ i, S i) ∪ A) (k + ∑ i, c i) := by
  suffices ∀ s : Finset I, Store ((⋃ i ∈ s, S i) ∪ A) (k + ∑ i ∈ s, c i) by
    simpa only [Finset.mem_univ, Set.iUnion_true] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    have := one i _ _ (fun x hx => Or.inr hx) ih
    rw [Finset.sum_insert hi]
    refine this.keep ?_ (by omega)
    rintro y (hy | hy)
    · simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert] at hy ⊢
      obtain ⟨j, hj, hyj⟩ := hy
      rcases hj with rfl | hj
      · exact Or.inl hyj
      · exact Or.inr (Or.inl ⟨j, hj, hyj⟩)
    · exact Or.inr (Or.inr hy)

/-- XOR of a family selected by `u`, plus a constant part `K`. -/
def xorW {n : ℕ} : ∀ {len : ℕ}, Table n → (Fin len → Table n) → Bits len → Table n
  | 0, K, _, _ => K
  | _ + 1, K, M, u => fun x =>
      xorW K (fun i => M i.succ) (fun i => u i.succ) x ^^ (u 0 && M 0 x)

theorem xorW_none {n : ℕ} {x : Bits n} : ∀ {len : ℕ} (K : Table n) (M : Fin len → Table n)
    (u : Bits len), (∀ o, M o x = false) → xorW K M u x = K x
  | 0, K, M, u, _ => rfl
  | len + 1, K, M, u, h => by
      simp only [xorW]
      rw [xorW_none K (fun i => M i.succ) (fun i => u i.succ) (fun o => h _), h 0]
      simp

theorem xorW_one {n : ℕ} {x : Bits n} : ∀ {len : ℕ} (K : Table n) (M : Fin len → Table n)
    (u : Bits len) (o₀ : Fin len), M o₀ x = true → (∀ o, o ≠ o₀ → M o x = false) →
      xorW K M u x = (K x ^^ u o₀)
  | 0, K, M, u, o₀, _, _ => o₀.elim0
  | len + 1, K, M, u, o₀, h1, h2 => by
      simp only [xorW]
      revert h1 h2
      induction o₀ using Fin.cases with
      | zero =>
        intro h1 h2
        rw [xorW_none K (fun i => M i.succ) (fun i => u i.succ)
          (fun o => h2 _ (Fin.succ_ne_zero o))]
        rw [h1]; simp
      | succ o₁ =>
        intro h1 h2
        rw [xorW_one K (fun i => M i.succ) (fun i => u i.succ) o₁ h1
          (fun o ho => h2 _ (fun e => ho (Fin.succ_injective _ e)))]
        rw [h2 0 (Fin.succ_ne_zero o₁).symm]
        simp

theorem Store.xorWords {n k len : ℕ} {A : Set (Table n)} (h : Store A k) (K : Table n)
    (hK : K ∈ A) (M : Fin len → Table n) (hM : ∀ i, M i ∈ A) :
    Store (Set.range (xorW K M) ∪ A) (k + 2 ^ len) := by
  induction len with
  | zero =>
    refine h.keep ?_ (by omega)
    rintro f (⟨w, rfl⟩ | hf)
    · exact hK
    · exact hf
  | succ len ih =>
    let t := fun i : Fin len => M i.succ
    have prev := ih (M := t) (fun i => hM i.succ)
    let extend := fun w : Bits len => fun x => xorW K t w x ^^ M 0 x
    have all := prev.bulk extend 1 (fun w _ _ sub hb =>
      hb.gate (fun a b => xor a b) (sub (Or.inl ⟨w, rfl⟩)) (sub (Or.inr (hM 0))))
    apply all.keep
    · rintro f (⟨w, rfl⟩ | hf)
      · cases e : w 0
        · right; left
          refine ⟨fun i => w i.succ, ?_⟩
          funext x
          simp [xorW, e, t]
        · left
          refine ⟨fun i => w i.succ, ?_⟩
          funext x
          simp [xorW, e, t, extend]
      · exact Or.inr (Or.inr hf)
    · simp [pow_succ]; omega

/-- The row address of an input. -/
def rowAt {n a : ℕ} (r : Fin a → Table n) (x : Bits n) : Bits a := fun t => r t x

/-- With all row indicators available, a union of rows costs at most `2^a` gates. -/
theorem Store.liftMask {n k a : ℕ} {A : Set (Table n)} (hs : Store A k) (r : Fin a → Table n)
    (hdec : ∀ w : Bits a, test r w ∈ A) (f : Bits a → Bool) :
    Store (insert (fun x => f (rowAt r x)) A) (k + 2 ^ a) := by
  obtain ⟨R, hR⟩ : ∃ R, 2 ^ a = R + 1 := ⟨2 ^ a - 1, by have := @Nat.one_le_two_pow a; omega⟩
  let e : Bits a ≃ Fin (R + 1) := Fintype.equivFinOfCardEq (by simp [Bits, hR])
  have hs' := hs.constant false
  let u : Fin (R + 1) → Table n := fun i =>
    if f (e.symm i) = true then test r (e.symm i) else fun _ => false
  have hu : ∀ i, u i ∈ insert (fun _ : Bits n => false) A := by
    intro i
    by_cases hf : f (e.symm i) = true
    · simp only [u, hf, ↓reduceIte]; exact Set.mem_insert_of_mem _ (hdec _)
    · simp only [u, hf]; exact Set.mem_insert _ _
  have hd := hs'.disjoin u hu
  have heq : disj u = fun x => f (rowAt r x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [disj, word, decide_eq_true_eq]
    constructor
    · rintro ⟨i, -, hi⟩
      by_cases hf : f (e.symm i) = true
      · simp only [u, hf, ↓reduceIte, test, decide_eq_true_eq] at hi
        have : rowAt r x = e.symm i := hi
        rw [this]; exact hf
      · simp only [u, hf] at hi
        exact absurd hi (by simp)
    · intro hx
      refine ⟨e (rowAt r x), trivial, ?_⟩
      simp only [u, Equiv.symm_apply_apply, hx, ↓reduceIte, test, decide_eq_true_eq]
      rfl
  rw [heq] at hd
  refine hd.keep ?_ (by omega)
  rintro g (rfl | hg)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)

end DenseMcsp
