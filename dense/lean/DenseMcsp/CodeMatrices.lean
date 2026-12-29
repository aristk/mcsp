/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.Module.ZMod
import DenseMcsp.CodeTransp
import DenseMcsp.SeededPm

set_option linter.unusedSectionVars false

/-!
# The codes of Lemma 9 as matrices with circuit costs
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Finset
open scoped Classical

/-- Padding with zeros costs nothing: the constant wire is free. -/
theorem SC.pad (b c : ℕ) :
    SC (fun v : Fin b → ZMod 2 => (Fin.append v (fun _ : Fin c => (0 : ZMod 2)) : Fin (b + c) → ZMod 2)) 0 := by
  intro n t A k hs ht
  have hs' := hs.constant false
  refine ⟨fun i => Fin.addCases (fun q => t q) (fun _ => fun _ => false) i, ?_, hs'.keep ?_ (le_refl _)⟩
  · intro x o
    refine Fin.addCases (fun q => ?_) (fun q => ?_) o
    · simp [Fin.append_left]
    · simp [Fin.append_right, val]
  · rintro y (⟨o, rfl⟩ | hy)
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) o
      · simp only [Fin.addCases_left]; exact Set.mem_insert_of_mem _ (ht q)
      · simp only [Fin.addCases_right]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hy

variable {a N : ℕ}

/-- The matrix of an additive map between `𝔽₂`-vector spaces. -/
def codeMat (E : (Fin a → ZMod 2) → (Fin N → ZMod 2)) : Matrix (Fin N) (Fin a) (ZMod 2) :=
  fun i x => E (Pi.single x 1) i

theorem codeMat_mulVec (E : (Fin a → ZMod 2) → (Fin N → ZMod 2)) (hE : ∀ x y, E (x + y) = E x + E y)
    (x : Fin a → ZMod 2) : (codeMat E).mulVec x = E x := by
  funext k
  rw [add_map_basis E hE x k]
  simp only [Matrix.mulVec, dotProduct, codeMat]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem codeMat_transpose_mulVec (E : (Fin a → ZMod 2) → (Fin N → ZMod 2)) (w : Fin N → ZMod 2) :
    (codeMat E).transpose.mulVec w = transp E w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, codeMat, Matrix.transpose_apply, transp]

section DE

variable {κ : Type} [Fintype κ] {P : ℕ}

theorem lemma9_codes (b c : ℕ) (hcode : CodeAtT (b + c)) (eκP : κ × Fin P ≃ Fin (b + c)) :
    ∃ (Dm : Matrix (Fin (64 * (b + c))) (Fin b) (ZMod 2))
      (Em : Matrix (Fin (64 * (b + c))) (κ × Fin P) (ZMod 2)) (cD cE : ℕ),
      (∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : κ × Fin P → ZMod 2, x ≠ 0 →
        ∃ i, (Dm.mulVec v) i ≠ 0 ∧ (Em.mulVec x) i ≠ 0) ∧
      SC (fun v : Fin b → ZMod 2 => Dm.mulVec v) cD ∧ cD ≤ (16 + 2 ^ 21) * (b + c) ∧
      SC (fun w : Fin (64 * (b + c)) → ZMod 2 => Em.transpose.mulVec w) cE ∧
      cE ≤ (18 + 2 ^ 21) * (b + c) := by
  obtain ⟨N, hN, E, hcodeE, hadd, ⟨cD, hcD, hcD'⟩, cT, hcT, hcT'⟩ := hcode
  subst hN
  let Dm : Matrix (Fin (64 * (b + c))) (Fin b) (ZMod 2) := fun i k => E (Pi.single (Fin.castAdd c k) 1) i
  let Em : Matrix (Fin (64 * (b + c))) (κ × Fin P) (ZMod 2) := fun i l => codeMat E i (eκP l)
  have hDm : ∀ v, Dm.mulVec v = E (Fin.append v (fun _ : Fin c => (0 : ZMod 2))) := by
    intro v
    funext i
    rw [add_map_basis E hadd, Fin.sum_univ_add]
    simp only [Matrix.mulVec, dotProduct, Dm, Fin.append_left, Fin.append_right, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hEm : ∀ x, Em.mulVec x = E (fun y => x (eκP.symm y)) := by
    intro x
    rw [← codeMat_mulVec E hadd]
    funext i
    simp only [Matrix.mulVec, dotProduct, Em]
    rw [← Equiv.sum_comp eκP]
    simp
  refine ⟨Dm, Em, cD, cT, ?_, ?_, hcD', ?_, hcT'⟩
  · intro v hv x hx
    have hv' : (Fin.append v (fun _ : Fin c => (0 : ZMod 2))) ≠ 0 := by
      intro h
      apply hv
      funext k
      have := congrFun h (Fin.castAdd c k)
      simpa [Fin.append_left] using this
    have hx' : (fun y => x (eκP.symm y)) ≠ 0 := by
      intro h
      apply hx
      funext l
      have := congrFun h (eκP l)
      simpa using this
    obtain ⟨i, h1, h2⟩ := hcodeE.2 _ _ hv' hx'
    exact ⟨i, by rwa [hDm], by rwa [hEm]⟩
  · have h1 := (SC.pad b c).comp (SC.of_hasCost hcD)
    refine SC.congr (h1.mono (by omega)) ?_
    funext v
    rw [hDm]
    rfl
  · have h1 := (SC.of_hasCost hcT).reindex_out (fun l : κ × Fin P => eκP l)
    refine SC.congr h1 ?_
    funext w l
    simp only [Em]
    have := congrFun (codeMat_transpose_mulVec E w) (eκP l)
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rfl

end DE

section Fin

variable {ι G' : Type} [Fintype ι] [DecidableEq ι] [Fintype G'] [DecidableEq G'] {j M' : ℕ}

theorem lemma9_final_code (hcode : CodeAtT M') (eι : ι ≃ Fin M') (eblk : Fin j × G' ≃ Fin (64 * M')) :
    ∃ (Ec : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2)) (cF : ℕ),
      (∀ x, x ≠ 0 → 8 * M' ≤ (univ.filter fun p : Fin j × G' => Ec x p ≠ 0).card) ∧
      SC (fun w : Fin j × G' → ZMod 2 => fun c : ι => ∑ p, w p * Ec (Pi.single c 1) p) cF ∧
      cF ≤ (18 + 2 ^ 21) * M' := by
  obtain ⟨N, hN, E, hcodeE, hadd, _, cT, hcT, hcT'⟩ := hcode
  subst hN
  let f : (ι → ZMod 2) →+ (Fin j × G' → ZMod 2) :=
    { toFun := fun x p => E (fun y => x (eι.symm y)) (eblk p)
      map_zero' := by
        funext p
        have h0 : E 0 = 0 := by
          have := hadd 0 0
          simpa using this
        have : (fun y : Fin M' => (0 : ι → ZMod 2) (eι.symm y)) = (0 : Fin M' → ZMod 2) := rfl
        show E (fun y : Fin M' => (0 : ι → ZMod 2) (eι.symm y)) (eblk p) = 0
        rw [this, h0]; rfl
      map_add' := fun x y => by
        funext p
        exact congrFun (hadd (fun z => x (eι.symm z)) (fun z => y (eι.symm z))) (eblk p) }
  refine ⟨AddMonoidHom.toZModLinearMap 2 f, cT, ?_, ?_, hcT'⟩
  · intro x hx
    have hx' : (fun y => x (eι.symm y)) ≠ 0 := by
      intro h; apply hx; funext i; simpa using congrFun h (eι i)
    have h8 := hcodeE.1 _ hx'
    unfold wt at h8
    refine h8.trans (le_of_eq ?_)
    refine Finset.card_bij (fun k _ => eblk.symm k) (fun k hk => ?_) (fun a _ b _ h => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      show ¬ E (fun y => x (eι.symm y)) (eblk (eblk.symm k)) = 0
      rw [Equiv.apply_symm_apply]; exact hk
    · exact eblk.symm.injective h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨eblk p, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
  · have h1 := (SC.of_hasCost hcT).reindex_in (fun p : Fin (64 * M') => eblk.symm p)
    have h2 := h1.reindex_out (fun c : ι => eι c)
    refine SC.congr h2 ?_
    funext w c
    simp only [transp]
    rw [← Equiv.sum_comp eblk]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs : (fun y : Fin M' => (Pi.single c (1 : ZMod 2) : ι → ZMod 2) (eι.symm y)) =
        Pi.single (eι c) 1 := by
      funext y
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    simp [AddMonoidHom.toZModLinearMap, f, hs, mul_comm]

end Fin

end DenseMcsp
