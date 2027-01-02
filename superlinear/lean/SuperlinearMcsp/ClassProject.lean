/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassGrid

/-!
# Reindexing the parity probe and its accepted set at no gate cost
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open scoped Classical

variable {h a d w F n D q N T cost : ℕ}

open Finset

/-- A common filler for any a priori bound on the permitted tables. -/
theorem counted {ℓ : ℕ} (idx : Fin N ≃ Bits n) (hr : T+F+T ≤ N)
    (A : Finset (Table n)) (hc : A.card ≤ 2^(F+ℓ)) :
    ∃ f : Bits F, (univ.filter fun x : Bits (T+T) ↦ table idx T f x ∈ A).card ≤ 2^ℓ := by
  let code := fun z : Bits F × Bits (T+T) ↦ table idx T z.1 z.2
  let pairs := (univ ×ˢ univ).filter fun z ↦ code z ∈ A
  have hh : pairs.card ≤ A.card := by
    apply card_le_card_of_injOn code
    · exact fun _ hx ↦ (mem_filter.mp hx).2
    · exact (Filler.injective idx hr).injOn
  by_contra! hbad
  have he : pairs.card =
      ∑ f : Bits F, (univ.filter fun x : Bits (T+T) ↦ table idx T f x ∈ A).card := by
    simp only [pairs,card_filter,sum_product,code]
  have hlt : (∑ _f : Bits F, 2^ℓ) < pairs.card := he ▸
    sum_lt_sum_of_nonempty univ_nonempty (fun f _ ↦ hbad f)
  rw [sum_const,card_univ,Filler.size,smul_eq_mul,← pow_add] at hlt
  exact hlt.not_ge (hh.trans hc)

def Covers (idx : Fin N ≃ Bits n) (V : Circuit (N+q)) (D cost : ℕ)
    (P Q : Table n → Prop) (A : Finset (Table n)) :=
  ∀ X : Table n,
    (small X D cost → P X → parity V (fun i ↦ X (idx i)) = 1) ∧
    (Q X → parity V (fun i ↦ X (idx i)) ≠ 0 → X ∈ A)

theorem project_counted {A : Finset (Table n)} {idx idx₀ : Fin N ≃ Bits n} {V : Circuit (N+q)} {P Q : Table n → Prop}
    (e : Split h a d)
    (hs : ∀ (f : Bits F) (x : Bits (2^a*(2^d*w)+2^a*(2^d*w))),
      let X := table idx (2^h*w) f (x ∘ reindex e w)
      Q X ∧ (Permuted (2^a) (2^d*w) x → small X D cost ∧ P X))
    (hr : 2^h*w+F+2^h*w ≤ N) (hc : A.card ≤ 2^(F+(2^h*w+(2^h*w)/2^264)))
    (hv : Covers idx₀ V D cost P Q A) :
    ∃ p : ParityProbe (2^a*(2^d*w)), p.cost ≤ q+V.cost ∧ p.Admits (2^a) (2^d*w) := by
  obtain ⟨f,hf⟩ := counted idx hr A hc
  let pins := fun i ↦ (pin (2^h*w) f (idx.symm (idx₀ i))).rename
    (fun j ↦ .input (reindex e w j))
  obtain ⟨p,hp,he⟩ := restrict_parity V pins
  have he' (x) : p.score x =
      parity V (fun i ↦ table idx (2^h*w) f (x ∘ reindex e w) (idx₀ i)) := by
    rw [he]
    simp only [pins,Wire.eval_rename]
    rfl
  refine ⟨p,hp,fun x hx ↦ ?_,?_⟩
  · rw [he']
    exact (hv _).1 ((hs f x).2 hx).1 ((hs f x).2 hx).2
  · have eq : 2^h*w = 2^a*(2^d*w) := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (wordIndex e w)
    have hcard : (univ.filter fun x ↦ table idx (2^h*w) f x ∈ A).card ≤
        2^(2^a*(2^d*w)+(2^a*(2^d*w))/2^264) := by
      exact hf.trans (by rw [eq])
    refine le_trans (Finset.card_le_card_of_injOn (fun x ↦ x ∘ reindex e w) ?_ ?_) hcard
    · intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      rw [he'] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hv _).2 (hs f x).1 hh⟩
    · intro x _ y _ hxy
      funext i
      obtain ⟨j,rfl⟩ := (reindex e w).surjective i
      exact congrFun hxy j

end SuperlinearMcsp.RowClass
