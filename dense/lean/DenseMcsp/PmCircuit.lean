/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.StageCircuit
import DenseMcsp.PsiConcrete

set_option linter.unusedSectionVars false

/-!
# The circuit for the stage part of `Ψ_ξᵀ`
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {P rg b T B : ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- Input layout of the stage part: seeds `z_t`, selectors `ω_{t,i}(k)` and data `y_{t,i}`. -/
abbrev StageIn (κ ι' : Type) (T B rg b : ℕ) : Type :=
  (Fin T × ι') ⊕ ((Fin T × Fin B × κ × Fin rg) ⊕ (Fin T × Fin B × Fin b))

theorem stage_one (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    {cD cE : ℕ} (hD : SC (fun v : Fin b → ZMod 2 => D.mulVec v) cD)
    (hE : SC (fun w : ι' → ZMod 2 => E.transpose.mulVec w) cE) (t : Fin T) (i : Fin B) :
    SC (fun (x : StageIn κ ι' T B rg b → ZMod 2) (o : κ × (Fin rg → ZMod 2) × Fin P) =>
        (if (fun a => x (Sum.inr (Sum.inl (t, i, o.1, a)))) = o.2.1 then (1 : ZMod 2) else 0) *
          ((Hz D E (fun q => x (Sum.inl (t, q)))).transpose.mulVec
            (fun k' => x (Sum.inr (Sum.inr (t, i, k'))))) (o.1, o.2.2))
      ((cD + Fintype.card ι' + cE) + (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P)) := by
  have hz := (SC.hz_transp D E hD hE).reindex_in
    (fun q : ι' ⊕ Fin b => (match q with
      | Sum.inl q => Sum.inl (t, q)
      | Sum.inr k' => Sum.inr (Sum.inr (t, i, k')) : StageIn κ ι' T B rg b))
  have hs := SC.wire (I := StageIn κ ι' T B rg b) (O := κ × Fin rg)
    (fun p => Sum.inr (Sum.inl (t, i, p.1, p.2)))
  have hp := SC.pair hs hz
  have hc := hp.comp (SC.scatterZ (κ := κ) (rg := rg) (P := P))
  refine SC.congr (hc.mono (le_of_eq (by ring))) ?_
  funext x o
  rfl

theorem stage_part (hT : 0 < T) (hB : 0 < B) (D : Matrix ι' (Fin b) (ZMod 2))
    (E : Matrix ι' (κ × Fin P) (ZMod 2))
    {cD cE : ℕ} (hD : SC (fun v : Fin b → ZMod 2 => D.mulVec v) cD)
    (hE : SC (fun w : ι' → ZMod 2 => E.transpose.mulVec w) cE) :
    SC (fun (x : StageIn κ ι' T B rg b → ZMod 2) (o : κ × (Fin rg → ZMod 2) × Fin P) =>
        ∑ s : Fin T × Fin B,
        (if (fun a => x (Sum.inr (Sum.inl (s.1, s.2, o.1, a)))) = o.2.1 then (1 : ZMod 2) else 0) *
          ((Hz D E (fun q => x (Sum.inl (s.1, q)))).transpose.mulVec
            (fun k' => x (Sum.inr (Sum.inr (s.1, s.2, k'))))) (o.1, o.2.2))
      (T * B * ((cD + Fintype.card ι' + cE) +
          (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P)) +
        (T * B - 1) * (Fintype.card κ * 2 ^ rg * P)) := by
  have : Nonempty (Fin T × Fin B) := ⟨(⟨0, hT⟩, ⟨0, hB⟩)⟩
  have h := SC.sumType (O := κ × (Fin rg → ZMod 2) × Fin P) (S := Fin T × Fin B)
    (F := fun s x o =>
        (if (fun a => x (Sum.inr (Sum.inl (s.1, s.2, o.1, a)))) = o.2.1 then (1 : ZMod 2) else 0) *
          ((Hz D E (fun q => x (Sum.inl (s.1, q)))).transpose.mulVec
            (fun k' => x (Sum.inr (Sum.inr (s.1, s.2, k'))))) (o.1, o.2.2))
    (c := (cD + Fintype.card ι' + cE) +
          (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P))
    (fun s => stage_one D E hD hE s.1 s.2)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card] at h
  exact h.mono (le_of_eq (by ring))

/-- Input layout of the final sample: the position choice in each block, and the data. -/
abbrev FinalIn (j rg' : ℕ) : Type := (Fin j × Fin rg') ⊕ Fin j

theorem final_part {ι : Type} [Fintype ι] [DecidableEq ι] {j rg' : ℕ}
    (Ec : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × (Fin rg' → ZMod 2) → ZMod 2)) {cF : ℕ}
    (hF : SC (fun w : Fin j × (Fin rg' → ZMod 2) → ZMod 2 =>
      fun c : ι => ∑ p, w p * Ec (Pi.single c 1) p) cF) :
    SC (fun (x : FinalIn j rg' → ZMod 2) (c : ι) =>
        ∑ i : Fin j, x (Sum.inr i) * Ec (Pi.single c 1) (i, fun a => x (Sum.inl (i, a))))
      ((Fintype.card (Fin j) * (2 * 2 ^ rg') + Fintype.card (Fin j) * 2 ^ rg' * 1) + cF) := by
  have h0 := (SC.scatterZ (κ := Fin j) (rg := rg') (P := 1)).reindex_in
    (fun q : (Fin j × Fin rg') ⊕ (Fin j × Fin 1) => (match q with
      | Sum.inl q => Sum.inl q
      | Sum.inr q => Sum.inr q.1 : FinalIn j rg'))
  have h1 := h0.reindex_out
    (fun p : Fin j × (Fin rg' → ZMod 2) => (p.1, p.2, (0 : Fin 1)))
  have h2 := h1.comp hF
  refine SC.congr h2 ?_
  funext x c
  simp only [Function.comp]
  have key : ∀ i : Fin j, ∑ g : Fin rg' → ZMod 2,
      (if (fun a => x (Sum.inl (i, a))) = g then (1 : ZMod 2) else 0) * x (Sum.inr (i, 0).1) *
        Ec (Pi.single c 1) (i, g) =
      x (Sum.inr i) * Ec (Pi.single c 1) (i, fun a => x (Sum.inl (i, a))) := by
    intro i
    rw [Finset.sum_eq_single (fun a => x (Sum.inl (i, a)))]
    · simp
    · intro g _ hg
      have : ¬ (fun a => x (Sum.inl (i, a))) = g := fun h => hg h.symm
      simp [this]
    · simp
  rw [← Finset.sum_congr rfl fun i _ => key i, Fintype.sum_prod_type]

/-- Full input layout: stage inputs and final-sample inputs. -/
abbrev FullIn (κ ι' : Type) (T B rg b j rg' : ℕ) : Type :=
  StageIn κ ι' T B rg b ⊕ FinalIn j rg'

theorem pm_full (hT : 0 < T) (hB : 0 < B) (D : Matrix ι' (Fin b) (ZMod 2))
    (E : Matrix ι' (κ × Fin P) (ZMod 2)) {j rg' : ℕ}
    (Ec : ((κ × (Fin rg → ZMod 2) × Fin P) → ZMod 2) →ₗ[ZMod 2]
      (Fin j × (Fin rg' → ZMod 2) → ZMod 2))
    {cD cE cF : ℕ} (hD : SC (fun v : Fin b → ZMod 2 => D.mulVec v) cD)
    (hE : SC (fun w : ι' → ZMod 2 => E.transpose.mulVec w) cE)
    (hF : SC (fun w : Fin j × (Fin rg' → ZMod 2) → ZMod 2 =>
      fun c : κ × (Fin rg → ZMod 2) × Fin P => ∑ p, w p * Ec (Pi.single c 1) p) cF) :
    SC (fun (x : FullIn κ ι' T B rg b j rg' → ZMod 2) (c : κ × (Fin rg → ZMod 2) × Fin P) =>
        (∑ s : Fin T × Fin B,
          (if (fun a => x (Sum.inl (Sum.inr (Sum.inl (s.1, s.2, c.1, a))))) = c.2.1
            then (1 : ZMod 2) else 0) *
          ((Hz D E (fun q => x (Sum.inl (Sum.inl (s.1, q))))).transpose.mulVec
            (fun k' => x (Sum.inl (Sum.inr (Sum.inr (s.1, s.2, k')))))) (c.1, c.2.2)) +
        ∑ i : Fin j, x (Sum.inr (Sum.inr i)) *
          Ec (Pi.single c 1) (i, fun a => x (Sum.inr (Sum.inl (i, a)))))
      ((T * B * ((cD + Fintype.card ι' + cE) +
          (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P)) +
        (T * B - 1) * (Fintype.card κ * 2 ^ rg * P)) +
       ((Fintype.card (Fin j) * (2 * 2 ^ rg') + Fintype.card (Fin j) * 2 ^ rg' * 1) + cF) +
       Fintype.card (κ × (Fin rg → ZMod 2) × Fin P)) := by
  have h1 := (stage_part (rg := rg) hT hB D E hD hE).reindex_in
    (fun q : StageIn κ ι' T B rg b => (Sum.inl q : FullIn κ ι' T B rg b j rg'))
  have h2 := (final_part Ec hF).reindex_in
    (fun q : FinalIn j rg' => (Sum.inr q : FullIn κ ι' T B rg b j rg'))
  have h3 := (SC.pair h1 h2).comp
    (SC.xor_layer (I := κ × (Fin rg → ZMod 2) × Fin P))
  exact h3

end DenseMcsp
