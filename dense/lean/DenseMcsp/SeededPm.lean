/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.PmCircuit
import DenseMcsp.CondReindex

set_option linter.unusedSectionVars false

/-!
# The seeded map of Lemma 9 and its circuit, on concrete index types

Seeds `ξ = (stage seeds, final positions)`, data indexed by `(t, i, k)` or by a final block, the
column space `ι = κ × 𝔽₂^rg × Fin P`.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Finset Module
open scoped Classical

section Defs

variable (κ ι' : Type) (rg rg' T B j b : ℕ)

/-- Seeds of the construction. -/
abbrev Seeds : Type :=
  (Fin T → ((Fin B → (κ → (Fin rg → ZMod 2))) × (ι' → ZMod 2))) × (Fin j → (Fin rg' → ZMod 2))

/-- Coordinates of a seed. -/
abbrev SeedIdx : Type := (Fin T × ι') ⊕ ((Fin T × Fin B × κ × Fin rg) ⊕ (Fin j × Fin rg'))

/-- Coordinates of the data vector. -/
abbrev ObsIdx : Type := (Fin T × Fin B × Fin b) ⊕ Fin j

variable {κ ι' rg rg' T B j b}

/-- The value of a seed coordinate. -/
def seedVal (ξ : Seeds κ ι' rg rg' T B j) : SeedIdx κ ι' rg rg' T B j → ZMod 2
  | Sum.inl (t, q) => (ξ.1 t).2 q
  | Sum.inr (Sum.inl (t, i, k, a)) => (ξ.1 t).1 i k a
  | Sum.inr (Sum.inr (i, a)) => ξ.2 i a

/-- Regroup the seed and data coordinates into the input layout of `pm_full`. -/
def fullEquiv : FullIn κ ι' T B rg b j rg' ≃ SeedIdx κ ι' rg rg' T B j ⊕ ObsIdx T B j b where
  toFun
    | Sum.inl (Sum.inl zq) => Sum.inl (Sum.inl zq)
    | Sum.inl (Sum.inr (Sum.inl s)) => Sum.inl (Sum.inr (Sum.inl s))
    | Sum.inl (Sum.inr (Sum.inr y)) => Sum.inr (Sum.inl y)
    | Sum.inr (Sum.inl f) => Sum.inl (Sum.inr (Sum.inr f))
    | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl zq) => Sum.inl (Sum.inl zq)
    | Sum.inl (Sum.inr (Sum.inl s)) => Sum.inl (Sum.inr (Sum.inl s))
    | Sum.inl (Sum.inr (Sum.inr f)) => Sum.inr (Sum.inl f)
    | Sum.inr (Sum.inl y) => Sum.inl (Sum.inr (Sum.inr y))
    | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr i)
  left_inv x := by rcases x with (_ | _ | _) | (_ | _) <;> rfl
  right_inv x := by rcases x with (_ | _ | _) | (_ | _) <;> rfl

end Defs

section Sem

variable {κ ι' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι']
  {P rg rg' T B j b : ℕ}

/-- The input vector of `pm_full` for seed `ξ` and data `yO`. -/
def xFull (ξ : Seeds κ ι' rg rg' T B j) (yO : ObsIdx T B j b → ZMod 2) :
    FullIn κ ι' T B rg b j rg' → ZMod 2 :=
  fun f => Sum.elim (seedVal ξ) yO (fullEquiv f)

/-- The map computed by `pm_full`, as a function of its input vector. -/
def pmFormula (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    (Ec : ((κ × (Fin rg → ZMod 2) × Fin P) → ZMod 2) →ₗ[ZMod 2]
      (Fin j × (Fin rg' → ZMod 2) → ZMod 2))
    (x : FullIn κ ι' T B rg b j rg' → ZMod 2) (c : κ × (Fin rg → ZMod 2) × Fin P) : ZMod 2 :=
  (∑ s : Fin T × Fin B,
    (if (fun a => x (Sum.inl (Sum.inr (Sum.inl (s.1, s.2, c.1, a))))) = c.2.1
      then (1 : ZMod 2) else 0) *
    ((Hz D E (fun q => x (Sum.inl (Sum.inl (s.1, q))))).transpose.mulVec
      (fun k' => x (Sum.inl (Sum.inr (Sum.inr (s.1, s.2, k')))))) (c.1, c.2.2)) +
  ∑ i : Fin j, x (Sum.inr (Sum.inr i)) *
    Ec (Pi.single c 1) (i, fun a => x (Sum.inr (Sum.inl (i, a))))

theorem pmFormula_xFull (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    (Ec : ((κ × (Fin rg → ZMod 2) × Fin P) → ZMod 2) →ₗ[ZMod 2]
      (Fin j × (Fin rg' → ZMod 2) → ZMod 2))
    (ξ : Seeds κ ι' rg rg' T B j) (yO : ObsIdx T B j b → ZMod 2)
    (c : κ × (Fin rg → ZMod 2) × Fin P) :
    pmFormula D E Ec (xFull ξ yO) c =
      (LinearMap.toMatrix' (Psi (Fin rg → ZMod 2) (offC κ (Fin rg → ZMod 2) P) D E Ec T ξ)).transpose.mulVec
        yO c := by
  obtain ⟨k, g, r⟩ := c
  rw [Psi_transpose_concrete]
  unfold pmFormula
  rw [Fintype.sum_prod_type]
  rfl

end Sem

section Main

variable {κ ι' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι']
  {P rg rg' T B j b : ℕ}

theorem seeded_data (hT : 0 < T) (hB : 0 < B) (hP : 0 < (P : ℝ))
    (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : κ × Fin P → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (N0 κ' : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2b : (2 * b : ℝ) ≤ (N0 : ℝ) / Fintype.card (Fin rg → ZMod 2) - ε)
    (hκ : N0 + B * Fintype.card (κ × Fin P) ≤ κ')
    (Ec : ((κ × (Fin rg → ZMod 2) × Fin P) → ZMod 2) →ₗ[ZMod 2]
      (Fin j × (Fin rg' → ZMod 2) → ZMod 2)) (w0 : ℕ)
    (hEc : ∀ x, x ≠ 0 → w0 ≤ (univ.filter fun p : Fin j × (Fin rg' → ZMod 2) => Ec x p ≠ 0).card)
    (R : ℕ) (hTm : R ≤ κ' + T * (B * b)) {m' : ℕ}
    (eι : (κ × (Fin rg → ZMod 2) × Fin P) ≃ (Fin m' → Bool))
    {cD cE cF : ℕ} (hD : SC (fun v : Fin b → ZMod 2 => D.mulVec v) cD)
    (hE : SC (fun w : ι' → ZMod 2 => E.transpose.mulVec w) cE)
    (hF : SC (fun w : Fin j × (Fin rg' → ZMod 2) → ZMod 2 =>
      fun c : κ × (Fin rg → ZMod 2) × Fin P => ∑ p, w p * Ec (Pi.single c 1) p) cF) :
    ∃ (enc : Seeds κ ι' rg rg' T B j → Fin (Fintype.card (SeedIdx κ ι' rg rg' T B j)) → ZMod 2)
      (Am : Seeds κ ι' rg rg' T B j → (Fin (Fintype.card (ObsIdx T B j b)) → ZMod 2) →ₗ[ZMod 2]
        ((Fin m' → Bool) → ZMod 2))
      (Pm : (Fin (Fintype.card (SeedIdx κ ι' rg rg' T B j) + Fintype.card (ObsIdx T B j b)) →
          ZMod 2) → (Fin (Fintype.card (Fin m' → Bool)) → ZMod 2)) (c : ℕ),
      CondenserProp Am R
        (T * (B * Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) + B * (1 / 2) ^ b) +
          2 ^ κ' * Real.exp (-((w0 : ℝ) / Fintype.card (Fin rg' → ZMod 2)))) ∧
      (∀ ξ y, Pm (Fin.append (enc ξ) y) =
        fun i => Am ξ y ((Fintype.equivFin (Fin m' → Bool)).symm i)) ∧
      StoreCost Pm c ∧
      c = (T * B * ((cD + Fintype.card ι' + cE) +
          (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P)) +
        (T * B - 1) * (Fintype.card κ * 2 ^ rg * P)) +
       ((Fintype.card (Fin j) * (2 * 2 ^ rg') + Fintype.card (Fin j) * 2 ^ rg' * 1) + cF) +
       Fintype.card (κ × (Fin rg → ZMod 2) × Fin P) := by
  let eS := Fintype.equivFin (SeedIdx κ ι' rg rg' T B j)
  let eO := Fintype.equivFin (ObsIdx T B j b)
  let eN := Fintype.equivFin (Fin m' → Bool)
  let eF : (Fin (Fintype.card (ObsIdx T B j b)) → ZMod 2) ≃ₗ[ZMod 2] (ObsIdx T B j b → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eO
  let eE : ((κ × (Fin rg → ZMod 2) × Fin P) → ZMod 2) ≃ₗ[ZMod 2] ((Fin m' → Bool) → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eι.symm
  let Bm : Seeds κ ι' rg rg' T B j → (ObsIdx T B j b → ZMod 2) →ₗ[ZMod 2]
      ((κ × (Fin rg → ZMod 2) × Fin P) → ZMod 2) := fun ξ =>
    (LinearMap.toMatrix' (Psi (Fin rg → ZMod 2) (offC κ (Fin rg → ZMod 2) P) D E Ec T ξ)).transpose.mulVecLin
  have hcond := lemma9_condenser (Fin rg → ZMod 2) (blockSpec_offC) hP D E hint N0 κ' hε h2b hκ
    Ec w0 hEc T R hTm
  have hSC : SC (pmFormula D E Ec) _ := pm_full hT hB D E Ec hD hE hF
  refine ⟨fun ξ i => seedVal ξ (eS.symm i),
    fun ξ => (eE : _ →ₗ[ZMod 2] _).comp ((Bm ξ).comp (eF : _ →ₗ[ZMod 2] _)),
    fun v i => pmFormula D E Ec (fun f => (Sum.elim (fun s => v (Fin.castAdd _ (eS s)))
        (fun o => v (Fin.natAdd _ (eO o))) (fullEquiv f))) (eι.symm (eN.symm i)), _,
    CondenserProp.reindex hcond eF eE, ?_, ?_, rfl⟩
  · intro ξ y
    funext i
    have h := pmFormula_xFull D E Ec ξ (fun o => y (eO o)) (eι.symm (eN.symm i))
    have hx : (fun f => Sum.elim (fun s => (Fin.append (fun i => seedVal ξ (eS.symm i)) y :
          Fin (Fintype.card (SeedIdx κ ι' rg rg' T B j) + Fintype.card (ObsIdx T B j b)) → ZMod 2)
            (Fin.castAdd _ (eS s)))
        (fun o => (Fin.append (fun i => seedVal ξ (eS.symm i)) y :
          Fin (Fintype.card (SeedIdx κ ι' rg rg' T B j) + Fintype.card (ObsIdx T B j b)) → ZMod 2)
            (Fin.natAdd _ (eO o))) (fullEquiv f)) = xFull ξ (fun o => y (eO o)) := by
      funext f
      unfold xFull
      rcases fullEquiv f with s | o
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    show pmFormula D E Ec _ _ = _
    rw [hx]
    refine h.trans ?_
    rfl
  · have h1 := hSC.reindex_in (fun f : FullIn κ ι' T B rg b j rg' =>
      (Sum.elim (fun s => Fin.castAdd (Fintype.card (ObsIdx T B j b)) (eS s))
        (fun o => Fin.natAdd (Fintype.card (SeedIdx κ ι' rg rg' T B j)) (eO o)) (fullEquiv f) :
      Fin (Fintype.card (SeedIdx κ ι' rg rg' T B j) + Fintype.card (ObsIdx T B j b))))
    have h2 := h1.reindex_out (fun i : Fin (Fintype.card (Fin m' → Bool)) => eι.symm (eN.symm i))
    refine SC.toStoreCost (SC.congr h2 ?_)
    funext v i
    congr 1
    funext f
    generalize fullEquiv f = q
    rcases q with s | o <;> rfl

end Main

end DenseMcsp
