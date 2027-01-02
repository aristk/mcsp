/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Witness

namespace SuperlinearMcsp.Witness

open Research.B2 Filler
open scoped Classical

variable {N q : ℕ}

/-- Remove witness coordinates that the circuit never reads. The removed
coordinates contribute an independent factor to the accepting count. -/
theorem trim (V : Circuit (N + q)) :
    ∃ (s u : ℕ) (W : Circuit (N + s)),
      s + u = q ∧ s ≤ 2 * V.cost + 1 ∧ W.cost ≤ V.cost ∧
        ∀ x : Bits N, (accepted V x).card = 2 ^ u * (accepted W x).card := by
  classical
  let src : Fin (N + q) → Option (Fin q) :=
    Fin.addCases (fun _ ↦ none) (fun j ↦ some j)
  let S : Finset (Fin q) := Support.used src V
  let s : ℕ := S.card
  let u : ℕ := Sᶜ.card
  have hsle : S.card ≤ q := by simpa using (Finset.card_le_univ S)
  have hsu : s + u = q := by
    dsimp [s, u]
    simp only [Finset.card_compl, Fintype.card_fin]
    omega
  have hsupport : s ≤ 2 * V.cost + 1 := by
    dsimp [s, S]
    exact Support.used_bound src V
  let eS₀ : Fin s ≃ {j : Fin q // j ∈ S} := S.orderIsoOfFin rfl
  let eC₀ : Fin u ≃ {j : Fin q // j ∈ Sᶜ} := Sᶜ.orderIsoOfFin rfl
  let eS : Fin s ≃ (S : Set (Fin q)) :=
    eS₀.trans (Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl))
  let eC : Fin u ≃ (Sᶜ : Set (Fin q)) :=
    eC₀.trans (Equiv.subtypeEquivRight (by intro j; simp))
  let idx : Fin q ≃ Fin s ⊕ Fin u :=
    (Equiv.Set.sumCompl (S : Set (Fin q))).symm.trans (eS.sumCongr eC).symm
  let bitsEquiv : Bits q ≃ Bits s × Bits u :=
    (Equiv.piCongrLeft' (fun _ : Fin q ↦ Bool) idx).trans
      (Equiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin u ↦ Bool))
  let packed (y : Bits s) : Bits q := fun j ↦
    if hj : j ∈ S then y (eS.symm ⟨j, hj⟩) else false
  let σ : Fin (N + q) → Wire (N + s) :=
    Fin.addCases (fun i ↦ .input (Fin.castAdd s i))
      (fun j ↦ if hj : j ∈ S then
        .input (Fin.natAdd N (eS.symm ⟨j, hj⟩)) else .const false)
  let W : Circuit (N + s) := V.specialize σ
  have hbitsS (z : Bits q) (i : Fin s) :
      (bitsEquiv z).1 i = z (eS i).val := by
    change z (Equiv.Set.sumCompl (S : Set (Fin q)) (Sum.inl (eS i))) = z (eS i).val
    rw [Equiv.Set.sumCompl_apply_inl]
  have hbitsC (z : Bits q) (i : Fin u) :
      (bitsEquiv z).2 i = z (eC i).val := by
    change z (Equiv.Set.sumCompl (S : Set (Fin q)) (Sum.inr (eC i))) = z (eC i).val
    rw [Equiv.Set.sumCompl_apply_inr]
  have hσeval (x : Bits N) (y : Bits s) :
      (fun i ↦ (σ i).eval (Fin.append x y)) = Fin.append x (packed y) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [σ, Wire.eval, Fin.append_left]
    ·
      by_cases hj : j ∈ S <;> simp [σ, packed, hj, Wire.eval, Fin.append_right]
  have hW_eval (x : Bits N) (y : Bits s) :
      W.eval (Fin.append x y) = V.eval (Fin.append x (packed y)) := by
    change (V.specialize σ).eval _ = _
    rw [Circuit.eval_specialize]
    rw [hσeval]
  have hagree (x : Bits N) (z : Bits q) :
      Support.Agree src S (Fin.append x z)
        (Fin.append x (packed (bitsEquiv z).1)) := by
    intro i hi
    cases i using Fin.addCases with
    | left j => simp [Fin.append_left]
    | right j =>
      have hjS : j ∈ S := by
        have hsingle : ({j} : Finset (Fin q)) ⊆ S := by
          simpa [src] using hi
        exact Finset.singleton_subset_iff.mp hsingle
      have h := hbitsS z (eS.symm ⟨j, hjS⟩)
      simpa [Fin.append_right, packed, hjS] using h.symm
  have heval (x : Bits N) (z : Bits q) :
      V.eval (Fin.append x z) = W.eval (Fin.append x (bitsEquiv z).1) := by
    have hstable := Support.on_circuit src V (Fin.append x z)
      (Fin.append x (packed (bitsEquiv z).1)) (hagree x z)
    rw [hW_eval]
    exact hstable
  have hcard (x : Bits N) :
      (accepted V x).card =
        (Finset.univ.filter fun p : Bits s × Bits u =>
          W.eval (Fin.append x p.1) = true).card := by
    have himage : (accepted V x).image bitsEquiv =
        Finset.univ.filter (fun p : Bits s × Bits u =>
          W.eval (Fin.append x p.1) = true) := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← heval x z]
        exact (Finset.mem_filter.mp hz).2
      · intro hp
        refine Finset.mem_image.mpr ⟨bitsEquiv.symm p, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          have he : V.eval (Fin.append x (bitsEquiv.symm p)) =
              W.eval (Fin.append x p.1) := by
            simpa using heval x (bitsEquiv.symm p)
          rw [he]
          exact (Finset.mem_filter.mp hp).2
        · exact bitsEquiv.apply_symm_apply p
    have hcardImage : (accepted V x).card = ((accepted V x).image bitsEquiv).card :=
      (Finset.card_image_of_injective _ bitsEquiv.injective).symm
    exact hcardImage.trans (congrArg Finset.card himage)
  refine ⟨s, u, W, hsu, hsupport, Circuit.cost_specialize V σ, ?_⟩
  intro x
  rw [hcard]
  exact AppB.unread_card u (fun y : Bits s ↦ W.eval (Fin.append x y) = true)

end SuperlinearMcsp.Witness
