/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.StoreXor

set_option linter.unusedSectionVars false

/-!
# Circuit costs of maps between arbitrary index types

`SC F c`: the map `F : (I → 𝔽₂) → (O → 𝔽₂)` is computed by `c` gates on top of any store that
holds its input wires. Closed under composition, pairing, re-indexing, with gate layers for
`+` and `*`.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank

/-- `F` costs `c` gates on top of a store holding the input wires. -/
def SC {I O : Type} (F : (I → ZMod 2) → (O → ZMod 2)) (c : ℕ) : Prop :=
  ∀ (n : ℕ) (t : I → Table n) (A : Set (Table n)) (k : ℕ), Store A k → (∀ i, t i ∈ A) →
    ∃ out : O → Table n, (∀ x o, val (out o x) = F (fun i => val (t i x)) o) ∧
      Store (Set.range out ∪ A) (k + c)

variable {I O P : Type}

theorem SC.mono {F : (I → ZMod 2) → (O → ZMod 2)} {c c' : ℕ} (h : SC F c) (hc : c ≤ c') :
    SC F c' := by
  intro n t A k hs ht
  obtain ⟨out, ho, st⟩ := h n t A k hs ht
  exact ⟨out, ho, st.keep (fun y hy => hy) (by omega)⟩

theorem SC.comp {G : (I → ZMod 2) → (O → ZMod 2)} {F : (O → ZMod 2) → (P → ZMod 2)} {c₁ c₂ : ℕ}
    (hG : SC G c₁) (hF : SC F c₂) : SC (F ∘ G) (c₁ + c₂) := by
  intro n t A k hs ht
  obtain ⟨o1, r1, s1⟩ := hG n t A k hs ht
  obtain ⟨o2, r2, s2⟩ := hF n o1 (Set.range o1 ∪ A) _ s1 (fun j => Or.inl ⟨j, rfl⟩)
  refine ⟨o2, fun x p => ?_, s2.keep ?_ (by omega)⟩
  · have hv : (fun j => val (o1 j x)) = G (fun i => val (t i x)) := funext fun j => r1 x j
    rw [r2 x p, hv]; rfl
  · rintro y (hy | hy)
    · exact Or.inl hy
    · exact Or.inr (Or.inr hy)

theorem SC.reindex_in {I' : Type} {F : (I → ZMod 2) → (O → ZMod 2)} {c : ℕ} (h : SC F c)
    (σ : I → I') : SC (fun x' : I' → ZMod 2 => F (fun i => x' (σ i))) c := by
  intro n t A k hs ht
  obtain ⟨out, ho, st⟩ := h n (fun i => t (σ i)) A k hs (fun i => ht _)
  exact ⟨out, ho, st⟩

theorem SC.reindex_out {O' : Type} {F : (I → ZMod 2) → (O → ZMod 2)} {c : ℕ} (h : SC F c)
    (σ : O' → O) : SC (fun x => fun o' => F x (σ o')) c := by
  intro n t A k hs ht
  obtain ⟨out, ho, st⟩ := h n t A k hs ht
  refine ⟨fun o' => out (σ o'), fun x o' => ho x (σ o'), st.keep ?_ (le_refl _)⟩
  rintro y (⟨o', rfl⟩ | hy)
  · exact Or.inl ⟨σ o', rfl⟩
  · exact Or.inr hy

/-- Wiring: outputs are copies of inputs. -/
theorem SC.wire (σ : O → I) : SC (fun (x : I → ZMod 2) (o : O) => x (σ o)) 0 := by
  intro n t A k hs ht
  refine ⟨fun o => t (σ o), fun x o => rfl, hs.keep ?_ (le_refl _)⟩
  rintro y (⟨o, rfl⟩ | hy)
  · exact ht _
  · exact hy

theorem SC.pair {O' : Type} {F : (I → ZMod 2) → (O → ZMod 2)} {G : (I → ZMod 2) → (O' → ZMod 2)}
    {c₁ c₂ : ℕ} (hF : SC F c₁) (hG : SC G c₂) :
    SC (fun x => Sum.elim (F x) (G x)) (c₁ + c₂) := by
  intro n t A k hs ht
  obtain ⟨o1, r1, s1⟩ := hF n t A k hs ht
  obtain ⟨o2, r2, s2⟩ := hG n t (Set.range o1 ∪ A) _ s1 (fun i => Or.inr (ht i))
  refine ⟨Sum.elim o1 o2, fun x o => ?_, s2.keep ?_ (by omega)⟩
  · rcases o with o | o
    · exact r1 x o
    · exact r2 x o
  · rintro y (⟨o, rfl⟩ | hy)
    · rcases o with o | o
      · exact Or.inr (Or.inl ⟨o, rfl⟩)
      · exact Or.inl ⟨o, rfl⟩
    · exact Or.inr (Or.inr hy)

theorem val_and (a b : Bool) : val (a && b) = val a * val b := by
  cases a <;> cases b <;> decide

/-- Gate layer: pointwise AND of two copies of the wires. -/
theorem SC.and_layer [Fintype I] :
    SC (fun (x : I ⊕ I → ZMod 2) (o : I) => x (Sum.inl o) * x (Sum.inr o)) (Fintype.card I) := by
  intro n t A k hs ht
  let f : I → Table n := fun o x => t (Sum.inl o) x && t (Sum.inr o) x
  have hb := hs.bulk f 1 (fun o B j sub hb =>
    hb.gate (fun p q => p && q) (sub (ht _)) (sub (ht _)))
  exact ⟨f, fun x o => val_and _ _, hb.keep (fun y hy => hy) (by omega)⟩

/-- Gate layer: pointwise XOR of two copies of the wires. -/
theorem SC.xor_layer [Fintype I] :
    SC (fun (x : I ⊕ I → ZMod 2) (o : I) => x (Sum.inl o) + x (Sum.inr o)) (Fintype.card I) := by
  intro n t A k hs ht
  let f : I → Table n := fun o x => t (Sum.inl o) x ^^ t (Sum.inr o) x
  have hb := hs.bulk f 1 (fun o B j sub hb =>
    hb.gate (fun p q => p ^^ q) (sub (ht _)) (sub (ht _)))
  exact ⟨f, fun x o => val_xor _ _, hb.keep (fun y hy => hy) (by omega)⟩

theorem SC.of_hasCost {a N : ℕ} {F : (Fin a → ZMod 2) → (Fin N → ZMod 2)} {c : ℕ}
    (h : HasCost F c) : SC F c := by
  intro n t A k hs ht
  obtain ⟨out, r, s⟩ := hascost_store h t A k hs ht
  exact ⟨out, fun x o => r o x, s⟩

theorem SC.toStoreCost {a N : ℕ} {F : (Fin a → ZMod 2) → (Fin N → ZMod 2)} {c : ℕ}
    (h : SC F c) : StoreCost F c := by
  intro n t A k hs ht
  obtain ⟨out, r, s⟩ := h n t A k hs ht
  exact ⟨out, fun o x => r x o, s⟩

theorem SC.congr {F F' : (I → ZMod 2) → (O → ZMod 2)} {c : ℕ} (h : SC F c) (e : F = F') :
    SC F' c := e ▸ h

/-- A sum of `n + 1` computable vectors: `n` XOR layers on top of the summands. -/
theorem SC.sumFin [Fintype O] {F : ℕ → (I → ZMod 2) → (O → ZMod 2)} {c : ℕ}
    (h : ∀ s, SC (F s) c) (n : ℕ) :
    SC (fun x o => ∑ s : Fin (n + 1), F s x o) ((n + 1) * c + n * Fintype.card O) := by
  induction n with
  | zero =>
    simpa using (h 0).mono (le_of_eq (by simp))
  | succ n ih =>
    have hp := SC.pair ih (h (n + 1))
    have hx := (SC.xor_layer (I := O))
    have hc := hp.comp hx
    refine SC.congr (hc.mono (c' := (n + 1 + 1) * c + (n + 1) * Fintype.card O) ?_) ?_
    · nlinarith
    · funext x o
      simp [Function.comp, Fin.sum_univ_castSucc]

/-- A sum over a nonempty finite index type. -/
theorem SC.sumType [Fintype O] {S : Type} [Fintype S] [Nonempty S]
    {F : S → (I → ZMod 2) → (O → ZMod 2)} {c : ℕ} (h : ∀ s, SC (F s) c) :
    SC (fun x o => ∑ s, F s x o) (Fintype.card S * c + (Fintype.card S - 1) * Fintype.card O) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card S = n + 1 :=
    ⟨Fintype.card S - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let e : S ≃ Fin (n + 1) := (Fintype.equivFinOfCardEq hn)
  have h' := SC.sumFin (F := fun m => if hm : m < n + 1 then F (e.symm ⟨m, hm⟩) else F (e.symm 0))
    (c := c) (fun m => by
      by_cases hm : m < n + 1
      · simpa [hm] using h (e.symm ⟨m, hm⟩)
      · simpa [hm] using h (e.symm 0)) n
  rw [hn]
  refine SC.congr (h'.mono (by simp)) ?_
  funext x o
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [m.2]

end DenseMcsp
