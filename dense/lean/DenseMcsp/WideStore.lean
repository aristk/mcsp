/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideSlots

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Building the wide lookup inside a `Store`

`lt r idx f` is the table `x ↦ f (idx (row x))` of a function `f` of the slots. `LS W` is the set of
tables of the slot functions in `W` together with a base set `A₀`. The rules below add whole
families of slot functions at a stated cost.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

section LS

variable {n a : ℕ} {V : Type} (r : Fin a → Table n) (idx : Bits a → V) (A₀ : Set (Table n))

/-- The table of a slot function. -/
def lt (f : V → Bool) : Table n := fun x => f (idx (rowAt r x))

/-- The tables of the slot functions in `W`, together with `A₀`. -/
def LS (W : Set (V → Bool)) : Set (Table n) := (lt r idx) '' W ∪ A₀

variable {r idx A₀}

theorem LS.keep {W W' : Set (V → Bool)} {k k' : ℕ} (h : Store (LS r idx A₀ W') k) (sub : W ⊆ W')
    (le : k ≤ k') : Store (LS r idx A₀ W) k' := by
  refine h.keep ?_ le
  rintro f (⟨g, hg, rfl⟩ | hf)
  · exact Or.inl ⟨g, sub hg, rfl⟩
  · exact Or.inr hf

theorem LS.mem {W : Set (V → Bool)} {f : V → Bool} (hf : f ∈ W) : lt r idx f ∈ LS r idx A₀ W :=
  Or.inl ⟨f, hf, rfl⟩

/-- A family of gates over members of `W`. -/
theorem LS.gates {W : Set (V → Bool)} {k : ℕ} (h : Store (LS r idx A₀ W) k) {I : Type}
    [Fintype I] (F : I → V → Bool) (op : I → Gate) (f1 f2 : I → V → Bool)
    (h1 : ∀ i, f1 i ∈ W) (h2 : ∀ i, f2 i ∈ W)
    (hF : ∀ i s, F i s = op i (f1 i s) (f2 i s)) :
    Store (LS r idx A₀ (W ∪ Set.range F)) (k + Fintype.card I) := by
  have := h.bulk (fun i => lt r idx (F i)) 1 (fun i B j sub hb => by
    have g := hb.gate (op i) (f := lt r idx (f1 i)) (g := lt r idx (f2 i))
      (sub (LS.mem (h1 i))) (sub (LS.mem (h2 i)))
    have e : lt r idx (F i) = fun x => op i (lt r idx (f1 i) x) (lt r idx (f2 i) x) := by
      funext x; exact hF i _
    rw [e]; exact g)
  refine this.keep ?_ (by omega)
  rintro f (⟨g, hg | ⟨i, rfl⟩, rfl⟩ | hf)
  · exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inr hf)

/-- A family of masks (unions of rows); needs the decoder in the base set. -/
theorem LS.masks {W : Set (V → Bool)} {k : ℕ} (h : Store (LS r idx A₀ W) k)
    (hdec : ∀ w : Bits a, test r w ∈ A₀) {I : Type} [Fintype I] (F : I → V → Bool) :
    Store (LS r idx A₀ (W ∪ Set.range F)) (k + Fintype.card I * 2 ^ a) := by
  have := h.bulk (fun i => lt r idx (F i)) (2 ^ a) (fun i B j sub hb =>
    DenseMcsp.Store.liftMask hb r (fun w => sub (Or.inr (hdec w))) (fun ρ => F i (idx ρ)))
  refine this.keep ?_ le_rfl
  rintro f (⟨g, hg | ⟨i, rfl⟩, rfl⟩ | hf)
  · exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inr hf)

/-- XOR words at the level of slot functions. -/
def xorWs {V : Type} : ∀ {len : ℕ}, (V → Bool) → (Fin len → V → Bool) → Bits len → V → Bool
  | 0, K, _, _ => K
  | len + 1, K, M, u => fun s =>
      xorWs K (fun i => M i.succ) (fun i => u i.succ) s ^^ (u 0 && M 0 s)

theorem xorWs_none {V : Type} {s : V} : ∀ {len : ℕ} (K : V → Bool) (M : Fin len → V → Bool)
    (u : Bits len), (∀ o, M o s = false) → xorWs K M u s = K s
  | 0, K, M, u, _ => rfl
  | len + 1, K, M, u, h => by
      simp only [xorWs]
      rw [xorWs_none K (fun i => M i.succ) (fun i => u i.succ) (fun o => h _), h 0]
      simp

theorem xorWs_one {V : Type} {s : V} : ∀ {len : ℕ} (K : V → Bool) (M : Fin len → V → Bool)
    (u : Bits len) (o₀ : Fin len), M o₀ s = true → (∀ o, o ≠ o₀ → M o s = false) →
      xorWs K M u s = (K s ^^ u o₀)
  | 0, K, M, u, o₀, _, _ => o₀.elim0
  | len + 1, K, M, u, o₀, h1, h2 => by
      simp only [xorWs]
      revert h1 h2
      induction o₀ using Fin.cases with
      | zero =>
        intro h1 h2
        rw [xorWs_none K (fun i => M i.succ) (fun i => u i.succ)
          (fun o => h2 _ (Fin.succ_ne_zero o))]
        rw [h1]; simp
      | succ o₁ =>
        intro h1 h2
        rw [xorWs_one K (fun i => M i.succ) (fun i => u i.succ) o₁ h1
          (fun o ho => h2 _ (fun e => ho (Fin.succ_injective _ e)))]
        rw [h2 0 (Fin.succ_ne_zero o₁).symm]
        simp

theorem xorW_lt : ∀ {len : ℕ} (K : V → Bool) (M : Fin len → V → Bool) (u : Bits len),
    xorW (lt r idx K) (fun i => lt r idx (M i)) u = lt r idx (xorWs K M u)
  | 0, K, M, u => rfl
  | len + 1, K, M, u => by
      funext x
      simp only [xorW, xorWs]
      have := xorW_lt K (fun i => M i.succ) (fun i => u i.succ)
      rw [this]
      rfl

/-- Families of XOR words over a family of classes. -/
theorem LS.xorFam {W : Set (V → Bool)} {k : ℕ} (h : Store (LS r idx A₀ W) k) {C : Type}
    [Fintype C] (len : C → ℕ) (K : C → V → Bool) (M : ∀ c, Fin (len c) → V → Bool)
    (hK : ∀ c, K c ∈ W) (hM : ∀ c o, M c o ∈ W) :
    Store (LS r idx A₀ (W ∪ {f | ∃ c u, f = xorWs (K c) (M c) u})) (k + ∑ c, 2 ^ len c) := by
  have := DenseMcsp.Store.bulk_nu h (fun c => Set.range (xorW (lt r idx (K c))
      (fun o => lt r idx (M c o)))) (fun c => 2 ^ len c)
    (fun c B j sub hb => DenseMcsp.Store.xorWords hb (lt r idx (K c)) (sub (LS.mem (hK c)))
      (fun o => lt r idx (M c o)) (fun o => sub (LS.mem (hM c o))))
  refine this.keep ?_ le_rfl
  rintro f (⟨g, hg | ⟨c, u, rfl⟩, rfl⟩ | hf)
  · exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
  · refine Or.inl (Set.mem_iUnion.2 ⟨c, u, ?_⟩)
    exact xorW_lt (K c) (M c) u
  · exact Or.inr (Or.inr hf)

/-- Copies of `Φ` over members of `W`. -/
theorem LS.phis {W : Set (V → Bool)} {k : ℕ} (h : Store (LS r idx A₀ W) k) (hw : ℕ) {I : Type}
    [Fintype I] (F : I → V → Bool) (inp : I → Pos hw → V → Bool) (hin : ∀ i π, inp i π ∈ W)
    (hF : ∀ i s, F i s = phi hw (fun π => inp i π s)) :
    Store (LS r idx A₀ (W ∪ Set.range F)) (k + Fintype.card I * (3 * 2 ^ hw - 3)) := by
  have := h.bulk (fun i => lt r idx (F i)) (3 * 2 ^ hw - 3) (fun i B j sub hb => by
    have g := phi_store hw hb (fun π => lt r idx (inp i π)) (fun π => sub (LS.mem (hin i π)))
    have e : lt r idx (F i) = fun x => phi hw (fun π => lt r idx (inp i π) x) := by
      funext x; exact hF i _
    rw [e]; exact g)
  refine this.keep ?_ le_rfl
  rintro f (⟨g, hg | ⟨i, rfl⟩, rfl⟩ | hf)
  · exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inr hf)

/-- Disjunctions of `R + 1` members, one for each element of a family. -/
theorem LS.disjs {W : Set (V → Bool)} {k : ℕ} (h : Store (LS r idx A₀ W) k) (R : ℕ) {I : Type}
    [Fintype I] (F : I → V → Bool) (term : I → Fin (R + 1) → V → Bool)
    (hin : ∀ i b, term i b ∈ W) (hF : ∀ i s, F i s = decide (∃ b, term i b s = true)) :
    Store (LS r idx A₀ (W ∪ Set.range F)) (k + Fintype.card I * R) := by
  have := h.bulk (fun i => lt r idx (F i)) R (fun i B j sub hb => by
    have g := hb.disjoin (fun b => lt r idx (term i b)) (fun b => sub (LS.mem (hin i b)))
    have e : lt r idx (F i) = disj (fun b => lt r idx (term i b)) := by
      funext x
      simp only [lt, disj, word, hF, true_and]
    rw [e]; exact g)
  refine this.keep ?_ le_rfl
  rintro f (⟨g, hg | ⟨i, rfl⟩, rfl⟩ | hf)
  · exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inr hf)

/-- The constant `b` is free. -/
theorem LS.const {W : Set (V → Bool)} {k : ℕ} (h : Store (LS r idx A₀ W) k) (b : Bool) :
    Store (LS r idx A₀ (insert (fun _ => b) W)) k := by
  refine (h.constant b).keep ?_ le_rfl
  rintro f (⟨g, hg | hg, rfl⟩ | hf)
  · subst hg; exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Or.inl ⟨g, hg, rfl⟩)
  · exact Set.mem_insert_of_mem _ (Or.inr hf)

end LS

section Reach

variable {n a : ℕ} {V : Type} {r : Fin a → Table n} {idx : Bits a → V} {A₀ : Set (Table n)}

/-- The slot functions in `P` are available after `k` gates. -/
def Reach (r : Fin a → Table n) (idx : Bits a → V) (A₀ : Set (Table n)) (k : ℕ)
    (P : Set (V → Bool)) : Prop :=
  ∃ W, P ⊆ W ∧ Store (LS r idx A₀ W) k

theorem Reach.mono {k k' : ℕ} {P P' : Set (V → Bool)} (h : Reach r idx A₀ k P) (sub : P' ⊆ P)
    (le : k ≤ k') : Reach r idx A₀ k' P' := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨W, sub.trans hW, hs.keep subset_rfl le⟩

theorem Reach.start {k : ℕ} (h : Store A₀ k) : Reach r idx A₀ k ∅ :=
  ⟨∅, subset_rfl, h.keep (fun f hf => by
    rcases hf with ⟨g, hg, _⟩ | hf
    · exact absurd hg (Set.notMem_empty g)
    · exact hf) le_rfl⟩

theorem Reach.masks {k : ℕ} {P : Set (V → Bool)} (h : Reach r idx A₀ k P)
    (hdec : ∀ w : Bits a, test r w ∈ A₀) {I : Type} [Fintype I] (F : I → V → Bool) :
    Reach r idx A₀ (k + Fintype.card I * 2 ^ a) (P ∪ Set.range F) := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨W ∪ Set.range F, Set.union_subset_union_left _ hW, LS.masks hs hdec F⟩

theorem Reach.const {k : ℕ} {P : Set (V → Bool)} (h : Reach r idx A₀ k P) (b : Bool) :
    Reach r idx A₀ k (insert (fun _ => b) P) := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨insert (fun _ => b) W, Set.insert_subset_insert hW, LS.const hs b⟩

theorem Reach.gates {k : ℕ} {P : Set (V → Bool)} (h : Reach r idx A₀ k P) {I : Type} [Fintype I]
    (F : I → V → Bool) (op : I → Gate) (f1 f2 : I → V → Bool) (h1 : ∀ i, f1 i ∈ P)
    (h2 : ∀ i, f2 i ∈ P) (hF : ∀ i s, F i s = op i (f1 i s) (f2 i s)) :
    Reach r idx A₀ (k + Fintype.card I) (P ∪ Set.range F) := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨W ∪ Set.range F, Set.union_subset_union_left _ hW,
    LS.gates hs F op f1 f2 (fun i => hW (h1 i)) (fun i => hW (h2 i)) hF⟩

theorem Reach.xorFam {k : ℕ} {P : Set (V → Bool)} (h : Reach r idx A₀ k P) {C : Type} [Fintype C]
    (len : C → ℕ) (K : C → V → Bool) (M : ∀ c, Fin (len c) → V → Bool)
    (hK : ∀ c, K c ∈ P) (hM : ∀ c o, M c o ∈ P) :
    Reach r idx A₀ (k + ∑ c, 2 ^ len c) (P ∪ {f | ∃ c u, f = xorWs (K c) (M c) u}) := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨_, Set.union_subset_union_left _ hW, LS.xorFam hs len K M (fun c => hW (hK c))
    (fun c o => hW (hM c o))⟩

theorem Reach.xorFam' {k : ℕ} {P : Set (V → Bool)} (h : Reach r idx A₀ k P) {C : Type}
    [Fintype C] (len : C → ℕ) (K : C → V → Bool) (M : ∀ c, Fin (len c) → V → Bool)
    (hK : ∀ c, K c ∈ P) (hM : ∀ c o, M c o ∈ P) {Lb : Type} (F : Lb → V → Bool)
    (hF : ∀ lb, ∃ c u, F lb = xorWs (K c) (M c) u) :
    Reach r idx A₀ (k + ∑ c, 2 ^ len c) (P ∪ Set.range F) :=
  (h.xorFam len K M hK hM).mono (by
    rintro f (hf | ⟨lb, rfl⟩)
    · exact Or.inl hf
    · obtain ⟨c, u, e⟩ := hF lb
      exact Or.inr ⟨c, u, e⟩) le_rfl

theorem Reach.phis {k : ℕ} {P : Set (V → Bool)} (h : Reach r idx A₀ k P) (hw : ℕ) {I : Type}
    [Fintype I] (F : I → V → Bool) (inp : I → Pos hw → V → Bool) (hin : ∀ i π, inp i π ∈ P)
    (hF : ∀ i s, F i s = phi hw (fun π => inp i π s)) :
    Reach r idx A₀ (k + Fintype.card I * (3 * 2 ^ hw - 3)) (P ∪ Set.range F) := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨_, Set.union_subset_union_left _ hW, LS.phis hs hw F inp (fun i π => hW (hin i π)) hF⟩

theorem Reach.disjs {k : ℕ} {P : Set (V → Bool)} (h : Reach r idx A₀ k P) (R : ℕ) {I : Type}
    [Fintype I] (F : I → V → Bool) (term : I → Fin (R + 1) → V → Bool)
    (hin : ∀ i b, term i b ∈ P) (hF : ∀ i s, F i s = decide (∃ b, term i b s = true)) :
    Reach r idx A₀ (k + Fintype.card I * R) (P ∪ Set.range F) := by
  obtain ⟨W, hW, hs⟩ := h
  exact ⟨_, Set.union_subset_union_left _ hW, LS.disjs hs R F term (fun i b => hW (hin i b)) hF⟩

end Reach

end DenseMcsp
