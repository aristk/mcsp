/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.SeqUnion
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finite.Basic

set_option linter.unusedSectionVars false

/-!
# Stacking independent observations (§4.3, "Finishing the rank construction")

`T` independent copies of an observation family that is onto on every large subspace, followed by
a final family that is injective on every small subspace, give a map injective on `V` except with
the summed failure probabilities.
-/

namespace DenseMcsp

open Finset Module

variable {V Tg : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Tg] [Module (ZMod 2) Tg]
  [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) Tg]
  {S : Type} [Fintype S] [DecidableEq S] [Inhabited S] {T : ℕ}

/-- The subspace of `V` killed by the first `i` observations. -/
def Wsub (V0 : Submodule (ZMod 2) V) (o : S → V →ₗ[ZMod 2] Tg) (s : Fin T → S) (i : ℕ) :
    Submodule (ZMod 2) V :=
  V0 ⊓ ⨅ j : Fin T, ⨅ (_ : j.val < i), LinearMap.ker (o (s j))

theorem Wsub_zero (V0 : Submodule (ZMod 2) V) (o : S → V →ₗ[ZMod 2] Tg) (s : Fin T → S) :
    Wsub V0 o s 0 = V0 := by
  simp [Wsub]

theorem finrank_Wsub_succ (V0 : Submodule (ZMod 2) V) (o : S → V →ₗ[ZMod 2] Tg) (s : Fin T → S)
    (i : Fin T)
    (hsurj : Function.Surjective ((o (s i)).domRestrict (Wsub V0 o s i.val))) :
    finrank (ZMod 2) (Wsub V0 o s (i.val + 1)) + finrank (ZMod 2) Tg =
      finrank (ZMod 2) (Wsub V0 o s i.val) := by
  set W := Wsub V0 o s i.val with hW
  set φ := (o (s i)).domRestrict W with hφ
  have hmem : ∀ x : V, x ∈ Wsub V0 o s (i.val + 1) ↔ x ∈ W ∧ o (s i) x = 0 := by
    intro x
    simp only [Wsub, hW, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨h0, fun j hj => h1 j (by omega)⟩, h1 i (by omega)⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; exact h2
      · exact h1 j (by
          have : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega)
  have hle : Wsub V0 o s (i.val + 1) ≤ W := fun x hx => ((hmem x).1 hx).1
  have hker : LinearMap.ker φ = (Wsub V0 o s (i.val + 1)).comap W.subtype := by
    ext x
    simp only [LinearMap.mem_ker, hφ, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, hmem]
    constructor
    · intro h; exact ⟨x.2, h⟩
    · intro h; exact h.2
  have h1 : finrank (ZMod 2) (LinearMap.ker φ) = finrank (ZMod 2) (Wsub V0 o s (i.val + 1)) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [h3, finrank_top] at h2
  omega

theorem finrank_Wsub_le (V0 : Submodule (ZMod 2) V) (o : S → V →ₗ[ZMod 2] Tg) (s : Fin T → S)
    (κ R : ℕ) (hR : finrank (ZMod 2) V0 ≤ R)
    (hgood : ∀ i : Fin T, κ ≤ finrank (ZMod 2) (Wsub V0 o s i.val) →
      Function.Surjective ((o (s i)).domRestrict (Wsub V0 o s i.val)))
    (n : ℕ) (hn : n ≤ T) :
    finrank (ZMod 2) (Wsub V0 o s n) ≤ max κ (R - n * finrank (ZMod 2) Tg) := by
  induction n with
  | zero =>
    rw [Wsub_zero, Nat.zero_mul, Nat.sub_zero]
    exact hR.trans (le_max_right _ _)
  | succ n ih =>
    have ih' := ih (by omega)
    set i : Fin T := ⟨n, by omega⟩ with hi
    have hv : i.val = n := rfl
    by_cases hk : κ ≤ finrank (ZMod 2) (Wsub V0 o s n)
    · have hk' : κ ≤ finrank (ZMod 2) (Wsub V0 o s i.val) := by rw [hv]; exact hk
      have := finrank_Wsub_succ V0 o s i (hgood i hk')
      rw [hv] at this
      have e : (n + 1) * finrank (ZMod 2) Tg = n * finrank (ZMod 2) Tg + finrank (ZMod 2) Tg := by ring
      rw [e]
      omega
    · have hle : Wsub V0 o s (n + 1) ≤ Wsub V0 o s n := by
        intro x hx
        simp only [Wsub, Submodule.mem_inf, Submodule.mem_iInf] at hx ⊢
        exact ⟨hx.1, fun j hj => hx.2 j (by omega)⟩
      have := Submodule.finrank_mono hle
      have e : (n + 1) * finrank (ZMod 2) Tg = n * finrank (ZMod 2) Tg + finrank (ZMod 2) Tg := by ring
      rw [e]
      omega

open Classical in
theorem stack_injective {Fn : Type} [AddCommGroup Fn] [Module (ZMod 2) Fn] {F : Type} [Fintype F]
    [DecidableEq F]
    (V0 : Submodule (ZMod 2) V) (o : S → V →ₗ[ZMod 2] Tg) (f : F → V →ₗ[ZMod 2] Fn)
    (κ R : ℕ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hR : finrank (ZMod 2) V0 ≤ R)
    (hTm : R ≤ κ + T * finrank (ZMod 2) Tg)
    (hstage : ∀ W : Submodule (ZMod 2) V, W ≤ V0 → κ ≤ finrank (ZMod 2) W →
      ((univ.filter fun s : S => ¬ Function.Surjective ((o s).domRestrict W)).card : ℝ) ≤
        δ * Fintype.card S)
    (hfinal : ∀ W : Submodule (ZMod 2) V, W ≤ V0 → finrank (ZMod 2) W ≤ κ →
      ((univ.filter fun φ : F => ∃ x ∈ W, x ≠ 0 ∧ f φ x = 0).card : ℝ) ≤ ε * Fintype.card F) :
    ((univ.filter fun p : (Fin T → S) × F =>
        ∃ x ∈ V0, x ≠ 0 ∧ (∀ j, o (p.1 j) x = 0) ∧ f p.2 x = 0).card : ℝ) ≤
      (T * δ + ε) * (Fintype.card S : ℝ) ^ T * Fintype.card F := by
  classical
  let bad : Fin T → (Fin T → S) → Prop := fun i s =>
    κ ≤ finrank (ZMod 2) (Wsub V0 o s i.val) ∧
      ¬ Function.Surjective ((o (s i)).domRestrict (Wsub V0 o s i.val))
  have hWle : ∀ (s : Fin T → S) (i : ℕ), Wsub V0 o s i ≤ V0 := fun s i => inf_le_left
  have hWupd : ∀ (η : Fin T → S) (i : Fin T) (x : S), Wsub V0 o (Function.update η i x) i.val =
      Wsub V0 o η i.val := by
    intro η i x
    simp only [Wsub]
    congr 2
    funext j
    congr 1
    funext hj
    have : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
    simp [Function.update_of_ne this]
  have hbadupd : ∀ (i : Fin T) (η : Fin T → S) (x : S), bad i (Function.update η i x) ↔
      (κ ≤ finrank (ZMod 2) (Wsub V0 o η i.val) ∧
        ¬ Function.Surjective ((o x).domRestrict (Wsub V0 o η i.val))) := by
    intro i η x
    simp only [bad, Function.update_self]
    rw [hWupd]
  have hbad : ∀ i η, ((univ.filter fun x : S => bad i (Function.update η i x)).card : ℝ) ≤
      δ * Fintype.card S := by
    intro i η
    by_cases hk : κ ≤ finrank (ZMod 2) (Wsub V0 o η i.val)
    · have := hstage (Wsub V0 o η i.val) (hWle _ _) hk
      refine le_trans (le_of_eq ?_) this
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbadupd]
      simp [hk]
    · have : (univ.filter fun x : S => bad i (Function.update η i x)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbadupd, Finset.notMem_empty,
          iff_false, not_and]
        intro h; exact absurd h hk
      rw [this]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hseq := seq_union (B := T) (Ξ := S) bad δ hbad
  have hF0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ T := by positivity
  -- fibre counts over `s`
  have hterm : ∀ s : Fin T → S, ((univ.filter fun φ : F =>
        ∃ x ∈ V0, x ≠ 0 ∧ (∀ j, o (s j) x = 0) ∧ f φ x = 0).card : ℝ) ≤
      (if ∃ i, bad i s then (Fintype.card F : ℝ) else 0) + ε * Fintype.card F := by
    intro s
    by_cases hb : ∃ i, bad i s
    · simp only [hb, ite_true]
      have : ((univ.filter fun φ : F => ∃ x ∈ V0, x ≠ 0 ∧ (∀ j, o (s j) x = 0) ∧ f φ x = 0).card : ℝ)
          ≤ Fintype.card F := by exact_mod_cast Finset.card_filter_le _ _
      nlinarith [mul_nonneg hε hF0]
    · simp only [hb, ite_false, zero_add]
      push Not at hb
      have hgood : ∀ i : Fin T, κ ≤ finrank (ZMod 2) (Wsub V0 o s i.val) →
          Function.Surjective ((o (s i)).domRestrict (Wsub V0 o s i.val)) := by
        intro i hk
        by_contra hns
        exact hb i ⟨hk, hns⟩ |>.elim
      have hdim := finrank_Wsub_le V0 o s κ R hR hgood T le_rfl
      have hdim' : finrank (ZMod 2) (Wsub V0 o s T) ≤ κ := by
        refine hdim.trans ?_
        omega
      have := hfinal (Wsub V0 o s T) (hWle _ _) hdim'
      refine le_trans ?_ this
      exact_mod_cast Finset.card_le_card (fun φ hφ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
        obtain ⟨x, hx0, hxne, hxo, hxf⟩ := hφ
        refine ⟨x, ?_, hxne, hxf⟩
        simp only [Wsub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
        exact ⟨hx0, fun j _ => hxo j⟩)
  have hcount : ((univ.filter fun p : (Fin T → S) × F =>
        ∃ x ∈ V0, x ≠ 0 ∧ (∀ j, o (p.1 j) x = 0) ∧ f p.2 x = 0).card : ℝ) =
      ∑ s : Fin T → S, ((univ.filter fun φ : F =>
        ∃ x ∈ V0, x ≠ 0 ∧ (∀ j, o (s j) x = 0) ∧ f φ x = 0).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcount]
  calc _ ≤ ∑ s : Fin T → S, ((if ∃ i, bad i s then (Fintype.card F : ℝ) else 0) +
        ε * Fintype.card F) := Finset.sum_le_sum fun s _ => hterm s
    _ = (((univ.filter fun s : Fin T → S => ∃ i, bad i s).card : ℝ)) * Fintype.card F +
        (Fintype.card S : ℝ) ^ T * (ε * Fintype.card F) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      congr 1
      rw [Finset.card_filter]; push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    _ ≤ (T * δ * (Fintype.card S : ℝ) ^ T) * Fintype.card F +
        (Fintype.card S : ℝ) ^ T * (ε * Fintype.card F) := by
      gcongr
    _ = _ := by ring

end DenseMcsp
