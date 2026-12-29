/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.GroupHits
import DenseMcsp.Triangular
import DenseMcsp.ReusedMatrix
import DenseMcsp.SeqUnion

set_option linter.unusedSectionVars false

/-!
# Joint ontoness of one stage (§4.2, "Reusing one matrix", last paragraph)

`B` groups, one map `H` applied to each; if `H` maps the image of `W_i` (vectors of `W` vanishing
on all coordinates of the earlier groups) in group `i` onto the target, the joint map is onto.
-/

namespace DenseMcsp

open Finset Module

section Joint

variable {ι L : Type} {Γ : Type} {b B : ℕ}

/-- Restriction along a group `γ : L → ι`. -/
def resG (γ : L → ι) : (ι → ZMod 2) →ₗ[ZMod 2] (L → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) γ

theorem tri_onto {V T : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup T]
    [Module (ZMod 2) T] (W : Submodule (ZMod 2) V) (f : ℕ → V →ₗ[ZMod 2] T) (n : ℕ)
    (h : ∀ i < n, ∀ t : T, ∃ w ∈ W, (∀ j < i, f j w = 0) ∧ f i w = t) (y : ℕ → T) :
    ∃ w ∈ W, ∀ i < n, f i w = y i := by
  induction n with
  | zero => exact ⟨0, W.zero_mem, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨w0, hw0, hw0f⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨u, hu, hu0, hun⟩ := h n (by omega) (y n - f n w0)
    refine ⟨w0 + u, W.add_mem hw0 hu, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [map_add, hw0f i hlt, hu0 i hlt, add_zero]
    · rw [map_add, hun]; abel

/-- Vectors of `W` vanishing on all coordinates of the first `i` groups. -/
def Wg (W : Submodule (ZMod 2) (ι → ZMod 2)) (γ : Γ → L → ι) (g : Fin B → Γ) (i : ℕ) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  W ⊓ ⨅ j : Fin B, ⨅ (_ : j.val < i), LinearMap.ker (resG (γ (g j)))

theorem joint_onto (W : Submodule (ZMod 2) (ι → ZMod 2)) (γ : Γ → L → ι) (g : Fin B → Γ)
    (H : (L → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2))
    (hsurj : ∀ i : Fin B, ∀ t : Fin b → ZMod 2,
      ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))), H u = t)
    (y : Fin B → Fin b → ZMod 2) :
    ∃ w ∈ W, ∀ i : Fin B, H (resG (γ (g i)) w) = y i := by
  classical
  let f : ℕ → (ι → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2) := fun i =>
    if h : i < B then H.comp (resG (γ (g ⟨i, h⟩))) else 0
  obtain ⟨w, hw, hwf⟩ := tri_onto W f B (fun i hi t => by
    obtain ⟨u, ⟨x, hx, hxu⟩, hHu⟩ := hsurj ⟨i, hi⟩ t
    refine ⟨x, (Submodule.mem_inf.mp hx).1, fun j hj => ?_, ?_⟩
    · have hjB : j < B := by omega
      have := (Submodule.mem_inf.mp hx).2
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at this
      simp only [f, hjB, dite_true, LinearMap.comp_apply, this ⟨j, hjB⟩ hj, map_zero]
    · simp only [f, hi, dite_true, LinearMap.comp_apply]
      rw [hxu]; exact hHu)
    (fun i => if h : i < B then y ⟨i, h⟩ else 0)
  refine ⟨w, hw, fun i => ?_⟩
  have := hwf i.val i.2
  simpa [f, i.2] using this

theorem finrank_Wg [Fintype ι] [Fintype L] (W : Submodule (ZMod 2) (ι → ZMod 2)) (γ : Γ → L → ι)
    (g : Fin B → Γ) (i : ℕ) :
    finrank (ZMod 2) W ≤ finrank (ZMod 2) (Wg W γ g i) + B * Fintype.card L := by
  classical
  let Φ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin B → L → ZMod 2) :=
    LinearMap.pi fun j => if j.val < i then resG (γ (g j)) else 0
  have hle : Wg W γ g i ≤ W := inf_le_left
  have hker : LinearMap.ker (Φ.domRestrict W) = (Wg W γ g i).comap W.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, Wg,
      Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro h
      refine ⟨x.2, fun j hj => ?_⟩
      have := congrFun h j
      simpa [Φ, hj] using this
    · rintro ⟨_, h⟩
      funext j
      by_cases hj : j.val < i
      · simpa [Φ, hj] using h j hj
      · simp [Φ, hj]
  have h1 : finrank (ZMod 2) (LinearMap.ker (Φ.domRestrict W)) =
      finrank (ZMod 2) (Wg W γ g i) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h2 := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict W)
  have h3 : finrank (ZMod 2) (LinearMap.range (Φ.domRestrict W)) ≤ B * Fintype.card L := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  omega

end Joint

section Fail

variable {ι L Γ ι' : Type} {b B : ℕ} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Fintype ι'] [DecidableEq ι']

theorem Wg_update (W : Submodule (ZMod 2) (ι → ZMod 2)) (γ : Γ → L → ι) (η : Fin B → Γ)
    (i : Fin B) (x : Γ) : Wg W γ (Function.update η i x) i.val = Wg W γ η i.val := by
  simp only [Wg]
  congr 2
  funext j
  congr 1
  funext hj
  have : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
  simp [Function.update_of_ne this]

open Classical in
/-- Fixed good groups: the failure over the matrix seed `z`. -/
theorem z_fail (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' L (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : L → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (γ : Γ → L → ι) (g : Fin B → Γ)
    (hgood : ∀ i : Fin B, 2 * b ≤ finrank (ZMod 2) ((Wg W γ g i.val).map (resG (γ (g i)))))
    :
    (((univ.filter fun z : ι' → ZMod 2 => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E z).mulVec (resG (γ (g i)) w) = y i).card : ℕ) : ℝ) ≤
      B * (1 / 2) ^ b * Fintype.card (ι' → ZMod 2) := by
  classical
  have hsub : (univ.filter fun z : ι' → ZMod 2 => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E z).mulVec (resG (γ (g i)) w) = y i) ⊆
      univ.biUnion fun i : Fin B => univ.filter fun z : ι' → ZMod 2 =>
        ¬ ∀ t : Fin b → ZMod 2, ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))),
          (Hz D E z).mulVec u = t := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hz ⊢
    by_contra hcon
    push Not at hcon
    exact hz (fun y => joint_onto W γ g (Hz D E z).mulVecLin
      (fun i t => by simpa using hcon i t) y)
  have hone : ∀ i : Fin B, (((univ.filter fun z : ι' → ZMod 2 =>
        ¬ ∀ t : Fin b → ZMod 2, ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))),
          (Hz D E z).mulVec u = t).card : ℕ) : ℝ) ≤ (1 / 2) ^ b * Fintype.card (ι' → ZMod 2) := by
    intro i
    have h := reused_matrix D E hint ((Wg W γ g i.val).map (resG (γ (g i))))
    have h2 : ((2 : ℝ) ^ (2 * b)) ≤ 2 ^ finrank (ZMod 2)
        ((Wg W γ g i.val).map (resG (γ (g i)))) :=
      pow_le_pow_right₀ (by norm_num) (hgood i)
    have h' : (((univ.filter fun z : ι' → ZMod 2 =>
        ¬ ∀ t : Fin b → ZMod 2, ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))),
          (Hz D E z).mulVec u = t).card : ℕ) : ℝ) *
        2 ^ finrank (ZMod 2) ((Wg W γ g i.val).map (resG (γ (g i)))) ≤
        2 ^ b * Fintype.card (ι' → ZMod 2) := by exact_mod_cast h
    have hc0 : (0 : ℝ) ≤ (((univ.filter fun z : ι' → ZMod 2 =>
        ¬ ∀ t : Fin b → ZMod 2, ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))),
          (Hz D E z).mulVec u = t).card : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have h4 : (((univ.filter fun z : ι' → ZMod 2 =>
        ¬ ∀ t : Fin b → ZMod 2, ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))),
          (Hz D E z).mulVec u = t).card : ℕ) : ℝ) * 2 ^ (2 * b) ≤
        2 ^ b * Fintype.card (ι' → ZMod 2) := h3.trans h'
    have h5 : (2 : ℝ) ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    rw [h5] at h4
    have hp : (0 : ℝ) < 2 ^ b := by positivity
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ hp]
    nlinarith [h4, hp]
  calc _ ≤ ((univ.biUnion fun i : Fin B => univ.filter fun z : ι' → ZMod 2 =>
        ¬ ∀ t : Fin b → ZMod 2, ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))),
          (Hz D E z).mulVec u = t).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i : Fin B, (((univ.filter fun z : ι' → ZMod 2 =>
        ¬ ∀ t : Fin b → ZMod 2, ∃ u ∈ (Wg W γ g i.val).map (resG (γ (g i))),
          (Hz D E z).mulVec u = t).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin B, (1 / 2 : ℝ) ^ b * Fintype.card (ι' → ZMod 2) := Finset.sum_le_sum fun i _ => hone i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

open Classical in
/-- Failure of one stage: random groups and a random matrix seed. -/
theorem stage_fail (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' L (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : L → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (γ : Γ → L → ι) (N0 : ℕ) (p : ℝ)
    (hdim : ∀ W' : Submodule (ZMod 2) (ι → ZMod 2), N0 ≤ finrank (ZMod 2) W' →
      ((univ.filter fun x : Γ => finrank (ZMod 2) (W'.map (resG (γ x))) < 2 * b).card : ℝ) ≤
        p * Fintype.card Γ)
    (hW : N0 + B * Fintype.card L ≤ finrank (ZMod 2) W) :
    ((univ.filter fun s : (Fin B → Γ) × (ι' → ZMod 2) => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E s.2).mulVec (resG (γ (s.1 i)) w) = y i).card : ℝ) ≤
      (B * p + B * (1 / 2) ^ b) * (Fintype.card Γ : ℝ) ^ B * Fintype.card (ι' → ZMod 2) := by
  let bad : Fin B → (Fin B → Γ) → Prop := fun i g =>
    finrank (ZMod 2) ((Wg W γ g i.val).map (resG (γ (g i)))) < 2 * b
  have hbad : ∀ i η, ((univ.filter fun x : Γ => bad i (Function.update η i x)).card : ℝ) ≤
      p * Fintype.card Γ := by
    intro i η
    have h := hdim (Wg W γ η i.val) (by
      have := finrank_Wg W γ η i.val
      omega)
    refine le_trans (le_of_eq ?_) h
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad]
    rw [Wg_update, Function.update_self]
  have hseq := seq_union bad p hbad
  set Gbad := univ.filter fun g : Fin B → Γ => ∃ i, bad i g with hGbad
  have hcount : ((univ.filter fun s : (Fin B → Γ) × (ι' → ZMod 2) => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E s.2).mulVec (resG (γ (s.1 i)) w) = y i).card : ℝ) =
      ∑ g : Fin B → Γ, (((univ.filter fun z : ι' → ZMod 2 => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E z).mulVec (resG (γ (g i)) w) = y i).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.card_filter]; push_cast; rfl
  have hterm : ∀ g : Fin B → Γ, (((univ.filter fun z : ι' → ZMod 2 => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E z).mulVec (resG (γ (g i)) w) = y i).card : ℕ) : ℝ) ≤
      (if g ∈ Gbad then (Fintype.card (ι' → ZMod 2) : ℝ) else 0) +
        B * (1 / 2) ^ b * Fintype.card (ι' → ZMod 2) := by
    intro g
    by_cases hg : g ∈ Gbad
    · simp only [hg, ite_true]
      have : (((univ.filter fun z : ι' → ZMod 2 => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E z).mulVec (resG (γ (g i)) w) = y i).card : ℕ) : ℝ) ≤
          Fintype.card (ι' → ZMod 2) := by exact_mod_cast Finset.card_filter_le _ _
      have h0 : (0 : ℝ) ≤ B * (1 / 2) ^ b * Fintype.card (ι' → ZMod 2) := by positivity
      linarith
    · simp only [hg, ite_false, zero_add]
      refine z_fail D E hint W γ g (fun i => ?_)
      by_contra hlt
      exact hg (by simp only [hGbad, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, by simpa [bad] using hlt⟩)
  rw [hcount]
  calc _ ≤ ∑ g : Fin B → Γ, ((if g ∈ Gbad then (Fintype.card (ι' → ZMod 2) : ℝ) else 0) +
        B * (1 / 2) ^ b * Fintype.card (ι' → ZMod 2)) := Finset.sum_le_sum fun g _ => hterm g
    _ = (Gbad.card : ℝ) * Fintype.card (ι' → ZMod 2) +
        (Fintype.card Γ : ℝ) ^ B * (B * (1 / 2) ^ b * Fintype.card (ι' → ZMod 2)) := by
      have hc : Fintype.card (Fin B → Γ) = Fintype.card Γ ^ B := by simp
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (B * p * (Fintype.card Γ : ℝ) ^ B) * Fintype.card (ι' → ZMod 2) +
        (Fintype.card Γ : ℝ) ^ B * (B * (1 / 2) ^ b * Fintype.card (ι' → ZMod 2)) := by
      have hZ : (0 : ℝ) ≤ Fintype.card (ι' → ZMod 2) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right hseq hZ
      linarith
    _ = _ := by ring

end Fail

end DenseMcsp
