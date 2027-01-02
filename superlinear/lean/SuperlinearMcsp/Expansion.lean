/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Permutations with uniform edge expansion

The first assertion of Lemma 16 is proved by counting random lists of
permutations that fail on a fixed set and then taking a union bound.
-/

namespace SuperlinearMcsp.Expansion

open Finset
open scoped BigOperators

theorem choose_le_four_mul (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ (4 * (n : ℝ) / k) ^ k := by
  have hchoose : (n.choose k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) :=
    Finset.single_le_sum (fun i hi ↦ Nat.cast_nonneg _) (by simp)
  have hsum := Real.sum_choose_le_exp_pow hkn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hparam : Real.exp 1 / (k : ℝ) * n ≤ 4 * (n : ℝ) / k := by
    calc
      Real.exp 1 / (k : ℝ) * n = Real.exp 1 * n / k := by ring
      _ ≤ 4 * (n : ℝ) / k := by
        gcongr
        exact Real.exp_one_lt_three.le.trans (by norm_num)
  calc
    (n.choose k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := hchoose
    _ ≤ (Real.exp 1 / (k : ℝ) * n) ^ k := hsum
    _ ≤ (4 * (n : ℝ) / k) ^ k := pow_le_pow_left₀ (by positivity) hparam k

noncomputable def permBetweenWithProof {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Finset α) (hUV : U.card = V.card) :
    {σ : Equiv.Perm α // ∀ x (hx : x ∈ U), σ x = (U.equivOfCardEq hUV ⟨x, hx⟩ : V)} := by
  classical
  let eUV : U ≃ V := U.equivOfCardEq hUV
  let f : α → α := fun x ↦ if hx : x ∈ U then eUV ⟨x, hx⟩ else x
  have happly : ∀ x (hx : x ∈ U), f x = (eUV ⟨x, hx⟩ : α) := by
    intro x hx
    dsimp [f]
    by_cases h : x ∈ U
    · rw [dite_eq_left h]
    · exact (h hx).elim
  have hf : Set.InjOn f U := by
    intro x hx y hy hxy
    have hxy' : (eUV ⟨x, hx⟩ : α) = (eUV ⟨y, hy⟩ : α) := by
      rw [← happly x hx, ← happly y hy]
      exact hxy
    exact congrArg Subtype.val (eUV.injective (Subtype.ext hxy'))
  have hcard : Fintype.card α = (Finset.univ : Finset α).card := by simp
  have hsub : Finset.image f U ⊆ (Finset.univ : Finset α) := Finset.subset_univ _
  have hex : ∃ g : α ≃ (Finset.univ : Finset α), ∀ i ∈ U, (g i : α) = f i :=
    Finset.exists_equiv_extend_of_card_eq hcard hsub hf
  let g := Classical.choose hex
  have hg := Classical.choose_spec hex
  let eUniv : (Finset.univ : Finset α) ≃ α :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : Equiv.Perm α := g.trans eUniv
  refine ⟨σ, ?_⟩
  intro x hx
  calc
    (g.trans eUniv) x = (g x : α) := rfl
    _ = f x := hg x hx
    _ = (eUV ⟨x, hx⟩ : α) := happly x hx

noncomputable def permBetween {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Finset α) (hUV : U.card = V.card) : Equiv.Perm α :=
  (permBetweenWithProof U V hUV).val

theorem permBetween_apply {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Finset α) (hUV : U.card = V.card) (x : α) (hx : x ∈ U) :
    permBetween U V hUV x = (U.equivOfCardEq hUV ⟨x, hx⟩ : V) := by
  exact (permBetweenWithProof U V hUV).property x hx

theorem permBetween_image {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Finset α) (hUV : U.card = V.card) :
    U.image (permBetween U V hUV) = V := by
  classical
  ext y
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
    rw [← hxy, permBetween_apply U V hUV x hx]
    exact (U.equivOfCardEq hUV ⟨x, hx⟩).property
  · intro hy
    obtain ⟨x, hx⟩ := (U.equivOfCardEq hUV).surjective ⟨y, hy⟩
    refine Finset.mem_image.mpr ⟨x.1, x.2, ?_⟩
    rw [permBetween_apply U V hUV x.1 x.2]
    exact congrArg Subtype.val hx

def ImageFiber {α : Type*} [DecidableEq α] (s U : Finset α) :=
  {π : Equiv.Perm α // s.image π = U}

noncomputable instance imageFiberFintype {α : Type*} [Fintype α] [DecidableEq α]
    (s U : Finset α) : Fintype (ImageFiber s U) := Subtype.fintype _

theorem image_mul {α : Type*} [DecidableEq α] (s : Finset α)
    (σ τ : Equiv.Perm α) : s.image (σ * τ) = (s.image τ).image σ := by
  ext x
  simp

noncomputable def imageFiberEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (s U V : Finset α) (hUV : U.card = V.card) : ImageFiber s U ≃ ImageFiber s V := by
  classical
  let σ := permBetween U V hUV
  have hσ : U.image σ = V := by simpa [σ] using permBetween_image U V hUV
  have hσinv : V.image σ.symm = U := by
    calc
      V.image σ.symm = (U.image σ).image σ.symm := by rw [hσ]
      _ = U := by rw [Finset.image_image]; simp
  exact
    { toFun := fun π ↦ ⟨σ * π.1, by
        rw [image_mul, π.2, hσ]⟩
      invFun := fun π ↦ ⟨σ.symm * π.1, by
        rw [image_mul, π.2, hσinv]⟩
      left_inv := fun π ↦ by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        simp [Equiv.Perm.mul_def]
      right_inv := fun π ↦ by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        simp [Equiv.Perm.mul_def] }

noncomputable def imageSubsetEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (s B : Finset α) :
    {π : Equiv.Perm α // s.image π ⊆ B} ≃
      Σ U : B.powersetCard s.card, ImageFiber s U.1 := by
  classical
  exact
    { toFun := fun π ↦
        let U := s.image π.1
        have hcard : U.card = s.card := Finset.card_image_of_injective _ π.1.injective
        ⟨⟨U, Finset.mem_powersetCard.mpr ⟨π.2, hcard⟩⟩, ⟨π.1, rfl⟩⟩
      invFun := fun x ↦
        ⟨x.2.1, by
          have hU := (Finset.mem_powersetCard.mp x.1.2).1
          rw [x.2.2]
          exact hU⟩
      left_inv := fun π ↦ by apply Subtype.ext; rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨U, hU⟩, ⟨π, hπ⟩⟩
        cases hπ
        rfl }

theorem image_subset_card {α : Type*} [Fintype α] [DecidableEq α]
    (s B : Finset α) :
    Fintype.card {π : Equiv.Perm α // s.image π ⊆ B} =
      Nat.choose B.card s.card * Fintype.card (ImageFiber s s) := by
  classical
  let e := imageSubsetEquiv s B
  rw [Fintype.card_congr e, Fintype.card_sigma]
  calc
    (∑ U : B.powersetCard s.card, Fintype.card (ImageFiber s U.1)) =
        ∑ _U : B.powersetCard s.card, Fintype.card (ImageFiber s s) := by
          apply Finset.sum_congr rfl
          intro U hU
          have hcard : U.1.card = s.card :=
            (Finset.mem_powersetCard.mp U.2).2
          exact Fintype.card_congr (imageFiberEquiv s U.1 s hcard)
    _ = Nat.choose B.card s.card * Fintype.card (ImageFiber s s) := by
      simp [Finset.card_powersetCard]

theorem choose_ratio_bound {n b k : ℕ} (hk : 0 < k) (hkb : k ≤ b) (hbn : b ≤ n) :
    (b.choose k : ℝ) ≤ (n.choose k : ℝ) * ((b : ℝ) / n) ^ k := by
  have hdescNN :
      (b.descFactorial k : NNReal) * (n : NNReal) ^ k ≤
        (n.descFactorial k : NNReal) * (b : NNReal) ^ k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    rw [Nat.cast_prod, Nat.cast_prod]
    have hnprod : (n : NNReal) ^ k = ∏ _i ∈ Finset.range k, (n : NNReal) := by simp
    have hbprod : (b : NNReal) ^ k = ∏ _i ∈ Finset.range k, (b : NNReal) := by simp
    rw [hnprod, hbprod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hib : i ≤ b := by omega
    have hin : i ≤ n := by omega
    rw [Nat.cast_tsub, Nat.cast_tsub]
    have hbnR : (b : NNReal) ≤ n := by exact_mod_cast hbn
    have hiR : (0 : NNReal) ≤ i := by positivity
    have hmul : (i : NNReal) * b ≤ i * n := mul_le_mul_of_nonneg_left hbnR hiR
    have hreal : ((b - i : ℕ) : ℝ) * n ≤ ((n - i : ℕ) : ℝ) * b := by
      rw [Nat.cast_sub hib, Nat.cast_sub hin]
      have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
      have hi' : (0 : ℝ) ≤ i := by positivity
      have hmul' : (i : ℝ) * b ≤ i * n := mul_le_mul_of_nonneg_left hbn' hi'
      nlinarith
    exact_mod_cast hreal
  have hdesc :
      (b.descFactorial k : ℝ) * (n : ℝ) ^ k ≤
        (n.descFactorial k : ℝ) * (b : ℝ) ^ k := by exact_mod_cast hdescNN
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hcancel : (b.choose k : ℝ) * (n : ℝ) ^ k ≤
      (n.choose k : ℝ) * (b : ℝ) ^ k := by
    have hdesc' : (k.factorial : ℝ) * ((b.choose k : ℝ) * n ^ k) ≤
        (k.factorial : ℝ) * ((n.choose k : ℝ) * b ^ k) := by
      simpa [Nat.cast_mul, mul_assoc] using hdesc
    exact le_of_mul_le_mul_left hdesc' hf
  have hn : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le hk (le_trans hkb hbn))
  calc
    (b.choose k : ℝ) = (b.choose k : ℝ) * (n : ℝ) ^ k / (n : ℝ) ^ k := by
      field_simp
    _ ≤ (n.choose k : ℝ) * (b : ℝ) ^ k / (n : ℝ) ^ k := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      exact mul_le_mul_of_nonneg_right hcancel (by positivity)
    _ = (n.choose k : ℝ) * ((b : ℝ) / n) ^ k := by rw [div_pow]; ring

noncomputable def tupleImageIn {n : ℕ} (s B : Finset (Fin n)) :
    {t : Fin 48 → Equiv.Perm (Fin n) // ∀ j, s.image (t j) ⊆ B} ≃
      (Fin 48 → {π : Equiv.Perm (Fin n) // s.image π ⊆ B}) := by
  classical
  exact
    { toFun := fun t j ↦ ⟨t.1 j, t.2 j⟩
      invFun := fun t ↦ ⟨fun j ↦ (t j).1, fun j ↦ (t j).2⟩
      left_inv := fun t ↦ by apply Subtype.ext; funext j; rfl
      right_inv := fun t ↦ by funext j; apply Subtype.ext; rfl }

theorem tuple_image_card {n : ℕ} (s B : Finset (Fin n)) :
    Fintype.card {t : Fin 48 → Equiv.Perm (Fin n) // ∀ j, s.image (t j) ⊆ B} =
      (Nat.choose B.card s.card * Fintype.card (ImageFiber s s)) ^ 48 := by
  classical
  rw [Fintype.card_congr (tupleImageIn s B), Fintype.card_pi_const, image_subset_card]

theorem probability_base_bound (n k : ℕ) (hk : 0 < k) (hkn : 2 * k ≤ n) :
    (4 * (n : ℝ) / k) ^ 3 * (3 * k / (2 * (n : ℝ))) ^ 48 ≤ (1 / 4 : ℝ) := by
  have hn : 0 < n := by omega
  let r : ℝ := 2 * k / n
  have hr : r ≤ 1 := by
    dsimp [r]
    rw [div_le_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast hkn
  have heq :
      (4 * (n : ℝ) / k) ^ 3 * (3 * k / (2 * (n : ℝ))) ^ 48 =
        512 * (3 / 4 : ℝ) ^ 48 * r ^ 45 := by
    dsimp [r]
    field_simp
    ring
  have hc : 512 * (3 / 4 : ℝ) ^ 48 < (1 / 4 : ℝ) := by norm_num
  rw [heq]
  have hr0 : 0 ≤ r := by positivity
  have hrpow : r ^ 45 ≤ 1 := by
    calc
      r ^ 45 ≤ 1 ^ 45 := pow_le_pow_left₀ hr0 hr 45
      _ = 1 := by norm_num
  calc
    512 * (3 / 4 : ℝ) ^ 48 * r ^ 45 ≤ 512 * (3 / 4 : ℝ) ^ 48 * 1 :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = 512 * (3 / 4 : ℝ) ^ 48 := by ring
    _ ≤ 1 / 4 := hc.le

theorem outgoing_card {n : ℕ} (s : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (s.filter fun i ↦ π i ∉ s).card = (s.image π \ s).card := by
  classical
  have himg : (s.filter fun i ↦ π i ∉ s).image π = s.image π \ s := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hx, hnot⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hnot⟩
    · intro hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyimg, hynot⟩
      rcases Finset.mem_image.mp hyimg with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hynot⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ π.injective, himg]

theorem image_union_card_le {n : ℕ} (s : Finset (Fin n)) (t : Fin 48 → Equiv.Perm (Fin n)) :
    (s ∪ Finset.univ.biUnion fun j ↦ s.image (t j)).card ≤
      s.card + ∑ j, (s.filter fun i ↦ t j i ∉ s).card := by
  classical
  let out : Finset (Fin n) := Finset.univ.biUnion fun j ↦ s.image (t j) \ s
  have hu : s ∪ Finset.univ.biUnion (fun j ↦ s.image (t j)) = s ∪ out := by
    ext x
    simp only [mem_union, mem_biUnion, out]
    constructor
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact Or.inl hx
      · by_cases hxs : x ∈ s
        · exact Or.inl hxs
        · exact Or.inr ⟨j, hj, mem_sdiff.mpr ⟨hx, hxs⟩⟩
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨j, hj, (mem_sdiff.mp hx).1⟩
  calc
    (s ∪ Finset.univ.biUnion (fun j ↦ s.image (t j))).card = (s ∪ out).card := by rw [hu]
    _ ≤ s.card + out.card := Finset.card_union_le _ _
    _ ≤ s.card + ∑ j, (s.image (t j) \ s).card := by
      gcongr
      exact Finset.card_biUnion_le
    _ = s.card + ∑ j, (s.filter fun i ↦ t j i ∉ s).card := by
      apply congrArg (fun z : ℕ ↦ s.card + z)
      apply Finset.sum_congr rfl
      intro j hj
      exact (outgoing_card s (t j)).symm

theorem exists_image_container {n : ℕ} (s : Finset (Fin n))
    (t : Fin 48 → Equiv.Perm (Fin n)) (hsmall : 2 * s.card ≤ n)
    (hfail : 10 * ∑ j, (s.filter fun i ↦ t j i ∉ s).card < s.card) :
    ∃ B : Finset (Fin n), s ∪ Finset.univ.biUnion (fun j ↦ s.image (t j)) ⊆ B ∧
      B.card = s.card + s.card / 2 := by
  have hout : ∑ j, (s.filter fun i ↦ t j i ∉ s).card ≤ s.card / 2 := by omega
  have hcard : (s ∪ Finset.univ.biUnion (fun j ↦ s.image (t j))).card ≤ s.card + s.card / 2 := by
    exact (image_union_card_le s t).trans (by omega)
  have hbn : s.card + s.card / 2 ≤ n := by omega
  obtain ⟨B, hsub, hB⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hcard (by simpa using hbn)
  exact ⟨B, hsub, hB.2⟩

theorem union_term_bound (n k q : ℕ) (hk : 0 < k) (hkn : 2 * k ≤ n) :
    (n.choose k : ℝ) * (n.choose (k + k / 2) : ℝ) *
        ((Nat.choose (k + k / 2) k * q : ℕ) : ℝ) ^ 48 ≤
      ((Nat.choose n k * q : ℕ) : ℝ) ^ 48 * (1 / 4 : ℝ) ^ k := by
  let b := k + k / 2
  let x : ℝ := 4 * n / k
  let y : ℝ := 3 * k / (2 * n)
  have hkb : k ≤ b := by dsimp [b]; omega
  have hb2 : b ≤ 2 * k := by dsimp [b]; omega
  have hb3 : 2 * b ≤ 3 * k := by dsimp [b]; omega
  have hbn : b ≤ n := by omega
  have hn : 0 < n := by omega
  have hknR : 2 * (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hkbR : (k : ℝ) ≤ b := by exact_mod_cast hkb
  have hx : 1 ≤ x := by
    dsimp [x]
    rw [one_le_div₀ (by positivity)]
    nlinarith [hknR]
  have hck : (n.choose k : ℝ) ≤ x ^ k := by
    dsimp [x]
    exact choose_le_four_mul n k hk (by omega)
  have hcb : (n.choose b : ℝ) ≤ x ^ b := by
    have hfirst := choose_le_four_mul n b (by omega) hbn
    have hdiv : 4 * (n : ℝ) / b ≤ 4 * (n : ℝ) / k := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hmul := mul_le_mul_of_nonneg_left hkbR (by positivity : 0 ≤ 4 * (n : ℝ))
      nlinarith
    dsimp [x, b]
    exact hfirst.trans (pow_le_pow_left₀ (by positivity) hdiv _)
  have hchoose : (n.choose k : ℝ) * (n.choose b : ℝ) ≤ x ^ (3 * k) := by
    calc
      (n.choose k : ℝ) * (n.choose b : ℝ) ≤ x ^ k * x ^ b :=
        mul_le_mul hck hcb (by positivity) (by positivity)
      _ = x ^ (k + b) := by rw [← pow_add]
      _ ≤ x ^ (3 * k) := pow_le_pow_right₀ hx (by omega)
  have hratio : (b : ℝ) / n ≤ y := by
    dsimp [y]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hb3R : 2 * (b : ℝ) ≤ 3 * k := by exact_mod_cast hb3
    have hmul := mul_le_mul_of_nonneg_right hb3R (show (0 : ℝ) ≤ n by positivity)
    nlinarith
  have hratioPow : ((b : ℝ) / n) ^ (48 * k) ≤ y ^ (48 * k) :=
    pow_le_pow_left₀ (by positivity) hratio _
  have hE : ((b.choose k * q : ℕ) : ℝ) ^ 48 ≤
      ((n.choose k * q : ℕ) : ℝ) ^ 48 * ((b : ℝ) / n) ^ (48 * k) := by
    have hbase : (b.choose k : ℝ) * q ≤ (n.choose k : ℝ) * q * ((b : ℝ) / n) ^ k := by
      calc
        (b.choose k : ℝ) * q ≤ (n.choose k : ℝ) * ((b : ℝ) / n) ^ k * q :=
          mul_le_mul_of_nonneg_right (choose_ratio_bound hk hkb hbn) (Nat.cast_nonneg q)
        _ = (n.choose k : ℝ) * q * ((b : ℝ) / n) ^ k := by ring
    calc
      ((b.choose k * q : ℕ) : ℝ) ^ 48 ≤
          ((n.choose k : ℝ) * q * ((b : ℝ) / n) ^ k) ^ 48 := by
        have hbase' : ((b.choose k * q : ℕ) : ℝ) ≤
            (n.choose k : ℝ) * q * ((b : ℝ) / n) ^ k := by
          simpa [Nat.cast_mul] using hbase
        exact pow_le_pow_left₀ (by positivity) hbase' _
      _ = ((n.choose k * q : ℕ) : ℝ) ^ 48 * ((b : ℝ) / n) ^ (48 * k) := by
        calc
          ((n.choose k : ℝ) * q * ((b : ℝ) / n) ^ k) ^ 48 =
              ((n.choose k : ℝ) * q) ^ 48 * (((b : ℝ) / n) ^ k) ^ 48 := by rw [mul_pow]
          _ = ((n.choose k : ℝ) * q) ^ 48 * ((b : ℝ) / n) ^ (k * 48) := by rw [pow_mul]
          _ = ((n.choose k * q : ℕ) : ℝ) ^ 48 * ((b : ℝ) / n) ^ (48 * k) := by
            rw [Nat.cast_mul]
            rw [Nat.mul_comm k 48]
  have hpow : x ^ (3 * k) * y ^ (48 * k) ≤ (1 / 4 : ℝ) ^ k := by
    calc
      x ^ (3 * k) * y ^ (48 * k) = (x ^ 3 * y ^ 48) ^ k := by
        rw [mul_pow, pow_mul, pow_mul]
      _ ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity)
        (probability_base_bound n k hk hkn) _
  calc
    (n.choose k : ℝ) * (n.choose b : ℝ) * ((b.choose k * q : ℕ) : ℝ) ^ 48 ≤
        x ^ (3 * k) * (((n.choose k * q : ℕ) : ℝ) ^ 48 * y ^ (48 * k)) := by
      have hEv : ((b.choose k * q : ℕ) : ℝ) ^ 48 ≤
          ((n.choose k * q : ℕ) : ℝ) ^ 48 * y ^ (48 * k) :=
        hE.trans (mul_le_mul_of_nonneg_left hratioPow (by positivity))
      exact mul_le_mul hchoose hEv (by positivity) (by positivity)
    _ = ((n.choose k * q : ℕ) : ℝ) ^ 48 *
        (x ^ (3 * k) * y ^ (48 * k)) := by ring
    _ ≤ ((n.choose k * q : ℕ) : ℝ) ^ 48 * (1 / 4 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hpow (by positivity)

noncomputable def imageSubsetUnivEquiv {n : ℕ} (s : Finset (Fin n)) :
    {π : Equiv.Perm (Fin n) // s.image π ⊆ Finset.univ} ≃ Equiv.Perm (Fin n) := by
  classical
  exact
    { toFun := Subtype.val
      invFun := fun π ↦ ⟨π, Finset.subset_univ _⟩
      left_inv := fun π ↦ by apply Subtype.ext; rfl
      right_inv := fun _ ↦ rfl }

theorem perm_card_from_fiber {n k : ℕ} (s : Finset (Fin n)) (hk : s.card = k) :
    Fintype.card (Equiv.Perm (Fin n)) =
      Nat.choose n k * Fintype.card (ImageFiber s s) := by
  classical
  calc
    Fintype.card (Equiv.Perm (Fin n)) =
        Fintype.card {π : Equiv.Perm (Fin n) // s.image π ⊆ Finset.univ} :=
      (Fintype.card_congr (imageSubsetUnivEquiv s)).symm
    _ = Nat.choose n k * Fintype.card (ImageFiber s s) := by
      rw [image_subset_card]
      simp [hk]

noncomputable def boundedTupleSet {n : ℕ} (s B : Finset (Fin n)) :
    Finset (Fin 48 → Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun t ↦ ∀ j, s.image (t j) ⊆ B

theorem boundedTupleSet_card {n : ℕ} (s B : Finset (Fin n)) :
    (boundedTupleSet s B).card =
      (Nat.choose B.card s.card * Fintype.card (ImageFiber s s)) ^ 48 := by
  classical
  unfold boundedTupleSet
  rw [← Fintype.card_subtype]
  exact tuple_image_card s B

theorem tuple_univ_card {n k : ℕ} (s : Finset (Fin n)) (hk : s.card = k) :
    Fintype.card (Fin 48 → Equiv.Perm (Fin n)) =
      (Nat.choose n k * Fintype.card (ImageFiber s s)) ^ 48 := by
  rw [Fintype.card_pi_const, perm_card_from_fiber s hk]

def candidateSizes (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k ↦ 0 < k ∧ 2 * k ≤ n

noncomputable def badCover (n : ℕ) : Finset (Fin 48 → Equiv.Perm (Fin n)) := by
  classical
  exact (candidateSizes n).biUnion fun k ↦
    (Finset.univ.powersetCard k).biUnion fun s ↦
      (Finset.univ.powersetCard (k + k / 2)).biUnion fun B ↦ boundedTupleSet s B

theorem fail_mem_badCover {n : ℕ} (t : Fin 48 → Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (hsmall : 2 * s.card ≤ n)
    (hfail : 10 * ∑ j, (s.filter fun i ↦ t j i ∉ s).card < s.card) :
    t ∈ badCover n := by
  classical
  obtain ⟨B, hcontainer, hBcard⟩ := exists_image_container s t hsmall hfail
  have hk : s.card ∈ candidateSizes n := by
    have hpos : 0 < s.card := by
      have hsum : 0 ≤ ∑ j, (s.filter fun i ↦ t j i ∉ s).card := by positivity
      omega
    simp [candidateSizes, hpos]
    omega
  have hs : s ∈ Finset.univ.powersetCard s.card := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, rfl⟩
  have hB : B ∈ Finset.univ.powersetCard (s.card + s.card / 2) := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hBcard⟩
  have htu : t ∈ boundedTupleSet s B := by
    simp only [boundedTupleSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    apply Finset.Subset.trans _ hcontainer
    intro x hx
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩))
  simp only [badCover, Finset.mem_biUnion]
  exact ⟨s.card, hk, s, hs, B, hB, htu⟩

theorem fiber_card_eq {n k : ℕ} (s s' : Finset (Fin n)) (hs : s.card = k) (hs' : s'.card = k) :
    Fintype.card (ImageFiber s s) = Fintype.card (ImageFiber s' s') := by
  have hkn : k ≤ n := by
    rw [← hs]
    simpa using Finset.card_le_univ s
  have hmul : Nat.choose n k * Fintype.card (ImageFiber s s) =
      Nat.choose n k * Fintype.card (ImageFiber s' s') := by
    calc
      Nat.choose n k * Fintype.card (ImageFiber s s) =
          Fintype.card (Equiv.Perm (Fin n)) := (perm_card_from_fiber s hs).symm
      _ = Nat.choose n k * Fintype.card (ImageFiber s' s') := perm_card_from_fiber s' hs'
  exact Nat.mul_left_cancel (Nat.choose_pos hkn) hmul

theorem sum_boundedTuple_card {n k : ℕ} (s₀ : Finset (Fin n)) (hs₀ : s₀.card = k) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + k / 2), (boundedTupleSet s B).card) =
      Nat.choose n k * Nat.choose n (k + k / 2) *
        (Nat.choose (k + k / 2) k * Fintype.card (ImageFiber s₀ s₀)) ^ 48 := by
  classical
  let S : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let T : Finset (Finset (Fin n)) := Finset.univ.powersetCard (k + k / 2)
  let C := (Nat.choose (k + k / 2) k * Fintype.card (ImageFiber s₀ s₀)) ^ 48
  have hconst : ∀ s ∈ S, ∀ B ∈ T, (boundedTupleSet s B).card = C := by
    intro s hs B hB
    have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hBcard : B.card = k + k / 2 := (Finset.mem_powersetCard.mp hB).2
    rw [boundedTupleSet_card, hBcard, hscard]
    congr 2
    exact fiber_card_eq s s₀ hscard hs₀
  calc
    (∑ s ∈ S, ∑ B ∈ T, (boundedTupleSet s B).card) =
        ∑ s ∈ S, ∑ _B ∈ T, C := by
          apply Finset.sum_congr rfl
          intro s hs
          apply Finset.sum_congr rfl
          intro B hB
          exact hconst s hs B hB
    _ = S.card * (T.card * C) := by simp [Finset.sum_const]
    _ = Nat.choose n k * Nat.choose n (k + k / 2) * C := by
      simp [S, T, Finset.card_powersetCard]
      ring
    _ = _ := by rfl

theorem candidate_weight_sum_lt_third (n : ℕ) :
    (∑ k ∈ candidateSizes n, (1 / 4 : ℝ) ^ k) < 1 / 3 := by
  let R := Finset.range (n + 1)
  let P := R.erase 0
  have hsub : candidateSizes n ⊆ P := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    simp only [Finset.mem_range] at hk'
    rcases hk' with ⟨hkr, hkpos, _⟩
    simp [P, R, hkr, Nat.ne_of_gt hkpos]
  have hweight :
      (∑ k ∈ candidateSizes n, (1 / 4 : ℝ) ^ k) ≤
        ∑ k ∈ P, (1 / 4 : ℝ) ^ k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k hk hknot
    positivity
  have hzero : (0 : ℕ) ∈ R := by simp [R]
  have hsplit : (∑ k ∈ R, (1 / 4 : ℝ) ^ k) =
      1 + ∑ k ∈ P, (1 / 4 : ℝ) ^ k := by
    rw [← Finset.sum_erase_add R (fun k ↦ (1 / 4 : ℝ) ^ k) hzero]
    simp [P]
    ring
  have hgeom : (∑ k ∈ R, (1 / 4 : ℝ) ^ k) * (1 - 1 / 4) =
      1 - (1 / 4 : ℝ) ^ (n + 1) := by
    simpa [R] using geom_sum_mul_neg (1 / 4 : ℝ) (n + 1)
  have hfull : (∑ k ∈ R, (1 / 4 : ℝ) ^ k) < 4 / 3 := by
    have hpow : 0 < (1 / 4 : ℝ) ^ (n + 1) := by positivity
    nlinarith [hgeom]
  rw [hsplit] at hfull
  linarith

theorem badCover_card_le_sum (n : ℕ) :
    (badCover n).card ≤
      ∑ k ∈ candidateSizes n,
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + k / 2),
            (boundedTupleSet s B).card := by
  classical
  unfold badCover
  calc
    ((candidateSizes n).biUnion fun k ↦
        (Finset.univ.powersetCard k).biUnion fun s ↦
          (Finset.univ.powersetCard (k + k / 2)).biUnion fun B ↦ boundedTupleSet s B).card ≤
      ∑ k ∈ candidateSizes n,
        ((Finset.univ.powersetCard k).biUnion fun s ↦
          (Finset.univ.powersetCard (k + k / 2)).biUnion fun B ↦ boundedTupleSet s B).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ k ∈ candidateSizes n,
        ∑ s ∈ Finset.univ.powersetCard k,
          ((Finset.univ.powersetCard (k + k / 2)).biUnion fun B ↦ boundedTupleSet s B).card := by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.card_biUnion_le
    _ ≤ ∑ k ∈ candidateSizes n,
        ∑ s ∈ Finset.univ.powersetCard k,
          ∑ B ∈ Finset.univ.powersetCard (k + k / 2), (boundedTupleSet s B).card := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro s hs
      exact Finset.card_biUnion_le

theorem candidateLayer_bound (n k : ℕ) (hk : 0 < k) (hkn : 2 * k ≤ n) :
    ((∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + k / 2),
        (boundedTupleSet s B).card : ℕ) : ℝ) ≤
      (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) * (1 / 4 : ℝ) ^ k := by
  classical
  have hkn' : k ≤ n := by omega
  obtain ⟨s₀, hs₀⟩ :=
    (Finset.powersetCard_nonempty (n := k) (s := (Finset.univ : Finset (Fin n)))).2
      (by simpa using hkn')
  have hs₀card : s₀.card = k := (Finset.mem_powersetCard.mp hs₀).2
  have hsum := sum_boundedTuple_card s₀ hs₀card
  have hterm :=
    union_term_bound n k (Fintype.card (ImageFiber s₀ s₀)) hk hkn
  have htotal := tuple_univ_card s₀ hs₀card
  calc
    ((∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + k / 2),
        (boundedTupleSet s B).card : ℕ) : ℝ) =
        (n.choose k : ℝ) * (n.choose (k + k / 2) : ℝ) *
          ((Nat.choose (k + k / 2) k * Fintype.card (ImageFiber s₀ s₀) : ℕ) : ℝ) ^ 48 := by
            rw [hsum]
            simp [Nat.cast_mul, Nat.cast_pow]
    _ ≤ ((Nat.choose n k * Fintype.card (ImageFiber s₀ s₀) : ℕ) : ℝ) ^ 48 *
          (1 / 4 : ℝ) ^ k := hterm
    _ = (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) * (1 / 4 : ℝ) ^ k := by
          rw [← Nat.cast_pow, ← htotal]

theorem badCover_card_fraction (n : ℕ) :
    ((badCover n).card : ℝ) <
      (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) / 3 := by
  classical
  let K := candidateSizes n
  let layer : ℕ → ℕ := fun k ↦
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + k / 2),
        (boundedTupleSet s B).card
  let N := Fintype.card (Fin 48 → Equiv.Perm (Fin n))
  have hsum : (∑ k ∈ K, (layer k : ℕ) : ℝ) ≤ (N : ℝ) *
      ∑ k ∈ K, (1 / 4 : ℝ) ^ k := by
    calc
      (∑ k ∈ K, (layer k : ℕ) : ℝ) = ∑ k ∈ K, (layer k : ℝ) := by simp
      _ ≤ ∑ k ∈ K, (N : ℝ) * (1 / 4 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_filter.mp hk
        exact candidateLayer_bound n k hk'.2.1 hk'.2.2
      _ = (N : ℝ) * ∑ k ∈ K, (1 / 4 : ℝ) ^ k := by rw [Finset.mul_sum]
  have hweights := candidate_weight_sum_lt_third n
  have hN : 0 < (N : ℝ) := by positivity
  have hcoverR : ((badCover n).card : ℝ) ≤ (N : ℝ) *
      ∑ k ∈ K, (1 / 4 : ℝ) ^ k := by
    calc
      ((badCover n).card : ℝ) ≤ (∑ k ∈ K, (layer k : ℕ) : ℝ) := by
        exact_mod_cast (badCover_card_le_sum n)
      _ ≤ (N : ℝ) * ∑ k ∈ K, (1 / 4 : ℝ) ^ k := hsum
  calc
    ((badCover n).card : ℝ) ≤ (N : ℝ) *
        ∑ k ∈ K, (1 / 4 : ℝ) ^ k := hcoverR
    _ < (N : ℝ) / 3 := by nlinarith

theorem badCover_card_lt (n : ℕ) :
    (badCover n).card < Fintype.card (Fin 48 → Equiv.Perm (Fin n)) := by
  have hfrac := badCover_card_fraction n
  have hpos : (0 : ℝ) < Fintype.card (Fin 48 → Equiv.Perm (Fin n)) := by positivity
  have hlt : ((badCover n).card : ℝ) <
      (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) := by nlinarith
  exact_mod_cast hlt

theorem exists_permutations (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : Fin 48 → Equiv.Perm (Fin n),
      ∀ s : Finset (Fin n), 2 * s.card ≤ n →
        s.card ≤ 10 * ∑ j, (s.filter fun i ↦ t j i ∉ s).card := by
  classical
  have _hnpos : 0 < n := by omega
  have hlt : (badCover n).card < Fintype.card (Fin 48 → Equiv.Perm (Fin n)) :=
    badCover_card_lt n
  obtain ⟨t, ht⟩ := Finset.sdiff_nonempty_of_card_lt_card hlt
  have htnot : t ∉ badCover n := (Finset.mem_sdiff.mp ht).2
  refine ⟨t, ?_⟩
  intro s hs
  by_contra hnot
  have hfail : 10 * ∑ j, (s.filter fun i ↦ t j i ∉ s).card < s.card := by omega
  exact htnot (fail_mem_badCover t s hs hfail)

end SuperlinearMcsp.Expansion
