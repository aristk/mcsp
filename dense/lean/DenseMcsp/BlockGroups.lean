/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.StageOnto

set_option linter.unusedSectionVars false

/-!
# Groups made of blocks (§4.2, "Selecting the groups")

A group chooses one block of `P` coordinates in each interval; `γb off ω` lists its coordinates as
a map `κ × Fin P → ι`. The dimension tail of `group_dim_tail` is restated for `resG (γb off ω)`.
-/

namespace DenseMcsp

open Finset Module

variable {ι κ G : Type} {P : ℕ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Coordinates of the group selected by `ω`, listed by (interval, offset). -/
def γb (off : κ → G → Fin P → ι) (ω : κ → G) : κ × Fin P → ι := fun l => off l.1 (ω l.1) l.2

/-- The block `g` of interval `k` as a set of coordinates. -/
def blkOf (off : κ → G → Fin P → ι) (k : κ) (g : G) : Finset ι := univ.image (off k g)

theorem dim_ge_hits_map {L : Type} [Fintype L] [DecidableEq L] (W : Submodule (ZMod 2) (ι → ZMod 2))
    (C : Finset ι) (hC : ∀ y : C → ZMod 2, ∃ w ∈ W, restr C w = y) (γ : L → ι)
    (hinj : Function.Injective γ) :
    (univ.filter fun l : L => γ l ∈ C).card ≤ finrank (ZMod 2) (W.map (resG γ)) := by
  classical
  let ψ : (W.map (resG γ)) →ₗ[ZMod 2] ({l : L // γ l ∈ C} → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : {l : L // γ l ∈ C} → L)).comp
      (Submodule.subtype _)
  have hsurj : Function.Surjective ψ := by
    intro t
    let y : C → ZMod 2 := fun c =>
      if h : ∃ l : L, γ l = c.1 then t ⟨h.choose, by rw [h.choose_spec]; exact c.2⟩ else 0
    obtain ⟨w, hw, hwy⟩ := hC y
    refine ⟨⟨resG γ w, Submodule.mem_map_of_mem hw⟩, ?_⟩
    funext l
    have := congrFun hwy ⟨γ l.1, l.2⟩
    have hex : ∃ l' : L, γ l' = γ l.1 := ⟨l.1, rfl⟩
    simp only [restr, y, hex, dite_true] at this
    have hch : hex.choose = l.1 := hinj hex.choose_spec
    show w (γ l.1) = t l
    rw [this]
    congr 1
    exact Subtype.ext hch
  have := LinearMap.finrank_range_le ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype] at this
  exact this

section Tail

variable (G : Type) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G]

/-- The coordinates are partitioned by the blocks, and each block lists distinct coordinates. -/
structure BlockSpec (off : κ → G → Fin P → ι) : Prop where
  inj : ∀ k g, Function.Injective (off k g)
  part : ∀ c : ι, ∃! p : κ × G, c ∈ blkOf off p.1 p.2

variable {off : κ → G → Fin P → ι}

theorem γb_injective (hs : BlockSpec G off) (ω : κ → G) : Function.Injective (γb off ω) := by
  intro l l' h
  simp only [γb] at h
  obtain ⟨p, _, hu⟩ := hs.part (off l.1 (ω l.1) l.2)
  have h1 := hu (l.1, ω l.1) (by simp [blkOf])
  have h2 := hu (l'.1, ω l'.1) (by rw [h]; simp [blkOf])
  have hk : l.1 = l'.1 := (Prod.mk.inj (h1.trans h2.symm)).1
  obtain ⟨k, r⟩ := l
  obtain ⟨k', r'⟩ := l'
  simp only at hk
  subst hk
  simp only at h
  exact Prod.ext rfl (hs.inj _ _ h)

theorem card_hits_eq (hs : BlockSpec G off) (C : Finset ι) (ω : κ → G) :
    (univ.filter fun l : κ × Fin P => γb off ω l ∈ C).card = (grp G (blkOf off) ω ∩ C).card := by
  classical
  have himg : (univ.filter fun l : κ × Fin P => γb off ω l ∈ C).image (γb off ω) =
      grp G (blkOf off) ω ∩ C := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, grp,
      Finset.mem_inter, Finset.mem_biUnion, blkOf]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l.1, l.2, rfl⟩, hl⟩
    · rintro ⟨⟨k, hk⟩, hc⟩
      obtain ⟨r, rfl⟩ := hk
      exact ⟨(k, r), hc, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (γb_injective G hs ω)]

theorem block_dim_tail (hs : BlockSpec G off) (hP : 0 < (P : ℝ)) (W : Submodule (ZMod 2) (ι → ZMod 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (((univ.filter fun ω : κ → G =>
        (finrank (ZMod 2) (W.map (resG (γb off ω))) : ℝ) <
          (finrank (ZMod 2) W : ℝ) / Fintype.card G - ε).card : ℕ) : ℝ) ≤
      Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) *
        (Fintype.card G : ℝ) ^ Fintype.card κ := by
  classical
  obtain ⟨C, hCc, hC⟩ := exists_coord_basis W
  have hcard : ∀ k g, ((blkOf off k g).card : ℝ) ≤ P := by
    intro k g
    have : (blkOf off k g).card ≤ P := by
      simpa [blkOf] using Finset.card_image_le (s := (univ : Finset (Fin P))) (f := off k g)
    exact_mod_cast this
  refine le_trans ?_ (hits_tail G (blkOf off) hs.part (P : ℝ) hP hcard C hε)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  have h := dim_ge_hits_map W C hC (γb off ω) (γb_injective G hs ω)
  rw [card_hits_eq G hs C ω] at h
  have h' : ((grp G (blkOf off) ω ∩ C).card : ℝ) ≤
      finrank (ZMod 2) (W.map (resG (γb off ω))) := by exact_mod_cast h
  rw [hCc]
  linarith

section Stage

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {b B : ℕ} [Inhabited G]

open Classical in
/-- One stage with block groups: failure of the stage to be onto on `W`. -/
theorem stage_block (hs : BlockSpec G off) (hP : 0 < (P : ℝ))
    (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : κ × Fin P → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (N0 : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2b : (2 * b : ℝ) ≤ (N0 : ℝ) / Fintype.card G - ε)
    (hW : N0 + B * Fintype.card (κ × Fin P) ≤ finrank (ZMod 2) W) :
    ((univ.filter fun s : (Fin B → (κ → G)) × (ι' → ZMod 2) => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E s.2).mulVec (resG (γb off (s.1 i)) w) = y i).card : ℝ) ≤
      (B * Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) + B * (1 / 2) ^ b) *
        (Fintype.card (κ → G) : ℝ) ^ B * Fintype.card (ι' → ZMod 2) := by
  refine stage_fail D E hint W (γb off) N0 (Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)))
    ?_ hW
  intro W' hW'
  have hcardΓ : (Fintype.card (κ → G) : ℝ) = (Fintype.card G : ℝ) ^ Fintype.card κ := by
    rw [Fintype.card_fun]; push_cast; rfl
  rw [hcardΓ]
  refine le_trans ?_ (block_dim_tail G hs hP W' hε)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : (N0 : ℝ) / Fintype.card G ≤ (finrank (ZMod 2) W' : ℝ) / Fintype.card G :=
    div_le_div_of_nonneg_right (by exact_mod_cast hW') hG.le
  have h3 : ((finrank (ZMod 2) (W'.map (resG (γb off ω))) : ℕ) : ℝ) < 2 * b := by
    exact_mod_cast hω
  linarith

end Stage

end Tail

end DenseMcsp
