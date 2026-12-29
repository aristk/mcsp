/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CoordBasis
import DenseMcsp.HoeffdingLower
import DenseMcsp.ShiftCount

set_option linter.unusedSectionVars false

/-!
# Hits of a randomly selected group (§4.2, "Selecting the groups")

A group `S` contains at least `|S ∩ C|` independent coordinates of a subspace `W`, where `C` is a
coordinate set on which `W` projects bijectively.
-/

namespace DenseMcsp

open Finset Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restriction to a set of coordinates, as a linear map. -/
def resS (S : Finset ι) : (ι → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : S → ι)

theorem dim_ge_hits (W : Submodule (ZMod 2) (ι → ZMod 2)) (C : Finset ι)
    (hC : ∀ y : C → ZMod 2, ∃ w ∈ W, restr C w = y) (S : Finset ι) :
    (S ∩ C).card ≤ finrank (ZMod 2) (W.map (resS S)) := by
  let ψ : (W.map (resS S)) →ₗ[ZMod 2] ((S ∩ C : Finset ι) → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2)
      (fun h : (S ∩ C : Finset ι) => (⟨h.1, (Finset.mem_inter.mp h.2).1⟩ : S))).comp
      (Submodule.subtype _)
  have hsurj : Function.Surjective ψ := by
    intro t
    let y : C → ZMod 2 := fun c =>
      if h : c.1 ∈ S then t ⟨c.1, Finset.mem_inter.mpr ⟨h, c.2⟩⟩ else 0
    obtain ⟨w, hw, hwy⟩ := hC y
    refine ⟨⟨resS S w, Submodule.mem_map_of_mem hw⟩, ?_⟩
    funext h
    have hS : h.1 ∈ S := (Finset.mem_inter.mp h.2).1
    have hCm : h.1 ∈ C := (Finset.mem_inter.mp h.2).2
    have := congrFun hwy ⟨h.1, hCm⟩
    simp only [restr, y, hS, dite_true] at this
    show w h.1 = t h
    exact this
  have := LinearMap.finrank_range_le ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at this
  exact this

section Tail

open MeasureTheory

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (G : Type) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G]

/-- Coordinates of the group selected by `ω`. -/
def grp (blk : κ → G → Finset ι) (ω : κ → G) : Finset ι := univ.biUnion fun k => blk k (ω k)

theorem sum_hits (blk : κ → G → Finset ι)
    (hpart : ∀ c : ι, ∃! p : κ × G, c ∈ blk p.1 p.2) (C : Finset ι) :
    ∑ k, ∑ g, ((blk k g ∩ C).card : ℝ) = C.card := by
  have h1 : ∀ k g, ((blk k g ∩ C).card : ℝ) = ∑ c ∈ C, if c ∈ blk k g then (1 : ℝ) else 0 := by
    intro k g
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    push_cast
    rfl
  simp only [h1]
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨p, hp, hu⟩ := hpart c
  rw [Finset.sum_eq_single p]
  · simp [hp]
  · intro q _ hq
    have : c ∉ blk q.1 q.2 := fun h => hq (hu q h)
    simp [this]
  · simp

theorem card_grp_inter (blk : κ → G → Finset ι)
    (hpart : ∀ c : ι, ∃! p : κ × G, c ∈ blk p.1 p.2) (C : Finset ι) (ω : κ → G) :
    (grp G blk ω ∩ C).card = ∑ k, (blk k (ω k) ∩ C).card := by
  have : grp G blk ω ∩ C = univ.biUnion fun k => blk k (ω k) ∩ C := by
    ext c; simp [grp, Finset.mem_biUnion]
  rw [this, Finset.card_biUnion]
  intro k _ k' _ hkk'
  rw [Function.onFun, Finset.disjoint_left]
  intro c hc hc'
  obtain ⟨p, _, hu⟩ := hpart c
  have h1 := hu (k, ω k) (Finset.mem_inter.mp hc).1
  have h2 := hu (k', ω k') (Finset.mem_inter.mp hc').1
  exact hkk' (by
    have := h1.trans h2.symm
    exact (Prod.mk.inj this).1)

theorem hits_tail (blk : κ → G → Finset ι)
    (hpart : ∀ c : ι, ∃! p : κ × G, c ∈ blk p.1 p.2) (P : ℝ) (hP : 0 < P)
    (hcard : ∀ k g, ((blk k g).card : ℝ) ≤ P) (C : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    (((univ.filter fun ω : κ → G =>
        ((grp G blk ω ∩ C).card : ℝ) ≤ (C.card : ℝ) / Fintype.card G - ε).card : ℕ) : ℝ) ≤
      Real.exp (-2 * ε ^ 2 / (Fintype.card κ * P ^ 2)) * (Fintype.card G : ℝ) ^ Fintype.card κ := by
  classical
  set f : κ → G → ℝ := fun k g => ((blk k g ∩ C).card : ℝ) with hf
  have hf01 : ∀ k g, 0 ≤ f k g ∧ f k g ≤ P := by
    intro k g
    refine ⟨Nat.cast_nonneg _, le_trans ?_ (hcard k g)⟩
    show ((blk k g ∩ C).card : ℝ) ≤ _
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hmean : (∑ k, (∑ g, f k g) / Fintype.card G) = (C.card : ℝ) / Fintype.card G := by
    rw [← Finset.sum_div]
    congr 1
    exact sum_hits G blk hpart C
  have key := lower_tail G f P hP hf01 hε
  rw [hmean] at key
  refine card_le_of_real G _ _ ?_
  refine le_trans (le_of_eq ?_) key
  congr 1
  ext ω
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [card_grp_inter G blk hpart C ω]
  push_cast
  rfl

theorem group_dim_tail (blk : κ → G → Finset ι)
    (hpart : ∀ c : ι, ∃! p : κ × G, c ∈ blk p.1 p.2) (P : ℝ) (hP : 0 < P)
    (hcard : ∀ k g, ((blk k g).card : ℝ) ≤ P) (W : Submodule (ZMod 2) (ι → ZMod 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (((univ.filter fun ω : κ → G =>
        (finrank (ZMod 2) (W.map (resS (grp G blk ω))) : ℝ) <
          (finrank (ZMod 2) W : ℝ) / Fintype.card G - ε).card : ℕ) : ℝ) ≤
      Real.exp (-2 * ε ^ 2 / (Fintype.card κ * P ^ 2)) * (Fintype.card G : ℝ) ^ Fintype.card κ := by
  classical
  obtain ⟨C, hCc, hC⟩ := exists_coord_basis W
  refine le_trans ?_ (hits_tail G blk hpart P hP hcard C hε)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  have h := dim_ge_hits W C hC (grp G blk ω)
  have h' : ((grp G blk ω ∩ C).card : ℝ) ≤ finrank (ZMod 2) (W.map (resS (grp G blk ω))) := by
    exact_mod_cast h
  rw [hCc]
  linarith

end Tail

end DenseMcsp
