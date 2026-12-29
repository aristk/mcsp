/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.RankBridge
import DenseMcsp.Fibers
import Mathlib.FieldTheory.Finite.Basic

set_option linter.unusedSectionVars false

/-!
# The table `X(j, v)` of §5.2 and the decomposition of `F X` by rows

Columns `j ∈ cols`, rows `v ∈ G`; shifts `h : cols → G`; the entry `(j, v)` lies in array row
`e (v + h j)`, with `e : G ≃ Fin B`. The row vector of array row `r` is `Am (ξ r) (Y r)`, where
`Am ξ : T →ₗ (cols → 𝔽₂)` plays the role of `A_ξᵀ`.
-/

namespace DenseMcsp

open Finset Module

section

variable {cols G T : Type*} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [AddCommGroup T] [Module (ZMod 2) T] {B : ℕ} {Ξ : Type*}

/-- The array row of the table position `(j, v)`. -/
def rowOf (e : G ≃ Fin B) (h : cols → G) (p : cols × G) : Fin B := e (p.2 + h p.1)

/-- The table of §5.2. -/
def tableX (e : G ≃ Fin B) (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (h : cols → G)
    (ξ : Fin B → Ξ) (Y : Fin B → T) : cols × G → ZMod 2 :=
  fun p => Am (ξ (rowOf e h p)) (Y (rowOf e h p)) p.1

/-- Embedding of the row vector of array row `i` into the table. -/
def embedRow (e : G ≃ Fin B) (h : cols → G) (i : Fin B) :
    (cols → ZMod 2) →ₗ[ZMod 2] (cols × G → ZMod 2) where
  toFun z p := if rowOf e h p = i then z p.1 else 0
  map_add' z w := by ext p; by_cases hp : rowOf e h p = i <;> simp [hp]
  map_smul' c z := by ext p; by_cases hp : rowOf e h p = i <;> simp [hp]

theorem tableX_eq_sum (e : G ≃ Fin B) (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (h : cols → G)
    (ξ : Fin B → Ξ) (Y : Fin B → T) :
    tableX e Am h ξ Y = ∑ i : Fin B, embedRow e h i (Am (ξ i) (Y i)) := by
  ext p
  simp only [Finset.sum_apply, embedRow, LinearMap.coe_mk, AddHom.coe_mk, tableX]
  rw [Finset.sum_eq_single (rowOf e h p)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end

section Blocks

variable {cols G T Q : Type*} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [AddCommGroup T] [Module (ZMod 2) T] [AddCommGroup Q] [Module (ZMod 2) Q]
  {B : ℕ} {Ξ : Type*}

/-- The coefficient block `F_i` of array row `i`. -/
def blockMap (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (e : G ≃ Fin B) (h : cols → G) (i : Fin B) :
    (cols → ZMod 2) →ₗ[ZMod 2] Q :=
  F ∘ₗ embedRow e h i

/-- The map from the data vectors to `F X`. -/
def dataMap (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (e : G ≃ Fin B)
    (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (h : cols → G) (ξ : Fin B → Ξ) :
    (Fin B → T) →ₗ[ZMod 2] Q :=
  ∑ i : Fin B, (blockMap F e h i ∘ₗ Am (ξ i)) ∘ₗ LinearMap.proj i

theorem dataMap_apply (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (e : G ≃ Fin B)
    (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (h : cols → G) (ξ : Fin B → Ξ) (Y : Fin B → T) :
    dataMap F e Am h ξ Y = F (tableX e Am h ξ Y) := by
  rw [tableX_eq_sum, map_sum]
  simp [dataMap, blockMap, LinearMap.sum_apply]

/-- The `ℕ`-indexed blocks used by the row invariant; dummy rows are zero. -/
noncomputable def blockN (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (e : G ≃ Fin B) (h : cols → G)
    (k : ℕ) : (cols → ZMod 2) →ₗ[ZMod 2] Q :=
  if hk : k < B then blockMap F e h ⟨k, hk⟩ else 0

theorem Gs_le_range [Inhabited Ξ] (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (e : G ≃ Fin B)
    (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (h : cols → G) (ξ : Fin B → Ξ) :
    Gs (blockN F e h) (fun _ => Am) ξ B ≤ LinearMap.range (dataMap F e Am h ξ) := by
  unfold Gs
  refine Finset.sup_le fun k hk => ?_
  have hkB : k < B := Finset.mem_range.mp hk
  rintro _ ⟨y, rfl⟩
  refine ⟨Pi.single (⟨k, hkB⟩ : Fin B) y, ?_⟩
  simp [dataMap, LinearMap.sum_apply, blockN, hkB, seed]
  rw [Finset.sum_eq_single (⟨k, hkB⟩ : Fin B)]
  · simp
  · intro d _ hd; simp [Pi.single_eq_of_ne hd]
  · simp

end Blocks

section Marks

open Classical

variable {cols G T Q : Type*} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [AddCommGroup T] [Module (ZMod 2) T] [AddCommGroup Q] [Module (ZMod 2) Q]
  {B : ℕ} {Ξ : Type*}

/-- The marked positions that fall into array row `k`. -/
def marksRow (P : Finset (cols × G)) (e : G ≃ Fin B) (h : cols → G) (k : ℕ) :
    Finset (cols × G) :=
  if hk : k < B then P.filter fun p => rowOf e h p = ⟨k, hk⟩ else ∅

/-- The span of the marked columns of array row `k`. -/
noncomputable def markSpace (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (P : Finset (cols × G)) (e : G ≃ Fin B)
    (h : cols → G) (k : ℕ) : Submodule (ZMod 2) Q :=
  Submodule.span (ZMod 2) (((marksRow P e h k).image fun p => F (Pi.single p 1) : Finset Q) : Set Q)

theorem marksRow_empty (P : Finset (cols × G)) (e : G ≃ Fin B) (h : cols → G) (k : ℕ)
    (hk : B ≤ k) : marksRow P e h k = ∅ := by
  simp [marksRow, not_lt.mpr hk]

theorem markSpace_le_range (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (P : Finset (cols × G))
    (e : G ≃ Fin B) (h : cols → G) (k : ℕ) :
    markSpace F P e h k ≤ LinearMap.range (blockN F e h k) := by
  unfold markSpace
  rw [Submodule.span_le]
  intro x hx
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hkB : k < B := by
    by_contra hk
    rw [marksRow_empty P e h k (not_lt.mp hk)] at hp
    simp at hp
  simp only [marksRow, hkB, dite_true, Finset.mem_filter] at hp
  refine ⟨Pi.single p.1 1, ?_⟩
  simp only [blockN, hkB, dite_true, blockMap, LinearMap.comp_apply]
  congr 1
  ext q
  simp only [embedRow, LinearMap.coe_mk, AddHom.coe_mk]
  have hpk : rowOf e h p = ⟨k, hkB⟩ := hp.2
  by_cases hq : rowOf e h q = ⟨k, hkB⟩
  · simp only [hq, ite_true]
    by_cases hqp : q = p
    · subst hqp; simp
    · have hne : q.1 ≠ p.1 := by
        intro hc
        apply hqp
        have h1 : e (q.2 + h q.1) = e (p.2 + h p.1) := by
          have := hq.trans hpk.symm
          simpa [rowOf] using this
        have h2 := e.injective h1
        rw [hc] at h2
        exact Prod.ext hc (add_right_cancel h2)
      simp [hne, hqp]
  · have hqp : q ≠ p := by
      rintro rfl; exact hq hpk
    simp [hq, hqp]

end Marks

section Onto

open Classical

variable {cols G T Q : Type*} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [AddCommGroup T] [Module (ZMod 2) T] [AddCommGroup Q] [Module (ZMod 2) Q]
  {B : ℕ} {Ξ : Type*} [Fintype Ξ] [Inhabited Ξ] [FiniteDimensional (ZMod 2) Q]

theorem marks_span_top (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (P : Finset (cols × G))
    (e : G ≃ Fin B) (h : cols → G)
    (hP : Submodule.span (ZMod 2) ((P.image fun p => F (Pi.single p 1) : Finset Q) : Set Q) = ⊤) :
    markSpace F P e h 0 ⊔ Ts (markSpace F P e h) B 0 = ⊤ := by
  rw [eq_top_iff, ← hP, Submodule.span_le]
  intro x hx
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hk : (rowOf e h p : ℕ) < B := (rowOf e h p).2
  have hmem : F (Pi.single p 1) ∈ markSpace F P e h (rowOf e h p) := by
    refine Submodule.subset_span ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨p, by simp [marksRow, hk, hp], rfl⟩
  have hle : markSpace F P e h (rowOf e h p) ≤ markSpace F P e h 0 ⊔ Ts (markSpace F P e h) B 0 := by
    by_cases h0 : (rowOf e h p : ℕ) = 0
    · rw [h0]; exact le_sup_left
    · refine le_trans ?_ le_sup_right
      unfold Ts
      exact Finset.le_sup (f := markSpace F P e h) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  exact hle hmem

theorem fraction_not_onto [DecidableEq Ξ] (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q)
    (e : G ≃ Fin B) (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (h : cols → G)
    (P : Finset (cols × G))
    (hP : Submodule.span (ZMod 2) ((P.image fun p => F (Pi.single p 1) : Finset Q) : Set Q) = ⊤)
    (R : ℕ) (hload : ∀ i : Fin B, (P.filter fun p => rowOf e h p = i).card ≤ R)
    (ε : ℝ) (hε : 0 ≤ ε) (hcond : CondenserProp Am R ε) :
    ((Finset.univ.filter fun ξ : Fin B → Ξ => ¬ Function.Surjective (dataMap F e Am h ξ)).card : ℝ)
      ≤ B * ε * (Fintype.card Ξ : ℝ) ^ B := by
  have hmain := rank_rows_condenser (blockN F e h) (fun _ => Am) (markSpace F P e h) R ε hε
    (fun i _ => markSpace_le_range F P e h i)
    (by simp [markSpace, marksRow_empty P e h B le_rfl])
    (marks_span_top F P e h hP)
    (fun i hi => by
      unfold markSpace
      refine (finrank_span_finset_le_card _).trans ?_
      refine Finset.card_image_le.trans ?_
      simpa [marksRow, hi] using hload ⟨i, hi⟩)
    (fun _ _ => hcond)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun ξ hξ => ?_)) hmain
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
  intro htop
  apply hξ
  rw [← LinearMap.range_eq_top]
  exact eq_top_iff.mpr (htop ▸ Gs_le_range F e Am h ξ)

end Onto

section Basis

open Classical

variable {cols G Q : Type*} [Fintype cols] [DecidableEq cols] [Fintype G] [DecidableEq G]
  [AddCommGroup Q] [Module (ZMod 2) Q] [FiniteDimensional (ZMod 2) Q]

/-- The columns of a surjective `F` contain a spanning family of at most `finrank Q` marked
columns (§5.3: "mark `q` columns forming a basis"). -/
theorem exists_marks (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (hF : Function.Surjective F) :
    ∃ P : Finset (cols × G), P.card ≤ finrank (ZMod 2) Q ∧
      Submodule.span (ZMod 2) ((P.image fun p => F (Pi.single p 1) : Finset Q) : Set Q) = ⊤ := by
  let v : cols × G → Q := fun p => F (Pi.single p 1)
  have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := hF x
    have hy : y = ∑ p, y p • (Pi.single p 1 : cols × G → ZMod 2) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum]
    exact Submodule.sum_mem _ fun p _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  obtain ⟨b, hbt, hbspan, hli⟩ := exists_linearIndependent (ZMod 2) (Set.range v)
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  choose g hg using fun x : b => hbt x.2
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    exact hli.fintype_card_le_finrank
  · rw [eq_top_iff, ← hspan, ← hbspan]
    refine Submodule.span_mono ?_
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
    exact ⟨g ⟨x, hx⟩, by simpa using hg ⟨x, hx⟩⟩

end Basis

end DenseMcsp
