/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BadTriples

/-!
# Fixing the first left list while the right data remain unrestricted

For a uniform translate of the alphabet the sum of all row sizes has a
known mean. Fix one translate and record the right seed and the shifted
right data separately. Their difference determines the right data.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Projection
open scoped Classical

variable {X K : Type*} [Fintype X] [DecidableEq X] {D : ℕ}
  {S : Finset (Pair X)} {A : Finset (Cube X)}

def charge (S : Finset (Pair X)) (A : Finset (Cube X)) (z : Cube X) :=
  (row S z).card + ∑ x ∈ A, (row S (z + x)).card

theorem charges (S : Finset (Pair X)) (A : Finset (Cube X)) :
    (∑ z, charge S A z) = S.card + A.card * S.card := by
  have hh (x : Cube X) : (∑ z, (row S (z + x)).card) = S.card :=
    (Equiv.sum_comp (Equiv.addRight x) (fun z ↦ (row S z).card)).trans (card_rows S)
  unfold charge
  rw [sum_add_distrib, card_rows, sum_comm]
  simp only [hh, sum_const, Nat.nsmul_eq_mul]

theorem choose_anchor (hd : 1 ≤ D)
    (hs : S.card ≤ Fintype.card (Cube X) * D) (ha : A.card ≤ D) :
    ∃ z, charge S A z ≤ 2 * D ^ 2 := by
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun z _ ↦ h z)
  rw [sum_const, Nat.nsmul_eq_mul, card_univ, charges] at hlt
  apply (not_le_of_gt hlt)
  calc
    _ ≤ Fintype.card (Cube X) * D + D * (Fintype.card (Cube X) * D) :=
      Nat.add_le_add hs (Nat.mul_le_mul ha hs)
    _ = Fintype.card (Cube X) * D * (1 + D) := by ring
    _ ≤ Fintype.card (Cube X) * D * (2 * D) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

def shifted (S : Finset (Pair X)) (A : Finset (Cube X)) (z : Cube X) :=
  A.biUnion (fun x ↦ (row S (z + x)).image (fun y ↦ (x,y)))

theorem shifted_card (S : Finset (Pair X)) (A : Finset (Cube X)) (z : Cube X) :
    (shifted S A z).card ≤ charge S A z := by
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum (fun _ _ ↦ card_image_le)).trans (Nat.le_add_left _ _)

variable [Fintype K] [DecidableEq K]

def record (z : Cube X) (t : (K → K) × (K → K) × Cube X × Pair X) : Base X K :=
  ⟨t.1, t.2.1, (t.2.2.2.1, t.2.2.2.2 - t.2.2.1), (z, t.2.2.1)⟩

def candidates (K : Type*) [Fintype K] [DecidableEq K] (S : Finset (Pair X))
    (A : Finset (Cube X)) (z : Cube X) :=
  (univ ×ˢ univ ×ˢ row S z ×ˢ shifted S A z).image (record (K := K) z)

theorem candidates_mem {z : Cube X} (u : Base X K) (hz : u.seed.1 = z)
    (ha : u.data.1 ∈ A) (hu : u.seed ∈ S) (hx : u.seed + u.data ∈ S) :
    u ∈ candidates K S A z := by
  subst z
  have h₁ : u.seed.2 ∈ row S u.seed.1 := in_row.mpr hu
  have h₂ : (u.data.1, u.seed.2 + u.data.2) ∈ shifted S A u.seed.1 :=
    mem_biUnion.mpr ⟨_, ha, mem_image.mpr ⟨_, in_row.mpr hx, rfl⟩⟩
  apply mem_image.mpr
  refine ⟨(u.a, u.p, u.seed.2, u.data.1, u.seed.2 + u.data.2), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨h₁, h₂⟩⟩⟩
  · simp [record]

theorem candidate_bound {z : Cube X} (hd : 2 ≤ D) (hk : Fintype.card (K → K) ≤ D)
    (hc : charge S A z ≤ 2 * D ^ 2) :
    (candidates K S A z).card ≤ D ^ 8 := by
  have h₁ : (row S z).card ≤ 2 * D ^ 2 := (Nat.le_add_right _ _).trans hc
  have h₂ := (shifted_card S A z).trans hc
  refine card_image_le.trans ?_
  simp only [card_product, card_univ]
  calc
    _ ≤ D * (D * (2 * D ^ 2 * (2 * D ^ 2))) :=
      Nat.mul_le_mul hk (Nat.mul_le_mul hk (Nat.mul_le_mul h₁ h₂))
    _ = 2 ^ 2 * D ^ 6 := by ring
    _ ≤ D ^ 2 * D ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
    _ = _ := by rw [← pow_add]

end SuperlinearMcsp.Records
