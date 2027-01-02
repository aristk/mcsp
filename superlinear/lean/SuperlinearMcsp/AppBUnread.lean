/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Appendix B: Unread witness bits and count scaling

A verifier that ignores the last `u` witness bits has accepting count `2 ^ u`
times the reduced count. Scaling count sets by `2 ^ u` preserves cardinality,
disjointness, and boundedness.
-/

namespace SuperlinearMcsp.AppB

open Finset in
theorem unread_card {α : Type*} [Fintype α] (u : ℕ) (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun x : α × (Fin u → Bool) => P x.1)).card = 2 ^ u * (univ.filter P).card := by
  have h : univ.filter (fun x : α × (Fin u → Bool) => P x.1) =
      (univ.filter P) ×ˢ (univ : Finset (Fin u → Bool)) := by
    ext ⟨a, b⟩
    simp [mem_product]
  rw [h, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.mul_comm]

theorem scaled_injective (u : ℕ) : Function.Injective (fun a : ℕ => 2 ^ u * a) := by
  intro a b h
  exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) h

theorem scaled_card (u : ℕ) (S : Finset ℕ) :
    (S.image (fun a : ℕ => 2 ^ u * a)).card = S.card :=
  Finset.card_image_of_injective S (scaled_injective u)

theorem scaled_disjoint_iff (u : ℕ) (S T : Finset ℕ) :
    Disjoint (S.image (fun a : ℕ => 2 ^ u * a)) (T.image (fun a : ℕ => 2 ^ u * a)) ↔ Disjoint S T := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  constructor
  · intro h a ha hb
    exact h ⟨a, ha, rfl⟩ ⟨a, hb, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact h ha (scaled_injective u hab ▸ hb)

theorem scaled_bounded {u r : ℕ} {S : Finset ℕ}
    (h : ∀ t ∈ S.image (fun a : ℕ => 2 ^ u * a), t ≤ 2 ^ (u + r)) : ∀ t ∈ S, t ≤ 2 ^ r := by
  intro t ht
  have hle : 2 ^ u * t ≤ 2 ^ u * 2 ^ r := by
    rw [← Nat.pow_add]
    exact h (2 ^ u * t) (Finset.mem_image_of_mem _ ht)
  exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by decide))

end SuperlinearMcsp.AppB
