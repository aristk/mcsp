/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Splice
import Mathlib.Tactic.Positivity

/-!
# Bounded descriptions of splice outcomes

Write M for the size of the cube. Common neighbors have cardinality at
least M²/L, and the relation has size at most MD. The reverse splice
recovers all omitted bits of the identifying pair. We then apply the finite fiber
estimate once per splice and once to U+W.
-/

noncomputable section

namespace SuperlinearMcsp.Splice

open Finset
open scoped Classical

variable {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X]
  {S : Finset (Pair A)} {U W : X → Pair A} {B C : Finset A} {D L : ℕ}

def space (A : Type*) [Fintype A] := 2 ^ Fintype.card A

omit [DecidableEq A] in
theorem space_pos (A : Type*) [Fintype A] : 0 < space A := Nat.two_pow_pos _

theorem partition (B : Finset A) : 2 ^ B.card * 2 ^ Bᶜ.card = space A := by
  rw [← pow_add, card_add_card_compl, space]

omit [DecidableEq A] in
theorem label_cost (hx : space A * space A ≤ L * Fintype.card X)
    (hs : S.card ≤ space A * D) :
    Fintype.card S * Fintype.card S ≤ L * D ^ 2 * Fintype.card X := by
  rw [Fintype.card_coe]
  calc
    _ ≤ space A * D * (space A * D) := Nat.mul_le_mul hs hs
    _ = D ^ 2 * (space A * space A) := by ring
    _ ≤ D ^ 2 * (L * Fintype.card X) := Nat.mul_le_mul_left _ hx
    _ = _ := by ring

/-- The reverse splice contains both omitted parts of the identifying pair.
The same bound therefore applies to all four observation maps. -/
theorem reverse_fiber (h : Sample S U W) (t : Tests S U W B C) (b : Cut B × Cut Cᶜ) :
    (Fiber.set (visible S B C ∘ join t) b).card ≤ Fintype.card S := by
  apply Fiber.limit _ (fun x ↦ (⟨splice B C (W x) (U x), t.backward x⟩ : S))
  intro x y he hr
  apply recover h t x y he
  have hh : splice B C (W x) (U x) = splice B C (W y) (U y) := congrArg Subtype.val hr
  have hc := congrArg (fun p ↦ (read Bᶜ p.1, read C p.2)) hh
  simpa only [omitted,splice,read_mix_compl,read_mix] using hc

theorem describe_splice (h : Sample S U W) (t : Tests S U W B C)
    (hx : space A * space A ≤ L * Fintype.card X) (hs : S.card ≤ space A * D)
    (hL : 0 < L) (hD : 0 < D) :
    ∃ (bad : Finset X) (label : X → Fin (8 * (L * D ^ 2))),
      8 * bad.card ≤ Fintype.card X ∧
      ∀ x y, x ∉ bad → y ∉ bad → W x = W y →
        read B (U x).1 = read B (U y).1 → label x = label y → read C (U x).2 = read C (U y).2 := by
  obtain ⟨bad, label, hb, dec⟩ :=
    Fiber.encode (visible S B C) (join t) (by positivity) (reverse_fiber h t) (label_cost hx hs)
  refine ⟨bad, label, hb, ?_⟩
  intro x y h₁ h₂ hw hu he
  have hv : visible S B C (join t x) = visible S B C (join t y) := by
    rw [visible_eq, visible_eq, hw, hu]
  have hk := congrArg (fun p : S ↦ read C p.val.2) (dec x y h₁ h₂ hv he)
  simpa only [join, splice, read_mix] using hk

def total (h : Sample S U W) (x : X) : S := ⟨U x + W x, h.plus x⟩

def second (p : S) := p.val.2

omit [Fintype A] [DecidableEq A] in
theorem sum_fiber (h : Sample S U W) (z : Cube A) :
    (Fiber.set (second ∘ total h) z).card ≤ Fintype.card S := by
  apply Fiber.limit _ (fun x ↦ (⟨U x, h.left x⟩ : S))
  intro x y he hu
  have huv : U x = U y := congrArg Subtype.val hu
  have hv : (U x).2 + (W x).2 = (U y).2 + (W y).2 := he
  rw [huv] at hv
  exact h.identify x y (congrArg Prod.fst huv) (add_left_cancel hv)

theorem describe_sum (h : Sample S U W)
    (hx : space A * space A ≤ L * Fintype.card X) (hs : S.card ≤ space A * D)
    (hL : 0 < L) (hD : 0 < D) :
    ∃ (bad : Finset X) (label : X → Fin (8 * (L * D ^ 2))),
      8 * bad.card ≤ Fintype.card X ∧
      ∀ x y, x ∉ bad → y ∉ bad → W x = W y →
        (U x).2 = (U y).2 → label x = label y → x = y := by
  obtain ⟨bad, label, hb, dec⟩ :=
    Fiber.encode second (total h) (by positivity) (sum_fiber h) (label_cost hx hs)
  refine ⟨bad, label, hb, ?_⟩
  intro x y h₁ h₂ hw hu he
  have hv : second (total h x) = second (total h y) := by
    change (U x).2 + (W x).2 = (U y).2 + (W y).2
    rw [hw, hu]
  have hk : U x + W x = U y + W y := congrArg Subtype.val (dec x y h₁ h₂ hv he)
  rw [hw] at hk
  exact h.identify x y (congrArg Prod.fst (add_right_cancel hk)) (congrArg Prod.snd hw)

end SuperlinearMcsp.Splice
