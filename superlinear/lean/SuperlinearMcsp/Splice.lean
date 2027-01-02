/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Fiber
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# Visible and omitted coordinates of a splice

An arbitrary finite sample space indexes the common neighbors. A sample is
identified by u on the left of U and t on the right of W. The two orders
of every splice allow simultaneous exchange of sides and neighbors.
-/

noncomputable section

namespace SuperlinearMcsp.Splice

open Finset
open scoped Classical

abbrev Cube (A : Type*) := A → ZMod 2
abbrev Pair (A : Type*) := Cube A × Cube A

variable {A X : Type*}

abbrev Cut (B : Finset A) := B → ZMod 2

def read (B : Finset A) (u : Cube A) : Cut B := fun i ↦ u i.val

theorem read_eq {B : Finset A} {u z : Cube A} :
    read B u = read B z ↔ ∀ i ∈ B, u i = z i :=
  ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i.val i.property⟩

theorem read_mono {B C : Finset A} {u z : Cube A}
    (h : B ⊆ C) (he : read C u = read C z) : read B u = read B z :=
  read_eq.mpr fun i hi ↦ read_eq.mp he i (h hi)

theorem cut_card [DecidableEq A] (B : Finset A) : Fintype.card (Cut B) = 2 ^ B.card := by
  simp [Cut]

variable [DecidableEq A]

def mix (B : Finset A) (u z : Cube A) : Cube A := fun i ↦ if i ∈ B then u i else z i

def splice (B C : Finset A) (U W : Pair A) : Pair A :=
  (mix B U.1 W.1, mix C U.2 W.2)

theorem read_mix (B : Finset A) (u z : Cube A) : read B (mix B u z) = read B u :=
  read_eq.mpr fun _ hi ↦ ite_eq_left hi

def transpose (S : Finset (Pair A)) := S.image Prod.swap

omit [DecidableEq A] in
theorem transpose_size (S : Finset (Pair A)) : (transpose S).card = S.card :=
  card_image_of_injective S Prod.swap_injective

omit [DecidableEq A] in
theorem transpose_mem {S : Finset (Pair A)} {p : Pair A} (h : p ∈ S) :
    p.swap ∈ transpose S := mem_image_of_mem _ h

structure Sample (S : Finset (Pair A)) (U W : X → Pair A) : Prop where
  left : ∀ x, U x ∈ S
  right : ∀ x, W x ∈ S
  plus : ∀ x, U x + W x ∈ S
  identify : ∀ x y, (U x).1 = (U y).1 → (W x).2 = (W y).2 → x = y

structure Tests (S : Finset (Pair A)) (U W : X → Pair A) (B C : Finset A) : Prop where
  forward : ∀ x, splice B C (U x) (W x) ∈ S
  backward : ∀ x, splice B C (W x) (U x) ∈ S

variable {S : Finset (Pair A)} {U W : X → Pair A} {B C : Finset A}

omit [DecidableEq A] in
theorem Sample.flip (h : Sample S U W) :
    Sample (transpose S) (Prod.swap ∘ W) (Prod.swap ∘ U) := by
  refine ⟨fun x ↦ transpose_mem (h.right x), fun x ↦ transpose_mem (h.left x), ?_, ?_⟩
  · intro x
    have hh := h.plus x
    rw [add_comm] at hh
    exact transpose_mem hh
  · exact fun x y h₁ h₂ ↦ h.identify x y h₂ h₁

theorem Tests.flip (h : Tests S U W B C) :
    Tests (transpose S) (Prod.swap ∘ W) (Prod.swap ∘ U) C B :=
  ⟨fun x ↦ transpose_mem (h.backward x), fun x ↦ transpose_mem (h.forward x)⟩

def join (t : Tests S U W B C) (x : X) : S :=
  ⟨splice B C (U x) (W x), t.forward x⟩

variable [Fintype A]

theorem read_rest {u z : Cube A} (h : read B u = read B z) (hc : read Bᶜ u = read Bᶜ z) :
    u = z := by
  funext i
  by_cases hi : i ∈ B
  · exact read_eq.mp h i hi
  · exact read_eq.mp hc i (mem_compl.mpr hi)

theorem read_mix_compl (B : Finset A) (u z : Cube A) : read Bᶜ (mix B u z) = read Bᶜ z :=
  read_eq.mpr fun _ hi ↦ ite_eq_right (mem_compl.mp hi)

def visible (S : Finset (Pair A)) (B C : Finset A) (p : S) : Cut B × Cut Cᶜ :=
  (read B p.val.1, read Cᶜ p.val.2)

def omitted (U W : X → Pair A) (B C : Finset A) (x : X) : Cut Bᶜ × Cut C :=
  (read Bᶜ (U x).1, read C (W x).2)

theorem visible_eq (t : Tests S U W B C) (x : X) :
    visible S B C (join t x) = (read B (U x).1, read Cᶜ (W x).2) := by
  simp only [visible, join, splice, read_mix, read_mix_compl]

theorem recover (h : Sample S U W) (t : Tests S U W B C) (x y : X)
    (hv : visible S B C (join t x) = visible S B C (join t y))
    (ho : omitted U W B C x = omitted U W B C y) : x = y := by
  rw [visible_eq, visible_eq] at hv
  exact h.identify x y (read_rest (congrArg Prod.fst hv) (congrArg Prod.fst ho))
    (read_rest (congrArg Prod.snd ho) (congrArg Prod.snd hv))

variable [Fintype X]

theorem visible_fiber (h : Sample S U W) (t : Tests S U W B C) (b : Cut B × Cut Cᶜ) :
    (Fiber.set (visible S B C ∘ join t) b).card ≤ 2 ^ Bᶜ.card * 2 ^ C.card := by
  rw [← cut_card, ← cut_card, ← Fintype.card_prod]
  exact Fiber.limit _ (omitted U W B C) (recover h t) b

theorem sample_bound (h : Sample S U W) (t : Tests S U W B C) :
    Fintype.card X ≤ S.card * (2 ^ Bᶜ.card * 2 ^ C.card) := by
  let f (x : X) := (join t x, omitted U W B C x)
  have hi : Function.Injective f := fun x y he ↦ recover h t x y
    (congrArg (visible S B C) (congrArg Prod.fst he)) (congrArg Prod.snd he)
  simpa only [Fintype.card_prod, Fintype.card_coe, cut_card] using Fintype.card_le_of_injective f hi

end SuperlinearMcsp.Splice
