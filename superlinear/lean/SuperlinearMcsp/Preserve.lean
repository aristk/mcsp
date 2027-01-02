/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FixedLists

/-!
# Exact word transport preserves every sparse-relation query

When all records hold, every auxiliary pair, entrywise sum and splice is
related by the same permutation of words. No linearity assumption on the
word encoder is required for this direction.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Disagreements
open scoped Classical

variable {X K W : Type*}

def Wordwise (e : X ≃ K × W) (p : K → K) (z : Pair X) := ∀ j, aligned e p z j

def Contains (e : X ≃ K × W) (S : Finset (Pair X)) :=
  ∀ (p : K → K), Function.Bijective p → ∀ z, Wordwise e p z → z ∈ S

def Complete (e : X ≃ K × W) (u : Base X K) (z : Lists X) :=
  (∀ j, forward e u z j) ∧ (∀ i, backward e u z i)

def Routed (e : X ≃ K × W) (u : Base X K) :=
  (∀ j, u.a (u.p j) = j) ∧ Wordwise e u.p u.data

variable {e : X ≃ K × W} {p : K → K} {u : Base X K} {z : Lists X}
  {a b c : Pair X} {S : Finset (Pair X)} {addr : K ↪ Binary W}
  {τ : Fin 48 → Equiv.Perm W} {code : Code (Binary W) W}

theorem pointwise : Wordwise e p a ↔ a.1 ∘ outer e p = a.2 := by
  constructor
  · intro h
    funext x
    obtain ⟨⟨j,i⟩, rfl⟩ := e.symm.surjective x
    simpa [split, outer, pull, words] using congrFun (h j) i
  · intro h j
    funext i
    simpa [split, outer, pull, words] using congrFun h (e.symm (j,i))

theorem Wordwise.add (ha : Wordwise e p a) (hb : Wordwise e p b) :
    Wordwise e p (a + b) := by
  apply pointwise.mpr
  funext i
  exact congrArg₂ (· + ·) (congrFun (pointwise.mp ha) i) (congrFun (pointwise.mp hb) i)

theorem Wordwise.inner (h : Wordwise e p a) (π : Equiv.Perm W) :
    Wordwise e p (a.1 ∘ Disagreements.inner e π, a.2 ∘ Disagreements.inner e π) := by
  intro j
  funext i
  simpa [aligned, split, Disagreements.inner, conjugate, lift] using congrFun (h j) (π i)

theorem Wordwise.encoded {x y : K → Binary W} (h : ∀ j, x (p j) = y j) (r : Fin 8) :
    Wordwise e p (piece e code x r, piece e code y r) := by
  intro j
  funext i
  simp [split, piece, h]

theorem Wordwise.reversed {q : K → K} (h : Wordwise e p a.swap)
    (hinv : ∀ j, p (q j) = j) : Wordwise e q a := by
  intro j
  have he : split e a.2 (p (q j)) = split e a.1 (q j) := h (q j)
  rw [hinv] at he
  exact he.symm

theorem preserves_labels (h : ∀ j, valid e u a j) (addr : K ↪ Binary W)
    (l : Fin 5) (j : K) :
    left e addr u a l (u.p j) = right e addr u a l j := by
  obtain ⟨⟨ha, hx, hz⟩, hw⟩ := h j
  fin_cases l
  · rfl
  · exact congrArg addr ha
  · exact hx
  · exact hz
  · exact hw

theorem preserves_masks (h : ∀ j, valid e u a j) {x y : Cube X}
    (hm : Masks e addr τ code u a x y) : Wordwise e u.p (x,y) := by
  have h₀ : Wordwise e u.p a := fun j ↦ (h j).2
  rcases hm with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨l,r,rfl,rfl⟩
  · exact h₀
  · exact h₀.inner (τ i)
  · exact Wordwise.encoded (preserves_labels h addr l) r

variable [Fintype X] [DecidableEq X]

theorem Wordwise.splice (ha : Wordwise e p a) (hb : Wordwise e p b)
    {x y : Cube X} (hm : Wordwise e p (x,y)) :
    Wordwise e p (Splice.splice (support x) (support y) a b) := by
  apply pointwise.mpr
  funext i
  have ha' : a.1 (outer e p i) = a.2 i := congrFun (pointwise.mp ha) i
  have hb' : b.1 (outer e p i) = b.2 i := congrFun (pointwise.mp hb) i
  have hm' : x (outer e p i) = y i := congrFun (pointwise.mp hm) i
  simp [Splice.splice, mix, support, ha', hb', hm']

theorem passes (hc : Contains e S) (hp : Function.Bijective u.p)
    (h : ∀ j, valid e u a j) (hb : Wordwise e u.p b) (hd : Wordwise e u.p c) :
    Passes S (Masks e addr τ code u) a b c := by
  have ht := hc u.p hp
  refine ⟨ht a (fun j ↦ (h j).2), ht _ hb, ht _ hd, ht _ (hb.add hd), ?_⟩
  intro x y hm
  have hw := preserves_masks h hm
  exact ⟨ht _ (hb.splice hd hw), ht _ (hd.splice hb hw)⟩

omit [Fintype X] [DecidableEq X] in
theorem Complete.routed (h : Complete e u z) : Routed e u :=
  ⟨fun j ↦ (h.1 j).1.1, fun j ↦ (h.1 j).1.2.1⟩

omit [Fintype X] [DecidableEq X] in
theorem Routed.bijective [Fintype K] (h : Routed e u) : Function.Bijective u.p :=
  ⟨Function.LeftInverse.injective h.1, Finite.surjective_of_injective
    (Function.LeftInverse.injective h.1)⟩

theorem Complete.accepts [Fintype K] (h : Complete e u z) (hc : Contains e S) :
    Accepts S e addr τ code u z := by
  have hp := h.routed.bijective
  have hs : Wordwise e u.p u.seed := fun j ↦ (h.1 j).1.2.2
  have h₁ : Wordwise e u.p z.z₁ := fun j ↦ (h.1 j).2.1
  have h₂ : Wordwise e u.p z.z₂ := fun j ↦ (h.1 j).2.2
  have h₃ : Wordwise e u.p z.z₃ := Wordwise.reversed (p := u.a) (fun j ↦ (h.2 j).1) h.routed.1
  have h₄ : Wordwise e u.p z.z₄ := Wordwise.reversed (p := u.a) (fun j ↦ (h.2 j).2) h.routed.1
  have hv (a : Pair X) (ha : Wordwise e u.p a) (j : K) : valid e u a j := ⟨(h.1 j).1, ha j⟩
  exact ⟨hc u.p hp _ hs, hc u.p hp _ (hs.add h.routed.2), passes hc hp (hv _ h₁) h₂ h₃,
    passes hc hp (hv _ h₂) h₁ h₃, passes hc hp (hv _ h₃) h₄ h₁, passes hc hp (hv _ h₄) h₃ h₁⟩

end SuperlinearMcsp.Records
