/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Color

/-!
# Bilinear colors with a layer-dependent input to the linear map

The last input bit of the linear map is the layer bit of the sample.
A translation within each layer gives the correct marginal. The
involutions used for the joint distribution preserve the layer.
-/

noncomputable section

namespace SuperlinearMcsp.IndexedColor

open Color

variable {n m : ℕ}

abbrev Layer (m : ℕ) := F2 → Vec m

def paint (c : Vec n) (T : LinearVec m n) (x : Layer m) (ω : Omega n) : Bool :=
  boolShade c T (x ω.1) ω

def adjust (T : LinearVec m n) (x : Layer m) : Equiv.Perm (Omega n) where
  toFun ω := (ω.1,ω.2.1,ω.2.2 + T (x ω.1))
  invFun ω := (ω.1,ω.2.1,ω.2.2 - T (x ω.1))
  left_inv := by intro ω; simp
  right_inv := by intro ω; simp

def Fair {α : Type} [Fintype α] (f : α → Bool) :=
  fiberCard f false = fiberCard f true

theorem Fair.translate {α : Type} [Fintype α] {f : α → Bool} (hf : Fair f)
    (e : Equiv.Perm α) : Fair (fun a ↦ f (e a)) :=
  (fiberCard_comp_equiv e f false).trans (hf.trans (fiberCard_comp_equiv e f true).symm)

theorem fair (c : Vec n) (T : LinearVec m n) (x : Layer m) : Fair (paint c T x) := by
  have he : paint c T x = fun ω ↦ boolShade c T 0 (adjust T x ω) := by
    funext ω
    simp [paint,boolShade,shade,adjust,T.map_zero]
  rw [he]
  exact Fair.translate (marginal_balanced c T 0) _

def opposite (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n) (x y : Layer m)
    (τ : Mask n m) (ω : Omega n) :=
  Bool.xor (paint c₁ T₁ x ω) (paint c₂ T₂ y (shift τ ω))

theorem opposite_at (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n) (x y : Layer m)
    (τ : Mask n m) (ω : Omega n) :
    opposite c₁ c₂ T₁ T₂ x y τ ω =
      bit (edgeParity c₁ c₂ T₁ T₂ (x ω.1) (y (ω.1 + τ.b)) τ ω) :=
  edgeXorColor_eq_bit _ _ _ _ _ _ _ _

theorem fair_opposite (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n) (x y : Layer m)
    (τ : Mask n m) (h : c₁ + c₂ + τ.r ≠ 0) :
    Fair (opposite c₁ c₂ T₁ T₂ x y τ) := by
  let e := witness (c₁+c₂+τ.r)
  apply balanced_of_flip _ _ (toggleS_involutive e)
  intro ω
  rw [opposite_at,opposite_at,edgeParity_toggleS,
    show dot (c₁+c₂+τ.r) e = 1 from witness_dot _ h]
  exact bit_add_one _

theorem fair_loop (c : Vec n) (T : LinearVec m n) (x y : Layer m) (τ : Mask n m)
    (hx : ∀ b, y (b + τ.b) = x b + τ.index) (h : τ.s + T τ.index ≠ 0) :
    Fair (opposite c c T T x y τ) := by
  let e := witness (τ.s + T τ.index)
  apply balanced_of_flip _ _ (toggleR_involutive e)
  intro ω
  rw [opposite_at,opposite_at,hx,hx,edgeParity_loop_toggleR,
    dot_comm e, show dot (τ.s + T τ.index) e = 1 from witness_dot _ h]
  exact bit_add_one _

theorem uniform (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n) (x y : Layer m)
    (τ : Mask n m) (h : Fair (opposite c₁ c₂ T₁ T₂ x y τ)) (b c : Bool) :
    4 * pairCard (paint c₁ T₁ x) (fun ω ↦ paint c₂ T₂ y (shift τ ω)) b c =
      Fintype.card (Omega n) :=
  pair_uniform_exact_count _ _ (pair_uniform_of_characters _ _ (fair c₁ T₁ x)
    ((fair c₂ T₂ y).translate (shiftEquiv τ)) h) b c

end SuperlinearMcsp.IndexedColor
