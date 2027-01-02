/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GroupIndex

/-!
# Attaching an edge family to a repeated graph

A field can initially be indexed at a third location, such as the center
of a pair. Translation equivariance suffices to number the base ports
once and change each copy index to the index at its first end.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router ShiftLeg
open scoped Classical

variable {V F A E : Type} {g d : ℕ}

def translate (a : Word g) (O : Group g V) : Group g V := (xor a O.1,O.2)

theorem xor_assoc (a b c : Word g) : xor (xor a b) c = xor a (xor b c) :=
  Fin.ext (Nat.xor_assoc _ _ _)

@[simp] theorem translate_zero (O : Group g V) : translate 0 O = O := by
  simp [translate,xor_comm (0 : Word g)]

@[simp] theorem translate_from (a : Word g) (v : V) :
    translate a (0,v) = (a,v) := by simp [translate]

variable (G : Shape V E g d)

theorem translate_side (a x : Word g) (e : E) (k : Fin 2) :
    G.side (xor a x) e k = xor a (G.side x e k) := by
  by_cases hk : k = 0 <;> simp [side,hk,xor_assoc]

theorem translate_home (a : Word g) (x : Word g × E) (k : Fin 2) :
    G.homeOf (xor a x.1,x.2) k = translate a (G.homeOf x k) :=
  Prod.ext (G.translate_side a x.1 x.2 k) rfl

theorem translate_go (a : Word g) (O : Group g V) (j : Fin d) :
    G.go (translate a O) j = translate a (G.go O j) := by
  obtain ⟨⟨x,k⟩,he⟩ := G.endPort.surjective (O,j)
  have he' : G.homeOf x k = O := congrArg Prod.fst he
  have hj : (G.port (x.2,k)).2 = j := congrArg Prod.snd he
  rw [← he',← hj,← translate_home,go_end,go_end,translate_home]

structure Frame (V F A : Type) (g : ℕ) where
  number : Word g × F ≃ A
  leg : A → Fin 2 → Group g V
  uniform : ∀ i e k, leg (number (i,e)) k = translate i (leg (number (0,e)) k)

namespace Frame

variable (T : Frame V F A g)

def base (x : F × Fin 2) := T.leg (T.number (0,x.1)) x.2

def vertex (x : F × Fin 2) := (T.base x).2

def anchor : Equiv.Perm (Word g × F) :=
  let f := fun x : Word g × F ↦ (xor x.1 (T.base (x.2,0)).1,x.2)
  have hf : Function.Involutive f := by intro x; simp [f]
  ⟨f,f,hf,hf⟩

def reorder : A ≃ Word g × F := T.number.symm.trans T.anchor

variable [Fintype F] [Fintype A] [Fintype V]

def Regular (d : ℕ) : Prop :=
  ∀ f : V → ℕ, (∑ e, ∑ k, f (T.leg e k).2) = d * ∑ O : Group g V, f O.2

theorem base_regular (hr : T.Regular d) (f : V → ℕ) :
    (∑ x, f (T.vertex x)) = d * ∑ v, f v := by
  have h := hr f
  rw [← Equiv.sum_comp T.number, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hb (i : Word g) (e : F) (k : Fin 2) :
      (T.leg (T.number (i,e)) k).2 = T.vertex (e,k) := by rw [T.uniform]; rfl
  simp only [hb] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  rw [Nat.mul_left_comm d] at h
  rw [Fintype.sum_prod_type]
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Word g)) h

theorem degree (hr : T.Regular d) (v : V) :
    Fintype.card {x // T.vertex x = v} = d := by
  have h := T.base_regular hr (fun u ↦ if u = v then 1 else 0)
  rw [Fintype.card_subtype, Finset.card_filter]
  simpa only [Fintype.sum_ite_eq',mul_one] using h

def ports (hr : T.Regular d) : F × Fin 2 ≃ V × Fin d :=
  (Equiv.sigmaFiberEquiv T.vertex).symm.trans <|
    Equiv.sigmaEquivProdOfEquiv (fun v ↦ Fintype.equivFinOfCardEq (T.degree hr v))

def shape (hr : T.Regular d) : Shape V F g d where
  port := T.ports hr
  shift e := xor (T.base (e,0)).1 (T.base (e,1)).1

theorem shape_leg (hr : T.Regular d) (x : A) (k : Fin 2) :
    (T.shape hr).homeOf (T.reorder x) k = T.leg x k := by
  obtain ⟨⟨i,e⟩,rfl⟩ := T.number.surjective x
  rw [T.uniform i,reorder,Equiv.trans_apply,Equiv.symm_apply_apply]
  apply Prod.ext
  · change (T.shape hr).side (xor i (T.base (e,0)).1) e k = xor i (T.base (e,k)).1
    by_cases hk : k = 0
    · simp [side,hk]
    · rw [show k = 1 by omega, side, ite_eq_right (by decide)]
      change xor (xor i _) (xor _ _) = _
      rw [← xor_assoc,cancel]
  · rfl

end Frame

end SuperlinearMcsp.RegularNetwork.Shape
