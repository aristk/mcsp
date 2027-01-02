/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Balanced colors for XOR-masked edges

For a fixed wire, the two endpoint colors are uniform when the three Boolean
characters consisting of each endpoint and their XOR are balanced. The
bilinear coloring below gives those balances, including the separate loop
condition from the paper. A common shift then gives the weighted averaging
step for bichromatic wires.
-/

namespace SuperlinearMcsp.Color

abbrev F2 := ZMod 2
abbrev Vec (n : Nat) := Fin n → F2
abbrev Omega (n : Nat) := F2 × Vec n × Vec n

open scoped BigOperators

def dot {n : Nat} (x y : Vec n) : F2 := ∑ i, x i * y i

def bit (x : F2) : Bool := decide (x = 1)

theorem eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · have hval0 : x.val ≠ 0 := by
      intro hz
      exact hx (ZMod.val_injective 2 hz)
    have hval1 : x.val = 1 := by
      have hlt := x.val_lt
      omega
    exact Or.inr (ZMod.val_injective 2 hval1)

theorem bit_add_one (x : F2) : bit (x + 1) = ! bit x := by
  rcases eq_zero_or_one x with hx | hx <;> simp [bit, hx]

theorem bit_add (x y : F2) : bit (x + y) = Bool.xor (bit x) (bit y) := by
  rcases eq_zero_or_one x with hx | hx <;>
    rcases eq_zero_or_one y with hy | hy <;> simp [bit, hx, hy]

structure LinearVec (m n : Nat) where
  toFun : Vec m → Vec n
  map_zero : toFun 0 = 0
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y

instance {m n : Nat} : CoeFun (LinearVec m n) (fun _ ↦ Vec m → Vec n) :=
  ⟨LinearVec.toFun⟩

theorem dot_add_left {n : Nat} (x y z : Vec n) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, Finset.sum_add_distrib, add_mul]

theorem dot_add_right {n : Nat} (x y z : Vec n) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot, Finset.sum_add_distrib, mul_add]

theorem dot_comm {n : Nat} (x y : Vec n) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem add_add_cancel (x y : F2) : x + y + y = x := by
  calc
    x + y + y = x + (y + y) := by ac_rfl
    _ = x := by rw [ZModModule.add_self, add_zero]

theorem exists_dot_eq_one {n : Nat} (x : Vec n) (hx : x ≠ 0) :
    ∃ y : Vec n, dot x y = 1 := by
  classical
  by_contra h
  have hall : ∀ y : Vec n, dot x y = 0 := by
    intro y
    have hy : dot x y ≠ 1 := by
      intro h1
      exact h ⟨y, h1⟩
    by_contra hn
    have hval0 : (dot x y).val ≠ 0 := by
      intro hz
      exact hn (ZMod.val_injective 2 hz)
    have hval1 : (dot x y).val = 1 := by
      have hlt := (dot x y).val_lt
      omega
    exact hy (ZMod.val_injective 2 hval1)
  apply hx
  funext i
  let e : Vec n := fun j ↦ if j = i then 1 else 0
  have he : dot x e = x i := by
    simp [dot, e]
  rw [← he]
  exact hall e

noncomputable def witness {n : Nat} (x : Vec n) : Vec n :=
  if hx : x = 0 then 0 else Classical.choose (exists_dot_eq_one x hx)

theorem witness_dot {n : Nat} (x : Vec n) (hx : x ≠ 0) : dot x (witness x) = 1 := by
  simp [witness, hx, Classical.choose_spec (exists_dot_eq_one x hx)]

def ColorIndex (m : Nat) := Vec m

structure Mask (n m : Nat) where
  r : Vec n
  s : Vec n
  b : F2
  index : Vec m

def shift {n m : Nat} (τ : Mask n m) (ω : Omega n) : Omega n :=
  (ω.1 + τ.b, ω.2.1 + τ.r, ω.2.2 + τ.s)

def shade {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (ω : Omega n) : F2 :=
  ω.1 + dot (ω.2.1 + c) (ω.2.2 + T x)

def leftShade {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (ω : Omega n) := shade c T x ω

def rightShade {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m) (ω : Omega n) := shade c T x (shift τ ω)

def boolShade {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (ω : Omega n) : Bool := bit (shade c T x ω)

def pairShade {n m : Nat} (c₁ c₂ : Vec n)
    (T₁ T₂ : LinearVec m n) (x₁ x₂ : Vec m)
    (τ : Mask n m) (ω : Omega n) : Bool × Bool :=
  (boolShade c₁ T₁ x₁ ω, boolShade c₂ T₂ x₂ (shift τ ω))

def toggleS {n : Nat} (e : Vec n) (ω : Omega n) : Omega n :=
  (ω.1, ω.2.1, ω.2.2 + e)

def toggleR {n : Nat} (e : Vec n) (ω : Omega n) : Omega n :=
  (ω.1, ω.2.1 + e, ω.2.2)

def toggleB {n : Nat} (ω : Omega n) : Omega n :=
  (ω.1 + 1, ω.2.1, ω.2.2)

noncomputable def marginalFlip {n : Nat} (c : Vec n) (ω : Omega n) : Omega n :=
  let a := ω.2.1 + c
  if a = 0 then toggleB ω else toggleS (witness a) ω

theorem marginalFlip_involutive {n : Nat} (c : Vec n) (ω : Omega n) :
    marginalFlip c (marginalFlip c ω) = ω := by
  by_cases ha : ω.2.1 + c = 0
  · simp only [marginalFlip, ite_eq_left ha, toggleB]
    apply Prod.ext
    · calc
        ω.1 + 1 + 1 = ω.1 + (1 + 1) := by ac_rfl
        _ = ω.1 := by rw [ZModModule.add_self, add_zero]
    · rfl
  · simp only [marginalFlip, ite_eq_right ha, toggleS]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · ext i
        calc
          ω.2.2 i + witness (ω.2.1 + c) i + witness (ω.2.1 + c) i =
              ω.2.2 i + (witness (ω.2.1 + c) i + witness (ω.2.1 + c) i) := by ac_rfl
          _ = ω.2.2 i := by rw [ZModModule.add_self, add_zero]

theorem marginalFlip_changes {n m : Nat} (c : Vec n)
    (T : LinearVec m n) (x : Vec m) (ω : Omega n) :
    boolShade c T x (marginalFlip c ω) = ! boolShade c T x ω := by
  by_cases ha : ω.2.1 + c = 0
  · change bit (shade c T x
      (if ω.2.1 + c = 0 then toggleB ω else toggleS (witness (ω.2.1 + c)) ω)) =
        ! bit (shade c T x ω)
    rw [ite_eq_left ha]
    simp only [shade, toggleB]
    have hd : dot (ω.2.1 + c) (ω.2.2 + T x) = 0 := by rw [ha]; simp [dot]
    rw [hd]
    simpa using bit_add_one ω.1
  · have hw := witness_dot (ω.2.1 + c) ha
    change bit (shade c T x
      (if ω.2.1 + c = 0 then toggleB ω else toggleS (witness (ω.2.1 + c)) ω)) =
        ! bit (shade c T x ω)
    rw [ite_eq_right ha]
    simp only [shade, toggleS]
    have hdot : dot (ω.2.1 + c) (ω.2.2 + witness (ω.2.1 + c) + T x) =
        dot (ω.2.1 + c) (ω.2.2 + T x) + 1 := by
      rw [show ω.2.2 + witness (ω.2.1 + c) + T x =
        (ω.2.2 + T x) + witness (ω.2.1 + c) by
          ext i
          simp [add_assoc, add_comm]]
      rw [dot_add_right, hw]
    rw [hdot]
    simpa [add_assoc] using bit_add_one (ω.1 + dot (ω.2.1 + c) (ω.2.2 + T x))

def Fiber {α : Type} (f : α → Bool) (b : Bool) := {x : α // f x = b}

def PairFiber {α : Type} (f g : α → Bool) (b c : Bool) :=
  {x : α // f x = b ∧ g x = c}

noncomputable instance fiberFintype {α : Type} [Fintype α] (f : α → Bool) (b : Bool) :
    Fintype (Fiber f b) := by
  letI : Finite (Fiber f b) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite (Fiber f b)

noncomputable instance pairFiberFintype {α : Type} [Fintype α]
    (f g : α → Bool) (b c : Bool) : Fintype (PairFiber f g b c) := by
  letI : Finite (PairFiber f g b c) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite (PairFiber f g b c)

noncomputable def fiberCard {α : Type} [Fintype α] (f : α → Bool) (b : Bool) : Nat := by
  classical
  exact Fintype.card (Fiber f b)

noncomputable def pairCard {α : Type} [Fintype α] (f g : α → Bool) (b c : Bool) : Nat := by
  classical
  exact Fintype.card (PairFiber f g b c)

theorem marginal_balanced {n m : Nat} (c : Vec n)
    (T : LinearVec m n) (x : Vec m) :
    fiberCard (boolShade c T x) false = fiberCard (boolShade c T x) true := by
  let flip := marginalFlip c
  have hinv : ∀ ω, flip (flip ω) = ω := marginalFlip_involutive c
  have hchange : ∀ ω, boolShade c T x (flip ω) = ! boolShade c T x ω :=
    marginalFlip_changes c T x
  let e : Fiber (boolShade c T x) false ≃ Fiber (boolShade c T x) true :=
    { toFun := fun ω ↦ ⟨flip ω.1, by simp [hchange ω.1, ω.2]⟩
      invFun := fun ω ↦ ⟨flip ω.1, by simp [hchange ω.1, ω.2]⟩
      left_inv := fun ω ↦ by apply Subtype.ext; exact hinv ω.1
      right_inv := fun ω ↦ by apply Subtype.ext; exact hinv ω.1 }
  exact Fintype.card_congr e

theorem balanced_of_flip {α : Type} [Fintype α] (f : α → Bool) (flip : α → α)
    (hinv : ∀ x, flip (flip x) = x) (hflip : ∀ x, f (flip x) = ! f x) :
    fiberCard f false = fiberCard f true := by
  classical
  let e : Fiber f false ≃ Fiber f true :=
    { toFun := fun x ↦ ⟨flip x.1, by simp [hflip x.1, x.2]⟩
      invFun := fun x ↦ ⟨flip x.1, by simp [hflip x.1, x.2]⟩
      left_inv := fun x ↦ by apply Subtype.ext; exact hinv x.1
      right_inv := fun x ↦ by apply Subtype.ext; exact hinv x.1 }
  exact Fintype.card_congr e

theorem fiberCard_eq_pair_add {α : Type} [Fintype α]
    (f g : α → Bool) (b : Bool) :
    fiberCard f b = pairCard f g b false + pairCard f g b true := by
  classical
  let e : Fiber f b ≃ Σ c : Bool, PairFiber f g b c :=
    { toFun := fun x ↦ ⟨g x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x ↦ ⟨x.2.1, x.2.2.1⟩
      left_inv := fun x ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨c, ⟨v, hfv, hgv⟩⟩
        subst c
        rfl }
  rw [fiberCard, Fintype.card_congr e, Fintype.card_sigma]
  simp [pairCard, PairFiber]; omega

theorem pairCard_swap {α : Type} [Fintype α] (f g : α → Bool) (b c : Bool) :
    pairCard f g b c = pairCard g f c b := by
  classical
  let e : PairFiber f g b c ≃ PairFiber g f c b :=
    { toFun := fun x ↦ ⟨x.1, ⟨x.2.2, x.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1, ⟨x.2.2, x.2.1⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [pairCard, pairCard]
  exact Fintype.card_congr e

theorem xorFalse_eq_pair_add {α : Type} [Fintype α] (f g : α → Bool) :
    fiberCard (fun x ↦ Bool.xor (f x) (g x)) false =
      pairCard f g false false + pairCard f g true true := by
  classical
  let toMap : Fiber (fun x ↦ Bool.xor (f x) (g x)) false →
      PairFiber f g false false ⊕ PairFiber f g true true := fun x ↦ by
        by_cases hf : f x.1 = false
        · left
          refine ⟨x.1, hf, ?_⟩
          have hx := x.2
          simp [hf] at hx
          exact hx
        · right
          have hf' : f x.1 = true := by cases h : f x.1 <;> simp_all
          refine ⟨x.1, hf', ?_⟩
          have hx := x.2
          simp [hf'] at hx
          exact hx
  let invMap : PairFiber f g false false ⊕ PairFiber f g true true →
      Fiber (fun x ↦ Bool.xor (f x) (g x)) false := fun x ↦ by
        cases x with
        | inl a => exact ⟨a.1, by simp [a.2.1, a.2.2]⟩
        | inr a => exact ⟨a.1, by simp [a.2.1, a.2.2]⟩
  let e : Fiber (fun x ↦ Bool.xor (f x) (g x)) false ≃
      PairFiber f g false false ⊕ PairFiber f g true true :=
    { toFun := toMap
      invFun := invMap
      left_inv := fun x ↦ by
        apply Subtype.ext
        by_cases hf : f x.1 = false <;> simp [toMap, invMap, hf]
      right_inv := fun x ↦ by
        cases x with
        | inl a =>
            simp [toMap, invMap, a.2.1]
            apply congrArg Sum.inl
            apply Subtype.ext
            rfl
        | inr a =>
            simp [toMap, invMap, a.2.1]
            apply congrArg Sum.inr
            apply Subtype.ext
            rfl }
  rw [fiberCard, Fintype.card_congr e, Fintype.card_sum]
  rfl

theorem xorTrue_eq_pair_add {α : Type} [Fintype α] (f g : α → Bool) :
    fiberCard (fun x ↦ Bool.xor (f x) (g x)) true =
      pairCard f g false true + pairCard f g true false := by
  classical
  let toMap : Fiber (fun x ↦ Bool.xor (f x) (g x)) true →
      PairFiber f g false true ⊕ PairFiber f g true false := fun x ↦ by
        by_cases hf : f x.1 = false
        · left
          refine ⟨x.1, hf, ?_⟩
          have hx := x.2
          simp [hf] at hx
          exact hx
        · right
          have hf' : f x.1 = true := by cases h : f x.1 <;> simp_all
          refine ⟨x.1, hf', ?_⟩
          have hx := x.2
          simp [hf'] at hx
          exact hx
  let invMap : PairFiber f g false true ⊕ PairFiber f g true false →
      Fiber (fun x ↦ Bool.xor (f x) (g x)) true := fun x ↦ by
        cases x with
        | inl a => exact ⟨a.1, by simp [a.2.1, a.2.2]⟩
        | inr a => exact ⟨a.1, by simp [a.2.1, a.2.2]⟩
  let e : Fiber (fun x ↦ Bool.xor (f x) (g x)) true ≃
      PairFiber f g false true ⊕ PairFiber f g true false :=
    { toFun := toMap
      invFun := invMap
      left_inv := fun x ↦ by
        apply Subtype.ext
        by_cases hf : f x.1 = false <;> simp [toMap, invMap, hf]
      right_inv := fun x ↦ by
        cases x with
        | inl a =>
            simp [toMap, invMap, a.2.1]
            apply congrArg Sum.inl
            apply Subtype.ext
            rfl
        | inr a =>
            simp [toMap, invMap, a.2.1]
            apply congrArg Sum.inr
            apply Subtype.ext
            rfl }
  rw [fiberCard, Fintype.card_congr e, Fintype.card_sum]
  rfl

theorem pair_uniform_of_characters {α : Type} [Fintype α]
    (f g : α → Bool)
    (hf : fiberCard f false = fiberCard f true)
    (hg : fiberCard g false = fiberCard g true)
    (hx : fiberCard (fun x ↦ Bool.xor (f x) (g x)) false =
      fiberCard (fun x ↦ Bool.xor (f x) (g x)) true) :
    ∀ b c, pairCard f g b c = pairCard f g false false := by
  classical
  have hF : pairCard f g false false + pairCard f g false true =
      pairCard f g true false + pairCard f g true true := by
    rw [← fiberCard_eq_pair_add f g false, ← fiberCard_eq_pair_add f g true]
    exact hf
  have hG : pairCard f g false false + pairCard f g true false =
      pairCard f g false true + pairCard f g true true := by
    have h := hg
    rw [fiberCard_eq_pair_add g f false, fiberCard_eq_pair_add g f true] at h
    simpa only [pairCard_swap] using h
  have hX : pairCard f g false false + pairCard f g true true =
      pairCard f g false true + pairCard f g true false := by
    rw [xorFalse_eq_pair_add, xorTrue_eq_pair_add] at hx
    exact hx
  intro b c
  cases b <;> cases c
  · rfl
  · omega
  · omega
  · omega

/-! ## Edge XOR balance -/

def edgeParity {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (ω : Omega n) : F2 :=
  shade c₁ T₁ x₁ ω + shade c₂ T₂ x₂ (shift τ ω)

def edgeXorColor {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (ω : Omega n) : Bool :=
  Bool.xor (boolShade c₁ T₁ x₁ ω) (boolShade c₂ T₂ x₂ (shift τ ω))

theorem edgeXorColor_eq_bit {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (ω : Omega n) :
    edgeXorColor c₁ c₂ T₁ T₂ x₁ x₂ τ ω = bit (edgeParity c₁ c₂ T₁ T₂ x₁ x₂ τ ω) := by
  exact (bit_add _ _).symm

theorem shift_toggleS {n m : Nat} (τ : Mask n m) (e : Vec n) (ω : Omega n) :
    shift τ (toggleS e ω) = toggleS e (shift τ ω) := by
  rcases ω with ⟨b, r, s⟩
  simp [shift, toggleS, add_comm, add_left_comm]

theorem shift_toggleR {n m : Nat} (τ : Mask n m) (e : Vec n) (ω : Omega n) :
    shift τ (toggleR e ω) = toggleR e (shift τ ω) := by
  rcases ω with ⟨b, r, s⟩
  simp [shift, toggleR, add_comm, add_left_comm]

theorem shift_involutive {n m : Nat} (τ : Mask n m) (ω : Omega n) :
    shift τ (shift τ ω) = ω := by
  rcases ω with ⟨b, r, s⟩
  simp only [shift]
  apply Prod.ext
  · exact add_add_cancel b τ.b
  · apply Prod.ext
    · ext i
      exact add_add_cancel (r i) (τ.r i)
    · ext i
      exact add_add_cancel (s i) (τ.s i)

theorem toggleS_involutive {n : Nat} (e : Vec n) (ω : Omega n) :
    toggleS e (toggleS e ω) = ω := by
  rcases ω with ⟨b, r, s⟩
  simp only [toggleS]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · ext i
      exact add_add_cancel (s i) (e i)

theorem toggleR_involutive {n : Nat} (e : Vec n) (ω : Omega n) :
    toggleR e (toggleR e ω) = ω := by
  rcases ω with ⟨b, r, s⟩
  simp only [toggleR]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ext i
      exact add_add_cancel (r i) (e i)
    · rfl

def shiftEquiv {n m : Nat} (τ : Mask n m) : Omega n ≃ Omega n :=
  { toFun := shift τ
    invFun := shift τ
    left_inv := shift_involutive τ
    right_inv := shift_involutive τ }

theorem fiberCard_comp_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → Bool) (b : Bool) :
    fiberCard (fun x ↦ f (e x)) b = fiberCard f b := by
  classical
  let ee : Fiber (fun x ↦ f (e x)) b ≃ Fiber f b :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun x ↦ ⟨e.symm x.1, by simpa using x.2⟩
      left_inv := fun x ↦ by apply Subtype.ext; simp
      right_inv := fun x ↦ by apply Subtype.ext; simp }
  exact Fintype.card_congr ee

theorem shade_toggleS {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (e : Vec n) (ω : Omega n) :
    shade c T x (toggleS e ω) = shade c T x ω + dot (ω.2.1 + c) e := by
  rcases ω with ⟨b, r, s⟩
  have hdot : dot (r + c) ((s + e) + T x) =
      dot (r + c) (s + T x) + dot (r + c) e := by
    calc
      dot (r + c) ((s + e) + T x) = dot (r + c) (s + e) + dot (r + c) (T x) :=
        dot_add_right _ _ _
      _ = (dot (r + c) s + dot (r + c) e) + dot (r + c) (T x) := by
        rw [dot_add_right]
      _ = (dot (r + c) s + dot (r + c) (T x)) + dot (r + c) e := by ac_rfl
      _ = dot (r + c) (s + T x) + dot (r + c) e := by rw [dot_add_right]
  simp only [shade, toggleS]
  rw [hdot]
  ac_rfl

theorem shade_toggleR {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (e : Vec n) (ω : Omega n) :
    shade c T x (toggleR e ω) = shade c T x ω + dot e (ω.2.2 + T x) := by
  rcases ω with ⟨b, r, s⟩
  have hvec : r + e + c = (r + c) + e := by
    ext i
    simp [add_comm, add_left_comm]
  simp only [shade, toggleR]
  rw [hvec, dot_add_left]
  ac_rfl

theorem edgeParity_toggleS {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (e : Vec n) (ω : Omega n) :
    edgeParity c₁ c₂ T₁ T₂ x₁ x₂ τ (toggleS e ω) =
      edgeParity c₁ c₂ T₁ T₂ x₁ x₂ τ ω + dot (c₁ + c₂ + τ.r) e := by
  unfold edgeParity
  rw [shift_toggleS, shade_toggleS, shade_toggleS]
  simp only [shift]
  have hvec : (ω.2.1 + c₁) + (ω.2.1 + τ.r + c₂) = c₁ + c₂ + τ.r := by
    ext i
    simp [add_assoc, add_comm, add_left_comm, ZModModule.add_self]
  have hdot : dot (ω.2.1 + c₁) e + dot (ω.2.1 + τ.r + c₂) e =
      dot (c₁ + c₂ + τ.r) e := by
    rw [← dot_add_left, hvec]
  calc
    _ = (shade c₁ T₁ x₁ ω + shade c₂ T₂ x₂ (shift τ ω)) +
        (dot (ω.2.1 + c₁) e + dot (ω.2.1 + τ.r + c₂) e) := by ac_rfl
    _ = (shade c₁ T₁ x₁ ω + shade c₂ T₂ x₂ (shift τ ω)) +
        dot (c₁ + c₂ + τ.r) e := by rw [hdot]

theorem edgeParity_toggleR {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (e : Vec n) (ω : Omega n) :
    edgeParity c₁ c₂ T₁ T₂ x₁ x₂ τ (toggleR e ω) =
      edgeParity c₁ c₂ T₁ T₂ x₁ x₂ τ ω +
        dot e ((ω.2.2 + T₁ x₁) + (ω.2.2 + τ.s + T₂ x₂)) := by
  unfold edgeParity
  rw [shift_toggleR, shade_toggleR, shade_toggleR]
  simp only [shift]
  have hdot : dot e (ω.2.2 + T₁ x₁) + dot e (ω.2.2 + τ.s + T₂ x₂) =
      dot e ((ω.2.2 + T₁ x₁) + (ω.2.2 + τ.s + T₂ x₂)) :=
    (dot_add_right e (ω.2.2 + T₁ x₁) (ω.2.2 + τ.s + T₂ x₂)).symm
  calc
    _ = (shade c₁ T₁ x₁ ω + shade c₂ T₂ x₂ (shift τ ω)) +
        (dot e (ω.2.2 + T₁ x₁) + dot e (ω.2.2 + τ.s + T₂ x₂)) := by ac_rfl
    _ = (shade c₁ T₁ x₁ ω + shade c₂ T₂ x₂ (shift τ ω)) +
        dot e ((ω.2.2 + T₁ x₁) + (ω.2.2 + τ.s + T₂ x₂)) := by rw [hdot]

theorem balanced_edge_xor_s {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (hcoeff : c₁ + c₂ + τ.r ≠ 0) :
    fiberCard (edgeXorColor c₁ c₂ T₁ T₂ x₁ x₂ τ) false =
      fiberCard (edgeXorColor c₁ c₂ T₁ T₂ x₁ x₂ τ) true := by
  classical
  let e := witness (c₁ + c₂ + τ.r)
  have hinv : ∀ ω, toggleS e (toggleS e ω) = ω := by
    exact toggleS_involutive e
  have hchange : ∀ ω,
      edgeXorColor c₁ c₂ T₁ T₂ x₁ x₂ τ (toggleS e ω) =
        ! edgeXorColor c₁ c₂ T₁ T₂ x₁ x₂ τ ω := by
    intro ω
    rw [edgeXorColor_eq_bit _ _ _ _ _ _ _ (toggleS e ω)]
    rw [edgeXorColor_eq_bit _ _ _ _ _ _ _ ω]
    rw [edgeParity_toggleS]
    have he : dot (c₁ + c₂ + τ.r) e = 1 := witness_dot _ hcoeff
    rw [he]
    exact bit_add_one _
  exact balanced_of_flip _ _ hinv hchange

def loopXorColor {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m) (ω : Omega n) : Bool :=
  edgeXorColor c c T T x (x + τ.index) τ ω

theorem edgeParity_loop_toggleR {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m) (e : Vec n) (ω : Omega n) :
    edgeParity c c T T x (x + τ.index) τ (toggleR e ω) =
      edgeParity c c T T x (x + τ.index) τ ω + dot e (τ.s + T τ.index) := by
  rw [edgeParity_toggleR]
  have hvec : (ω.2.2 + T x) + (ω.2.2 + τ.s + T (x + τ.index)) =
      τ.s + T τ.index := by
    rw [T.map_add]
    ext i
    calc
      (ω.2.2 i + T x i) + (ω.2.2 i + τ.s i + (T x i + T τ.index i)) =
          (ω.2.2 i + ω.2.2 i) + ((T x i + T x i) + (τ.s i + T τ.index i)) := by ac_rfl
      _ = τ.s i + T τ.index i := by
        rw [ZModModule.add_self, ZModModule.add_self]
        simp
  rw [hvec]

theorem balanced_loop_xor_r {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m) (hcoeff : τ.s + T τ.index ≠ 0) :
    fiberCard (loopXorColor c T x τ) false =
      fiberCard (loopXorColor c T x τ) true := by
  classical
  let e := witness (τ.s + T τ.index)
  have hinv : ∀ ω, toggleR e (toggleR e ω) = ω := by
    exact toggleR_involutive e
  have hchange : ∀ ω,
      edgeXorColor c c T T x (x + τ.index) τ (toggleR e ω) =
        ! edgeXorColor c c T T x (x + τ.index) τ ω := by
    intro ω
    rw [edgeXorColor_eq_bit _ _ _ _ _ _ _ (toggleR e ω)]
    rw [edgeXorColor_eq_bit _ _ _ _ _ _ _ ω]
    rw [edgeParity_loop_toggleR]
    have he' : dot e (τ.s + T τ.index) = 1 := by
      rw [dot_comm]
      exact witness_dot _ hcoeff
    have he := he'
    rw [he]
    exact bit_add_one _
  exact balanced_of_flip _ _ hinv hchange

theorem balanced_loop_xor {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m)
    (hmask : τ.r ≠ 0 ∨ (τ.r = 0 ∧ τ.s + T τ.index ≠ 0)) :
    fiberCard (loopXorColor c T x τ) false =
      fiberCard (loopXorColor c T x τ) true := by
  rcases hmask with hr | ⟨_, hs⟩
  · have hcc : c + c = 0 := by
      ext i
      exact ZModModule.add_self (c i)
    have hcoeff : c + c + τ.r ≠ 0 := by rw [hcc, zero_add]; exact hr
    exact balanced_edge_xor_s c c T T x (x + τ.index) τ hcoeff
  · exact balanced_loop_xor_r c T x τ hs

theorem edge_pair_uniform {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (hcoeff : c₁ + c₂ + τ.r ≠ 0) :
    ∀ b c, pairCard (boolShade c₁ T₁ x₁) (fun ω ↦ boolShade c₂ T₂ x₂ (shift τ ω)) b c =
      pairCard (boolShade c₁ T₁ x₁) (fun ω ↦ boolShade c₂ T₂ x₂ (shift τ ω)) false false := by
  apply pair_uniform_of_characters
  · simpa [fiberCard] using marginal_balanced c₁ T₁ x₁
  · calc
      fiberCard (fun ω ↦ boolShade c₂ T₂ x₂ (shift τ ω)) false =
          fiberCard (boolShade c₂ T₂ x₂) false :=
            fiberCard_comp_equiv (shiftEquiv τ) (boolShade c₂ T₂ x₂) false
      _ = fiberCard (boolShade c₂ T₂ x₂) true := by
        simpa [fiberCard] using marginal_balanced c₂ T₂ x₂
      _ = fiberCard (fun ω ↦ boolShade c₂ T₂ x₂ (shift τ ω)) true :=
            (fiberCard_comp_equiv (shiftEquiv τ) (boolShade c₂ T₂ x₂) true).symm
  · exact balanced_edge_xor_s c₁ c₂ T₁ T₂ x₁ x₂ τ hcoeff

theorem loop_edge_pair_uniform {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m)
    (hmask : τ.r ≠ 0 ∨ (τ.r = 0 ∧ τ.s + T τ.index ≠ 0)) :
    ∀ b d, pairCard (boolShade c T x)
      (fun ω ↦ boolShade c T (x + τ.index) (shift τ ω)) b d =
      pairCard (boolShade c T x)
        (fun ω ↦ boolShade c T (x + τ.index) (shift τ ω)) false false := by
  apply pair_uniform_of_characters
  · simpa [fiberCard] using marginal_balanced c T x
  · calc
      fiberCard (fun ω ↦ boolShade c T (x + τ.index) (shift τ ω)) false =
          fiberCard (boolShade c T (x + τ.index)) false :=
            fiberCard_comp_equiv (shiftEquiv τ) (boolShade c T (x + τ.index)) false
      _ = fiberCard (boolShade c T (x + τ.index)) true := by
        simpa [fiberCard] using marginal_balanced c T (x + τ.index)
      _ = fiberCard (fun ω ↦ boolShade c T (x + τ.index) (shift τ ω)) true :=
            (fiberCard_comp_equiv (shiftEquiv τ) (boolShade c T (x + τ.index)) true).symm
  · exact balanced_loop_xor c T x τ hmask

theorem fiberCard_total {α : Type} [Fintype α] (f : α → Bool) :
    Fintype.card α = fiberCard f false + fiberCard f true := by
  classical
  let e : α ≃ Σ b : Bool, Fiber f b :=
    { toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩
      invFun := fun y ↦ y.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        rcases y with ⟨b, ⟨x, h⟩⟩
        subst b
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [fiberCard, add_comm]

theorem pair_uniform_exact_count {α : Type} [Fintype α]
    (f g : α → Bool)
    (huniform : ∀ b c, pairCard f g b c = pairCard f g false false) :
    ∀ b c, 4 * pairCard f g b c = Fintype.card α := by
  classical
  intro b c
  have h0 := fiberCard_eq_pair_add f g false
  have h1 := fiberCard_eq_pair_add f g true
  have htotal := fiberCard_total f
  rw [h0, h1] at htotal
  rw [huniform false false, huniform false true,
    huniform true false, huniform true true] at htotal
  rw [huniform b c]
  omega

theorem omega_card (n : Nat) : Fintype.card (Omega n) = 2 ^ (2 * n + 1) := by
  have hcard : Fintype.card (Omega n) = 2 * (2 ^ n * 2 ^ n) := by
    simp [Omega, Vec, F2, Fintype.card_prod]
  have hp : 2 ^ n * 2 ^ n = 2 ^ (n + n) := by rw [← pow_add]
  rw [hcard, hp]
  have he : n + n + 1 = 2 * n + 1 := by omega
  calc
    2 * 2 ^ (n + n) = 2 ^ (n + n + 1) := by
      calc
        2 * 2 ^ (n + n) = 2 ^ (n + n) * 2 := by ac_rfl
        _ = 2 ^ (n + n + 1) := by rw [← Nat.pow_succ]
    _ = 2 ^ (2 * n + 1) := by rw [he]

theorem ordered_pair_count {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (hcoeff : c₁ + c₂ + τ.r ≠ 0) :
    ∀ b c, 4 * pairCard (boolShade c₁ T₁ x₁)
      (fun ω ↦ boolShade c₂ T₂ x₂ (shift τ ω)) b c = 2 ^ (2 * n + 1) := by
  intro b c
  rw [← omega_card]
  exact pair_uniform_exact_count _ _ (edge_pair_uniform c₁ c₂ T₁ T₂ x₁ x₂ τ hcoeff) b c

theorem ordered_loop_pair_count {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m)
    (hmask : τ.r ≠ 0 ∨ (τ.r = 0 ∧ τ.s + T τ.index ≠ 0)) :
    ∀ b d, 4 * pairCard (boolShade c T x)
      (fun ω ↦ boolShade c T (x + τ.index) (shift τ ω)) b d = 2 ^ (2 * n + 1) := by
  intro b d
  rw [← omega_card]
  exact pair_uniform_exact_count _ _ (loop_edge_pair_uniform c T x τ hmask) b d

theorem ordered_pair_exact_count {n m : Nat} (c₁ c₂ : Vec n) (T₁ T₂ : LinearVec m n)
    (x₁ x₂ : Vec m) (τ : Mask n m) (hcoeff : c₁ + c₂ + τ.r ≠ 0)
    (hn : 0 < n) :
    ∀ b c, pairCard (boolShade c₁ T₁ x₁)
      (fun ω ↦ boolShade c₂ T₂ x₂ (shift τ ω)) b c = 2 ^ (2 * n - 1) := by
  intro b c
  have hcount := ordered_pair_count c₁ c₂ T₁ T₂ x₁ x₂ τ hcoeff b c
  have hpow : 2 ^ (2 * n + 1) = 4 * 2 ^ (2 * n - 1) := by
    calc
      2 ^ (2 * n + 1) = 2 ^ ((2 * n - 1) + 2) := by congr 1; omega
      _ = 2 ^ (2 * n - 1) * 2 ^ 2 := by rw [pow_add]
      _ = 4 * 2 ^ (2 * n - 1) := by norm_num; ac_rfl
  rw [hpow] at hcount
  omega

theorem ordered_loop_pair_exact_count {n m : Nat} (c : Vec n) (T : LinearVec m n)
    (x : Vec m) (τ : Mask n m)
    (hmask : τ.r ≠ 0 ∨ (τ.r = 0 ∧ τ.s + T τ.index ≠ 0))
    (hn : 0 < n) :
    ∀ b d, pairCard (boolShade c T x)
      (fun ω ↦ boolShade c T (x + τ.index) (shift τ ω)) b d = 2 ^ (2 * n - 1) := by
  intro b d
  have hcount := ordered_loop_pair_count c T x τ hmask b d
  have hpow : 2 ^ (2 * n + 1) = 4 * 2 ^ (2 * n - 1) := by
    calc
      2 ^ (2 * n + 1) = 2 ^ ((2 * n - 1) + 2) := by congr 1; omega
      _ = 2 ^ (2 * n - 1) * 2 ^ 2 := by rw [pow_add]
      _ = 4 * 2 ^ (2 * n - 1) := by norm_num; ac_rfl
  rw [hpow] at hcount
  omega

end SuperlinearMcsp.Color
