/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.TestField
import SuperlinearMcsp.WireGates
import Mathlib.Data.Fintype.Pi

/-!
# Composing parity circuits on live inputs

The input type can include several tables of records. A port description
specifies what it means to have an input in a wire store. Private inputs
are explicit bit strings. Their number is added to the gate charge.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires Finset
open scoped Classical

variable {U V I : Type} {n a b c d : ℕ}

structure Ports (U : Type) where
  live : ∀ {n}, Set (Table n) → (Bits n → U) → Prop
  more : ∀ {n} {A B : Set (Table n)} {x : Bits n → U}, live A x → A ⊆ B → live B x

def Ports.family (P : Ports U) (I : Type) : Ports (I → U) where
  live A x := ∀ i, P.live A (fun b ↦ x b i)
  more h hs := fun i ↦ P.more (h i) hs

def Ports.privateBits (P : Ports U) (k : ℕ) : Ports (U × Bits k) where
  live A x := P.live A (Prod.fst ∘ x) ∧ ∀ i, (fun b ↦ (x b).2 i) ∈ A
  more h hs := ⟨P.more h.1 hs,fun i ↦ hs (h.2 i)⟩

def WiresFor (A : Set (Table n)) (z : Bits n → Bits a) :=
  ∀ i, (fun b ↦ z b i) ∈ A

def Computes (P : Ports U) (F : U → ZMod 2) (c : ℕ) :=
  ∃ (k g : ℕ) (v : U → Bits k → Bool), k+g ≤ c ∧
    (∀ x, (∑ z, TestField.value (v x z)) = F x) ∧
    ∀ {n} {A : Set (Table n)} (x : Bits n → U) (z : Bits n → Bits k),
      P.live A x → WiresFor A z → Build A (fun b ↦ v (x b) (z b)) g

def Prepares (P : Ports U) (Q : Ports V) (f : U → V) (c : ℕ) :=
  ∀ ⦃n⦄ ⦃A : Set (Table n)⦄ ⦃j⦄ (x : Bits n → U), P.live A x → Store A j →
    ∃ B, A ⊆ B ∧ Store B (j+c) ∧ Q.live B (f ∘ x)

variable {P : Ports U} {Q : Ports V} {F G : U → ZMod 2}

theorem Computes.congr (h : Computes P F c) (he : ∀ u, F u = G u) : Computes P G c :=
  (funext he : F = G) ▸ h

theorem Computes.mono (h : Computes P F c) (hle : c ≤ d) : Computes P F d := by
  obtain ⟨k,g,v,hc,hv,hb⟩ := h
  exact ⟨k,g,v,hc.trans hle,hv,hb⟩

theorem Computes.deterministic (f : U → Bool) (hf : ∀ {n} {A : Set (Table n)}
    (x : Bits n → U), P.live A x → Build A (f ∘ x) c) :
    Computes P (TestField.value ∘ f) c := by
  exact ⟨0,c,fun x _ ↦ f x,by omega,fun x ↦ by simp,fun x _ hx _ ↦ hf x hx⟩

theorem Prepares.free {f : U → V} (h : ∀ {n} {A : Set (Table n)} {x : Bits n → U},
    P.live A x → Q.live A (f ∘ x)) : Prepares P Q f 0 :=
  by intro n A j x hx hs; exact ⟨_,Set.Subset.refl _,hs,h hx⟩

theorem Computes.pre {f : U → V} {H : V → ZMod 2} (h : Computes Q H b)
    (hf : Prepares P Q f a) : Computes P (H ∘ f) (a+b) := by
  obtain ⟨k,g,v,hc,hv,hb⟩ := h
  refine ⟨k,a+g,v ∘ f,by omega,fun u ↦ hv (f u),?_⟩
  intro n A x z hx hz B j hAB hs
  obtain ⟨D,hBD,hd,hf'⟩ := hf x (P.more hx hAB) hs
  have hw : WiresFor D z := fun i ↦ hBD (hAB (hz i))
  exact (hb _ z hf' hw _ _ (Set.Subset.refl _) hd).keep
    (Set.insert_subset_insert hBD) (Nat.add_assoc ..).le

def join (a b : ℕ) : Bits (a+b) ≃ Bits a × Bits b where
  toFun z := (fun i ↦ z (i.castAdd b),fun j ↦ z (Fin.natAdd a j))
  invFun z := Fin.append z.1 z.2
  left_inv z := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro k; simp only [Fin.append_left]
    · intro k; simp only [Fin.append_right]
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [Fin.append_left]
    · funext i; simp only [Fin.append_right]

theorem value_and (x y : Bool) :
    TestField.value (x && y) = TestField.value x * TestField.value y := by
  cases x <;> cases y <;> decide

theorem Computes.mul (hF : Computes P F a) (hG : Computes P G b) :
    Computes P (fun u ↦ F u * G u) (a+b+1) := by
  obtain ⟨k,g,v,hc,hv,hb⟩ := hF
  obtain ⟨l,r,u,hd,hu,hr⟩ := hG
  let w := fun x (z : Bits k × Bits l) ↦ v x z.1 && u x z.2
  refine ⟨k+l,g+r+1,fun x ↦ w x ∘ join k l,by omega,?_,?_⟩
  · intro x
    refine (Equiv.sum_comp (join k l) (fun z ↦ TestField.value (w x z))).trans ?_
    dsimp only
    rw [Fintype.sum_prod_type,← hv,← hu,Finset.sum_mul]
    simp only [w,value_and,Finset.mul_sum]
  · intro n A x z hx hz
    exact gate (hb x (fun i ↦ (join k l (z i)).1) hx (fun i ↦ hz (i.castAdd l)))
      (hr x (fun i ↦ (join k l (z i)).2) hx (fun i ↦ hz (Fin.natAdd k i))) (· && ·)

theorem Computes.sum {H : U × Bits a → ZMod 2} (h : Computes (P.privateBits a) H b) :
    Computes P (fun u ↦ ∑ z, H (u,z)) (a+b) := by
  obtain ⟨k,g,v,hc,hv,hb⟩ := h
  let w := fun u (z : Bits a × Bits k) ↦ v (u,z.1) z.2
  refine ⟨a+k,g,fun x ↦ w x ∘ join a k,by omega,?_,?_⟩
  · intro x
    refine (Equiv.sum_comp (join a k) (fun z ↦ TestField.value (w x z))).trans ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun z _ ↦ hv (x,z)
  · intro n A x z hx hz
    exact hb (fun i ↦ (x i,(join a k (z i)).1)) (fun i ↦ (join a k (z i)).2)
      ⟨hx,fun i ↦ hz (i.castAdd k)⟩ (fun i ↦ hz (Fin.natAdd a i))

end SuperlinearMcsp.ParityCost
