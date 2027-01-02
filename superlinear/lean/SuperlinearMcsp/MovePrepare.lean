/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ChoicePorts

/-!
# Compaction of payloads and occupied-slot flags
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open LookupRows ChoicePorts
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {U : Type} {m q n w a : ℕ} {p : Collector m q} {P : Ports U}

abbrev Words (m w : ℕ) := Fin m → Fin w → ZMod 2
abbrev Rows (m w : ℕ) := Fin m → Fin 5 → Fin w → ZMod 2
abbrev blocks (m w : ℕ) := (binary w).family (Fin m)

def moved {X : Type} [Zero X] (p : Collector m q) (s : Finset (Fin m))
    (v : Fin m → X) (i : Fin q) := ((p s i).map v).getD 0

def selected (p : Collector m q) (s : Finset (Fin m)) (i : Fin q) := (p s i).isSome

variable {s : U → Finset (Fin m)}

theorem Moves.default (h : Moves p w a) (d : Fin w → ZMod 2) {v : U → Words m w}
    (hu : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      (flags (Fin m)).live A (s ∘ x) ∧ (blocks m w).live A (v ∘ x)) :
    Prepares P (blocks q w) (fun u i ↦ ((p (s u) i).map (v u)).getD d)
      (m*w+(a+q*w)) := by
  let y (u : U) (z : Fin q × Fin w) := ((p (s u) z.1).map (v u)).getD d z.2
  exact Prepares.from_cost (y := y)
    (fun hc hx ↦ h.with_default hc (hu hc hx).1 (hu hc hx).2 d)
    (fun _ _ hz i j ↦ hz (i,j))

theorem Moves.word (h : Moves p w a) {v : U → Words m w}
    (hu : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      (flags (Fin m)).live A (s ∘ x) ∧ (blocks m w).live A (v ∘ x)) :
    Prepares P (blocks q w) (fun u ↦ moved p (s u) (v u)) a := by
  apply Prepares.from_cost (y := fun u ↦ place p (s u) (v u))
  · exact fun hc hx ↦ h _ _ (hu hc hx).1 (hu hc hx).2
  · intro n A x _ _ hz i j
    have he : encoded (fun b ↦ moved p (s (x b)) (v (x b)) i) j =
        encoded (fun b ↦ place p (s (x b)) (v (x b))) (i,j) := by
      funext b
      simp only [encoded,moved,place]
      cases p (s (x b)) i <;> rfl
    exact he.symm ▸ hz (i,j)

theorem Moves.occupied (h : Moves p w a) (hw : 0 < w)
    (hu : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, P.live A x →
      (flags (Fin m)).live A (s ∘ x)) :
    Prepares P (SlotBits.boolean.family (Fin q)) (selected p ∘ s) a := by
  let v : U → Words m w := fun _ _ _ ↦ 1
  apply Prepares.from_cost (y := fun u ↦ place p (s u) (v u))
  · exact fun hc hx ↦ h _ _ (hu hx) (fun _ ↦ hc.fixed _)
  · intro n A x _ _ hz i
    have he : (fun b ↦ selected p (s (x b)) i) =
        encoded (fun b ↦ place p (s (x b)) (v (x b))) (i,⟨0,hw⟩) := by
      funext b
      simp only [selected,encoded,place,v]
      cases p (s (x b)) i <;> simp [bit]
    change (fun b ↦ selected p (s (x b)) i) ∈ A
    rw [he]
    exact hz _

theorem Moves.fields (h : Moves p w a) {v : U → Rows m w}
    (hu : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      (flags (Fin m)).live A (s ∘ x) ∧ (bank m w).live A (v ∘ x)) :
    Prepares P (bank q w) (fun u ↦ moved p (s u) (v u)) (5*a) := by
  let f (u : U) (j : Fin 5) := moved p (s u) (fun i ↦ v u i j)
  have he (j : Fin 5) : Prepares P (blocks q w) (fun u ↦ f u j) a :=
    h.word (s := s) (v := fun u i ↦ v u i j)
      (fun hc hx ↦ ⟨(hu hc hx).1,fun i ↦ (hu hc hx).2 i j⟩)
  have ht := Prepares.many (f := f) he
  rw [Fintype.card_fin] at ht
  have hh : Prepares ((blocks q w).family (Fin 5)) (bank q w)
      (fun z i j ↦ z j i) 0 :=
    Prepares.free (fun hx i j ↦ hx j i)
  have hx : (fun u ↦ moved p (s u) (v u)) = (fun z i j ↦ z j i) ∘ f := by
    funext u i j
    simp only [moved,f,Function.comp_apply]
    cases p (s u) i <;> rfl
  rw [hx]
  exact ht.after hh

end SuperlinearMcsp.ParityCost
