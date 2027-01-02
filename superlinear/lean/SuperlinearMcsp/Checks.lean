/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityBatch

/-!
# Deterministic local checks on bundles of wires

The cost of a conjunction includes the gate that joins its two inputs.
For a family of tests we also allow the cost of the empty conjunction.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {U V I : Type} {a b k n : ℕ} {P : Ports U} {Q : Ports V}

def wires (k : ℕ) : Ports (Bits k) where
  live := WiresFor
  more hx h := fun j ↦ h (hx j)

def Ports.pair (P : Ports U) (Q : Ports V) : Ports (U × V) where
  live A x := P.live A (Prod.fst ∘ x) ∧ Q.live A (Prod.snd ∘ x)
  more hx h := ⟨P.more hx.1 h,Q.more hx.2 h⟩

theorem Prepares.mono {f : U → V} (h : Prepares P Q f a) (hle : a ≤ b) :
    Prepares P Q f b := by
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hr⟩ := h x hx hs
  exact ⟨B,hAB,hB.keep (Set.Subset.refl _) (Nat.add_le_add_left hle j),hr⟩

theorem Prepares.lift {f : U → V} (h : Prepares P Q f a) {W : Type} (R : Ports W) :
    Prepares (R.pair P) (R.pair Q) (fun u ↦ (u.1,f u.2)) a := by
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hr⟩ := h _ hx.2 hs
  exact ⟨B,hAB,hB,R.more hx.1 hAB,hr⟩

theorem Prepares.fixed {f : U → V} (h : ∀ {n} {A : Set (Table n)} {x : Bits n → U},
    Constants A → P.live A x → Q.live A (f ∘ x)) : Prepares P Q f 0 := by
  intro n A j x hx hs
  let B := insert (fun _ ↦ true) (insert (fun _ ↦ false) A)
  have hc : A ⊆ B := fun _ h' ↦ Or.inr (Or.inr h')
  have ht : Constants B := by
    rintro (_|_)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  exact ⟨B,hc,(hs.constant false).constant true,h ht (P.more hx hc)⟩

def Checks (P : Ports U) (p : U → Prop) (a : ℕ) :=
  ∀ ⦃n⦄ ⦃A : Set (Table n)⦄ (x : Bits n → U), P.live A x →
    Build A (fun b ↦ decide (p (x b))) a

variable {p q : U → Prop}

theorem Checks.congr (h : Checks P p a) (he : ∀ u, p u ↔ q u) :
    Checks P q a := (funext fun u ↦ propext (he u) : p = q) ▸ h

theorem Checks.mono (h : Checks P p a) (hle : a ≤ b) :
    Checks P p b := by intro n A x hx; exact Build_mono (h x hx) hle

theorem Checks.and (hp : Checks P p a) (hq : Checks P q b) :
    Checks P (fun u ↦ p u ∧ q u) (a+b+1) := by
  intro n A x hx
  convert gate (hp x hx) (hq x hx) (· && ·) using 1
  funext t
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Checks.all [Fintype I] {F : I → U → Prop} (h : ∀ i, Checks P (F i) a) :
    Checks P (fun u ↦ ∀ i, F i u) (Fintype.card I*(a+1)) := by
  intro n A x hx
  have ha := all_gates (fun i t ↦ decide (F i (x t))) (fun i ↦ h i x hx)
  convert ha using 1
  funext t
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Checks.pre {f : U → V} {r : V → Prop} (h : Checks Q r b) (hf : Prepares P Q f a) :
    Checks P (r ∘ f) (a+b) := by
  intro n A x hx B j hAB hs
  obtain ⟨D,hBD,hD,hf'⟩ := hf x (P.more hx hAB) hs
  exact (h _ hf' _ _ (Set.Subset.refl _) hD).keep
    (Set.insert_subset_insert hBD) (Nat.add_assoc ..).le

theorem Checks.free {f : U → V} {r : V → Prop} (h : Checks Q r b)
    (hf : Prepares P Q f 0) : Checks P (r ∘ f) b :=
  by rw [← Nat.zero_add b]; exact h.pre hf

theorem Checks.computes (h : Checks P p a) :
    Computes P (fun u ↦ if p u then 1 else 0) a := by
  have ht := Computes.deterministic (P := P) (fun u ↦ decide (p u)) (fun x hx ↦ h x hx)
  exact ht.congr (fun u ↦ by simp [TestField.value])

end SuperlinearMcsp.ParityCost
