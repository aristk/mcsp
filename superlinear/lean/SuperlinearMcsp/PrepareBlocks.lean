/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CompactGuess

/-!
# Reusing the wires of several subcomputations
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires Finset
open scoped Classical

variable {U V R I : Type} {a b k n : ℕ} {P : Ports U} {Q : Ports V} {T : Ports R}

theorem Prepares.both {f : U → V} {g : U → R}
    (h : Prepares P Q f a) (hg : Prepares P T g b) :
    Prepares P (Q.pair T) (fun u ↦ (f u,g u)) (a+b) := by
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hf⟩ := h x hx hs
  obtain ⟨D,hBD,hD,hr⟩ := hg x (P.more hx hAB) hB
  exact ⟨D,hAB.trans hBD,by rwa [← Nat.add_assoc],Q.more hf hBD,hr⟩

theorem Prepares.keep {f : U → V} (h : Prepares P Q f a) :
    Prepares P (P.pair Q) (fun u ↦ (u,f u)) a := by
  have he : Prepares P P id 0 := Prepares.free (fun hx ↦ hx)
  rw [← Nat.zero_add a]
  exact he.both h

theorem Prepares.many [Fintype I] {f : U → I → V}
    (h : ∀ i, Prepares P Q (fun u ↦ f u i) a) :
    Prepares P (Q.family I) f (Fintype.card I*a) := by
  intro n A j x hx hs
  have aux (s : Finset I) : ∃ B, A ⊆ B ∧ Store B (j+s.card*a) ∧
      ∀ i ∈ s, Q.live B (fun v ↦ f (x v) i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A,Set.Subset.refl _,by simpa,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨D,hAD,hD,hf⟩ := ih
      obtain ⟨B,hDB,hB,hg⟩ := h i x (P.more hx hAD) hD
      rw [card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
      refine ⟨B,hAD.trans hDB,hB,?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact hg
      · exact Q.more (hf l hl) hDB
  obtain ⟨B,hAB,hB,hf⟩ := aux univ
  exact ⟨B,hAB,by rwa [card_univ] at hB,fun i ↦ hf i (mem_univ _)⟩

theorem Prepares.after {f : U → V} {g : V → R}
    (h : Prepares P Q f a) (hg : Prepares Q T g 0) : Prepares P T (g ∘ f) a :=
  h.then_do hg

theorem Prepares.prior {f : U → V} {g : V → R}
    (hg : Prepares Q T g b) (h : Prepares P Q f 0) : Prepares P T (g ∘ f) b := by
  rw [← Nat.zero_add b]
  exact h.then_do hg

theorem Prepares.from_cost {f : U → V} {y : U → I → ZMod 2}
    (h : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      Cost A (y ∘ x) a)
    (hz : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      Ready A (y ∘ x) → Q.live A (f ∘ x)) : Prepares P Q f a := by
  intro n A j x hx hs
  let B := insert (fun _ ↦ true) (insert (fun _ ↦ false) A)
  have hc : A ⊆ B := fun _ h' ↦ Or.inr (Or.inr h')
  have ht : Constants B := by
    rintro (_|_)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  have hu := h ht (P.more hx hc) _ _ (Set.Subset.refl _) ((hs.constant false).constant true)
  let D := Set.range (encoded (y ∘ x)) ∪ B
  have hBD : B ⊆ D := Set.subset_union_right
  exact ⟨D,hc.trans hBD,hu,hz (ht.more hBD) (P.more hx (hc.trans hBD))
    (fun i ↦ Or.inl ⟨i,rfl⟩)⟩

theorem Checks.fixed {p : U → Prop}
    (h : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      Build A (fun b ↦ decide (p (x b))) a) : Checks P p a := by
  intro n A x hx
  exact with_constants (fun _ hs ht ↦ h ht (P.more hx hs))

end SuperlinearMcsp.ParityCost
