/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityFolds
import SuperlinearMcsp.BatchNode

/-!
# Lifting local costs to an entire batch

All local tests are made on separate input rows and separate guessed
bits. A single concatenated child sees their output wires at once.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires Finset Subcalls
open scoped Classical

variable {U V W I : Type} {a b k n : ℕ} {P : Ports U} {Q : Ports V} {R : Ports W}

theorem Prepares.then_do {f : U → V} {g : V → W} (h : Prepares P Q f a)
    (h' : Prepares Q R g b) : Prepares P R (g ∘ f) (a+b) := by
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hf⟩ := h x hx hs
  obtain ⟨D,hBD,hD,hg⟩ := h' _ hf hB
  exact ⟨D,hAB.trans hBD,by rwa [← Nat.add_assoc],hg⟩

theorem Prepares.parallel [Fintype I] {f : U → V} (h : Prepares P Q f b) :
    Prepares (P.family I) (Q.family I) (fun u ↦ f ∘ u) (Fintype.card I*b) := by
  intro n A j x hx hs
  have aux (s : Finset I) : ∃ B, A ⊆ B ∧ Store B (j+s.card*b) ∧
      ∀ i ∈ s, Q.live B (fun v ↦ f (x v i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A,Set.Subset.refl _,by simpa,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨D,hAD,hD,hf⟩ := ih
      obtain ⟨B,hDB,hB,hg⟩ := h _ (P.more (hx i) hAD) hD
      rw [card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
      refine ⟨B,hAD.trans hDB,hB,?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact hg
      · exact Q.more (hf l hl) hDB
  obtain ⟨B,hAB,hB,hf⟩ := aux univ
  exact ⟨B,hAB,by rwa [card_univ] at hB,fun i ↦ hf i (mem_univ _)⟩

def spread (d : (Fin a → U) × Bits (a*k)) : Fin a → U × Bits k :=
  fun i ↦ (d.1 i,fun j ↦ d.2 (finProdFinEquiv (i,j)))

theorem spread_free (P : Ports U) (a k : ℕ) :
    Prepares ((P.family (Fin a)).privateBits (a*k)) ((P.privateBits k).family (Fin a))
      spread 0 :=
  Prepares.free (fun h i ↦ ⟨h.1 i,fun j ↦ h.2 (finProdFinEquiv (i,j))⟩)

theorem Computes.array {F : U → ZMod 2} (h : Computes P F b) (a : ℕ) :
    Computes (P.family (Fin a)) (fun u ↦ ∏ i, F (u i)) (a*(b+1)) := by
  have each (i : Fin a) : Computes (P.family (Fin a)) (fun u ↦ F (u i)) b := by
    have hu : Prepares (P.family (Fin a)) P (fun u ↦ u i) 0 :=
      Prepares.free (P := P.family (Fin a)) (Q := P) (f := fun u ↦ u i) (fun hx ↦ hx i)
    simpa only [Function.comp_def,zero_add] using h.pre hu
  simpa only [Fintype.card_fin] using Computes.all each

private theorem agree {p : Prop} {d e : Decidable p} {v : ZMod 2} :
    @ite _ p d v 0 = @ite _ p e v 0 := by rw [Subsingleton.elim d e]

theorem Computes.factor {F : U → V → ZMod 2} {g : Guess V k}
    (h : Computes (P.privateBits k) (g.guarded F) b) (a : ℕ) :
    Computes ((P.family (Fin a)).privateBits (a*k))
      ((g.array a).guarded (fun u w ↦ ∏ i, F (u i) (w i))) (a*(b+1)) := by
  have hh := (h.array a).pre (spread_free P a k)
  rw [zero_add] at hh
  apply hh.congr
  intro x
  simp only [Function.comp_apply,spread,Guess.guarded,Subcalls.prod_filter,
    Guess.array_legal]
  exact agree

theorem Prepares.array {f : U → V → W} (g : Guess V k)
    (h : Prepares (P.privateBits k) R (fun z ↦ f z.1 (g.decode z.2)) b) (a : ℕ) :
    Prepares ((P.family (Fin a)).privateBits (a*k)) (R.family (Fin a))
      (fun z i ↦ f (z.1 i) ((g.array a).decode z.2 i)) (a*b) := by
  have he := Prepares.then_do (spread_free P a k) (Prepares.parallel (I := Fin a) h)
  rw [Fintype.card_fin,zero_add] at he
  exact he

end SuperlinearMcsp.ParityCost
