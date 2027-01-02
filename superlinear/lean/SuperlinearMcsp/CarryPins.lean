/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ChoicePorts

/-!
# Carrying all five words through a lookup run

Each slot passes a stored row to the next slot. A request returns
the stored row. A table slot replaces it and a blank clears it.
-/

noncomputable section

namespace SuperlinearMcsp.CarryPins

open ParityCost LookupRows ChoicePorts
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {m r k w n a j : ℕ} {hm : m = 2^r} {A : Set (Table n)}

abbrev Row (w : ℕ) := Fin 5 → Fin w → ZMod 2
abbrev Field (w : ℕ) := Fin 5 × Fin w

def give (z : Slot m) (u : Row w) : Row w :=
  match z with
  | .ask _ => u
  | _ => 0

def update (z : Slot m) (u v : Row w) : Row w :=
  match z with
  | .table _ => v
  | .ask _ => u
  | .blank => 0

def word (x : Bits n → Row w) (i : Field w) (b : Bits n) := bit (x b i.1 i.2)

variable {z : Bits n → Slot m} {u v : Bits n → Row w}

theorem emit (hz : (SlotBits.ports hm).live A z) (hu : (fields w).live A u) (i : Field w) :
    Build A (word (fun b ↦ give (z b) (u b)) i) 1 := by
  convert gate (ready hz.2.1) (ready (hu i.1 i.2)) (· && ·) using 1
  funext b
  simp only [Function.comp_apply,word,encoded]
  have hzero : bit 0 = false := by decide
  cases z b <;> simp [give,SlotBits.ask,hzero]

theorem replace (hz : (SlotBits.ports hm).live A z) (hu : (fields w).live A u)
    (hv : (fields w).live A v) (i : Field w) :
    Build A (word (fun b ↦ update (z b) (u b) (v b)) i) 4 := by
  have hh := gate (gate (ready hz.1) (ready hz.2.1) (fun f t ↦ !f && !t))
    (ready (hv i.1 i.2)) (· && ·)
  convert gate hh (emit hz hu i) (· || ·) using 1
  funext b
  simp only [Function.comp_apply,word,encoded]
  have hzero : bit 0 = false := by decide
  cases z b <;> simp [update,give,SlotBits.empty,SlotBits.ask,hzero]

theorem step (hs : Store A j) (hz : (SlotBits.ports hm).live A z)
    (hu : (fields w).live A u) (hv : (fields w).live A v) :
    ∃ B, A ⊆ B ∧ Store B (j+25*w) ∧ (fields w).live B (fun b ↦ update (z b) (u b) (v b)) ∧
      (fields w).live B (fun b ↦ give (z b) (u b)) := by
  have h₁ := hs.bulk _ 1 (emit hz hu)
  let D := Set.range (word (fun b ↦ give (z b) (u b))) ∪ A
  have hD : A ⊆ D := Set.subset_union_right
  have h₂ := h₁.bulk _ 4 (replace ((SlotBits.ports hm).more hz hD)
    ((fields w).more hu hD) ((fields w).more hv hD))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h₂
  exact ⟨_,hD.trans Set.subset_union_right,h₂.keep (Set.Subset.refl _) (by omega),
    fun l i ↦ Or.inl ⟨(l,i),rfl⟩,fun l i ↦ Or.inr (Or.inl ⟨(l,i),rfl⟩)⟩

variable {y : Bits n → Fin k → Slot m} {data : Bits n → Fin k → Row w}

theorem run (hs : Store A j) (hc : Constants A)
    (hy : ((SlotBits.ports hm).family (Fin k)).live A y) (hd : (bank k w).live A data)
    (l : ℕ) (hl : l ≤ k) :
    ∃ B, A ⊆ B ∧ Store B (j+l*(25*w)) ∧
      (fields w).live B (fun b ↦ carry (y b) (data b) l) ∧
      ∀ i : Fin k, i.val < l → (fields w).live B (fun b ↦ result (y b) (data b) i) := by
  induction l with
  | zero =>
    exact ⟨A,Set.Subset.refl _,by simpa,fun _ _ ↦ hc (bit 0),fun i hi ↦ by omega⟩
  | succ l ih =>
    obtain ⟨D,hAD,hD,hu,hout⟩ := ih (by omega)
    let i : Fin k := ⟨l,hl⟩
    obtain ⟨B,hDB,hB,hv,hg⟩ := step hD ((SlotBits.ports hm).more (hy i) hAD) hu
      ((fields w).more (hd i) hAD)
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine ⟨B,hAD.trans hDB,hB,?_,?_⟩
    · have he (b) : carry (y b) (data b) (l+1) =
          update (y b i) (carry (y b) (data b) l) (data b i) := by
        rw [carry,dite_eq_left (show l < k from hl)]
        rfl
      simp only [he]
      exact hv
    · intro t ht
      by_cases he : t.val < l
      · exact (fields w).more (hout t he) hDB
      · have : t = i := Fin.ext (by change t.val = l; omega)
        subst t
        exact hg

theorem prepare (hm : m = 2^r) (k w : ℕ) :
    Prepares (((SlotBits.ports hm).family (Fin k)).pair (bank k w)) (bank k w)
      (fun z ↦ result z.1 z.2) (k*(25*w)) := by
  intro n A j x hx hs
  let B := insert (fun _ ↦ true) (insert (fun _ ↦ false) A)
  have hc : A ⊆ B := fun _ h' ↦ Or.inr (Or.inr h')
  have ht : Constants B := by
    rintro (_|_)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  obtain ⟨D,hBD,hD,_,hr⟩ := run ((hs.constant false).constant true) ht
    (((SlotBits.ports hm).family (Fin k)).more hx.1 hc)
    ((bank k w).more hx.2 hc) k le_rfl
  exact ⟨D,hc.trans hBD,hD,fun i ↦ hr i i.isLt⟩

end SuperlinearMcsp.CarryPins
