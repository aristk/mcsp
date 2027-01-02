/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnPatch
import SuperlinearMcsp.GroupLabels

/-!
# Recognizing each layout directly from the packed binary choices
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets
open scoped Classical

variable {V E F S X : Type} {p q g t n d m s v b : ℕ} [Fintype V] [Fintype E]
  {R : Budget} {A : Family (Inputs 2) V E p d} {c : Rules A X s}
  {z : A.Term ≃ Tape S R.high} {h : p = q + samples n} (C : ∀ l, (A.graph l).Paint h)
  (u : q = g+t) (hd : 2^t = d) (he : 2 ∣ d)
  (F : A.Term → Decisions g d V → Factor g (nextDegree d) V (Inputs 2))

def selectCost (p q n d m : ℕ) := m + shiftCost p q n m + widthCost p q n d m

theorem edges_le (G : Shape V E p d) : Fintype.card (Group p E) ≤ Fintype.card (Group p V)*d := by
  rw [Fintype.card_prod,Fintype.card_prod, mul_assoc,G.size.symm,← mul_assoc]
  exact Nat.le_mul_of_pos_right _ (by decide)

theorem correct_layout (l : A.Layout) (a : Omega n) (move : Bool)
    (i : A.Term × Decisions g d V) :
    (A.grouped C u hd v he F).which i = (l,a,move) ↔
      (A.which i.1 = l ∧ (C l).best u hd (A.width i.1) = a) ∧
        ((C l).stepData u hd (A.width i.1) v i.2).move = move := by
  change (A.which i.1,_,_) = (l,a,move) ↔ _
  simp only [Prod.mk.injEq]
  by_cases e : A.which i.1 = l
  · rw [e];simp
  · simp [e]

variable (hg : R.high ≤ g)

theorem Profile.select (P : Profile R A c z m) (hg : R.high ≤ g)
    (hc : A.positions*d ≤ R.columns*2^R.high) (hd₀ : 4 ≤ d) (hv : 24 ≤ v)
    (hB : ∀ i e, 2*mStar d*A.width i e ≤ R.width) (l : (A.grouped C u hd v he F).Layout) :
    Decides (extend hg z V d) (fun _ ↦ True) (selectCost p q n d m) R.columns (R.width^2)
      (fun i ↦ (A.grouped C u hd v he F).which i = l) := by
  rcases l with ⟨l,a,move⟩
  let tape := extend hg z V d
  let Y := A.Term × Decisions g d V
  have hc₁ := (edges_le (A.graph l)).trans hc
  have hc₂ := edges_le (Paint.next u hd ((A.graph l).upper h) he move)
  rw [← (C l).ports_conserved u hd] at hc₂
  have hs : ∀ (i : Y) j x, tape i (.inl j) x = z i.1 j x := extend_left hg z
  have h₀ := (P.layout l).lift Prod.fst Sum.inl (ok' := fun _ ↦ True) (fun _ _ ↦ trivial) hs
  have h₁ := (P.width l).lift Prod.fst Sum.inl
    (ok' := fun i : Y ↦ True ∧ A.which i.1 = l) (fun _ hi ↦ hi.2) hs
  have hb (i : Y) (_ : True ∧ A.which i.1 = l) (e : Group p E) :
      A.width i.1 e ≤ R.width :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*mStar d by unfold mStar; positivity)).trans (hB i.1 e)
  have h₂ := decide_shift (C l) u hd a h₁ (hg.trans (by omega : g ≤ q)) hc₁ hb
  let ok (i : Y) := True ∧ A.which i.1 = l ∧ (C l).best u hd (A.width i.1) = a
  have h₃ := h₁.implies (ok' := ok) (fun _ hi ↦ ⟨trivial,hi.2.1⟩)
  have h₄ := decide_placement (C l) u hd a move h₃ (decision_local hg z ok)
    hg (hc₂.trans hc) he hd₀ hv (fun i _ ↦ hB i.1) (fun _ hi ↦ hi.2.2)
  exact ((h₀.append h₂).append h₄).congr
    (fun i _ ↦ (correct_layout C u hd he F l a move i (v := v)).symm)

theorem Profile.groupWidth (P : Profile R A c z m) (hg : R.high ≤ g)
    (l : (A.grouped C u hd v he F).Layout) :
    Layer (extend hg z V d) (fun t ↦ (A.grouped C u hd v he F).which t = l)
      (widthCost p q n d m) (A.grouped C u hd v he F).width := by
  rcases l with ⟨l,a,move⟩
  let ok := fun i ↦ (A.grouped C u hd v he F).which i = (l,a,move)
  have hw := (P.width l).lift Prod.fst Sum.inl (ok' := ok)
    (fun i hi ↦ ((correct_layout C u hd he F l a move i).mp hi).1.1) (extend_left hg z)
  refine (width_local (C l) u hd a move hw (decision_local hg z ok) v he hg).congr ?_
  intro i hi
  obtain ⟨⟨hl,ha⟩,hm⟩ := (correct_layout C u hd he F l a move i).mp hi
  change _ = (C (A.which i.1)).stepWidths u hd (A.width i.1) v i.2 he
  rw [hl,width_eq (C l) u hd a move he _ _ ha hm]
  rfl

theorem groupRoute (l : (A.grouped C u hd v he F).Layout) (j : Fin (groupFactor d)) :
    Route (extend hg z V d) (fun t ↦ (A.grouped C u hd v he F).which t = l)
      (parentCost q n d) (Omega n) (fun i x t ↦
        ((C (A.which t.1)).batch u hd (A.width t.1) v t.2).symm (step x i,j)) := by
  rcases l with ⟨l,a,move⟩
  refine (parent_route (C l) u hd a move hg id (fun _ ↦ j)).congr ?_
  intro i x t ht
  obtain ⟨⟨hl,ha⟩,hm⟩ := (correct_layout C u hd he F l a move t).mp ht
  rw [hl,batch,ha,hm]
  rfl

end SuperlinearMcsp.Column
