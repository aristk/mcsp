/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnInstruction

/-!
# Transporting the support invariant through all slots of one grouping
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets
open scoped Classical

variable {V E S X : Type} {p q g t n d m s v b y M : ℕ} [Fintype V] [Fintype E]
  {R : Budget} {A : Family (Inputs 2) V E p d} {c : Rules A X s}
  {z : A.Term ≃ Tape S R.high} {h : p = q + samples n} (C : ∀ l, (A.graph l).Paint h)
  (u : q = g+t) (hd : 2^t = d) (P : PairProtocol (ZMod 2) v) (hd₀ : 4 ≤ d) (he : 2 ∣ d)
  (hw : ∀ i j, A.width i j < 2 ^ b)

set_option synthInstance.maxSize 512

def tags (i : A.Term) (terms : Decisions g d V) (x : Group g V) (s : Slot (groupFactor d) d) :=
  let B := C (A.which i)
  let a := B.best u hd (A.width i)
  let move := (B.stepData u hd (A.width i) v terms).move
  pieceAt B u hd a move P hd₀ he (A.width i) (hw i) terms
    ((chart (A.shape i) (B.batch u hd (A.width i) v terms)).symm ⟨x,s⟩)

def factors (i : A.Term) (terms : Decisions g d V) :=
  applyPatch (A.shape i) (A.width i) ((C (A.which i)).batch u hd (A.width i) v terms)
    (codeAt P hd₀ he) (tags C u hd P hd₀ he hw i terms) (A.factors i)

theorem Profile.tags (H : Profile R A c z m) (hg : R.high ≤ g)
    (F : A.Term → Decisions g d V → Factor g (nextDegree d) V (Inputs 2))
    (l : (A.grouped C u hd v he F).Layout) :
    Layer (extend hg z V d) (fun t ↦ (A.grouped C u hd v he F).which t = l)
      (fromTagsCost p q n d m) (fun i ↦ Column.tags C u hd P hd₀ he hw i.1 i.2) := by
  rcases l with ⟨l,a,move⟩
  let ok := fun i ↦ (A.grouped C u hd v he F).which i = (l,a,move)
  have hc := (H.width l).lift Prod.fst Sum.inl (ok' := ok)
    (fun i hi ↦ ((correct_layout C u hd he F l a move i).mp hi).1.1) (extend_left hg z)
  refine (instructions (C l) u hd a move P hd₀ he hc (decision_local hg z ok)
    (fun i ↦ hw i.1) hg).congr ?_
  intro i hi
  obtain ⟨⟨hl,ha⟩,hm⟩ := (correct_layout C u hd he F l a move i).mp hi
  subst l a move
  rfl

theorem Profile.group [Fintype S] (H : Profile R A c z m) (hc : Sizes A c y M) (ha : y < 2^b)
    (hg : R.high ≤ g) (hN : A.positions*d ≤ R.columns*2^R.high)
    (hv : 24 ≤ v) (hB : ∀ i e, 2*mStar d*A.width i e ≤ R.width) :
    Supported R (A.grouped C u hd v he (factors C u hd P hd₀ he hw))
      (groupCost p q n d m) (LocalChart.bits (groupFactor d) d b s (programBits d b))
      (groupFactor d*y) M := by
  let F := factors C u hd P hd₀ he hw
  let B := A.grouped C u hd v he F
  refine H.patch hc ha hw B Prod.fst
    (fun i ↦ (C (A.which i.1)).batch u hd (A.width i.1) v i.2)
    (programCode d b he) (codeAt P hd₀ he) (fun i ↦ Column.tags C u hd P hd₀ he hw i.1 i.2)
    (fun _ ↦ rfl) (extend hg z V d) Sum.inl (extend_left hg z) Prod.fst (fun _ ↦ rfl)
    (groupRoute C u hd he F hg) ?_ ?_ ?_
  · exact fun l ↦ (H.select C u hd he F hg hN hd₀ hv hB l).mono (Nat.le_add_right _ _)
  · exact fun l ↦ (H.groupWidth C u hd he F hg l).mono (by unfold selectCost;omega)
  · exact fun l ↦ (H.tags C u hd P hd₀ he hw hg F l).mono (Nat.le_add_left _ _)

end SuperlinearMcsp.Column
