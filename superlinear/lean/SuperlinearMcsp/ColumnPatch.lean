/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnInvariant
import SuperlinearMcsp.PatchLabels

/-!
# Composition of local descriptions at a graph replacement
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Family WordRead LocalChart
open GraphPackets (Rules)
open scoped Classical

variable {V E F I X Y W K T S J : Type} {L p q g t n d m r b l D k s a M : ℕ}

def patchCost (k d fan n r m : ℕ) :=
  k * ((fan*n+r)+(fan*n+r)) + (k*d*(fan*n+r)+m)

/-- Pulling a width through the chart only needs to know which old position
was selected. Port inversion then commutes with the common translation. -/
theorem chart_edge (G : Shape V E p d) (e : Group p V ≃ I × Fin k) (v : I) (j : Slot k d) :
    ((chart G e).symm ⟨v,j⟩).1 = (G.endPort.symm (e.symm (v,j.1),j.2)).1 := rfl

variable {R : Budget} {A : Family (Inputs 2) V E p d} {c : Rules A X s}
  {z : A.Term ≃ Tape S R.high} [Fintype W] [Fintype V] [Fintype J] [Fintype K]

set_option maxHeartbeats 800000 in
theorem Profile.patch (P : Profile R A c z n) (hc : Sizes A c a M) (ha : a < 2^b)
    (hw : ∀ i j, A.width i j < 2^b)
    (B : Family (Inputs 2) W F g D) (parent : B.Term → A.Term)
    (e : B.Term → (Group p V ≃ Group g W × Fin k))
    (code : ListCode Y l) (op : Y → Patch k d D (ZMod 2)) (tags : B.Term → Group g W → Y)
    (hf : ∀ i, B.factors i = applyPatch (A.shape (parent i)) (A.width (parent i))
      (e i) op (tags i) (A.factors (parent i)))
    (tape : B.Term ≃ Tape J R.high) (source : S → J)
    (hs : ∀ u i x, tape u (source i) x = z (parent u) i x)
    (old : B.Layout → A.Layout) (ho : ∀ i, A.which (parent i) = old (B.which i))
    (hroute : ∀ y j, Route tape (fun u ↦ B.which u = y) r K
      (fun i x t ↦ (e t).symm (step x i,j)))
    (hl : ∀ y, Decides tape (fun _ ↦ True) m R.columns (R.width^2) (fun u ↦ B.which u = y))
    (hx : ∀ y, Layer tape (fun u ↦ B.which u = y) m B.width)
    (ht : ∀ y, Layer tape (fun u ↦ B.which u = y) m tags) :
    Supported R B (patchCost k d (Fintype.card K) n r m) (bits k d b s l) (k*a) M := by
  let size (i : A.Term) (y : Group p V) : Word b :=
    ⟨(c.external i [] y).length,lt_of_le_of_lt (hc.each i [] y) ha⟩
  let v : Rules B (Tag X Y k d b) (bits k d b s l) := {
    code := LocalChart.code k d b c.code code
    table := LocalChart.run k b c.table op
    label i := tag (A.shape (parent i)) (A.width (parent i)) (e i) (hw (parent i))
      (c.label (parent i)) (size (parent i)) (tags i)
    external i x := pack (e i) (c.external (parent i) x)
    agrees i x := by
      rw [hf]
      exact interpret _ _ _ op (tags i) c.table _ (size (parent i)) (hw (parent i))
        _ _ x (hc.fixed _ _) (c.agrees _ _)
  }
  have hv : Sizes B v (k*a) M := by
    refine ⟨?_,fun i x y ↦ packed_le (e i) (hc.each (parent i) x) y,
      fun i x ↦ (packed_sum (e i) (c.external (parent i) x)).trans_le (hc.total _ _)⟩
    intro i x y
    change (pack _ (c.external _ x) y).length = (pack _ (c.external _ []) y).length
    rw [packed_length,packed_length]
    exact Fintype.sum_congr _ _ fun _ ↦ hc.fixed _ _ _
  let f := Fintype.card K*n+r
  have hm : m ≤ patchCost k d (Fintype.card K) n r m := by unfold patchCost;omega
  have forward (y : B.Layout) (u : B.Term) (hy : B.which u = y) :
      A.which (parent u) = old y := (ho u).trans (congrArg old hy)
  have he (y : B.Layout) (j : Fin k) : Trace R.index R.size tape (fun t ↦ B.which t = y)
      f (fun i x t D ↦ c.external (parent t) D ((e t).symm (step x i,j))) := by
    have H := (P.external (old y)).lift parent source (forward y) hs
    exact Trace.via (F := fun u ↦ c.external (parent u)) H (hroute y j)
  refine ⟨J,inferInstance,tape,_,v,hv,fun y ↦ (hl y).mono hm,fun y ↦ (hx y).mono hm,?_,?_⟩
  · intro y
    let loc (i : Group g W) (x : Word R.high) (u : B.Term) (j : Fin k) :=
      (e u).symm (step x i,j)
    have h₁ : Local tape (fun u ↦ B.which u = y) (k*(f+f))
        (fun i x u j ↦ (c.label (parent u) (loc i x u j),size (parent u) (loc i x u j))) := by
      apply Local.fan
      intro j
      have hh := (P.label (old y)).lift parent source (forward y) hs
      have hd := (hroute y j).get (w := c.label ∘ parent) hh
      refine hd.pair ((he y j).length.determines ?_)
      exact fun _ _ _ _ _ _ _ eq ↦ Fin.ext eq
    have h₂ : Local tape (fun u ↦ B.which u = y) (k*d*f) (fun i x u j ↦
        (tag (A.shape (parent u)) (A.width (parent u)) (e u) (hw (parent u))
          (c.label (parent u)) (size (parent u)) (tags u) (step x i)).2.1 j) := by
      rw [show k*d = Fintype.card (Slot k d) by simp [Slot]]
      apply Local.vector
      intro j
      let G := A.graph (old y)
      let edge (a : Group p V) := (G.endPort.symm (a,j.2)).1
      have hroute' := (hroute y j.1).over (fun _ ↦ edge)
        (fun _ x i ↦ congrArg Prod.fst (end_step G x i j.2))
      have hh := (P.width (old y)).lift parent source (forward y) hs
      have hd := hroute'.get (w := A.width ∘ parent) hh
      have hfor (i : Group g W) (x : Word R.high) (u : B.Term) (hu : B.which u = y) :
          A.width (parent u) (edge (loc i x u j.1)) =
            LocalChart.count (A.shape (parent u)) (A.width (parent u)) (e u) (step x i) j := by
        rw [LocalChart.count,chart_edge,Family.shape,forward y u hu]
      refine hd.determines ?_
      intro i i' x u u' hu hu' eq
      exact Fin.ext ((hfor _ _ _ hu).symm.trans (eq.trans (hfor _ _ _ hu')))
    exact h₁.pair (h₂.pair (ht y))
  · intro y
    have hh := Trace.concat (F := fun i x u j D ↦
      c.external (parent u) D ((e u).symm (step x i,j))) (he y)
    apply hh.mono
    exact (Nat.mul_le_mul_left k (Nat.le_add_right f f)).trans (Nat.le_add_right _ _)

end SuperlinearMcsp.Column
