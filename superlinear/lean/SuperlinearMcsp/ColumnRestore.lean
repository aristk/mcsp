/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnPatch
import SuperlinearMcsp.DegreeCodedRestore

/-!
# The demand matrix is a sufficient local record for degree restoration
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Family WordRead LocalChart DegreeCodedRestore
open scoped Classical

variable {V E F I X T S : Type} {L p q g t n d m r b l k s a M H J : ℕ}
  {z : T → Tape S L} {ok : T → Prop}

section Restore

variable (f : FirstScale.Fixed H) (G : Shape V E (g+span H) (D H))
  {w : T → Width (g+span H) E} (hw : Layer z ok n w)

def demand (G : Shape V E (g+span H) (D H)) (w : Width (g+span H) E)
    (u : Group g V) (x : Word (span H) × Word (span H)) :=
  physicalDemand G w u.1 u.2 x.1 x.2

include hw in
theorem demand_local (hl : L ≤ g) :
    Layer z ok (D H * D H * n) (fun u ↦ demand G (w u)) := by
  let R := Word (span H) × Word (span H)
  have hc : Fintype.card R = D H * D H := by simp [R,power_D]
  unfold Layer
  rw [← hc]
  apply Local.vector
  intro j
  let v (i : Group g V) := (BundleIndex.join (rfl : g+span H = g+span H) (i.1,j.1),i.2)
  let a := finCongr (power_D H).symm j.2
  refine (hw.pre (fun i ↦ G.edge (v i).1 (v i).2 a)).congr ?_
  intro i x t _
  change w t (step x (G.edge (v i).1 (v i).2 a)) = w t (G.edge
    (BundleIndex.join (rfl : g+span H = g+span H) (ShiftLeg.xor (pad g x) i.1,j.1)) i.2 a)
  rw [← edge_step,join_step rfl hl]
  rfl

def restoreLabelCost (H n : ℕ) := (span H + span H) + D H * D H * n

include hw in
theorem restore_label_local (hl : L ≤ g) (hb : ∀ t i, w t i < 2^b) :
    Layer z ok (restoreLabelCost H n) (fun u ↦ labelOf f G (w u) (hb u)) := by
  let key (i : Group g (Group (span H) V)) : Word (span H) × Word (span H) :=
    let e := G.port.symm (i.2.2,finCongr (power_D H).symm i.2.1)
    (i.2.1,if e.2 = 0 then 0 else
      ((BundleIndex.join (rfl : g+span H = g+span H)).symm (G.shift e.1)).2)
  have hs := Local.coded (z := z) (ok := ok)
    ((ListCode.word (span H)).pair (ListCode.word (span H))) key
  have hd := (demand_local G hw hl).pre
    (fun i : Group g (Group (span H) V) ↦ (i.1,i.2.2))
  refine (hs.pair hd).determines ?_
  intro i j x u v _ _ he
  have a : key i = key j := congrArg Prod.fst he
  have h₁ := congrArg Prod.fst a
  have h₂ := congrArg Prod.snd a
  refine Prod.ext h₁ (Prod.ext h₂ ?_)
  funext k
  exact Fin.ext (congrFun (congrArg Prod.snd he) k)

def restoreWidthCost (f : FirstScale.Fixed H) (n : ℕ) :=
  D H * n + 1 + (D H * D H * n + Fintype.card (BaseIntEdges f) + 1)

include hw in
theorem restore_width_local (hl : L ≤ g) :
    Layer z ok (restoreWidthCost f n) (fun u ↦ outWidth f G (w u)) := by
  let b := Equiv.prodSumDistrib (Word g) E (V × BaseIntEdges f)
  let F (i : Group g (E ⊕ V × BaseIntEdges f)) (x : Word L) (u : T) :=
    outWidth f G (w u) (step x i)
  have hc : Local z ok (restoreWidthCost f n) (fun i ↦ F (b.symm i)) := by
    apply Local.branch
    · have h₁ : Local z ok (D H * n) (fun i : Group g E ↦ fun x u j ↦
          w u (BundleIndex.join (rfl : g+span H = g+span H) ((step x i).1,j),i.2)) := by
        rw [show D H = Fintype.card (Word (span H)) by simp [power_D]]
        apply Local.vector
        intro j
        refine (hw.pre (fun i : Group g E ↦
          (BundleIndex.join (rfl : g+span H = g+span H) (i.1,j),i.2))).congr ?_
        intro i x t _
        simp only [step,translate,join_step rfl hl]
      exact h₁.map (fun v ↦ ∑ i, v i)
    · have hh := (demand_local G hw hl).pre
        (fun i : Group g (V × BaseIntEdges f) ↦ (i.1,i.2.1))
      have hi := Local.small (z := z) (ok := ok) (n := Fintype.card (BaseIntEdges f))
        Nat.lt_two_pow_self.le (fun i : Group g (V × BaseIntEdges f) ↦ i.2.2)
      refine ((hh.pair hi).map (fun h ↦ Sum.elim (fun pe ↦ RestoreRoutes.routeCap f
        (fun x ↦ h.1 (physicalSiteIndex f x.1,physicalSiteIndex f x.2)) pe)
        (fun _ ↦ 0) h.2)).congr ?_
      rintro ⟨i,v,(e|j)⟩ x u _ <;> rfl
  exact (hc.pre b).congr fun i _ _ _ ↦ by rw [Equiv.symm_apply_apply]

theorem restore_route (hl : L ≤ g) (j : Fin 1) :
    Route z ok 0 Unit (fun i x _ ↦ (groupE H g V).symm (step x i,j)) := by
  refine ⟨fun i _ ↦ (groupE H g V).symm (i,j),_,Local.constant (),?_⟩
  intro i x u _
  exact Prod.ext (join_step rfl hl x i.1 i.2.1) rfl

end Restore

def restoreCost (f : FirstScale.Fixed H) (n : ℕ) :=
  n + restoreWidthCost f n + restoreLabelCost H n

def endCost (f : FirstScale.Fixed H) (n : ℕ) :=
  loopCost (baseDegree H) (patchCost 1 (D H) 1 n 0 (restoreCost f n))

variable {R : Budget} [Fintype V] [Fintype E]

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 800000 in
theorem ending (f : FirstScale.Fixed H) (hJ : RestorationBudget H (routeAdditive f) J)
    (A : Family (Inputs 2) V E (g + span H) (D H))
    (hg : 0 < g) (hl : R.high ≤ g) {e : ℝ} (hb : A.Bound l) (he : A.EnergyBound e)
    (hr : Supported R A n s a M)
    (hw : D H ^ 32 * l + J < 2 ^ b) (ha : a < 2 ^ b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family (Inputs 2) (Group (span H) V) F g (baseDegree H)),
      B.value = A.value ∧ B.count = A.count ∧ B.Open ∧
      B.Bound (D H ^ 32 * l + J) ∧ B.EnergyBound (multiplier H * e +
        J * (A.positions:ℝ)^Price.beta) ∧
      Supported R B (endCost f n) (s + endCharge H (restoreK H) * (b+1)) a M ∧
      Extends B.Term B.positions A.Term A.positions := by
  have hi : l < 2 ^ b := lt_of_le_of_lt ((Nat.le_mul_of_pos_left _
    (pow_pos (D_pos H) 32)).trans (Nat.le_add_right _ _)) hw
  have hw₀ (i j) := lt_of_le_of_lt (hb i j) hi
  let F := E ⊕ V × BaseIntEdges f
  let tags (i : A.Term) := labelOf f (A.shape i) (A.width i) (hw₀ i)
  let B : Family (Inputs 2) (Group (span H) V) F g (baseDegree H) :=
    { Layout := A.Layout, Term := A.Term, graph := restoreShape f g ∘ A.graph,
      which := A.which, width i := outWidth f (A.shape i) (A.width i),
      factors := fun i ↦ applyPatch (A.shape i) (A.width i) (groupE H g V)
        (restorePatch f b) (tags i) (A.factors i) }
  have hv : B.value = A.value := by
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    funext x
    change (restoreShape f g (A.shape i)).eval (outWidth f (A.shape i) (A.width i))
      (applyPatch (A.shape i) (A.width i) (groupE H g V) (restorePatch f b) (tags i)
        (A.factors i)) x = _
    rw [evaluate,Shape.eval_apply,Shape.cut_eval]
    simp only [tags,contract_eq]
  have hwB : B.Bound (D H ^ 32 * l + J) :=
    fun i j ↦ outWidth_le f (A.shape i) (A.width i) l J (hb i) hJ j
  obtain ⟨S,si,z,X,c,hc,P⟩ := hr
  have hy : Supported R B (patchCost 1 (D H) 1 n 0 (restoreCost f n))
      (LocalChart.bits 1 (D H) b s (restoreK H * (b+1))) (1*a) M := by
    rw [show 1 = Fintype.card Unit from Fintype.card_unit.symm]
    refine P.patch hc ha hw₀ B id (fun _ ↦ groupE H g V) (labelCode H b) (restorePatch f b)
      tags (fun _ ↦ rfl) z id (fun _ _ _ ↦ rfl) id (fun _ ↦ rfl)
      (fun _ j ↦ restore_route hl j) (fun y ↦ (P.layout y).mono (by unfold restoreCost;omega)) ?_ ?_
    · intro y
      refine ((restore_width_local f (A.graph y) (P.width y) hl).mono
        (show restoreWidthCost f n ≤ restoreCost f n by unfold restoreCost;omega)).congr ?_
      intro i hy
      change outWidth f (A.graph y) (A.width i) = outWidth f (A.graph (A.which i)) (A.width i)
      rw [hy]
    · intro y
      refine ((restore_label_local f (A.graph y) (P.width y) hl hw₀).mono
        (show restoreLabelCost H n ≤ restoreCost f n by unfold restoreCost;omega)).congr ?_
      intro i hy
      change labelOf f (A.graph y) _ _ = labelOf f (A.graph (A.which i)) _ _
      rw [hy]
  obtain ⟨w,hs⟩ := mask_exists hg
  refine ⟨_,_,B.absorb w,(B.absorb_value w).trans hv,rfl,B.absorb_open hs,
    B.absorb_bound w hwB,B.absorb_energy w ?_,?_,?_⟩
  · intro i
    exact (outEnergy_le f (A.shape i) (A.width i) hJ).trans
      (add_le_add (mul_le_mul_of_nonneg_left (he i) (multiplier_nonneg H)) le_rfl)
  · exact (hy.absorb w (b := b) (fun i j ↦ lt_of_le_of_lt (hwB i j) hw)).mono
      le_rfl (end_charge H (restoreK H) b s) (one_mul a).le le_rfl
  · apply Extends.same
    change Fintype.card (Group g (Group (span H) V)) ≤ _
    rw [end_size]
    exact le_rfl

end SuperlinearMcsp.Column
