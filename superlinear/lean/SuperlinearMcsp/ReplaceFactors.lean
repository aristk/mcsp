/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphFactors

/-!
# Replacing old wire equalities by a family of local contractions

Each term may choose its own placement of the old factors and its own
new graph. After the terms are separated, every end of every old
wire becomes a private variable at the position of its old factor.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router LocalProduct
open scoped Classical

variable {V E R I A W D : Type} {p d g b : ℕ}

variable (S : Shape V E p d) (w : Width p E)

def assigned (loc : Group p V → A) : View A (Cut w) :=
  atOwner (fun j ↦ loc (S.homeOf j.1 j.2)) (fun j ↦ PairProtocol.Bits (ends w j))

theorem read_local (loc : Group p V → A) (v : Group p V) :
    Known (S.assigned w loc) (loc v) (fun x ↦ S.readCut w x v) := by
  intro x y he
  funext j
  unfold readCut
  have hh : S.homeOf (S.endPort.symm (v,j)).1 (S.endPort.symm (v,j)).2 = v :=
    congrArg Prod.fst (S.endPort.apply_symm_apply (v,j))
  exact congrArg List.ofFn (he _ (congrArg loc hh))

variable [CommSemiring R] [Fintype V] [Fintype E]

omit [Fintype E] in
theorem score_product [Fintype A] (loc : Group p V → A) (F : Factor p d V R) :
    Product (S.assigned w loc) (S.score w F) := by
  apply Product.all (f := fun v (x : Cut w) ↦ F v.1 v.2 (S.readCut w x v))
  intro v
  exact Product.single (loc v) ((S.read_local w loc v).map (F v.1 v.2))

variable [Fintype W] [Fintype D]
variable (G : Shape W D g b) (u : Width g D)

theorem replace_one (F : Factor p d V R) (loc : Group p V → Group g W)
    (f : Cut w → R) (h : Routes (S.assigned w loc) G.homeOf u f) :
    ∃ B, G.eval u B = ∑ x, S.score w F x * f x := by
  obtain ⟨L,hL,hf⟩ := h
  let K := together (visible G.homeOf u) (S.assigned w loc)
  have ho : Product K (fun a ↦ S.score w F a.2) :=
    (S.score_product w loc F).pull Prod.snd (fun _ _ _ he ↦ he.2)
  have hp : Product K (fun a ↦ L (a.2,a.1)) :=
    hL.pull Prod.swap (fun _ _ _ he ↦ ⟨he.2,he.1⟩)
  have hm := Product.sum_private
    (B := fun j : (Word p × E) × Fin 2 ↦ PairProtocol.Bits (w j.1))
    (fun j ↦ loc (S.homeOf j.1 j.2)) (ho.mul hp)
    (visible_refl G.homeOf u)
  obtain ⟨B,hB⟩ := G.realize_product u hm
  refine ⟨B,hB.trans ?_⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hf]

theorem replace_sum [Fintype I] (F : Factor p d V R)
    (graph : I → Shape W D g b) (width : I → Width g D)
    (loc : I → Group p V → Group g W) (f : I → Cut w → R)
    (hs : ∀ x, (∑ i, f i x) = ∏ e, agree R w x e)
    (hr : ∀ i, Routes (S.assigned w (loc i)) (graph i).homeOf (width i) (f i)) :
    ∃ B : I → Factor g b W R,
      S.eval w F = ∑ i, (graph i).eval (width i) (B i) := by
  choose B hB using fun i ↦
    S.replace_one w (graph i) (width i) F (loc i) (f i) (hr i)
  refine ⟨B,?_⟩
  rw [S.cut_eval]
  simp only [hB]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hs]

end SuperlinearMcsp.RegularNetwork.Shape
