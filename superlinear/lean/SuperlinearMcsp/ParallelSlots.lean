/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphFactors
import SuperlinearMcsp.BundleWords

/-!
# Splitting a wire into nearly equal parallel slots

The old slot number and the new subslot number are paired at each
end. The width assignment, including the handling of zeroes, is
independent of the factors and their input values.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router SlotPrice LocalProduct
open scoped Classical

variable {V E R : Type} {p d D k : ℕ}

variable (S : Shape V E p d) (hk : D = d*k)

def subPort (hk : D = d*k) : Fin d × Fin k ≃ Fin D :=
  finProdFinEquiv.trans (finCongr hk.symm)

def crossed (E : Type) (k : ℕ) : (E × Fin k) × Fin 2 ≃ (E × Fin 2) × Fin k where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def parallelGraph : Shape V (E × Fin k) p D where
  port := (crossed E k).trans <| (Equiv.prodCongr S.port (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (subPort hk))
  shift e := S.shift e.1

theorem parallel_home (i : Word p) (e : E) (j : Fin k) (s : Fin 2) :
    (S.parallelGraph hk).homeOf (i,e,j) s = S.homeOf (i,e) s := rfl

variable (w : Width p E)

def parallelWidth (k : ℕ) : Width p (E × Fin k) :=
  fun x ↦ balancedWidth (w (x.1,x.2.1)) k x.2.2

def piece (x : Word p × E) (h : 0 < k) :
    Bus (balancedWidth (w x) k) ≃ PairProtocol.Bits (w x) :=
  toWord _ (balancedWidth_sum _ _ h)

def regroup (k : ℕ) :
    Fields (parallelWidth w k) ≃ ((x : Word p × E) → Bus (balancedWidth (w x) k)) where
  toFun z x j := z (x.1,x.2,j)
  invFun z x := z (x.1,x.2.1) x.2.2
  left_inv _ := rfl
  right_inv _ := rfl

def parallelWords (h : 0 < k) : Fields (parallelWidth w k) ≃ Fields w :=
  (regroup w k).trans (Equiv.piCongrRight (fun i ↦ piece w i h))

theorem parallel_visible (h : 0 < k) (v : Group p V) (x y : Fields (parallelWidth w k))
    (he : visible (S.parallelGraph hk).homeOf (parallelWidth w k) v x y) :
    visible S.homeOf w v (parallelWords w h x) (parallelWords w h y) := by
  intro i s hi
  change piece w i h (regroup w k x i) = piece w i h (regroup w k y i)
  apply congrArg (piece w i h)
  funext j
  exact he (i.1,i.2,j) s hi

theorem parallel_bound (h : 0 < k) {m : ℕ} (hw : ∀ i, w i ≤ m) (x : Word p × E × Fin k) :
    parallelWidth w k x ≤ m := by
  apply (balancedWidth_le_ceilSlots _ _ _).trans
  exact ceilSlots_minimal _ _ _ h ((hw _).trans (Nat.le_mul_of_pos_left _ h))

variable [CommSemiring R] [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem panel_visible (v : Group p V) (x y : Fields w) (h : visible S.homeOf w v x y) :
    S.panel w v x = S.panel w v y := by
  funext i
  have hh : S.homeOf (S.endPort.symm (v,i)).1 (S.endPort.symm (v,i)).2 = v :=
    congrArg Prod.fst (S.endPort.apply_symm_apply (v,i))
  exact congrArg List.ofFn (h _ _ hh)

def evalAt (F : Factor p d V R) (z : Fields w) := ∏ v : Group p V, F v.1 v.2 (S.panel w v z)

omit [Fintype E] in
theorem panel_product (F : Factor p d V R) : Product (visible S.homeOf w) (S.evalAt w F) :=
  ⟨fun v x ↦ F v.1 v.2 (S.panel w v x),
    fun v x y h ↦ congrArg _ (S.panel_visible w v x y h), fun _ ↦ rfl⟩

theorem parallel_eval (h : 0 < k) (F : Factor p d V R) :
    ∃ B, (S.parallelGraph hk).eval (parallelWidth w k) B = S.eval w F := by
  have hv := (S.panel_product w F).pull (parallelWords w h) (S.parallel_visible hk w h)
  obtain ⟨B,hB⟩ := (S.parallelGraph hk).realize_product (parallelWidth w k) hv
  let _ : DecidableEq (E × Fin k) := Classical.typeDecidableEq _
  refine ⟨B,hB.trans ((Equiv.sum_comp (parallelWords w h) (S.evalAt w F)).trans ?_)⟩
  simp only [evalAt,Fintype.prod_prod_type]
  rfl

end SuperlinearMcsp.RegularNetwork.Shape
