/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.CutFields

/-!
# Realizing a local product by factors at the actual numbered ports
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router LocalProduct
open scoped Classical

variable {V E R I X : Type} {p d : ℕ}

theorem relabel [Fintype V] [CommSemiring R] [Fintype E] [Fintype I] [DecidableEq I]
    {H : View (Group p V) X} {L : I → Fin 2 → Group p V} {w : I → ℕ} {f : X → R}
    (G : Shape V E p d) (e : I ≃ Word p × E)
    (he : ∀ i k, G.homeOf (e i) k = L i k) (h : Routes H L w f) :
    Routes H G.homeOf (fun a ↦ w (e.symm a)) f := by
  apply Contract.reindex h (Equiv.piCongrLeft' (fun i ↦ PairProtocol.Bits (w i)) e).symm
  intro v x y hxy i k hik
  obtain ⟨a,rfl⟩ := e.symm.surjective i
  rw [← he,Equiv.apply_symm_apply] at hik
  simp only [Equiv.piCongrLeft'_symm_apply_apply]
  exact hxy a k hik

variable (S : Shape V E p d) (w : Width p E)

def panel (v : Group p V) (x : Fields w) : Fin d → WordRead.Bits :=
  S.inputs (fun e ↦ List.ofFn (x e)) v.1 v.2

theorem at_own_port (x : Fields w) (a : Word p × E) (k : Fin 2) :
    S.panel w (S.homeOf a k) x (S.port (a.2,k)).2 = List.ofFn (x a) := by
  obtain ⟨i,e⟩ := a
  change S.inputs (fun e ↦ List.ofFn (x e)) (S.side i e k)
    (S.port (e,k)).1 (S.port (e,k)).2 = _
  rw [input_at,side_cancel]

theorem sees (v : Group p V) (x y : Fields w) (he : S.panel w v x = S.panel w v y) :
    visible S.homeOf w v x y := by
  rintro a k rfl
  have hh := congrFun he (S.port (a.2,k)).2
  rw [at_own_port, at_own_port] at hh
  exact List.ofFn_injective hh

variable [CommSemiring R]

def realize (f : Group p V → Fields w → R) : Factor p d V R :=
  fun i v z ↦ if h : ∃ x, S.panel w (i,v) x = z then f (i,v) h.choose else 0

theorem realize_on (f : Group p V → Fields w → R)
    (hf : ∀ v x y, visible S.homeOf w v x y → f v x = f v y)
    (x : Fields w) (v : Group p V) :
    S.realize w f v.1 v.2 (S.panel w v x) = f v x := by
  have hh : ∃ y, S.panel w v y = S.panel w v x := ⟨x,rfl⟩
  rw [realize, dite_eq_left hh]
  exact hf v _ _ (S.sees w v _ _ hh.choose_spec)

variable [Fintype V] [Fintype E]

theorem realize_product {f : Fields w → R} (hf : Product (visible S.homeOf w) f) :
    ∃ F, S.eval w F = ∑ z, f z := by
  obtain ⟨g,hg,h⟩ := hf
  refine ⟨S.realize w g,?_⟩
  unfold eval
  apply Fintype.sum_congr
  intro z
  rw [← h,← Fintype.prod_prod_type']
  exact Fintype.prod_congr _ _ (S.realize_on w g hg z)

end SuperlinearMcsp.RegularNetwork.Shape
