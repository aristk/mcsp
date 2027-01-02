/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShiftNetwork
import SuperlinearMcsp.PlaceCells

/-!
# A uniform degree budget for the shift graph

The site count is D and the test budget is L H B. The two
applications use the same test. The additional address sources,
payload equalities and intermediate connections are counted as well.
-/

noncomputable section

namespace SuperlinearMcsp.RouterIndex

open Router ShiftLeg FactorNet
open scoped Classical

variable {a j B : ℕ} {hp : 2^j ≤ a+j}

theorem separate (hp : 2^j ≤ a+j) (D : Net (Fin (inputs (a+j))) (ZMod 2)) :
    (graph hp D).Separate :=
  (Net.restricted _ _ _).joint (Net.restricted _ _ _) _

theorem dimension (a j : ℕ) : Fintype.card (Site a j) = 2^(a+j)*2^j := by
  rw [Fintype.card_prod, Fintype.card_congr (addr a j), Fintype.card_fin, Fintype.card_fin]

theorem room (hb : 1 ≤ B) (hh : a+j ≤ 2*2^j) :
    1 ≤ Fintype.card (Site a j) * B ∧
    Fintype.card (Site a j) ≤ Fintype.card (Site a j) * B ∧
    inputs (a+j) ≤ 4 * (width (a+j)*B) ∧
    width (a+j)*B ≤ 2 * (Fintype.card (Site a j) * B) := by
  have he (n : ℕ) : n ≤ n*B := Nat.le_mul_of_pos_right _ hb
  refine ⟨?_,he _,Nat.mul_le_mul_left 4 (he _),?_⟩
  · rw [dimension]
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) hb
  · rw [dimension, width, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_assoc, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hh

structure Realization (hp : 2^j ≤ a+j) (B : ℕ) where
  test : Net (Fin (inputs (a+j))) (ZMod 2)
  exact : Exact (routerWeight test)
  sites : Net.Placement (graph hp test) (64*B)
  edges : (graph hp test).width ≤ 2^11 * B * Fintype.card (Site a j)

theorem realize (hb : 1 ≤ B) (hp : 2^j ≤ a+j) (hh : a+j ≤ 2*2^j)
    (ht : Enumeration.Feasible (inputs (a+j)) (width (a+j)*B) (check (a+j))) :
    Nonempty (Realization hp B) := by
  obtain ⟨D,ho,hw,hf⟩ := network ht
  obtain ⟨hn,hs,hi,hb'⟩ := room hb hh
  have hold : (graph hp D).order ≤ Fintype.card (Site a j) * (64 * B) := by
    rw [graph_order, Nat.mul_left_comm _ 64]
    omega
  obtain ⟨b⟩ := Net.placement (separate hp D) hold
  refine ⟨⟨D,hf,b,?_⟩⟩
  rw [graph_width, Nat.mul_assoc, Nat.mul_comm B]
  omega

namespace Realization

variable (b : Realization hp B)

abbrev net := graph hp b.test

theorem correct (m : Site a j) (x y : Row a j) :
    b.net.eval (Sum.elim x y) m = if moved m x = y then 1 else 0 :=
  graph_exact hp _ b.exact m x y

theorem vertices (hb : 1 ≤ B) (i : Site a j) :
    Fintype.card {v // b.sites.site v = i} < 512*B := by
  have h := (b.sites.vertices i).trans_lt (show 64*B+2 < 512*B by omega)
  convert h using 1
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

theorem ends (hb : 1 ≤ B) (i : Site a j) :
    Fintype.card {e // b.sites.location e = i} ≤ 2^11 * B := by
  have h := (b.sites.ends i).trans (show (64*B+2)*3 ≤ 2^11 * B by omega)
  convert h using 1
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

end Realization

end SuperlinearMcsp.RouterIndex
