/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RoundEnd
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Pi

/-!
# Network values for all input strings simultaneously

Diagram labels and widths are chosen independently of the input.
Only the vertex factors live in the function semiring.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork

open Router
open scoped Classical

variable {V E R X : Type} {p d : ℕ} [CommSemiring R]

def specialize (F : Factor p d V (X → R)) (x : X) : Factor p d V R :=
  fun i v z ↦ F i v z x

def collect (F : X → Factor p d V R) : Factor p d V (X → R) :=
  fun i v z x ↦ F x i v z

theorem Shape.eval_apply [Fintype V] [Fintype E] (S : Shape V E p d) (w : Width p E)
    (F : Factor p d V (X → R)) (x : X) :
    S.eval w F x = S.eval w (specialize F x) := by
  simp only [Shape.eval, Finset.sum_apply, Finset.prod_apply, specialize]

theorem Family.Restores.pi {H J : ℕ} (hR : Family.Restores R H J) (X : Type) :
    Family.Restores (X → R) H J := by
  intro V E vi ei g
  obtain ⟨F,fi,T,hT⟩ := hR V E g
  refine ⟨F,fi,T,?_⟩
  intro S w
  obtain ⟨u,hw,he,hf⟩ := hT S w
  refine ⟨u,hw,he,?_⟩
  intro f
  choose f' hh using fun x ↦ hf (specialize f x)
  refine ⟨collect f',?_⟩
  funext x
  rw [Shape.eval_apply, Shape.eval_apply]
  exact hh x

end SuperlinearMcsp.RegularNetwork
