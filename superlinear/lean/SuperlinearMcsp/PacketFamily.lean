/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketTable
import SuperlinearMcsp.InputFamily

/-!
# A single decoder for the whole sum

An outer guess gives a term, with zero contribution for unused strings.
The remaining guesses are the shared packets. Their lengths can vary
between terms without affecting uniqueness or completeness.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

variable [Fintype V] [Fintype E] {n k m : ℕ} {f : Format} {L : Type}
variable (A : Family (X → ZMod m) V E p d)

structure Rules (L : Type) (n : ℕ) where
  code : ListCode L n
  table : Rule L d m
  label : A.Term → Row p V → L
  external : A.Term → X → Row p V → Bits
  agrees : ∀ i x, Local table (label i) (external i x) (specialize (A.factors i) x)

def emptyFields (w : Width p E) : Fields w := fun _ _ ↦ false

variable (h : p = g+f.j) (r : Rules A L n)

def termWiring (x : X) (i : A.Term) :=
  wiring (A.shape i) h (cache h r.code (r.label i)) (r.external i x)
    (readFields (emptyFields (A.width i)))

def parse (a : ListCode A.Term k) (x : X) (z : Bits) : Option Wiring :=
  (a.read z).map (termWiring A h r x)

theorem term_value (x : X) (i : A.Term) :
    WeightedForest.direct (kernel r.code f.j r.table) f (termWiring A h r x i) =
      (A.shape i).eval (A.width i) (A.factors i) x := by
  rw [Shape.eval_apply]
  exact direct _ h _ _ _ _ _ (decode _ h _ _ _ _ _ _ (r.agrees i x)) _

theorem network (a : ListCode A.Term k) (x : X) :
    WeightedForest.network (kernel r.code f.j r.table) f k (parse A h r a x) = A.value x := by
  rw [WeightedForest.network,Family.value,Finset.sum_apply]
  simp only [parse,Option.map_map]
  rw [ListCode.weight]
  exact Fintype.sum_congr _ _ (term_value A h r x)

theorem parsed (a : ListCode A.Term k) (x : X) (z : Bits) (w : Wiring)
    (he : parse A h r a x z = some w) :
    ∃ i : A.Term, z = a.put i ∧ w = termWiring A h r x i := by
  obtain ⟨i,hi,hw⟩ := Option.map_eq_some_iff.mp he
  exact ⟨i,((a.read_iff z i).mp hi).symm,hw.symm⟩

end SuperlinearMcsp.GraphPackets
