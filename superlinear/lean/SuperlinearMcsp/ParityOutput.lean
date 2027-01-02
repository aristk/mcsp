/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityCost

/-!
# From a live-wire parity implementation to an enumerated circuit

The primary prefix is followed by all private bits in a fixed order.
The budget accounts for both parts and the output circuit.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires Finset

variable {U : Type} {m k c : ℕ} {P : Ports U} {F : U → ZMod 2}

def prefixBits (m : ℕ) (x : List Bool) : Bits m := fun i ↦ x.getD i.val false

theorem read_join (x : List Bool) (hx : x.length = m) (z : Bits k) :
    join m k (prefixBits (m+k) (x ++ List.ofFn z)) = (prefixBits m x,z) := by
  apply Prod.ext
  · funext i
    have hi : i.val < x.length := by rw [hx]; exact i.isLt
    simp only [join,Equiv.coe_fn_mk,prefixBits,Fin.val_castAdd,List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]
  · funext i
    have hi : x.length ≤ m+i.val := by omega
    simp only [join,Equiv.coe_fn_mk,prefixBits,Fin.val_natAdd,List.getD_eq_getElem?_getD,
      List.getElem?_append_right hi,hx,Nat.add_sub_cancel_left,List.getElem?_ofFn,
      dite_eq_left i.isLt, Option.getD_some]

theorem Computes.output (hc : Computes P F c) (read : Bits m → U)
    (hu : ∀ {n} {A : Set (Table n)} (x : Bits n → Bits m),
      WiresFor A x → P.live A (read ∘ x)) :
    ∃ (r : ℕ) (g : Circuit (m+r)), m+r+g.cost ≤ m+c ∧ ∀ x : List Bool, x.length = m →
      TestField.value (Enumeration.run m r g x) = F (read (prefixBits m x)) := by
  obtain ⟨k,b,v,hbudget,hscore,hbuild⟩ := hc
  let first : Bits (m+k) → Bits m := fun u ↦ (join m k u).1
  let last : Bits (m+k) → Bits k := fun u ↦ (join m k u).2
  let A := Set.range (fun i ↦ fun x : Bits (m+k) ↦ x i)
  have hfirst : WiresFor A first := fun i ↦ ⟨i.castAdd k,rfl⟩
  have hlast : WiresFor A last := fun i ↦ ⟨Fin.natAdd m i,rfl⟩
  obtain ⟨g,he,hg⟩ := Wires.finish (hbuild _ _ (hu _ hfirst) hlast)
  refine ⟨k,g,by omega,?_⟩
  intro x hx
  let f := fun z ↦ g.eval (prefixBits (m+k) (x ++ z))
  refine (TestField.assignment_sum k f).symm.trans ?_
  rw [← hscore]
  apply Finset.sum_congr rfl
  intro z _
  simp only [f,he,Function.comp_apply,first,last,read_join x hx]

end SuperlinearMcsp.ParityCost
