/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RouterIndex
import SuperlinearMcsp.FactorParity
import SuperlinearMcsp.FactorJoin

/-!
# The two-test shift network on one graph (§12.1)

The only factors depending on the mask are the constant sources attached to
address inputs. Unused payload positions in both tests are fixed at zero.
-/

noncomputable section

namespace SuperlinearMcsp.RouterIndex

open Router ShiftLeg FactorNet ParityCost
open scoped Classical

variable {a j : ℕ} (hp : 2^j ≤ a+j)

def constants (m : Address a j) : Fin (inputs (a+j)) → Bool :=
  prefixBits _ (pack (instanceOf hp m (fun _ ↦ false) (fun _ ↦ false)))

theorem payload_bit (x : Row a j) (i : Address a j) (k : Fin (a+j)) :
    (payload hp x (addr a j i)).val.testBit k.val = (pick i k).elim false x := by
  simp only [payload, Equiv.symm_apply_apply, ShiftLeg.field, WordRead.encode_testBit,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, pick]
  split <;> rfl

theorem load (m : Address a j) (x y : Row a j) :
    (pins hp).load (constants hp) (Sum.elim x y) m =
      prefixBits _ (pack (instanceOf hp m x y)) := by
  funext u
  obtain ⟨⟨t,i,k⟩,rfl⟩ := (index a j).surjective u
  simp only [Pins.load, pins, Function.comp_apply, Equiv.symm_apply_apply, constants,
    index_bit, instanceOf, wiring]
  fin_cases t
  · rfl
  · rfl
  · change ((pick i k).map Sum.inl).elim
      ((payload hp (fun _ ↦ false) (addr a j i)).val.testBit k.val) (Sum.elim x y) =
      (payload hp x (addr a j i)).val.testBit k.val
    rw [payload_bit, payload_bit]
    cases pick i k <;> rfl
  · change ((pick i k).map Sum.inr).elim
      ((payload hp (fun _ ↦ false) (addr a j i)).val.testBit k.val) (Sum.elim x y) =
      (payload hp y (addr a j i)).val.testBit k.val
    rw [payload_bit, payload_bit]
    cases pick i k <;> rfl

def swap (a j : ℕ) : Equiv.Perm (Site a j) :=
  let f : Site a j → Site a j := fun i ↦ ((i.1.1,i.2),i.1.2)
  ⟨f, f, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (D : Net (Fin (inputs (a+j))) (ZMod 2))

def leg (m : Site a j → Address a j) :=
  D.restrict (pins hp) (constants hp ∘ m)

theorem leg_eval (m : Site a j → Address a j) (x y : Row a j) (d : Site a j) :
    (leg hp D m).eval (Sum.elim x y) d =
      ∑ e, routerWeight D (instanceOf hp (m d) x y) e := by
  rw [leg, Net.restrict_eval]
  change D.eval ((pins hp).load (constants hp) (Sum.elim x y) (m d)) = _
  rw [load]
  rfl

def graph : Net (Site a j ⊕ Site a j) (Site a j → ZMod 2) :=
  (leg hp D Prod.fst).joint (leg hp D (fun d ↦ (0,d.2))) (swap a j)

theorem graph_order : (graph hp D).order = 2*(inputs (a+j) + D.order) := by
  rw [graph, Net.joint_order, leg, leg, Net.restrict_order, Net.restrict_order, Fintype.card_fin]
  omega

theorem graph_width :
    (graph hp D).width = Fintype.card (Site a j) + 2*(inputs (a+j) + D.width) := by
  rw [graph, Net.joint_width, leg, leg, Net.restrict_width, Net.restrict_width, Fintype.card_fin]
  omega

set_option synthInstance.maxSize 1024

theorem graph_pair (m : Site a j) (x y : Row a j) :
    (graph hp D).eval (Sum.elim x y) m =
      ∑ z, pair hp (routerWeight D) m x y z := by
  rw [graph, Net.joint_eval, Finset.sum_apply]
  simp only [Pi.mul_apply, leg_eval, pair, Fintype.sum_prod_type, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rfl

theorem graph_exact (hf : Exact (routerWeight D)) (m : Site a j) (x y : Row a j) :
    (graph hp D).eval (Sum.elim x y) m = if moved m x = y then 1 else 0 :=
  (graph_pair hp D m x y).trans (shift_test hp hf m x y)

end SuperlinearMcsp.RouterIndex
