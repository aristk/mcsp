/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WordOps
import SuperlinearMcsp.Checks
import SuperlinearMcsp.AccessKeys
import SuperlinearMcsp.OriginWires

namespace SuperlinearMcsp.WordOps

open ParityCost Research.WireBuild Research.B2 Research.LookupBank Wires
open scoped Classical

lemma fullAdder_bit_spec (a b c : ZMod 2) :
    bit (a + b + c) = Bool.xor (bit a) (Bool.xor (bit b) (bit c)) ∧
      bit (a * b + c * (a + b)) = Bool.atLeastTwo (bit a) (bit b) (bit c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def pairInput {w : Nat} (x y : BitVec w) : (Fin w ⊕ Fin w) → ZMod 2 :=
  Sum.elim (fun i => val (x.getLsbD i.val)) (fun i => val (y.getLsbD i.val))

private theorem addStages_carry_succ {w k : Nat} (x y : BitVec w) (hk : k + 1 ≤ w) :
    addStages 0 (pairInput x y) (k + 1) hk (Sum.inr ()) =
      val (x.getLsbD k) * val (y.getLsbD k) +
        (addStages 0 (pairInput x y) k (by omega) (Sum.inr ())) *
          (val (x.getLsbD k) + val (y.getLsbD k)) := by
  have hklt : k < w := by omega
  simp [addStages, addStep, addStepFinish, addStepPropagate, addStepA, addStepB,
    addStepCarry, pairInput, ← BitVec.getLsbD_eq_getElem hklt]
  first | done | ring

theorem addStages_carry_correct {w : Nat} (x y : BitVec w) :
    ∀ k (hk : k ≤ w),
      addStages 0 (pairInput x y) k hk (Sum.inr ()) = val (BitVec.carry k x y false) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [addStages, BitVec.carry_zero, Research.WireBuild.val]
  | succ k ih =>
      intro hk
      have hklt : k < w := by omega
      rw [addStages_carry_succ x y hk]
      rw [ih (by omega), BitVec.carry_succ]
      let a := val (x.getLsbD k)
      let b := val (y.getLsbD k)
      let c := val (BitVec.carry k x y false)
      have hc := congrArg val (fullAdder_bit_spec a b c).2
      simpa [a, b, c, Research.WireBuild.left, Research.WireBuild.right] using hc

private theorem addStages_sum_succ_last {w k : Nat} (x y : BitVec w) (hk : k + 1 ≤ w) :
    addStages 0 (pairInput x y) (k + 1) hk (Sum.inl (Fin.last k)) =
      val (x.getLsbD k) + val (y.getLsbD k) +
        addStages 0 (pairInput x y) k (by omega) (Sum.inr ()) := by
  have hklt : k < w := by omega
  simp [addStages, addStep, addStepFinish, addStepPropagate, addStepA, addStepB,
    addStepCarry, pairInput, ← BitVec.getLsbD_eq_getElem hklt]

theorem addStages_sum_correct {w : Nat} (x y : BitVec w) :
    ∀ k (hk : k ≤ w) (j : Fin k),
      addStages 0 (pairInput x y) k hk (Sum.inl j) =
        val ((x + y).getLsbD j.val) := by
  intro k
  induction k with
  | zero =>
      intro hk j
      exact Fin.elim0 j
  | succ k ih =>
      intro hk j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hklt : k < w := by omega
        rw [addStages_sum_succ_last x y hk,
          addStages_carry_correct x y k (by omega), Fin.val_last,
          BitVec.getLsbD_add hklt]
        let a := val (x.getLsbD k)
        let b := val (y.getLsbD k)
        let c := val (BitVec.carry k x y false)
        have hs := congrArg val (fullAdder_bit_spec a b c).1
        simpa [a, b, c, Research.WireBuild.left, Research.WireBuild.right] using hs
      · have hprefix :
            addStages 0 (pairInput x y) (k + 1) hk (Sum.inl i.castSucc) =
              addStages 0 (pairInput x y) k (by omega) (Sum.inl i) := by
          simp [addStages, addStep, addStepFinish, addStepPropagate,
            addStepA, addStepB, addStepCarry]
        rw [hprefix]
        simpa using ih (by omega) i

theorem addWord_field_bit_correct {w : Nat} (x y : Fin (2 ^ w)) (i : Fin w) :
    bit (addWord (pairInput (BitVec.ofFin x) (BitVec.ofFin y)) i) =
      (AccessKeys.field w (x.val + y.val)).val.testBit i.val := by
  let bx : BitVec w := BitVec.ofFin x
  let bvecY : BitVec w := BitVec.ofFin y
  let sum : BitVec w := bx + bvecY
  have hstage : addWord (pairInput bx bvecY) i = val (sum.getLsbD i.val) := by
    simpa [addWord, addWithCarry, sum] using
      (addStages_sum_correct (x := bx) (y := bvecY) w le_rfl i)
  have hget : sum.getLsbD i.val = sum.toFin.val.testBit i.val := by
    have h := BitVec.getLsbD_ofFin sum.toFin i.val
    rw [BitVec.ofFin_toFin] at h
    exact h
  have hto : sum.toFin.val = sum.toNat := by
    simpa only [BitVec.toNat_ofFin] using
      congrArg BitVec.toNat (BitVec.ofFin_toFin sum)
  have hmod : sum.toNat = (x.val + y.val) % 2 ^ w := by
    change (BitVec.ofFin x + BitVec.ofFin y).toNat = (x.val + y.val) % 2 ^ w
    rw [BitVec.toNat_add, BitVec.toNat_ofFin, BitVec.toNat_ofFin]
  calc
    bit (addWord (pairInput bx bvecY) i) = sum.getLsbD i.val := by
      rw [hstage]
      exact Research.WireBuild.right _
    _ = (AccessKeys.field w (x.val + y.val)).val.testBit i.val := by
      rw [hget, hto, hmod]
      rfl

theorem addWord_prepares (w : Nat) :
    TickCost.Addition w (5 * w) := by
  intro n A j x hx hs
  rcases hx with ⟨hx, hy⟩
  let input : Bits n → Fin w ⊕ Fin w → ZMod 2 := fun b =>
    pairInput (BitVec.ofFin (x b).1) (BitVec.ofFin (x b).2)
  let output : Bits n → Word w := fun b => addWord (input b)
  have hready : Ready A input := by
    intro i
    cases i with
    | inl i =>
        change (fun b => bit (val ((BitVec.ofFin (x b).1).getLsbD i.val))) ∈ A
        simpa [Function.comp_def, Research.WireBuild.right,
          BitVec.getLsbD_ofFin] using hx i
    | inr i =>
        change (fun b => bit (val ((BitVec.ofFin (x b).2).getLsbD i.val))) ∈ A
        simpa [Function.comp_def, Research.WireBuild.right,
          BitVec.getLsbD_ofFin] using hy i
  have hcost : Wires.Cost A output (5 * w) := hready.compute addWord_sc
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, ?_, ?_, ?_⟩
  · exact Set.subset_union_right
  · exact hcost A j (Set.Subset.refl _) hs
  · intro i
    have hbits : Wires.encoded output i =
        (fun b => (AccessKeys.field w ((x b).1.val + (x b).2.val)).val.testBit i.val) := by
      funext b
      simp only [Wires.encoded, output]
      exact addWord_field_bit_correct _ _ i
    change (fun b =>
      (AccessKeys.field w ((x b).1.val + (x b).2.val)).val.testBit i.val) ∈ B
    rw [← hbits]
    exact Or.inl ⟨i, rfl⟩

end SuperlinearMcsp.WordOps
