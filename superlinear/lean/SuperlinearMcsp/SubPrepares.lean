/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.AddPrepares

/-! # Preparing modular word subtraction and comparisons -/

namespace SuperlinearMcsp.WordOps

open ParityCost Research.WireBuild Research.B2 Research.LookupBank Wires

private theorem addStages_carry_succ_init {w k : Nat} (x y : BitVec w) (c : Bool)
    (hk : k + 1 ≤ w) :
    addStages (val c) (pairInput x y) (k + 1) hk (Sum.inr ()) =
      val (x.getLsbD k) * val (y.getLsbD k) +
        (addStages (val c) (pairInput x y) k (by omega) (Sum.inr ())) *
          (val (x.getLsbD k) + val (y.getLsbD k)) := by
  have hklt : k < w := by omega
  simp [addStages, addStep, addStepFinish, addStepPropagate, addStepA, addStepB,
    addStepCarry, pairInput, ← BitVec.getLsbD_eq_getElem hklt]
  first | done | ring

private theorem addStages_sum_succ_last_init {w k : Nat} (x y : BitVec w) (c : Bool)
    (hk : k + 1 ≤ w) :
    addStages (val c) (pairInput x y) (k + 1) hk (Sum.inl (Fin.last k)) =
      val (x.getLsbD k) + val (y.getLsbD k) +
        addStages (val c) (pairInput x y) k (by omega) (Sum.inr ()) := by
  have hklt : k < w := by omega
  simp [addStages, addStep, addStepFinish, addStepPropagate, addStepA, addStepB,
    addStepCarry, pairInput, ← BitVec.getLsbD_eq_getElem hklt]

private theorem addStages_carry_correct_init {w : Nat} (x y : BitVec w) (c : Bool) :
    ∀ k (hk : k ≤ w),
      addStages (val c) (pairInput x y) k hk (Sum.inr ()) = val (BitVec.carry k x y c) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp [addStages, BitVec.carry_zero]
  | succ k ih =>
      intro hk
      rw [addStages_carry_succ_init x y c hk, ih (by omega), BitVec.carry_succ]
      let a := val (x.getLsbD k)
      let b := val (y.getLsbD k)
      let c₀ := val (BitVec.carry k x y c)
      have hc := congrArg val (fullAdder_bit_spec a b c₀).2
      simpa [a, b, c₀, Research.WireBuild.left, Research.WireBuild.right] using hc

private theorem addStages_sum_correct_init {w : Nat} (x y : BitVec w) (c : Bool) :
    ∀ k (hk : k ≤ w) (j : Fin k),
      addStages (val c) (pairInput x y) k hk (Sum.inl j) =
        val ((x + y + BitVec.setWidth w (BitVec.ofBool c)).getLsbD j.val) := by
  intro k
  induction k with
  | zero =>
      intro hk j
      exact Fin.elim0 j
  | succ k ih =>
      intro hk j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hklt : k < w := by omega
        rw [addStages_sum_succ_last_init x y c hk,
          addStages_carry_correct_init x y c k (by omega), Fin.val_last,
          BitVec.getLsbD_add_add_bool hklt]
        let a := val (x.getLsbD k)
        let b := val (y.getLsbD k)
        let c₀ := val (BitVec.carry k x y c)
        have hs := congrArg val (fullAdder_bit_spec a b c₀).1
        simpa [a, b, c₀, Research.WireBuild.left, Research.WireBuild.right] using hs
      · have hprefix :
            addStages (val c) (pairInput x y) (k + 1) hk (Sum.inl i.castSucc) =
              addStages (val c) (pairInput x y) k (by omega) (Sum.inl i) := by
          simp [addStages, addStep, addStepFinish, addStepPropagate,
            addStepA, addStepB, addStepCarry]
        rw [hprefix]
        simpa using ih (by omega) i

private theorem subWord_field_bit_correct {w : Nat} (x y : Fin (2 ^ w)) (i : Fin w) :
    bit (subWord (pairInput (BitVec.ofFin x) (BitVec.ofFin y)) i) =
      (AccessKeys.field w (2 ^ w - y.val + x.val)).val.testBit i.val := by
  let bx : BitVec w := BitVec.ofFin x
  let bvecY : BitVec w := BitVec.ofFin y
  let ny : BitVec w := ~~~bvecY
  have hnot (j : Fin w) : val (bvecY.getLsbD j.val) + 1 = val (ny.getLsbD j.val) := by
    rw [BitVec.getLsbD_not]
    cases hbit : bvecY.getLsbD j.val
    · simp [val, j.isLt]
    · have h2 : (1 : ZMod 2) + 1 = 0 := by
        calc
          (1 : ZMod 2) + 1 = 2 := by norm_num
          _ = 0 := ZMod.natCast_self 2
      simpa [val, j.isLt, hbit] using h2
  have hinput :
      (fun z => Sum.elim (fun j => (pairInput bx bvecY) (Sum.inl j))
        (fun j => (pairInput bx bvecY) (Sum.inr j) + 1) z) = pairInput bx ny := by
    funext z
    cases z with
    | inl j => rfl
    | inr j =>
        simp only [pairInput]
        exact hnot j
  have hstage :
      subWord (pairInput bx bvecY) i =
        val ((bx + ny + BitVec.setWidth w (BitVec.ofBool true)).getLsbD i.val) := by
    rw [subWord, hinput]
    simpa [addWithCarry, val] using
      (addStages_sum_correct_init bx ny true w le_rfl i)
  have hone : BitVec.setWidth w (BitVec.ofBool true) = (1#w) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hsub : bx + ny + BitVec.setWidth w (BitVec.ofBool true) = bx - bvecY := by
    calc
      bx + ny + BitVec.setWidth w (BitVec.ofBool true) = bx + (ny + (1#w)) := by
        rw [BitVec.add_assoc, hone]
      _ = bx + -bvecY := by rw [← BitVec.neg_eq_not_add]
      _ = bx - bvecY := by rw [← BitVec.sub_eq_add_neg]
  have hz : (bx - bvecY).getLsbD i.val = (bx - bvecY).toFin.val.testBit i.val := by
    have h := BitVec.getLsbD_ofFin (bx - bvecY).toFin i.val
    rw [BitVec.ofFin_toFin] at h
    exact h
  have hto : (bx - bvecY).toFin.val = (bx - bvecY).toNat := by
    simpa only [BitVec.toNat_ofFin] using
      congrArg BitVec.toNat (BitVec.ofFin_toFin (bx - bvecY))
  have hmod : (bx - bvecY).toNat = (2 ^ w - y.val + x.val) % 2 ^ w := by
    simp [bx, bvecY, BitVec.toNat_sub]
  calc
    bit (subWord (pairInput bx bvecY) i) = (bx - bvecY).getLsbD i.val := by
      rw [hstage, hsub]
      exact Research.WireBuild.right _
    _ = (AccessKeys.field w (2 ^ w - y.val + x.val)).val.testBit i.val := by
      rw [hz, hto, hmod]
      rfl

theorem subWord_prepares (w : Nat) :
    Prepares ((TickCost.digits w).pair (TickCost.digits w)) (TickCost.digits w)
      (fun z => AccessKeys.field w (2 ^ w - z.2.val + z.1.val)) (6 * w) := by
  intro n A j x hx hs
  rcases hx with ⟨hx, hy⟩
  let input : Bits n → Fin w ⊕ Fin w → ZMod 2 := fun b =>
    pairInput (BitVec.ofFin (x b).1) (BitVec.ofFin (x b).2)
  let output : Bits n → Word w := fun b => subWord (input b)
  have hready : Ready A input := by
    intro i
    cases i with
    | inl i =>
        change (fun b => bit (val ((BitVec.ofFin (x b).1).getLsbD i.val))) ∈ A
        simpa [Function.comp_def, pairInput, Research.WireBuild.right,
          BitVec.getLsbD_ofFin] using hx i
    | inr i =>
        change (fun b => bit (val ((BitVec.ofFin (x b).2).getLsbD i.val))) ∈ A
        simpa [Function.comp_def, pairInput, Research.WireBuild.right,
          BitVec.getLsbD_ofFin] using hy i
  have hcost : Wires.Cost A output (6 * w) := hready.compute subWord_sc
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hs, ?_⟩
  intro i
  have hbits : Wires.encoded output i = fun b =>
      (AccessKeys.field w (2 ^ w - (x b).2.val + (x b).1.val)).val.testBit i.val := by
    funext b
    simp only [Wires.encoded, output]
    exact subWord_field_bit_correct (x b).1 (x b).2 i
  change (fun b =>
    (AccessKeys.field w (2 ^ w - (x b).2.val + (x b).1.val)).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

theorem compareWords_checks (w : Nat) :
    Checks ((TickCost.digits w).pair (TickCost.digits w))
      (fun z => z.1 ≤ z.2) (4 * w) := by
  intro n A x hx
  rcases hx with ⟨hx, hy⟩
  convert compareWords_build (x := fun b => (x b).1) (y := fun b => (x b).2)
    ((ParityCost.live_bits (x := fun b => (x b).1)).mp hx)
    ((ParityCost.live_bits (x := fun b => (x b).2)).mp hy) using 1
  funext b
  exact Bool.eq_iff_iff.mpr (by simp)

end SuperlinearMcsp.WordOps
