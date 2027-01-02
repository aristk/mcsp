/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.AddPrepares

/-! # Preparing bitwise word operations -/

namespace SuperlinearMcsp.WordOps

open ParityCost Research.WireBuild Research.B2 Research.LookupBank Wires

def xorWord {w : Nat} (x : (Fin w ⊕ Fin w) → ZMod 2) : Word w :=
  fun i => x (Sum.inl i) + x (Sum.inr i)

def andWord {w : Nat} (x : (Fin w ⊕ Fin w) → ZMod 2) : Word w :=
  fun i => x (Sum.inl i) * x (Sum.inr i)

def orWord {w : Nat} (x : (Fin w ⊕ Fin w) → ZMod 2) : Word w :=
  fun i => x (Sum.inl i) + x (Sum.inr i) + x (Sum.inl i) * x (Sum.inr i)

def complementWord {w : Nat} (x : Word w) : Word w := fun i => x i + 1

abbrev MuxInput (w : Nat) := Unit ⊕ (Fin w ⊕ Fin w)

def muxWords {w : Nat} (x : MuxInput w → ZMod 2) : Word w := fun i =>
  x (Sum.inr (Sum.inl i)) +
    x (Sum.inl ()) * (x (Sum.inr (Sum.inl i)) + x (Sum.inr (Sum.inr i)))

theorem xorWord_sc {w : Nat} :
    DenseMcsp.SC (fun x : (Fin w ⊕ Fin w) → ZMod 2 => xorWord x) w := by
  change DenseMcsp.SC
    (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun i => x (Sum.inl i) + x (Sum.inr i)) w
  simpa [Fintype.card_fin] using (DenseMcsp.SC.xor_layer (I := Fin w))

theorem andWord_sc {w : Nat} :
    DenseMcsp.SC (fun x : (Fin w ⊕ Fin w) → ZMod 2 => andWord x) w := by
  change DenseMcsp.SC
    (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun i => x (Sum.inl i) * x (Sum.inr i)) w
  simpa [Fintype.card_fin] using (DenseMcsp.SC.and_layer (I := Fin w))

theorem orWord_sc {w : Nat} :
    DenseMcsp.SC (fun x : (Fin w ⊕ Fin w) → ZMod 2 => orWord x) (3 * w) := by
  have h := (xorWord_sc (w := w)).pair (andWord_sc (w := w))
  have h' := h.comp (DenseMcsp.SC.xor_layer (I := Fin w))
  have heq :
      (fun x : (Fin w ⊕ Fin w) → ZMod 2 =>
        (fun z : (Fin w ⊕ Fin w) → ZMod 2 =>
          fun i => z (Sum.inl i) + z (Sum.inr i)) (Sum.elim (xorWord x) (andWord x))) =
        (fun x => orWord x) := by
    funext x i
    rfl
  have hfinal := DenseMcsp.SC.congr h' heq
  have hcost : w + w + w = 3 * w := by omega
  simp only [Fintype.card_fin] at hfinal
  rw [hcost] at hfinal
  exact hfinal

theorem complementWord_sc {w : Nat} :
    DenseMcsp.SC (fun x : Word w => complementWord x) w := by
  have hdata : DenseMcsp.SC (fun x : Word w => fun i => x i) 0 := DenseMcsp.SC.wire id
  have hone : DenseMcsp.SC (fun _ : Word w => fun _ : Fin w => (1 : ZMod 2)) 0 :=
    constantSC (fun _ : Fin w => (1 : ZMod 2))
  have h := (hdata.pair hone).comp (DenseMcsp.SC.xor_layer (I := Fin w))
  have heq :
      (fun x : Word w =>
        (fun z : (Fin w ⊕ Fin w) → ZMod 2 =>
          fun i => z (Sum.inl i) + z (Sum.inr i))
          (Sum.elim (fun i => x i) (fun _ => 1))) =
        (fun x => complementWord x) := by
    funext x i
    rfl
  simpa [Fintype.card_fin] using DenseMcsp.SC.congr h heq

theorem muxWords_sc {w : Nat} : DenseMcsp.SC (muxWords (w := w)) (3 * w) := by
  let σ : Fin w ⊕ Fin w → MuxInput w := fun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr i => Sum.inr (Sum.inr i)
  have hdiff : DenseMcsp.SC
      (fun x : MuxInput w → ZMod 2 => fun i =>
        x (Sum.inr (Sum.inl i)) + x (Sum.inr (Sum.inr i))) w := by
    have h := (DenseMcsp.SC.xor_layer (I := Fin w)).reindex_in σ
    simpa [σ, Fintype.card_fin] using h
  have hctrl : DenseMcsp.SC
      (fun x : MuxInput w → ZMod 2 => fun _ : Fin w => x (Sum.inl ())) 0 :=
    DenseMcsp.SC.wire (fun _ => Sum.inl ())
  have hmask : DenseMcsp.SC
      (fun x : MuxInput w → ZMod 2 => fun i =>
        x (Sum.inl ()) * (x (Sum.inr (Sum.inl i)) + x (Sum.inr (Sum.inr i)))) (2 * w) := by
    have h := hctrl.pair hdiff
    have heq :
        (fun x : MuxInput w → ZMod 2 =>
          (fun z : (Fin w ⊕ Fin w) → ZMod 2 =>
            fun i => z (Sum.inl i) * z (Sum.inr i))
            (Sum.elim (fun _ : Fin w => x (Sum.inl ()))
              (fun i => x (Sum.inr (Sum.inl i)) + x (Sum.inr (Sum.inr i))))) =
          (fun x => fun i =>
            x (Sum.inl ()) * (x (Sum.inr (Sum.inl i)) + x (Sum.inr (Sum.inr i)))) := by
      funext x i
      rfl
    have h' := DenseMcsp.SC.congr (h.comp (DenseMcsp.SC.and_layer (I := Fin w))) heq
    have hcost : 0 + w + w = 2 * w := by omega
    simp only [Fintype.card_fin] at h'
    rw [hcost] at h'
    exact h'
  have hdata : DenseMcsp.SC
      (fun x : MuxInput w → ZMod 2 => fun i => x (Sum.inr (Sum.inl i))) 0 :=
    DenseMcsp.SC.wire (fun i => Sum.inr (Sum.inl i))
  have h := (hdata.pair hmask).comp (DenseMcsp.SC.xor_layer (I := Fin w))
  have heq :
      (fun x : MuxInput w → ZMod 2 => fun i =>
        x (Sum.inr (Sum.inl i)) +
          x (Sum.inl ()) * (x (Sum.inr (Sum.inl i)) + x (Sum.inr (Sum.inr i)))) =
        muxWords (w := w) := by
    funext x i
    rfl
  have hfinal := DenseMcsp.SC.congr h heq
  have hcost : 0 + 2 * w + w = 3 * w := by omega
  simp only [Fintype.card_fin] at hfinal
  rw [hcost] at hfinal
  exact hfinal

private theorem xorBit_spec (a b : ZMod 2) :
    bit (a + b) = Bool.xor (bit a) (bit b) := by
  simpa [Research.WireBuild.bit] using (fullAdder_bit_spec a b 0).1

private theorem andBit_spec (a b : ZMod 2) : bit (a * b) = (bit a && bit b) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem orBit_spec (a b : ZMod 2) :
    bit (a + b + a * b) = (bit a || bit b) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem complementBit_spec (a : ZMod 2) : bit (a + 1) = !bit a := by
  fin_cases a <;> decide

private theorem muxWord_one_local {a b : ZMod 2} : a + 1 * (a + b) = b := by
  have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  calc
    a + 1 * (a + b) = a + a + b := by ring
    _ = (2 : ZMod 2) * a + b := by ring
    _ = b := by rw [h2, zero_mul, zero_add]

private theorem prepareBinaryWord {w cost : Nat}
    (G : ((Fin w ⊕ Fin w) → ZMod 2) → Word w)
    (f : Fin (2 ^ w) × Fin (2 ^ w) → Fin (2 ^ w))
    (hsc : DenseMcsp.SC G cost)
    (hsem : ∀ x y i, bit (G (pairInput (BitVec.ofFin x) (BitVec.ofFin y)) i) =
      (f (x, y)).val.testBit i.val) :
    Prepares ((TickCost.digits w).pair (TickCost.digits w)) (TickCost.digits w) f cost := by
  intro n A j x hx hs
  rcases hx with ⟨hx, hy⟩
  let input : Bits n → (Fin w ⊕ Fin w) → ZMod 2 := fun b =>
    pairInput (BitVec.ofFin (x b).1) (BitVec.ofFin (x b).2)
  let output : Bits n → Word w := fun b => G (input b)
  have hready : Ready A input := by
    intro i
    cases i with
    | inl i =>
        change (fun b => bit (val ((x b).1.val.testBit i.val))) ∈ A
        simpa [Function.comp_def, pairInput, Research.WireBuild.right,
          BitVec.getLsbD_ofFin] using hx i
    | inr i =>
        change (fun b => bit (val ((x b).2.val.testBit i.val))) ∈ A
        simpa [Function.comp_def, pairInput, Research.WireBuild.right,
          BitVec.getLsbD_ofFin] using hy i
  have hcost : Wires.Cost A output cost := hready.compute hsc
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hs, ?_⟩
  intro i
  have hbits : Wires.encoded output i = fun b => (f ((x b).1, (x b).2)).val.testBit i.val := by
    funext b
    simp only [Wires.encoded, output, input]
    exact hsem (x b).1 (x b).2 i
  change (fun b => (f ((x b).1, (x b).2)).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

theorem xorWord_prepares (w : Nat) :
    Prepares ((TickCost.digits w).pair (TickCost.digits w)) (TickCost.digits w)
      (fun z => AccessKeys.field w (z.1.val ^^^ z.2.val)) w := by
  apply prepareBinaryWord xorWord (fun z => AccessKeys.field w (z.1.val ^^^ z.2.val))
    xorWord_sc
  intro x y i
  simp [xorWord, pairInput, Research.WireBuild.right, xorBit_spec,
    AccessKeys.field, Nat.testBit_mod_two_pow,
    Nat.testBit_xor, i.isLt]

theorem andWord_prepares (w : Nat) :
    Prepares ((TickCost.digits w).pair (TickCost.digits w)) (TickCost.digits w)
      (fun z => AccessKeys.field w (z.1.val &&& z.2.val)) w := by
  apply prepareBinaryWord andWord (fun z => AccessKeys.field w (z.1.val &&& z.2.val))
    andWord_sc
  intro x y i
  simp [andWord, pairInput, Research.WireBuild.right, andBit_spec,
    AccessKeys.field, Nat.testBit_mod_two_pow,
    Nat.testBit_and, i.isLt]

theorem orWord_prepares (w : Nat) :
    Prepares ((TickCost.digits w).pair (TickCost.digits w)) (TickCost.digits w)
      (fun z => AccessKeys.field w (z.1.val ||| z.2.val)) (3 * w) := by
  apply prepareBinaryWord orWord (fun z => AccessKeys.field w (z.1.val ||| z.2.val))
    orWord_sc
  intro x y i
  simp [orWord, pairInput, Research.WireBuild.right, orBit_spec,
    AccessKeys.field, Nat.testBit_mod_two_pow,
    Nat.testBit_or, i.isLt]

theorem complementWord_prepares (w : Nat) :
    Prepares (TickCost.digits w) (TickCost.digits w)
      (fun x => AccessKeys.field w (x.val ^^^ (2 ^ w - 1))) w := by
  intro n A j x hx hs
  let input : Bits n → Word w := fun b i => val ((x b).val.testBit i.val)
  let output : Bits n → Word w := fun b => complementWord (input b)
  have hready : Ready A input := by
    intro i
    change (fun b => bit (val ((x b).val.testBit i.val))) ∈ A
    simpa [input, Research.WireBuild.right] using hx i
  have hcost : Wires.Cost A output w := hready.compute complementWord_sc
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hs, ?_⟩
  intro i
  have hbits : Wires.encoded output i = fun b =>
      (AccessKeys.field w ((x b).val ^^^ (2 ^ w - 1))).val.testBit i.val := by
    funext b
    simp only [Wires.encoded, output, input, complementWord]
    rw [complementBit_spec]
    simp [Research.WireBuild.right, AccessKeys.field, Nat.testBit_mod_two_pow, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, i.isLt]
  change (fun b =>
    (AccessKeys.field w ((x b).val ^^^ (2 ^ w - 1))).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

private theorem muxWord_bit_spec (c : Bool) (x y : ZMod 2) :
    bit (x + val c * (x + y)) = if c then bit y else bit x := by
  cases c
  · simp [val]
  · have h := congrArg bit (muxWord_one_local (a := x) (b := y))
    simpa [val] using h

theorem muxWords_prepares (w : Nat) :
    Prepares ((TickCost.digits 1).pair ((TickCost.digits w).pair (TickCost.digits w)))
      (TickCost.digits w)
      (fun u => AccessKeys.field w
        (if u.1.val.testBit 0 then u.2.2.val else u.2.1.val)) (3 * w) := by
  intro n A j x hx hs
  rcases hx with ⟨hc, hxy⟩
  rcases hxy with ⟨hx, hy⟩
  let input : Bits n → MuxInput w → ZMod 2 := fun b =>
    Sum.elim (fun _ => val ((x b).1.val.testBit 0))
      (Sum.elim (fun i => val ((x b).2.1.val.testBit i.val))
        (fun i => val ((x b).2.2.val.testBit i.val)))
  let output : Bits n → Word w := fun b => muxWords (input b)
  have hready : Ready A input := by
    intro i
    cases i with
    | inl _ =>
        change (fun b => bit (val ((x b).1.val.testBit 0))) ∈ A
        simpa [Function.comp_def, Research.WireBuild.right] using hc ⟨0, by decide⟩
    | inr ij =>
        cases ij with
        | inl i =>
            change (fun b => bit (val ((x b).2.1.val.testBit i.val))) ∈ A
            simpa [Function.comp_def, Research.WireBuild.right] using hx i
        | inr i =>
            change (fun b => bit (val ((x b).2.2.val.testBit i.val))) ∈ A
            simpa [Function.comp_def, Research.WireBuild.right] using hy i
  have hcost : Wires.Cost A output (3 * w) := hready.compute muxWords_sc
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hs, ?_⟩
  intro i
  have hbits : Wires.encoded output i = fun b =>
      (AccessKeys.field w
        (if (x b).1.val.testBit 0 then (x b).2.2.val else (x b).2.1.val)).val.testBit i.val := by
    funext b
    simp only [Wires.encoded, output, input, muxWords]
    have hsem := muxWord_bit_spec ((x b).1.val.testBit 0)
      (val ((x b).2.1.val.testBit i.val)) (val ((x b).2.2.val.testBit i.val))
    cases hctrl : (x b).1.val.testBit 0 <;>
      simpa [hctrl, Research.WireBuild.right, AccessKeys.field,
        Nat.testBit_mod_two_pow, i.isLt] using hsem
  change (fun b =>
    (AccessKeys.field w
      (if (x b).1.val.testBit 0 then (x b).2.2.val else (x b).2.1.val)).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

end SuperlinearMcsp.WordOps
