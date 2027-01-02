/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramPins
import SuperlinearMcsp.BitwisePrepares
import SuperlinearMcsp.AddPrepares

/-!
# Gate bounds for the arithmetic operations in the finite-control ISA
-/

namespace SuperlinearMcsp.ProgramOps

open ParityCost ProgramISA ProgramPins WordOps
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {r c a : ℕ}

private theorem prepares_congr {U V : Type} {P : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (h : Prepares P Q f cost)
    (he : ∀ u, f u = g u) : Prepares P Q g cost := by
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hr⟩ := h x hx hs
  have hfun : f ∘ x = g ∘ x := by funext z; exact he (x z)
  exact ⟨B,hAB,hB,hfun ▸ hr⟩

private theorem field_val (b : ℕ) (w : Fin (2 ^ b)) :
    AccessKeys.field b w.val = w := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt w.isLt

private theorem low_bit_field (a : ℕ) (w : Fin (2 ^ a)) :
    (AccessKeys.field 1 w.val).val.testBit 0 = w.val.testBit 0 := by
  simp [AccessKeys.field]

private theorem prepareBinaryWord {w cost : ℕ}
    (G : ((Fin w ⊕ Fin w) → ZMod 2) → WordOps.Word w)
    (f : Fin (2 ^ w) × Fin (2 ^ w) → Fin (2 ^ w))
    (hsc : DenseMcsp.SC (fun x : (Fin w ⊕ Fin w) → ZMod 2 ↦ G x) cost)
    (hsem : ∀ x y i, bit (G (WordOps.pairInput (BitVec.ofFin x) (BitVec.ofFin y)) i) =
      (f (x, y)).val.testBit i.val) :
    Prepares ((integer (2 ^ w) w).pair (integer (2 ^ w) w))
      (integer (2 ^ w) w) f cost := by
  intro n A j x hx hs
  rcases hx with ⟨hx, hy⟩
  let input : Bits n → (Fin w ⊕ Fin w) → ZMod 2 := fun b =>
    WordOps.pairInput (BitVec.ofFin (x b).1) (BitVec.ofFin (x b).2)
  let output : Bits n → WordOps.Word w := fun b => G (input b)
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
  have hcost : Wires.Cost A output cost := hready.compute hsc
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hs, ?_⟩
  intro i
  have hbits : Wires.encoded output i =
      (fun b => (f ((x b).1, (x b).2)).val.testBit i.val) := by
    funext b
    simp only [Wires.encoded, output, input]
    exact hsem (x b).1 (x b).2 i
  change (fun b => (f ((x b).1, (x b).2)).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

/-- A fixed register is an already-live word wire. -/
theorem register (i : Fin r) :
    Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ x.regs i) 0 := by
  apply Prepares.free
  intro n A x hx
  change (configFields r c a).live A (fun b ↦ ((x b).pc, (x b).regs)) at hx
  exact hx.2 i

/-- Fixed-width XOR, AND, and OR on two registers. -/
theorem bitwise (op : BitOp) (lhs rhs : Fin r) :
    Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.bitwise a op (x.regs lhs) (x.regs rhs)) (3 * a) := by
  have hxy : Prepares (configPorts r c a)
      ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (fun x ↦ (x.regs lhs, x.regs rhs)) 0 :=
    (register lhs).both (register rhs)
  cases op with
  | xor =>
      have hWord : Prepares (configPorts r c a) (integer (2 ^ a) a)
          (fun x ↦ AccessKeys.field a ((x.regs lhs).val ^^^ (x.regs rhs).val)) a := by
        simpa [TickCost.digits, Nat.zero_add, Function.comp_def] using
          hxy.then_do (WordOps.xorWord_prepares a)
      have hWord' := hWord.mono (by omega : a ≤ 3 * a)
      exact prepares_congr hWord' (by intro x; rfl)
  | and =>
      have hWord : Prepares (configPorts r c a) (integer (2 ^ a) a)
          (fun x ↦ AccessKeys.field a ((x.regs lhs).val &&& (x.regs rhs).val)) a := by
        simpa [TickCost.digits, Nat.zero_add, Function.comp_def] using
          hxy.then_do (WordOps.andWord_prepares a)
      have hWord' := hWord.mono (by omega : a ≤ 3 * a)
      exact prepares_congr hWord' (by intro x; rfl)
  | or =>
      have hWord : Prepares (configPorts r c a) (integer (2 ^ a) a)
          (fun x ↦ AccessKeys.field a ((x.regs lhs).val ||| (x.regs rhs).val)) (3 * a) := by
        simpa [TickCost.digits, Nat.zero_add, Function.comp_def] using
          hxy.then_do (WordOps.orWord_prepares a)
      exact prepares_congr hWord (by intro x; rfl)

/-- Fixed-width complement is one XOR layer with the all-one constant. -/
theorem complement (src : Fin r) :
    Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.complement a (x.regs src)) a := by
  have hsrc := register (r := r) (c := c) (a := a) src
  have hWord : Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ AccessKeys.field a ((x.regs src).val ^^^ (2 ^ a - 1))) a := by
    simpa [TickCost.digits, Nat.zero_add, Function.comp_def] using
      hsrc.then_do (WordOps.complementWord_prepares a)
  exact prepares_congr hWord (by intro x; rfl)

/-- Addition on two register words keeps the low `a` bits. -/
theorem add (lhs rhs : Fin r) :
    Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.add a (x.regs lhs) (x.regs rhs)) (5 * a) := by
  have hxy : Prepares (configPorts r c a)
      ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (fun x ↦ (x.regs lhs, x.regs rhs)) 0 :=
    (register lhs).both (register rhs)
  have hWord : Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ AccessKeys.field a ((x.regs lhs).val + (x.regs rhs).val)) (5 * a) := by
    simpa [TickCost.digits, Nat.zero_add, Function.comp_def] using
      hxy.then_do (WordOps.addWord_prepares a)
  exact prepares_congr hWord (by intro x; rfl)

/-- Two's-complement subtraction on a pair of register words. -/
theorem sub (lhs rhs : Fin r) :
    Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.sub a (x.regs lhs) (x.regs rhs)) (6 * a) := by
  have hxy : Prepares (configPorts r c a)
      ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (fun x ↦ (x.regs lhs, x.regs rhs)) 0 :=
    (register lhs).both (register rhs)
  have hsem : ∀ x y i,
      bit (WordOps.subWord (WordOps.pairInput (BitVec.ofFin x) (BitVec.ofFin y)) i) =
        (ProgramISA.sub a x y).val.testBit i.val := by
    intro x y i
    rw [ProgramISA.sub, ProgramISA.fromWordBits_testBit]
  have hRaw := hxy.then_do (prepareBinaryWord WordOps.subWord
    (fun z ↦ ProgramISA.sub a z.1 z.2) WordOps.subWord_sc hsem)
  simpa [Nat.zero_add, Function.comp_def] using hRaw

/-- The low input bit as a one-bit word, with no gates. -/
theorem lowBit (ha : 0 < a) :
    Prepares (integer (2 ^ a) a) (integer 2 1)
      (fun x ↦ AccessKeys.field 1 x.val) 0 := by
  apply Prepares.free
  intro n A x hx
  change ∀ i : Fin 1, (fun b ↦ (AccessKeys.field 1 (x b).val).val.testBit i.val) ∈ A
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change (fun b ↦ (AccessKeys.field 1 (x b).val).val.testBit 0) ∈ A
  have hbit := hx ⟨0, ha⟩
  have he : (fun b ↦ (AccessKeys.field 1 (x b).val).val.testBit 0) =
      (fun b ↦ (x b).val.testBit 0) := by
    funext b
    simp [AccessKeys.field]
  rw [he]
  change (fun b ↦ (x b).val.testBit 0) ∈ A at hbit
  exact hbit

/-- A conditional register move controlled by the low bit of a register. -/
theorem selectBit (ha : 0 < a) (test whenClear whenSet : Fin r) :
    Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.selectedBit x test whenClear whenSet) (3 * a) := by
  have hcontrol : Prepares (configPorts r c a) (integer 2 1)
      (fun x ↦ AccessKeys.field 1 (x.regs test).val) 0 :=
    (register (r := r) (c := c) (a := a) test).then_do (lowBit ha)
  have hchoices : Prepares (configPorts r c a)
      ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (fun x ↦ (x.regs whenClear, x.regs whenSet)) 0 :=
    (register whenClear).both (register whenSet)
  have hinputs := hcontrol.both hchoices
  have hWord : Prepares (configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ AccessKeys.field a
        (if (AccessKeys.field 1 (x.regs test).val).val.testBit 0 then (x.regs whenSet).val
          else (x.regs whenClear).val)) (3 * a) := by
    simpa [TickCost.digits, Nat.zero_add, Function.comp_def] using
      hinputs.then_do (WordOps.muxWords_prepares a)
  exact prepares_congr hWord (by
    intro x
    rw [low_bit_field a (x.regs test)]
    by_cases h : (x.regs test).val.testBit 0
    · simp only [selectedBit, h]
      exact field_val a (x.regs whenSet)
    · simp only [selectedBit, h]
      exact field_val a (x.regs whenClear))

/-- Write one prepared word into the register file and set the next PC. The
other registers remain free wires. -/
theorem write_prepares (dst : Fin r) (target : Fin (2 ^ c))
    {f : Config r c a → Fin (2 ^ a)} {cost : ℕ}
    (hf : Prepares (configPorts r c a) (integer (2 ^ a) a) f cost) :
    Prepares (configPorts r c a) (configPorts r c a)
      (fun x ↦ x.write dst (f x) target) (r * cost) := by
  have hpc : Prepares (configPorts r c a) (integer (2 ^ c) c)
      (fun _ ↦ target) 0 := by
    apply Prepares.fixed
    intro n A x hc hx i
    exact hc (target.val.testBit i.val)
  have hregs_i (i : Fin r) :
      Prepares (configPorts r c a) (integer (2 ^ a) a)
        (fun x ↦ Function.update x.regs dst (f x) i) cost := by
    by_cases hi : i = dst
    · subst i
      exact prepares_congr hf (by intro x; simp)
    · exact prepares_congr (register i |>.mono (by omega : 0 ≤ cost))
        (by intro x; simp [Function.update, hi])
  have hregs : Prepares (configPorts r c a)
      ((integer (2 ^ a) a).family (Fin r))
      (fun x ↦ Function.update x.regs dst (f x)) (r * cost) := by
    simpa [Fintype.card_fin] using Prepares.many hregs_i
  have hfields : Prepares (configPorts r c a) (configFields r c a)
      (fun x ↦ (target, Function.update x.regs dst (f x))) (r * cost) := by
    simpa [configFields, Nat.zero_add] using hpc.both hregs
  have hrewire : Prepares (configFields r c a) (configPorts r c a)
      (configEquiv r c a) 0 := by
    apply Prepares.free
    intro n A x hx
    change (configFields r c a).live A
      (fun b ↦ (((configEquiv r c a) (x b)).pc, ((configEquiv r c a) (x b)).regs))
    exact hx
  have h := hfields.then_do hrewire
  exact prepares_congr h (by intro x; rfl)

/-- Register-file transition circuits for the straight-line arithmetic opcodes. -/
theorem move_step (dst src : Fin r) (target : Fin (2 ^ c)) :
    Prepares (configPorts r c a) (configPorts r c a)
      (fun x ↦ x.write dst (x.regs src) target) 0 := by
  simpa using write_prepares dst target (register src)

theorem bitwise_step (op : BitOp) (dst lhs rhs : Fin r) (target : Fin (2 ^ c)) :
    Prepares (configPorts r c a) (configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.bitwise a op (x.regs lhs) (x.regs rhs)) target)
      (r * (3 * a)) :=
  write_prepares dst target (bitwise op lhs rhs)

theorem complement_step (dst src : Fin r) (target : Fin (2 ^ c)) :
    Prepares (configPorts r c a) (configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.complement a (x.regs src)) target) (r * a) :=
  write_prepares dst target (complement src)

theorem add_step (dst lhs rhs : Fin r) (target : Fin (2 ^ c)) :
    Prepares (configPorts r c a) (configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.add a (x.regs lhs) (x.regs rhs)) target)
      (r * (5 * a)) :=
  write_prepares dst target (add lhs rhs)

theorem sub_step (dst lhs rhs : Fin r) (target : Fin (2 ^ c)) :
    Prepares (configPorts r c a) (configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.sub a (x.regs lhs) (x.regs rhs)) target)
      (r * (6 * a)) :=
  write_prepares dst target (sub lhs rhs)

theorem selectBit_step (ha : 0 < a) (dst test whenClear whenSet : Fin r)
    (target : Fin (2 ^ c)) :
    Prepares (configPorts r c a) (configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.selectedBit x test whenClear whenSet) target)
      (r * (3 * a)) :=
  write_prepares dst target (selectBit ha test whenClear whenSet)

end SuperlinearMcsp.ProgramOps
