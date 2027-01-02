/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WireWords
import SuperlinearMcsp.Wires
import SuperlinearMcsp.Compare

/-! # Gate bounds for fixed-width word operations -/

open scoped Classical

namespace SuperlinearMcsp.WordOps

open Research.B2 Research.WireBuild Research.LookupBank

abbrev Word (w : Nat) := Fin w → ZMod 2

lemma constantSC {I O : Type} (v : O → ZMod 2) :
    DenseMcsp.SC (fun _ : I → ZMod 2 => v) 0 := by
  intro n t A k hs ht
  let out : O → Table n := fun o _ => bit (v o)
  refine ⟨out, ?_, ?_⟩
  · intro x o
    change DenseMcsp.val (bit (v o)) = v o
    exact Research.WireBuild.left _
  · have hs0 := hs.constant false
    have hs1 := hs0.constant true
    have hsub : Set.range out ∪ A ⊆
        Set.insert (fun _ : Bits n => true) (Set.insert (fun _ => false) A) := by
      intro y hy
      rcases hy with ⟨o, rfl⟩ | hy
      · cases hbit : bit (v o)
        · apply Set.mem_insert_iff.mpr
          right
          apply Set.mem_insert_iff.mpr
          left
          funext x
          simp [out, hbit]
        · apply Set.mem_insert_iff.mpr
          left
          funext x
          simp [out, hbit]
      · exact Or.inr (Or.inr hy)
    exact hs1.keep hsub (le_refl _)

def shiftRightBy {w : Nat} (x : Word w) (amount : Nat) : Word w := fun i =>
  if h : i.val + amount < w then x ⟨i.val + amount, h⟩ else 0

def shiftLeftBy {w : Nat} (x : Word w) (amount : Nat) : Word w := fun i =>
  if h : amount ≤ i.val then x ⟨i.val - amount, by omega⟩ else 0

def muxWord {w : Nat} (control : ZMod 2) (x y : Word w) : Word w :=
  fun i => x i + control * (x i + y i)

def muxStage {w : Nat} (shifted : Word w → Word w)
    (x : (PUnit ⊕ Fin w) → ZMod 2) : Word w :=
  muxWord (x (Sum.inl PUnit.unit)) (fun i => x (Sum.inr i))
    (shifted (fun i => x (Sum.inr i)))

theorem shiftRightBy_sc {w : Nat} (amount : Nat) :
    DenseMcsp.SC (fun x : Word w => shiftRightBy x amount) 0 := by
  have hdata : DenseMcsp.SC (fun x : Word w => fun i : Fin w => x i) 0 :=
    DenseMcsp.SC.wire id
  have hzero : DenseMcsp.SC
      (fun _ : Word w => fun _ : PUnit => (0 : ZMod 2)) 0 :=
    constantSC (fun _ : PUnit => 0)
  have hpair := hdata.pair hzero
  let index : Fin w → Fin w ⊕ PUnit := fun i =>
    if h : i.val + amount < w then Sum.inl ⟨i.val + amount, h⟩ else Sum.inr PUnit.unit
  have h := hpair.reindex_out index
  have heq : (fun x i => Sum.elim (fun j => x j) (fun _ => 0) (index i)) =
      (fun x => shiftRightBy x amount) := by
    funext x i
    by_cases hlt : i.val + amount < w <;> simp [index, shiftRightBy, hlt]
  exact DenseMcsp.SC.congr h heq

theorem shiftLeftBy_sc {w : Nat} (amount : Nat) :
    DenseMcsp.SC (fun x : Word w => shiftLeftBy x amount) 0 := by
  have hdata : DenseMcsp.SC (fun x : Word w => fun i : Fin w => x i) 0 :=
    DenseMcsp.SC.wire id
  have hzero : DenseMcsp.SC
      (fun _ : Word w => fun _ : PUnit => (0 : ZMod 2)) 0 :=
    constantSC (fun _ : PUnit => 0)
  have hpair := hdata.pair hzero
  let index : Fin w → Fin w ⊕ PUnit := fun i =>
    if h : amount ≤ i.val then Sum.inl ⟨i.val - amount, by omega⟩ else Sum.inr PUnit.unit
  have h := hpair.reindex_out index
  have heq : (fun x i => Sum.elim (fun j => x j) (fun _ => 0) (index i)) =
      (fun x => shiftLeftBy x amount) := by
    funext x i
    by_cases hle : amount ≤ i.val <;> simp [index, shiftLeftBy, hle]
  exact DenseMcsp.SC.congr h heq

theorem muxStage_sc {w : Nat} {shifted : Word w → Word w}
    (hs : DenseMcsp.SC (fun x : (PUnit ⊕ Fin w) → ZMod 2 =>
      shifted (fun i => x (Sum.inr i))) 0) :
    DenseMcsp.SC (muxStage shifted) (3 * w) := by
  have hdata : DenseMcsp.SC
      (fun x : (PUnit ⊕ Fin w) → ZMod 2 => fun i : Fin w => x (Sum.inr i)) 0 :=
    DenseMcsp.SC.wire Sum.inr
  have hctrl : DenseMcsp.SC
      (fun x : (PUnit ⊕ Fin w) → ZMod 2 => fun _ : Fin w => x (Sum.inl PUnit.unit)) 0 :=
    DenseMcsp.SC.wire (fun _ => Sum.inl PUnit.unit)
  have hdiff : DenseMcsp.SC (fun x : (PUnit ⊕ Fin w) → ZMod 2 =>
      fun i : Fin w => x (Sum.inr i) + shifted (fun j => x (Sum.inr j)) i) w := by
    have h := (hdata.pair hs).comp (DenseMcsp.SC.xor_layer (I := Fin w))
    have heq :
        (fun x : (PUnit ⊕ Fin w) → ZMod 2 =>
          (fun z : (Fin w ⊕ Fin w) → ZMod 2 =>
            fun i : Fin w => z (Sum.inl i) + z (Sum.inr i))
            (Sum.elim (fun i : Fin w => x (Sum.inr i))
              (shifted (fun i : Fin w => x (Sum.inr i))))) =
        (fun x : (PUnit ⊕ Fin w) → ZMod 2 =>
          fun i : Fin w => x (Sum.inr i) + shifted (fun j : Fin w => x (Sum.inr j)) i) := by
      funext x i
      rfl
    simpa using DenseMcsp.SC.congr h heq
  have hmasked : DenseMcsp.SC (fun x : (PUnit ⊕ Fin w) → ZMod 2 => fun i : Fin w =>
      x (Sum.inl PUnit.unit) *
        (x (Sum.inr i) + shifted (fun j => x (Sum.inr j)) i)) (2 * w) := by
    have h := (hctrl.pair hdiff).comp (DenseMcsp.SC.and_layer (I := Fin w))
    have heq :
        (fun x : (PUnit ⊕ Fin w) → ZMod 2 =>
          (fun z : (Fin w ⊕ Fin w) → ZMod 2 =>
            fun i : Fin w => z (Sum.inl i) * z (Sum.inr i))
            (Sum.elim (fun _ : Fin w => x (Sum.inl PUnit.unit))
              (fun i : Fin w => x (Sum.inr i) + shifted (fun j => x (Sum.inr j)) i))) =
        (fun x : (PUnit ⊕ Fin w) → ZMod 2 => fun i : Fin w =>
          x (Sum.inl PUnit.unit) *
            (x (Sum.inr i) + shifted (fun j => x (Sum.inr j)) i)) := by
      funext x i
      rfl
    exact (DenseMcsp.SC.congr h heq).mono (by simp [Fintype.card_fin]; omega)
  have hout : DenseMcsp.SC (fun x : (PUnit ⊕ Fin w) → ZMod 2 =>
      fun i : Fin w => x (Sum.inr i) +
        x (Sum.inl PUnit.unit) *
          (x (Sum.inr i) + shifted (fun j => x (Sum.inr j)) i)) (3 * w) := by
    have h := (hdata.pair hmasked).comp (DenseMcsp.SC.xor_layer (I := Fin w))
    have heq :
        (fun x : (PUnit ⊕ Fin w) → ZMod 2 =>
          (fun z : (Fin w ⊕ Fin w) → ZMod 2 =>
            fun i : Fin w => z (Sum.inl i) + z (Sum.inr i))
            (Sum.elim (fun i : Fin w => x (Sum.inr i))
              (fun i : Fin w => x (Sum.inl PUnit.unit) *
                (x (Sum.inr i) + shifted (fun j => x (Sum.inr j)) i)))) =
        (fun x : (PUnit ⊕ Fin w) → ZMod 2 => fun i : Fin w =>
          x (Sum.inr i) + x (Sum.inl PUnit.unit) *
            (x (Sum.inr i) + shifted (fun j => x (Sum.inr j)) i)) := by
      funext x i
      rfl
    exact (DenseMcsp.SC.congr h heq).mono (by simp [Fintype.card_fin]; omega)
  exact DenseMcsp.SC.congr hout (by
    funext x i
    rfl)

def rightStages {h w : Nat} (x : (Fin h ⊕ Fin w) → ZMod 2) :
    (k : Nat) → k ≤ h → Word w
  | 0, _ => fun i => x (Sum.inr i)
  | k + 1, hk =>
      let prev := rightStages x k (by omega)
      let control := x (Sum.inl ⟨k, by omega⟩)
      muxWord control prev (shiftRightBy prev (2 ^ k))

def leftStages {h w : Nat} (x : (Fin h ⊕ Fin w) → ZMod 2) :
    (k : Nat) → k ≤ h → Word w
  | 0, _ => fun i => x (Sum.inr i)
  | k + 1, hk =>
      let prev := leftStages x k (by omega)
      let control := x (Sum.inl ⟨k, by omega⟩)
      muxWord control prev (shiftLeftBy prev (2 ^ k))

def variableShiftRight {h w : Nat} (x : (Fin h ⊕ Fin w) → ZMod 2) : Word w :=
  rightStages x h le_rfl

def variableShiftLeft {h w : Nat} (x : (Fin h ⊕ Fin w) → ZMod 2) : Word w :=
  leftStages x h le_rfl

theorem rightStages_sc {h w k : Nat} (hk : k ≤ h) :
    DenseMcsp.SC (fun x : (Fin h ⊕ Fin w) → ZMod 2 => rightStages x k hk) (3 * w * k) := by
  induction k with
  | zero =>
      simpa [rightStages] using
        (DenseMcsp.SC.wire (fun i : Fin w => Sum.inr i) :
          DenseMcsp.SC (fun x : (Fin h ⊕ Fin w) → ZMod 2 => fun i : Fin w => x (Sum.inr i)) 0)
  | succ k ih =>
      have hk' : k ≤ h := by omega
      have hprev := ih hk'
      have hctrl : DenseMcsp.SC
          (fun x : (Fin h ⊕ Fin w) → ZMod 2 => fun j : Fin h => x (Sum.inl j)) 0 :=
        DenseMcsp.SC.wire Sum.inl
      have hpair := hprev.pair hctrl
      let inputMap : PUnit ⊕ Fin w → Fin w ⊕ Fin h := fun
        | Sum.inl _ => Sum.inr ⟨k, by omega⟩
        | Sum.inr i => Sum.inl i
      let shifted : Word w → Word w := fun z => shiftRightBy z (2 ^ k)
      have hshift : DenseMcsp.SC
          (fun x : (PUnit ⊕ Fin w) → ZMod 2 => shifted (fun i => x (Sum.inr i))) 0 := by
        have h := (shiftRightBy_sc (w := w) (2 ^ k)).reindex_in
          (fun i : Fin w => (Sum.inr i : PUnit ⊕ Fin w))
        exact DenseMcsp.SC.congr h (by funext x; rfl)
      have hstage := (muxStage_sc hshift).reindex_in inputMap
      have hcomp := hpair.comp hstage
      have heq :
          (fun x : (Fin h ⊕ Fin w) → ZMod 2 =>
            muxStage shifted
              (Sum.elim (rightStages x k hk') (fun j => x (Sum.inl j)) ∘ inputMap)) =
            (fun x => rightStages x (k + 1) hk) := by
        funext x i
        simp [muxStage, muxWord, inputMap, shifted, rightStages]
      have hresult := DenseMcsp.SC.congr hcomp heq
      simpa [Nat.mul_succ, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hresult

theorem leftStages_sc {h w k : Nat} (hk : k ≤ h) :
    DenseMcsp.SC (fun x : (Fin h ⊕ Fin w) → ZMod 2 => leftStages x k hk) (3 * w * k) := by
  induction k with
  | zero =>
      simpa [leftStages] using
        (DenseMcsp.SC.wire (fun i : Fin w => Sum.inr i) :
          DenseMcsp.SC (fun x : (Fin h ⊕ Fin w) → ZMod 2 => fun i : Fin w => x (Sum.inr i)) 0)
  | succ k ih =>
      have hk' : k ≤ h := by omega
      have hprev := ih hk'
      have hctrl : DenseMcsp.SC
          (fun x : (Fin h ⊕ Fin w) → ZMod 2 => fun j : Fin h => x (Sum.inl j)) 0 :=
        DenseMcsp.SC.wire Sum.inl
      have hpair := hprev.pair hctrl
      let inputMap : PUnit ⊕ Fin w → Fin w ⊕ Fin h := fun
        | Sum.inl _ => Sum.inr ⟨k, by omega⟩
        | Sum.inr i => Sum.inl i
      let shifted : Word w → Word w := fun z => shiftLeftBy z (2 ^ k)
      have hshift : DenseMcsp.SC
          (fun x : (PUnit ⊕ Fin w) → ZMod 2 => shifted (fun i => x (Sum.inr i))) 0 := by
        have h := (shiftLeftBy_sc (w := w) (2 ^ k)).reindex_in
          (fun i : Fin w => (Sum.inr i : PUnit ⊕ Fin w))
        exact DenseMcsp.SC.congr h (by funext x; rfl)
      have hstage := (muxStage_sc hshift).reindex_in inputMap
      have hcomp := hpair.comp hstage
      have heq :
          (fun x : (Fin h ⊕ Fin w) → ZMod 2 =>
            muxStage shifted
              (Sum.elim (leftStages x k hk') (fun j => x (Sum.inl j)) ∘ inputMap)) =
            (fun x => leftStages x (k + 1) hk) := by
        funext x i
        simp [muxStage, muxWord, inputMap, shifted, leftStages]
      have hresult := DenseMcsp.SC.congr hcomp heq
      simpa [Nat.mul_succ, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hresult

theorem variableShiftRight_sc {h w : Nat} :
    DenseMcsp.SC (fun x : (Fin h ⊕ Fin w) → ZMod 2 => variableShiftRight x) (3 * w * h) := by
  simpa [variableShiftRight] using rightStages_sc (h := h) (w := w) (k := h) le_rfl

theorem variableShiftLeft_sc {h w : Nat} :
    DenseMcsp.SC (fun x : (Fin h ⊕ Fin w) → ZMod 2 => variableShiftLeft x) (3 * w * h) := by
  simpa [variableShiftLeft] using leftStages_sc (h := h) (w := w) (k := h) le_rfl

/-- Barrel shifts with the usual `log₂(w)+1` bits for a saturating shift amount. -/
def wordShiftRight {w : Nat} :
    ((Fin (Nat.log2 w + 1) ⊕ Fin w) → ZMod 2) → Word w :=
  variableShiftRight

def wordShiftLeft {w : Nat} :
    ((Fin (Nat.log2 w + 1) ⊕ Fin w) → ZMod 2) → Word w :=
  variableShiftLeft

theorem wordShiftRight_sc {w : Nat} :
    DenseMcsp.SC (fun x : (Fin (Nat.log2 w + 1) ⊕ Fin w) → ZMod 2 => wordShiftRight x)
      (3 * w * (Nat.log2 w + 1)) := by
  simpa [wordShiftRight] using
    (variableShiftRight_sc (h := Nat.log2 w + 1) (w := w))

theorem wordShiftLeft_sc {w : Nat} :
    DenseMcsp.SC (fun x : (Fin (Nat.log2 w + 1) ⊕ Fin w) → ZMod 2 => wordShiftLeft x)
      (3 * w * (Nat.log2 w + 1)) := by
  simpa [wordShiftLeft] using
    (variableShiftLeft_sc (h := Nat.log2 w + 1) (w := w))

abbrev AddStepInput (k : Nat) := (Fin k ⊕ Unit) ⊕ (Unit ⊕ Unit)

def addStepA {k : Nat} (x : AddStepInput k → ZMod 2) : ZMod 2 :=
  x (Sum.inr (Sum.inl ()))

def addStepB {k : Nat} (x : AddStepInput k → ZMod 2) : ZMod 2 :=
  x (Sum.inr (Sum.inr ()))

def addStepCarry {k : Nat} (x : AddStepInput k → ZMod 2) : ZMod 2 :=
  x (Sum.inl (Sum.inr ()))

def addStepPropagate {k : Nat} (x : AddStepInput k → ZMod 2) : ZMod 2 :=
  addStepA x + addStepB x

def addStepFinish {k : Nat} (x : (AddStepInput k ⊕ Unit) → ZMod 2) :
    Fin (k + 1) ⊕ Unit → ZMod 2 := fun o =>
  let base : AddStepInput k → ZMod 2 := fun i => x (Sum.inl i)
  Sum.elim
    (fun i => Fin.lastCases
      (x (Sum.inr ()) + addStepCarry base)
      (fun j => base (Sum.inl (Sum.inl j))) i)
    (fun _ =>
      addStepA base * addStepB base + x (Sum.inr ()) * addStepCarry base) o

def addStep {k : Nat} (x : AddStepInput k → ZMod 2) : Fin (k + 1) ⊕ Unit → ZMod 2 :=
  addStepFinish (Sum.elim x (fun _ => addStepPropagate x))

theorem addStep_sc {k : Nat} :
    DenseMcsp.SC (fun x : AddStepInput k → ZMod 2 => addStep x) 5 := by
  let extInput := AddStepInput k ⊕ Unit
  let abIndex : Unit ⊕ Unit → AddStepInput k := fun
    | Sum.inl _ => Sum.inr (Sum.inl ())
    | Sum.inr _ => Sum.inr (Sum.inr ())
  have hprop : DenseMcsp.SC
      (fun x : AddStepInput k → ZMod 2 => fun _ : Unit => addStepPropagate x) 1 := by
    have h := (DenseMcsp.SC.xor_layer (I := Unit)).reindex_in abIndex
    simpa [addStepPropagate, addStepA, addStepB, abIndex] using h
  let sumIndex : Unit ⊕ Unit → extInput := fun
    | Sum.inl _ => Sum.inr ()
    | Sum.inr _ => Sum.inl (Sum.inl (Sum.inr ()))
  let genIndex : Unit ⊕ Unit → extInput := fun
    | Sum.inl _ => Sum.inl (Sum.inr (Sum.inl ()))
    | Sum.inr _ => Sum.inl (Sum.inr (Sum.inr ()))
  let pcIndex : Unit ⊕ Unit → extInput := fun
    | Sum.inl _ => Sum.inr ()
    | Sum.inr _ => Sum.inl (Sum.inl (Sum.inr ()))
  have hsum : DenseMcsp.SC
      (fun x : extInput → ZMod 2 => fun _ : Unit =>
        x (Sum.inr ()) + x (Sum.inl (Sum.inl (Sum.inr ())))) 1 := by
    have h := (DenseMcsp.SC.xor_layer (I := Unit)).reindex_in sumIndex
    simpa [sumIndex] using h
  have hgen : DenseMcsp.SC
      (fun x : extInput → ZMod 2 => fun _ : Unit =>
        x (Sum.inl (Sum.inr (Sum.inl ()))) *
          x (Sum.inl (Sum.inr (Sum.inr ())))) 1 := by
    have h := (DenseMcsp.SC.and_layer (I := Unit)).reindex_in genIndex
    simpa [genIndex] using h
  have hpc : DenseMcsp.SC
      (fun x : extInput → ZMod 2 => fun _ : Unit =>
        x (Sum.inr ()) * x (Sum.inl (Sum.inl (Sum.inr ())))) 1 := by
    have h := (DenseMcsp.SC.and_layer (I := Unit)).reindex_in pcIndex
    simpa [pcIndex] using h
  have hcarry : DenseMcsp.SC
      (fun x : extInput → ZMod 2 => fun _ : Unit =>
        x (Sum.inl (Sum.inr (Sum.inl ()))) *
            x (Sum.inl (Sum.inr (Sum.inr ()))) +
          x (Sum.inr ()) * x (Sum.inl (Sum.inl (Sum.inr ())))) 3 := by
    have h := (hgen.pair hpc).comp (DenseMcsp.SC.xor_layer (I := Unit))
    have heq :
        (fun x : extInput → ZMod 2 =>
          (fun z : (Unit ⊕ Unit) → ZMod 2 =>
          fun _ : Unit => z (Sum.inl ()) + z (Sum.inr ()))
            (Sum.elim (fun _ : Unit =>
              x (Sum.inl (Sum.inr (Sum.inl ()))) *
                x (Sum.inl (Sum.inr (Sum.inr ()))))
              (fun _ : Unit =>
                x (Sum.inr ()) * x (Sum.inl (Sum.inl (Sum.inr ())))))) =
        (fun x : extInput → ZMod 2 => fun _ : Unit =>
          x (Sum.inl (Sum.inr (Sum.inl ()))) *
              x (Sum.inl (Sum.inr (Sum.inr ()))) +
            x (Sum.inr ()) * x (Sum.inl (Sum.inl (Sum.inr ())))) := by
      funext x i
      rfl
    simpa using DenseMcsp.SC.congr h heq
  let prefixIndex : Fin k → extInput := fun i => Sum.inl (Sum.inl (Sum.inl i))
  have hprefix : DenseMcsp.SC
      (fun x : extInput → ZMod 2 => fun i : Fin k => x (prefixIndex i)) 0 :=
    DenseMcsp.SC.wire prefixIndex
  have hscalars := hsum.pair hcarry
  have houtPair := hprefix.pair hscalars
  let outIndex : Fin (k + 1) ⊕ Unit → Fin k ⊕ (Unit ⊕ Unit) := fun
    | Sum.inl i => Fin.lastCases (Sum.inr (Sum.inl ()))
        (fun j => Sum.inl j) i
    | Sum.inr _ => Sum.inr (Sum.inr ())
  let sumFun : (extInput → ZMod 2) → Unit → ZMod 2 := fun x _ =>
    x (Sum.inr ()) + x (Sum.inl (Sum.inl (Sum.inr ())))
  let carryFun : (extInput → ZMod 2) → Unit → ZMod 2 := fun x _ =>
    x (Sum.inl (Sum.inr (Sum.inl ()))) *
        x (Sum.inl (Sum.inr (Sum.inr ()))) +
      x (Sum.inr ()) * x (Sum.inl (Sum.inl (Sum.inr ())))
  let finishFun : (extInput → ZMod 2) → (Fin (k + 1) ⊕ Unit) → ZMod 2 :=
    fun x o =>
        Sum.elim (fun i : Fin k => x (prefixIndex i))
          (fun p : Unit ⊕ Unit => Sum.elim (sumFun x) (carryFun x) p) (outIndex o)
  have hfinishRaw : DenseMcsp.SC finishFun 4 := by
    simpa [finishFun] using houtPair.reindex_out outIndex
  have heqFinish : finishFun = (fun x => addStepFinish x) := by
    funext x o
    cases o with
    | inl i =>
        induction i using Fin.lastCases with
        | last => simp [finishFun, outIndex, addStepFinish, sumFun, carryFun, addStepA,
            addStepB, addStepCarry, prefixIndex]
        | cast i => simp [finishFun, outIndex, addStepFinish, sumFun, carryFun, addStepA,
            addStepB, addStepCarry, prefixIndex]
    | inr i =>
        cases i
        simp [finishFun, outIndex, addStepFinish, sumFun, carryFun, addStepA, addStepB,
          addStepCarry, prefixIndex]
  have hfinish := DenseMcsp.SC.congr hfinishRaw heqFinish
  have hpropExt : DenseMcsp.SC
      (fun x : AddStepInput k → ZMod 2 => Sum.elim x (fun _ : Unit => addStepPropagate x)) 1 := by
    have h := (DenseMcsp.SC.wire id).pair hprop
    simpa using h
  have hcomp := hpropExt.comp hfinish
  have heq :
      (fun x : AddStepInput k → ZMod 2 => addStepFinish (Sum.elim x
        (fun _ => addStepPropagate x))) =
        (fun x => addStep x) := by
    funext x o
    rfl
  have hstep := DenseMcsp.SC.congr hcomp heq
  simpa [addStep] using hstep

def addStages {w : Nat} (carryIn : ZMod 2) (x : (Fin w ⊕ Fin w) → ZMod 2) :
    (k : Nat) → k ≤ w → (Fin k ⊕ Unit) → ZMod 2
  | 0, _ => fun o => Sum.elim (fun i => Fin.elim0 i) (fun _ => carryIn) o
  | k + 1, hk =>
      let prev := addStages carryIn x k (by omega)
      addStep (fun i =>
        Sum.elim prev
          (fun ab => Sum.elim
            (fun _ => x (Sum.inl ⟨k, by omega⟩))
            (fun _ => x (Sum.inr ⟨k, by omega⟩)) ab) i)

theorem addStages_sc {w : Nat} (carryIn : ZMod 2) :
    ∀ k (hk : k ≤ w),
      DenseMcsp.SC
        (fun x : (Fin w ⊕ Fin w) → ZMod 2 => addStages carryIn x k hk) (5 * k) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simpa [addStages] using
        (constantSC (fun o : Fin 0 ⊕ Unit =>
          Sum.elim (fun i => Fin.elim0 i) (fun _ => carryIn) o) :
          DenseMcsp.SC
            (fun _ : (Fin w ⊕ Fin w) → ZMod 2 =>
              fun o : Fin 0 ⊕ Unit =>
                Sum.elim (fun i => Fin.elim0 i) (fun _ => carryIn) o) 0)
  | succ k ih =>
      intro hk
      have hklt : k < w := by omega
      have hprev := ih (by omega)
      have hA : DenseMcsp.SC
          (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun _ : Unit =>
            x (Sum.inl ⟨k, hklt⟩)) 0 :=
        DenseMcsp.SC.wire (fun _ : Unit => (Sum.inl ⟨k, hklt⟩ : Fin w ⊕ Fin w))
      have hB : DenseMcsp.SC
          (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun _ : Unit =>
            x (Sum.inr ⟨k, hklt⟩)) 0 :=
        DenseMcsp.SC.wire (fun _ : Unit => (Sum.inr ⟨k, hklt⟩ : Fin w ⊕ Fin w))
      let index : AddStepInput k → ((Fin k ⊕ Unit) ⊕ Unit) ⊕ Unit := fun
        | Sum.inl state => Sum.inl (Sum.inl state)
        | Sum.inr (Sum.inl _) => Sum.inl (Sum.inr ())
        | Sum.inr (Sum.inr _) => Sum.inr ()
      have hin := ((hprev.pair hA).pair hB).reindex_out index
      have heq :
          (fun x => addStep (fun i =>
            Sum.elim
              (Sum.elim (addStages carryIn x k (by omega))
                (fun _ => x (Sum.inl ⟨k, hklt⟩)))
              (fun _ => x (Sum.inr ⟨k, hklt⟩)) (index i))) =
          (fun x => addStages carryIn x (k + 1) hk) := by
        funext x o
        cases o with
        | inl i =>
            induction i using Fin.lastCases with
            | last => simp [addStages, index, addStep, addStepFinish, addStepPropagate,
                addStepA, addStepB, addStepCarry]
            | cast i => simp [addStages, index, addStep, addStepFinish, addStepPropagate,
                addStepA, addStepB, addStepCarry]
        | inr i =>
            cases i
            simp [addStages, index, addStep, addStepFinish, addStepPropagate,
              addStepA, addStepB, addStepCarry]
      have hstep := DenseMcsp.SC.congr (hin.comp addStep_sc) heq
      simpa [Nat.mul_succ, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hstep

/-- Ripple-carry addition, retaining only the low `w` bits. -/
def addWithCarry {w : Nat} (carryIn : ZMod 2) (x : (Fin w ⊕ Fin w) → ZMod 2) :
    Word w := fun i => addStages carryIn x w le_rfl (Sum.inl i)

def addWord {w : Nat} (x : (Fin w ⊕ Fin w) → ZMod 2) : Word w :=
  addWithCarry 0 x

theorem addWithCarry_sc {w : Nat} (carryIn : ZMod 2) :
    DenseMcsp.SC (fun x : (Fin w ⊕ Fin w) → ZMod 2 => addWithCarry carryIn x) (5 * w) := by
  have h := (addStages_sc (w := w) carryIn w le_rfl).reindex_out Sum.inl
  exact DenseMcsp.SC.congr h (by funext x; rfl)

theorem addWord_sc {w : Nat} :
    DenseMcsp.SC (fun x : (Fin w ⊕ Fin w) → ZMod 2 => addWord x) (5 * w) := by
  simpa [addWord] using addWithCarry_sc (w := w) 0

/-- Two's-complement subtraction on `w`-bit words. -/
def subWord {w : Nat} (x : (Fin w ⊕ Fin w) → ZMod 2) : Word w :=
  addWithCarry 1 (fun i =>
    Sum.elim (fun j => x (Sum.inl j)) (fun j => x (Sum.inr j) + 1) i)

theorem subWord_sc {w : Nat} :
    DenseMcsp.SC (fun x : (Fin w ⊕ Fin w) → ZMod 2 => subWord x) (6 * w) := by
  have hA : DenseMcsp.SC
      (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun i : Fin w => x (Sum.inl i)) 0 :=
    DenseMcsp.SC.wire Sum.inl
  have hB : DenseMcsp.SC
      (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun i : Fin w => x (Sum.inr i)) 0 :=
    DenseMcsp.SC.wire Sum.inr
  have hone : DenseMcsp.SC
      (fun _ : (Fin w ⊕ Fin w) → ZMod 2 => fun _ : Fin w => (1 : ZMod 2)) 0 :=
    constantSC (fun _ : Fin w => (1 : ZMod 2))
  have hnot : DenseMcsp.SC
      (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun i : Fin w => x (Sum.inr i) + 1) w := by
    have h := (hB.pair hone).comp (DenseMcsp.SC.xor_layer (I := Fin w))
    have heq :
        (fun x : (Fin w ⊕ Fin w) → ZMod 2 =>
          (fun z : (Fin w ⊕ Fin w) → ZMod 2 =>
            fun i : Fin w => z (Sum.inl i) + z (Sum.inr i))
            (Sum.elim (fun i => x (Sum.inr i)) (fun _ => 1))) =
        (fun x : (Fin w ⊕ Fin w) → ZMod 2 => fun i => x (Sum.inr i) + 1) := by
      funext x i
      rfl
    simpa [Fintype.card_fin] using DenseMcsp.SC.congr h heq
  have hprep : DenseMcsp.SC
      (fun x : (Fin w ⊕ Fin w) → ZMod 2 =>
        Sum.elim (fun j => x (Sum.inl j)) (fun j => x (Sum.inr j) + 1)) w := by
    have h := hA.pair hnot
    simpa using DenseMcsp.SC.congr h (by funext x i; rfl)
  have h := hprep.comp (addWithCarry_sc (w := w) 1)
  have h' : DenseMcsp.SC
      (fun x : (Fin w ⊕ Fin w) → ZMod 2 => addWithCarry 1
        (fun i => Sum.elim (fun j => x (Sum.inl j)) (fun j => x (Sum.inr j) + 1) i))
      (w + 5 * w) := DenseMcsp.SC.congr h (by funext x; rfl)
  have hcost : w + 5 * w = 6 * w := by omega
  rw [hcost] at h'
  exact DenseMcsp.SC.congr h' (by funext x; rfl)

/-- Compare unsigned words represented by `Fin (2^w)` using their ready little-endian bits. -/
theorem compareWords_build {n w : Nat} {A : Set (Table n)}
    (x y : Bits n → Fin (2 ^ w))
    (hx : Wires.Ready A (Compare.bits w ∘ x))
    (hy : Wires.Ready A (Compare.bits w ∘ y)) :
    Build A (fun b => decide (x b ≤ y b)) (4 * w) := by
  exact Compare.Available.le (Compare.available_bits w) hx hy

theorem compareWords_withTie_build {n w a : Nat} {A : Set (Table n)}
    (x y : Bits n → Nat) (z : Table n)
    (hw : ∀ b, x b < 2 ^ w ∧ y b < 2 ^ w)
    (hx : ∀ i < w, (fun b => (x b).testBit i) ∈ A)
    (hy : ∀ i < w, (fun b => (y b).testBit i) ∈ A)
    (hz : Build A z a) :
    Build A (fun b => Compare.decideWith (x b) (y b) (z b)) (a + 4 * w) :=
  Compare.word_build (h := w) x y z hw hx hy hz

end SuperlinearMcsp.WordOps
