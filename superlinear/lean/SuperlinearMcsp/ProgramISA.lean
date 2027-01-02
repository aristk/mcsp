/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ChoiceTape
import SuperlinearMcsp.ScheduledRam
import SuperlinearMcsp.Codec
import SuperlinearMcsp.AddPrepares

/-!
# A fixed-control word RAM instruction set

The program counter and every register are fixed-width words. The finite
instruction table is independent of the current RAM contents. Each instruction
emits at most one memory operation, and the nondeterministic instruction uses
exactly one word guess.
-/

namespace SuperlinearMcsp.ProgramISA

noncomputable section

open Execution ChoiceTape
open Memory

variable {r c a : ℕ}

abbrev Word (a : ℕ) := Fin (2 ^ a)
abbrev Regs (r a : ℕ) := Fin r → Word a

/-- A fixed-size machine configuration. -/
structure Config (r c a : ℕ) where
  pc : Fin (2 ^ c)
  regs : Regs r a

inductive BitOp where
  | xor
  | and
  | or
  deriving DecidableEq, Repr

inductive ShiftDir where
  | left
  | right
  deriving DecidableEq, Repr

inductive Instruction (r c a : ℕ) where
  | halt (accept : Bool)
  | jump (target : Fin (2 ^ c))
  | branchZero (src : Fin r) (zeroTarget nonzeroTarget : Fin (2 ^ c))
  | guess (dst : Fin r) (target : Fin (2 ^ c))
  | move (dst src : Fin r) (target : Fin (2 ^ c))
  | bitwise (op : BitOp) (dst lhs rhs : Fin r) (target : Fin (2 ^ c))
  | complement (dst src : Fin r) (target : Fin (2 ^ c))
  | add (dst lhs rhs : Fin r) (target : Fin (2 ^ c))
  | sub (dst lhs rhs : Fin r) (target : Fin (2 ^ c))
  | shift (dir : ShiftDir) (dst src amount : Fin r) (target : Fin (2 ^ c))
  | selectBit (dst test whenClear whenSet : Fin r) (target : Fin (2 ^ c))
  | selectZero (dst test whenZero whenNonzero : Fin r) (target : Fin (2 ^ c))
  | load (dst address : Fin r) (target : Fin (2 ^ c))
  | store (address value : Fin r) (target : Fin (2 ^ c))
  deriving DecidableEq, Repr

/-- A finite read-only instruction table, with a distinguished entry point. -/
structure Program (r c a : ℕ) where
  start : Fin (2 ^ c)
  instruction : Fin (2 ^ c) → Instruction r c a

def Config.setPC (x : Config r c a) (pc : Fin (2 ^ c)) : Config r c a :=
  ⟨pc, x.regs⟩

def Config.setReg (x : Config r c a) (dst : Fin r) (value : Word a) : Config r c a :=
  ⟨x.pc, Function.update x.regs dst value⟩

def Config.write (x : Config r c a) (dst : Fin r) (value : Word a)
    (pc : Fin (2 ^ c)) : Config r c a :=
  (x.setReg dst value).setPC pc

def zeroConfig (r c a : ℕ) : Config r c a :=
  ⟨0, fun _ ↦ 0⟩

def wordOfNat (a n : ℕ) : Word a :=
  ⟨n % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩

def bitwise (a : ℕ) (op : BitOp) (x y : Word a) : Word a :=
  wordOfNat a <| match op with
    | .xor => x.val ^^^ y.val
    | .and => x.val &&& y.val
    | .or => x.val ||| y.val

def complement (a : ℕ) (x : Word a) : Word a :=
  wordOfNat a (x.val ^^^ (2 ^ a - 1))

def add (a : ℕ) (x y : Word a) : Word a := wordOfNat a (x.val + y.val)

def fromWordBits (a : ℕ) (bits : WordOps.Word a) : Word a :=
  (ParityCost.asBits a).symm ((ParityCost.bitEquiv a).symm bits)

theorem fromWordBits_testBit (a : ℕ) (bits : WordOps.Word a) (i : Fin a) :
    (fromWordBits a bits).val.testBit i.val = Research.WireBuild.bit (bits i) := by
  calc
    (fromWordBits a bits).val.testBit i.val = ParityCost.asBits a (fromWordBits a bits) i :=
      (ParityCost.asBits_at (fromWordBits a bits) i).symm
    _ = ((ParityCost.bitEquiv a).symm bits) i := by simp [fromWordBits]
    _ = Research.WireBuild.bit (bits i) := rfl

def sub (a : ℕ) (x y : Word a) : Word a :=
  fromWordBits a (WordOps.subWord
    (WordOps.pairInput (BitVec.ofFin x) (BitVec.ofFin y)))

def shift (a : ℕ) (dir : ShiftDir) (x amount : Word a) : Word a :=
  match dir with
  | .left => wordOfNat a (x.val * 2 ^ amount.val)
  | .right => wordOfNat a (x.val / 2 ^ amount.val)

def selected (x : Config r c a) (test whenZero whenNonzero : Fin r) : Word a :=
  if x.regs test = 0 then x.regs whenZero else x.regs whenNonzero

def selectedBit (x : Config r c a) (test whenClear whenSet : Fin r) : Word a :=
  if (x.regs test).val.testBit 0 then x.regs whenSet else x.regs whenClear

/-- Interpret a fixed table entry as one `ChoiceTape` instruction. -/
def compileInstruction (ins : Instruction r c a) (x : Config r c a) :
    ChoiceTape.Instruction (Config r c a) :=
  match ins with
  | .halt accept => .ordinary (.internal (.halt accept))
  | .jump target => .ordinary (.internal (.live (x.setPC target)))
  | .branchZero src zeroTarget nonzeroTarget =>
      .ordinary (.internal (.live (x.setPC (if x.regs src = 0 then zeroTarget else nonzeroTarget))))
  | .guess dst target =>
      .guess (fun n ↦ .live (x.write dst (wordOfNat a n) target))
  | .move dst src target =>
      .ordinary (.internal (.live (x.write dst (x.regs src) target)))
  | .bitwise op dst lhs rhs target =>
      .ordinary (.internal (.live (x.write dst (bitwise a op (x.regs lhs) (x.regs rhs)) target)))
  | .complement dst src target =>
      .ordinary (.internal (.live (x.write dst (complement a (x.regs src)) target)))
  | .add dst lhs rhs target =>
      .ordinary (.internal (.live (x.write dst (add a (x.regs lhs) (x.regs rhs)) target)))
  | .sub dst lhs rhs target =>
      .ordinary (.internal (.live (x.write dst (sub a (x.regs lhs) (x.regs rhs)) target)))
  | .shift dir dst src amount target =>
      .ordinary (.internal (.live (x.write dst (shift a dir (x.regs src) (x.regs amount)) target)))
  | .selectBit dst test whenClear whenSet target =>
      .ordinary (.internal (.live (x.write dst (selectedBit x test whenClear whenSet) target)))
  | .selectZero dst test whenZero whenNonzero target =>
      .ordinary (.internal (.live (x.write dst (selected x test whenZero whenNonzero) target)))
  | .load dst address target =>
      .ordinary (.load (x.regs address).val
        (fun value ↦ .live (x.write dst (wordOfNat a value) target)))
  | .store address value target =>
      .ordinary (.store (x.regs address).val (x.regs value).val (.live (x.setPC target)))

/-- The `Code` consumed by the path semantics and the scheduled RAM. -/
def code (p : Program r c a) : Code (Config r c a) :=
  fun x ↦ compileInstruction (p.instruction x.pc) x

def startState (p : Program r c a) : State (Config r c a) :=
  .live ⟨p.start, fun _ ↦ 0⟩

/-- High-level accepting-path count for the fixed-control ISA. -/
def evalPaths (p : Program r c a) (W : ℕ) :
    ℕ → State (Config r c a) → Mem → ℕ
  | _, .halt accepted, _ => accepted.toNat
  | 0, .live _, _ => 0
  | n + 1, .live x, m =>
      match p.instruction x.pc with
      | .halt accepted => accepted.toNat
      | .jump target => evalPaths p W n (.live (x.setPC target)) m
      | .branchZero src zeroTarget nonzeroTarget =>
          evalPaths p W n
            (.live (x.setPC (if x.regs src = 0 then zeroTarget else nonzeroTarget))) m
      | .guess dst target =>
          ((List.range W).map fun value ↦
            evalPaths p W n (.live (x.write dst (wordOfNat a value) target)) m).sum
      | .move dst src target =>
          evalPaths p W n (.live (x.write dst (x.regs src) target)) m
      | .bitwise op dst lhs rhs target =>
          evalPaths p W n (.live (x.write dst
            (bitwise a op (x.regs lhs) (x.regs rhs)) target)) m
      | .complement dst src target =>
          evalPaths p W n (.live (x.write dst (complement a (x.regs src)) target)) m
      | .add dst lhs rhs target =>
          evalPaths p W n (.live (x.write dst (add a (x.regs lhs) (x.regs rhs)) target)) m
      | .sub dst lhs rhs target =>
          evalPaths p W n (.live (x.write dst (sub a (x.regs lhs) (x.regs rhs)) target)) m
      | .shift dir dst src amount target =>
          evalPaths p W n (.live (x.write dst
            (shift a dir (x.regs src) (x.regs amount)) target)) m
      | .selectBit dst test whenClear whenSet target =>
          evalPaths p W n (.live (x.write dst
            (selectedBit x test whenClear whenSet) target)) m
      | .selectZero dst test whenZero whenNonzero target =>
          evalPaths p W n (.live (x.write dst (selected x test whenZero whenNonzero) target)) m
      | .load dst address target =>
          evalPaths p W n (.live (x.write dst (wordOfNat a (m (x.regs address).val)) target)) m
      | .store address value target =>
          evalPaths p W n (.live (x.setPC target))
            (fun i ↦ if i = (x.regs address).val then (x.regs value).val else m i)

/-- The explicit ISA semantics agrees exactly with the general nondeterministic
RAM path counter used by the verifier. -/
theorem evalPaths_eq_runPaths (p : Program r c a) (W n : ℕ)
    (s : State (Config r c a)) (m : Mem) :
    evalPaths p W n s m = ChoiceTape.runPaths (code p) W n s m := by
  induction n generalizing s m with
  | zero => cases s <;> rfl
  | succ n ih =>
      cases s with
      | halt accepted => rfl
      | live x =>
          cases h : p.instruction x.pc <;>
            simp [evalPaths, ChoiceTape.runPaths, code, h, compileInstruction, ih]

theorem compile_halt (x : Config r c a) (accept : Bool) :
    compileInstruction (.halt (r := r) (c := c) (a := a) accept) x =
      .ordinary (.internal (.halt accept)) := rfl

theorem compile_guess (x : Config r c a) (dst : Fin r) (target : Fin (2 ^ c)) :
    compileInstruction (.guess (r := r) (c := c) (a := a) dst target) x =
      .guess (fun n ↦ .live (x.write dst (wordOfNat a n) target)) := rfl

theorem compile_load (x : Config r c a) (dst address : Fin r)
    (target : Fin (2 ^ c)) :
    compileInstruction (.load (r := r) (c := c) (a := a) dst address target) x =
      .ordinary (.load (x.regs address).val
        (fun value ↦ .live (x.write dst (wordOfNat a value) target))) := rfl

theorem compile_store (x : Config r c a) (address value : Fin r)
    (target : Fin (2 ^ c)) :
    compileInstruction (.store (r := r) (c := c) (a := a) address value target) x =
      .ordinary (.store (x.regs address).val (x.regs value).val (.live (x.setPC target))) := rfl

end
end SuperlinearMcsp.ProgramISA
