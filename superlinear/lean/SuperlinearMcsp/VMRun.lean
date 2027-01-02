/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VMExecute
import SuperlinearMcsp.LoaderLoop

/-!
# Big-step semantics and parity execution weight for the virtual machine
-/

set_option autoImplicit false

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory Block
open scoped Classical

namespace VM

def run : Block 32 := repeatWhile 2 step

inductive Sem {a : ℕ} (ro : Data a) : Data a → Word a → ℕ → ZMod 2 → Prop where
  | halt (s : Data a) : Sem ro s 0 0 1
  | det {s pc l T v} : At ro pc l → l.op ≠ .reject → l.op ≠ .draw →
      Sem ro (l.toAction.update ro s) (l.next s) T v → Sem ro s pc (T + 1) v
  | rej {s pc l T} : At ro pc l → l.op = .reject → Sem ro s pc (T + 1) 0
  | draw {s pc l T} {f : Word a → ZMod 2} : At ro pc l → l.op = .draw →
      (∀ w : Word a, Sem ro (Function.update s l.dst w) (l.next s) T (f w)) →
      Sem ro s pc (T + 1) (∑ w : Word a, f w)
  | mono {s pc T T' v} : Sem ro s pc T v → T ≤ T' → Sem ro s pc T' v

theorem run_weight {a : ℕ} {ro s : Data a} {pc : Word a} {x : Store 32 a} {T : ℕ} {v : ZMod 2}
    (ha : 4 ≤ a) (hx : StateAt ro s pc x) (h : Sem ro s pc T v) :
    run.Weight x ((stepTicks + 1) * T + 1) v := by
  induction h generalizing x with
  | halt _ =>
    exact Block.weight_stop step hx.cursor
  | det hi hrej hdraw _ ih =>
    obtain ⟨y, hy, hst⟩ := step_det ha hx hi hrej hdraw
    exact (Block.weight_again (by rw [hx.cursor]; exact hi.1) hy (ih hst)).mono
      (by rw [Nat.mul_succ]; omega)
  | rej hi hrej =>
    rw [Nat.mul_succ, show ∀ a b : ℕ, b + (a + 1) + 1 = a + (b + 1) + 1 from fun a b ↦ by omega]
    exact Block.weight_many (by rw [hx.cursor]; exact hi.1) (step_reject ha hx hi hrej)
      (fun _ ↦ (0 : ZMod 2)) (by simp)
  | draw hi hdraw hsem ih =>
    rename_i l T' f
    obtain ⟨g, hruns, hst⟩ := step_draw ha hx hi hdraw
    have g_inj : Function.Injective g := by
      intro w₁ w₂ hg
      have h1 := (hst w₁).upperBank l.dst
      have h2 := (hst w₂).upperBank l.dst
      rw [hg] at h1
      rw [Function.update_self] at h1 h2
      exact h1.symm.trans h2
    let val : Store 32 a → ZMod 2 := fun y ↦ if h : ∃ w, g w = y then f h.choose else 0
    have hval : ∀ w : Word a, val (g w) = f w := by
      intro w
      have hex : ∃ u, g u = g w := ⟨w, rfl⟩
      simp only [val, dite_eq_left hex]
      exact congrArg f (g_inj hex.choose_spec)
    have hsum : (((List.finRange (2 ^ a)).map g).map val).sum = ∑ w : Word a, f w := by
      rw [List.map_map]
      have hcongr : (List.finRange (2 ^ a)).map (val ∘ g) = (List.finRange (2 ^ a)).map f :=
        List.map_congr_left (fun w _ ↦ hval w)
      rw [hcongr, ← Fin.sum_univ_def]
    have hw := Block.weight_many (m := (stepTicks + 1) * T' + 1)
      (by rw [hx.cursor]; exact hi.1) hruns val (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
        rw [hval w]
        exact ih w (hst w))
    rw [hsum] at hw
    exact hw.mono (by rw [Nat.mul_succ]; omega)
  | mono _ hle ih =>
    exact (ih hx).mono (Nat.add_le_add_right (Nat.mul_le_mul_left (stepTicks + 1) hle) 1)

def initVM : Block 32 := copyReg 2 9
def machine : Block 32 := (Loader.loadPrefix.thenDo initVM).thenDo run

def vmMore (a : ℕ) (entry : Word a) : Regs 32 a := fun i ↦
  if i = 9 then entry else if i = 10 then wordOfNat a 1 else if i = 11 then wordOfNat a (half a) else if i = 12 then wordOfNat a (half a - 1) else 0

def initialRegs (a base n : ℕ) (entry : Word a) : Regs 32 a := Loader.controls a base n (vmMore a entry)

def loadedRO (a base : ℕ) (D : WordRead.Bits) (xs : List ℕ) : Data a := fun i ↦
  if h : base ≤ i.val ∧ i.val < base + xs.length then wordOfNat a (xs[i.val - base]'(by omega)) else wordOfNat a (Initialization.startMem D i.val)

theorem machine_weight {a base T : ℕ} {D : WordRead.Bits} {xs : List ℕ}
    {entry : Word a} {v : ZMod 2}
    (ha : 4 ≤ a) (hf : Loader.Fits a base D xs) (hlow : base + xs.length ≤ half a)
    (hsem : Sem (loadedRO a base D xs) (fun _ ↦ 0) entry T v) :
    machine.Weight ⟨initialRegs a base xs.length entry, Initialization.startMem D⟩
      (Loader.cost a xs.length + (stepTicks + 1) * T + 2) v := by
  obtain ⟨z, hz, hr⟩ := Loader.load_prefix hf (vmMore a entry)
  let x₀ : Store 32 a := ⟨initialRegs a base xs.length entry, Initialization.startMem D⟩
  let y := z.put 2 (z.regs 9)
  have hcomp : (Loader.loadPrefix.thenDo initVM).Computes x₀ (Loader.cost a xs.length + 1) y :=
    hz.thenCompute (copyReg_eq 2 9 z)
  have hfix : ∀ i : Fin 32, i.val < 2 ∨ 8 ≤ i.val → i ≠ 2 → y.regs i = x₀.regs i := by
    intro i hi hne
    dsimp only [y]
    rw [put_ne _ _ hne, hr.fixed i hi]
    rfl
  have hy_state : StateAt (loadedRO a base D xs) (fun _ ↦ 0) entry y := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      by_cases h : base ≤ i.val ∧ i.val < base + xs.length
      · simp only [loadedRO, dite_eq_left h, y, put_mem]
        have hw := hr.written (i.val - base) (by omega) (Nat.zero_le _)
        rw [Nat.add_sub_cancel' h.1] at hw
        rw [hw]
      · simp only [loadedRO, dite_eq_right h, y, put_mem]
        rw [hr.untouched i.val (by omega)]
    · intro i
      have hu : base + xs.length ≤ half a + i.val := by omega
      have hmem := hr.untouched (half a + i.val) (Or.inr hu)
      have hd : D.length ≤ half a + i.val := by
        have := hf.short
        omega
      dsimp only [y]
      rw [put_mem, hmem, Initialization.startMem, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hd]
      exact word_zero a
    · exact hfix 0 (by decide) (by decide)
    · exact hfix 10 (by decide) (by decide)
    · exact hfix 11 (by decide) (by decide)
    · exact hfix 12 (by decide) (by decide)
    · dsimp only [y]
      rw [put_eq, hr.fixed 9 (by decide)]
      rfl
  exact (hcomp.weight (run_weight ha hy_state hsem)).mono (by omega)

end VM

end SuperlinearMcsp.WordBlock
