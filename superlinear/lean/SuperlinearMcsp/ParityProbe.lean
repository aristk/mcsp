/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.CircuitCalls
import SuperlinearMcsp.FactorParity

/-!
# Parity tests as inputs to the sparse reduction

A probe charges the auxiliary bits and binary gates. The two primary
strings are supplied by the calling row, whose budget counts them
in the additive term. The score is a sum over all auxiliary settings.
-/

noncomputable section

namespace SuperlinearMcsp

open Research.B2

structure ParityProbe (n : ℕ) where
  guesses : ℕ
  circuit : Circuit (n+n+guesses)

namespace ParityProbe

open Research.WireBuild Wires Splice Records Neighbors Finset
open scoped Classical

variable {n k w : ℕ}

def cost (p : ParityProbe n) := p.guesses+p.circuit.cost

def score (p : ParityProbe n) (x : Fin (n+n) → Bool) : ZMod 2 :=
  ∑ z : Fin p.guesses → Bool, TestField.value (p.circuit.eval (Fin.append x z))

theorem as_run (p : ParityProbe n) (x : Fin (n+n) → Bool) :
    p.score x = TestField.value (Enumeration.run _ _ p.circuit (List.ofFn x)) := by
  rw [← FactorNet.run _ _ List.length_ofFn,FactorNet.test_eval]
  have he : ParityCost.prefixBits _ (List.ofFn x) = x := by
    funext j
    simp [ParityCost.prefixBits,List.getD_eq_getElem?_getD]
  rw [he]
  rfl

def accepted (p : ParityProbe n) :=
  univ.filter fun x ↦ p.score x ≠ 0

def Admits (k w : ℕ) (p : ParityProbe (k*w)) :=
  (∀ x, Filler.Permuted k w x → p.score x = 1) ∧
  p.accepted.card ≤ 2 ^ (k*w + k*w / 2^264)

def weight (p : ParityProbe n) (z : Pair (Fin n)) := p.score (BinaryRelation.join z)

def pairs (p : ParityProbe n) := univ.filter fun z ↦ p.weight z ≠ 0

theorem supported (p : ParityProbe n) : Supported p.pairs p.weight :=
  fun _ h ↦ mem_filter.mpr ⟨mem_univ _,h⟩

variable {p : ParityProbe (k*w)}

theorem normalized (h : Admits k w p) :
    Normalized (BinaryRelation.layout k w) p.weight :=
  fun _ hp _ hz ↦ h.1 _ (BinaryRelation.permuted hp hz)

theorem contains (h : Admits k w p) : Contains (BinaryRelation.layout k w) p.pairs := by
  intro u hu z hz
  exact p.supported z ((normalized h u hu z hz).trans_ne one_ne_zero)

set_option exponentiation.threshold 300

theorem size_upper (h : Admits k w p) :
    p.pairs.card ≤ 2^(k*w)*2^allowance (k*w) := by
  have hs : p.pairs.image BinaryRelation.join ⊆ p.accepted := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  rw [← pow_add, ← card_image_of_injective _ BinaryRelation.join_injective]
  exact (card_le_card hs).trans h.2

variable {m a : ℕ} {A : Set (Table n)} {x : Env n → Pair (Fin m)}

theorem copy (p : ParityProbe m) (h : PairCost A x a) {z : Env n → Fin p.guesses → Bool}
    (hz : ParityCost.WiresFor A z) :
    Build A (fun v ↦ p.circuit.eval (Fin.append (BinaryRelation.join (x v)) (z v)))
      (a+(a+p.circuit.cost)) := by
  apply h.l.use
  intro B hB hl
  apply (h.r.more hB).use
  intro C hC hr
  apply copy_circuit p.circuit (fun v ↦ Fin.append (BinaryRelation.join (x v)) (z v))
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [BinaryRelation.join_fst]
      exact hC (hl j)
    · simp only [BinaryRelation.join_snd]
      exact hr j
  · simp only [Fin.append_right]
    exact hC (hB (hz j))

end ParityProbe

end SuperlinearMcsp
