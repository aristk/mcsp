/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBank
import SuperlinearMcsp.ShallowScale
import SuperlinearMcsp.ParityBounds

/-!
# Restricting parity verifiers to shallow positive tables
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler
open scoped Classical

variable {n N T F q k w a b : ℕ}

def parity (V : Circuit (N+q)) (x : Bits N) : ZMod 2 :=
  ∑ y : Bits q, TestField.value (V.eval (Fin.append x y))

/-- A depth promise is imposed only on the accepting side.
On the specified subcube, an odd count implies ordinary size ≤ b. -/
def Solves (idx : Fin N ≃ Bits n) (V : Circuit (N+q)) (a b : ℕ) (P Q : Table n → Prop) :=
  ∀ X : Table n,
    (small X (n+8) a → P X → parity V (fun i ↦ X (idx i)) = 1) ∧
    (Q X → parity V (fun i ↦ X (idx i)) ≠ 0 → MCSP X b)

def Low (idx : Fin N ≃ Bits n) (k w F a : ℕ) (P Q : Table n → Prop) :=
  ∀ (f : Bits F) (x : Bits (k*w+k*w)),
    Q (table idx (k*w) f x) ∧
    (Permuted k w x → small (table idx (k*w) f x) (n+8) a ∧ P (table idx (k*w) f x))

/-- Only table pins change. Witness pins remain free. -/
def liftPins (q : ℕ) (u : Fin N → Wire T) : Fin (N+q) → Wire (T+q) :=
  Fin.append (fun i ↦ (u i).rename (fun j ↦ .input (Fin.castAdd q j)))
    (fun j ↦ .input (Fin.natAdd T j))

theorem liftPins_eval (V : Circuit (N+q)) (u : Fin N → Wire T) (x : Bits T) (y : Bits q) :
    (V.specialize (liftPins q u)).eval (Fin.append x y) =
      V.eval (Fin.append (fun i ↦ (u i).eval x) y) := by
  rw [Circuit.eval_specialize]
  congr 1
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [liftPins,Fin.append_left,Wire.eval_rename]
    simp only [Wire.eval,Fin.append_left]
  · simp only [liftPins,Fin.append_right,Wire.eval]

theorem restrict_parity (V : Circuit (N+q)) (u : Fin N → Wire (T+T)) :
    ∃ p : ParityProbe T, p.cost ≤ q + V.cost ∧
      ∀ x, p.score x = parity V (fun i ↦ (u i).eval x) := by
  refine ⟨⟨q,V.specialize (liftPins q u)⟩,Nat.add_le_add_left (V.cost_specialize _) _,?_⟩
  intro x
  simp only [ParityProbe.score,parity,liftPins_eval]

/-- Every permutation is accepted, and the same counted filler bounds
the accepted set irrespective of the verifier's behavior in the gap. -/
theorem project {idx idx₀ : Fin N ≃ Bits n} {V : Circuit (N+q)}
    {P Q : Table n → Prop} (hlow : Low idx k w F a P Q) (hv : Solves idx₀ V a b P Q) (f : Bits F)
    (hf : (allowed idx (k*w) b f).card ≤ 2^(k*w+k*w/2^264)) :
    ∃ p : ParityProbe (k*w), p.cost ≤ q+V.cost ∧ p.Admits k w := by
  let u := fun i ↦ pin (k*w) f (idx.symm (idx₀ i))
  obtain ⟨p,hp,he⟩ := restrict_parity V u
  refine ⟨p,hp,fun x hx ↦ ?_,le_trans (Finset.card_le_card ?_) hf⟩
  · rw [he]
    exact (hv _).1 ((hlow f x).2 hx).1 ((hlow f x).2 hx).2
  · intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    rw [he] at hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hv _).2 (hlow f x).1 hh⟩

theorem parity_zero (V : Circuit (N+0)) (x : Bits N) :
    parity (q := 0) V x = TestField.value (V.eval x) := by
  have he (z : Bits 0) : Fin.append x z = x := funext (Fin.append_left x z)
  simp only [parity,he]
  simp

end SuperlinearMcsp.Shallow
