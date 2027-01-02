/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessPins
import SuperlinearMcsp.PrepareBlocks

/-!
# Sending an encoded value and recovering its live ports

A sender can read every encoded bit directly. The decoder is total on
all bit strings. In contrast with a guessed certificate, a received
value needs no legality test, since its sender fixes every bit.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Wires Router
open scoped Classical

variable {U V : Type} {P : Ports U} {Q : Ports V} {k l a b : ℕ}

def Codec (P : Ports U) (k a : ℕ) :=
  ∃ g : Guess U k, (∀ {n} {A : Set (Table n)} {x : Bits n → U},
    P.live A x → WiresFor A (g.encode ∘ x)) ∧ Prepares (wires k) P g.decode a

theorem Codec.pair (hp : Codec P k a) (hq : Codec Q l b) :
    Codec (P.pair Q) (k+l) (a+b) := by
  obtain ⟨g,eg,dg⟩ := hp
  obtain ⟨h,eh,dh⟩ := hq
  refine ⟨g.pair h,?_,?_⟩
  · intro n A x hx i
    change (fun u ↦ Fin.append (g.encode (x u).1) (h.encode (x u).2) i) ∈ A
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]
      exact eg hx.1 j
    · simp only [Fin.append_right]
      exact eh hx.2 j
  · have hf : Prepares (wires (k+l)) (wires k) (fun x ↦ (join k l x).1) 0 :=
      Prepares.free (fun hx i ↦ hx (i.castAdd l))
    have hs : Prepares (wires (k+l)) (wires l) (fun x ↦ (join k l x).2) 0 :=
      Prepares.free (fun hx i ↦ hx (Fin.natAdd k i))
    exact (dg.prior hf).both (dh.prior hs)

theorem Codec.marked (hp : Codec P k a) (d : U) :
    Codec (P.marked d) (k+1) (k+a) := by
  obtain ⟨g,eg,dg⟩ := hp
  refine ⟨g.marked d,?_,g.decode_marked dg d⟩
  intro n A x hx i
  simp only [Function.comp_apply,Guess.marked]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]
    exact hx.1
  · simp only [Fin.cons_succ]
    exact eg hx.2 j

def asBits (k : ℕ) : Word k ≃ Bits k :=
  (RecordPins.addressEquiv k).trans (bitEquiv k).symm

theorem asBits_at (x : Word k) (j : Fin k) : asBits k x j = x.val.testBit j.val := by
  change Research.WireBuild.bit (Research.WireBuild.val _) = _
  rw [Research.WireBuild.right]

theorem Codec.word (k : ℕ) : Codec (integer (2^k) k) k 0 := by
  let e := asBits k
  refine ⟨⟨e,e.symm,e.symm_apply_apply⟩,?_,?_⟩
  · intro n A x hx j
    simp only [Function.comp_apply,e,asBits_at]
    exact hx j
  · apply Prepares.free
    intro n A x hx j
    have he (z : Bits k) : (e.symm z).val.testBit j.val = z j :=
      (asBits_at (e.symm z) j).symm.trans (congrFun (e.apply_symm_apply z) j)
    simp only [Function.comp_apply,he]
    exact hx j

theorem Codec.key (b : ℕ) : Codec (AccessPins.key b) (4*b) 0 := by
  have he := Codec.word b
  rw [show 4*b = b+(b+(b+b)) by omega]
  exact he.pair (he.pair (he.pair he))

theorem Codec.padded (b : ℕ) : Codec (AccessPins.padded b) (4*b+1) (4*b) :=
  (Codec.key b).marked (AccessPins.nilKey b)

end SuperlinearMcsp.ParityCost
