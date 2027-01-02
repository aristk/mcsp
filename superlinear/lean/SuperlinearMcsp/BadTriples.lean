/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.UniformMasks
import SuperlinearMcsp.Projection

/-!
# The exceptional triples of prescribed strings

For any fixed address, data and seed pairs, project the accepted triples
with many bad positions to their three prescribed strings. Their image
is small. This formulation lets us take a direct union over all possible
data and over the four choices of the bad index.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Splice Disagreements Neighbors Finset
open scoped Classical

variable {X K W : Type*} [DecidableEq X] [Fintype X]

def Passes (S : Finset (Pair X)) (M : Pair X → Cube X → Cube X → Prop)
    (z U V : Pair X) :=
  z ∈ S ∧ U ∈ S ∧ V ∈ S ∧ U + V ∈ S ∧
  ∀ x y, M z x y → splice (support x) (support y) U V ∈ S ∧
    splice (support x) (support y) V U ∈ S

variable {S : Finset (Pair X)} {e : X ≃ K × W} {addr : K ↪ Binary W}
  {τ : Fin 48 → Equiv.Perm W} {code : Code (Binary W) W} {u : Base X K}
  {z U V : Pair X}

theorem Passes.reverse (h : Passes S (Masks e addr τ code u) z U V) :
    Passes (transpose S) (Masks e addr τ code u.swap) z.swap U.swap V.swap := by
  obtain ⟨hz, hu, hv, hp, ht⟩ := h
  refine ⟨transpose_mem hz, transpose_mem hu, transpose_mem hv, transpose_mem hp, ?_⟩
  intro x y he
  obtain ⟨h₁, h₂⟩ := ht y x he.reverse
  exact ⟨transpose_mem h₁, transpose_mem h₂⟩

def specified (S : Finset (Pair X)) (a : S) (b : S × S) : Triple (Cube X) :=
  (a.val.1, b.1.val.1, b.2.val.2)

variable [Fintype K]

def exceptional (S : Finset (Pair X)) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (τ : Fin 48 → Equiv.Perm W) (code : Code (Binary W) W) (u : Base X K) :=
  Projection.possible (specified S) fun a b ↦
    Fintype.card K ≤ 2 ^ 22 * (bad e u a.val).card ∧
    Passes S (Masks e addr τ code u) a.val b.1.val b.2.val

theorem Passes.project (h : Passes S (Masks e addr τ code u) z U V)
    (hb : Fintype.card K ≤ 2 ^ 22 * (bad e u z).card) :
    (z.1, U.1, V.2) ∈ exceptional S e addr τ code u :=
  Projection.mem_possible.mpr ⟨⟨z, h.1⟩, (⟨U, h.2.1⟩, ⟨V, h.2.2.1⟩), rfl, hb, h⟩

section Size

variable {n : ℕ} [Nonempty K] [Fintype W] [Nonempty W] [DecidableEq W] [DecidableEq K]

set_option exponentiation.threshold 300

theorem rare (rounds : Rounds n) (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : Separates code) (ht : 2 ^ 264 ≤ n) {R : Finset (Pair (Fin n))}
    (lo : 2 ^ n ≤ R.card) (hi : R.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) (addr : K ↪ Binary W) (u : Base (Fin n) K) :
    (2 ^ allowance n) ^ 10 * (exceptional R e addr τ code u).card < (2 ^ n) ^ 3 := by
  by_contra! h
  let M := Masks e addr τ code u
  let P (a : R) (b : R × R) :=
    Fintype.card K ≤ 2 ^ 22 * (bad e u a.val).card ∧ Passes R M a.val b.1.val b.2.val
  obtain ⟨s, hs, hP, hinj⟩ := Projection.representatives (specified R) P
  have hedge : (2 ^ n) ^ 3 ≤ (2 ^ allowance n) ^ 10 * ∑ a, (s a).card := by
    rw [hs]
    exact h
  have htrip : Triples R s M := by
    refine ⟨?_, fun a b hb ↦ (hP a b hb).2.2.2.2.1,
      fun a b hb ↦ (hP a b hb).2.2.2.2.2⟩
    intro a b hb c d hd hx hu hv
    exact hinj a b hb c d hd (Prod.ext hx (Prod.ext hu hv))
  obtain ⟨a, ⟨b, hb⟩, hh⟩ := good_row rounds he hr hc ht lo hi htrip hedge
  exact (not_lt.mpr (hP a b hb).1) hh

end Size

end SuperlinearMcsp.Records
