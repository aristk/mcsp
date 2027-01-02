/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphOffsets
import SuperlinearMcsp.ColorCoordinates
import SuperlinearMcsp.LocalLoops
import SuperlinearMcsp.Energy

/-!
# Bilinear colors on the two ends of each lifted wire

One assignment of offsets and linear maps works at all surviving indices.
The same sample translation is used at every vertex, including both ends
of a shifted loop. For a fixed lifted edge exactly half the translations
produce a crossing. For a fixed translation each ordered color pair occurs
equally often in each bundle of copies.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router Color ColorCoordinates IndexedColor
open scoped Classical

variable {V E : Type} {p d n q : ℕ}

variable (S : Shape V E p d) (h : p = q + samples n)

def upper : Shape V E q d where
  port := S.port
  shift e := (grid h (S.shift e)).1

structure Paint where
  size : 2^n = 2*d
  c : V → Vec n
  T : V → LinearVec (q+1) n
  fairPair : ∀ (i : Word q) (e : E),
    Fair (opposite (c (S.endpoint e 0)) (c (S.endpoint e 1))
      (T (S.endpoint e 0)) (T (S.endpoint e 1)) (layer i)
      (layer (ShiftLeg.xor i ((S.upper h).shift e))) (mask h (S.shift e)))

theorem exists_paint [Fintype V] [Fintype E] (hs : 2^n = 2*d)
    (ho : ∀ e, ¬S.closed e) : Nonempty (S.Paint h) := by
  let δ := fun e ↦ mask h (S.shift e)
  have hd : 0 < 2^n := Nat.two_pow_pos _
  obtain ⟨c,hc⟩ := S.offsets (fun e ↦ (δ e).r) (by omega)
  obtain ⟨T,hT⟩ := S.loop_maps δ hs (fun e he ↦ admissible h (fun hz ↦ ho e ⟨hz,he⟩))
  refine ⟨⟨hs,c,T,?_⟩⟩
  intro i e
  by_cases he : S.endpoint e 0 = S.endpoint e 1
  · rw [← he]
    rcases hT e he with hr | ⟨_,hr⟩
    · apply fair_opposite
      have hh : c (S.endpoint e 0) + c (S.endpoint e 0) = 0 := by
        funext j
        exact ZModModule.add_self _
      rw [hh,zero_add]
      exact hr
    · exact fair_loop _ _ _ _ _ (fun b ↦ layer_add _ _ b _) hr
  · exact fair_opposite _ _ _ _ _ _ _ (hc e he)

namespace Paint

variable {S h} (C : S.Paint h)

def color (a : Omega n) (x : Word p) (v : V) : Bool :=
  paint (C.c v) (C.T v) (layer (grid h x).1) (a + (grid h x).2)

def left (a : Omega n) (i : Word q) (e : E) (ω : Omega n) : Bool :=
  paint (C.c (S.endpoint e 0)) (C.T (S.endpoint e 0)) (layer i) (a+ω)

def right (a : Omega n) (i : Word q) (e : E) (ω : Omega n) : Bool :=
  paint (C.c (S.endpoint e 1)) (C.T (S.endpoint e 1))
    (layer (ShiftLeg.xor i ((S.upper h).shift e))) (Color.shift (mask h (S.shift e)) (a+ω))

def mixed (a : Omega n) (x : Word p × E) : Bool :=
  Bool.xor (C.color a x.1 (S.endpoint x.2 0))
    (C.color a (ShiftLeg.xor x.1 (S.shift x.2)) (S.endpoint x.2 1))

theorem left_at (a : Omega n) (x : Word p) (e : E) :
    C.color a x (S.endpoint e 0) = C.left a (grid h x).1 e (grid h x).2 := rfl

theorem shift_add (a ω : Omega n) (τ : Mask n (q+1)) :
    a + Color.shift τ ω = Color.shift τ (a+ω) := by
  exact Prod.ext (add_assoc _ _ _).symm (Prod.ext (add_assoc _ _ _).symm (add_assoc _ _ _).symm)

theorem right_at (a : Omega n) (x : Word p) (e : E) :
    C.color a (ShiftLeg.xor x (S.shift e)) (S.endpoint e 1) =
      C.right a (grid h x).1 e (grid h x).2 := by
  rw [color,grid_xor,shift_add]
  rfl

theorem mixed_at (a : Omega n) (x : Word p × E) :
    C.mixed a x = Bool.xor (C.left a (grid h x.1).1 x.2 (grid h x.1).2)
      (C.right a (grid h x.1).1 x.2 (grid h x.1).2) := by
  rw [mixed,C.left_at,C.right_at]

theorem half (x : Word p × E) : Fair (fun a ↦ C.mixed a x) := by
  simp only [mixed_at]
  exact (C.fairPair (grid h x.1).1 x.2).translate (Equiv.addRight (grid h x.1).2)

theorem half_count (x : Word p × E) :
    2 * (Finset.univ.filter (fun a ↦ C.mixed a x = true)).card =
      Fintype.card (Omega n) := by
  have ht := fiberCard_total (fun a ↦ C.mixed a x)
  rw [show fiberCard (fun a ↦ C.mixed a x) false =
      fiberCard (fun a ↦ C.mixed a x) true from C.half x, ← two_mul] at ht
  rw [ht]
  exact congrArg (2 * ·) (@Fintype.card_subtype (Omega n) _ (fun a ↦ C.mixed a x = true)
    (fiberFintype (fun a ↦ C.mixed a x) true) _).symm

include C in
theorem total : Fintype.card (Omega n) = 4 * Energy.mStar d := by
  rw [omega_card, Nat.pow_succ, Nat.mul_comm 2 n, pow_mul, C.size]
  unfold Energy.mStar
  ring

theorem exact_count (a : Omega n) (i : Word q) (e : E) (b c : Bool) :
    pairCard (C.left a i e) (C.right a i e) b c = Energy.mStar d := by
  have hl : Fair (C.left a i e) :=
    (fair _ _ _).translate (Equiv.addLeft a)
  have hr : Fair (C.right a i e) :=
    ((fair _ _ _).translate (shiftEquiv (mask h (S.shift e)))).translate (Equiv.addLeft a)
  have hx : Fair (fun ω ↦ Bool.xor (C.left a i e ω) (C.right a i e ω)) :=
    (C.fairPair i e).translate (Equiv.addLeft a)
  have hu := pair_uniform_exact_count _ _ (pair_uniform_of_characters _ _ hl hr hx) b c
  rw [C.total] at hu
  omega

end Paint

end SuperlinearMcsp.RegularNetwork.Shape
