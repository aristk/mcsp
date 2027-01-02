/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMColumnBank

/-!
# The operands of the packed comparison program
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open Fragment

variable {N B b : ℕ} {P : T → Prop} {z : T → Column.Tape S L}

namespace Decision

variable (h : L = g+j) (D : Decision z n N B P) (loc : TestSlot n → ℕ)
    (t : T)

def term (i : Fin n) (side : Bool) (x : Fin N) (y : Word g) :=
  Sums.term h (D.parts i side) x y t

theorem total (i : Fin n) (side : Bool) :
    (∑ x, ∑ y, D.term h t i side x y) = (D.parts i side).value t :=
  Sums.total h _ t

theorem bound (hm : N*(2^L*B) < half a) (i : Fin n) (side : Bool) :
    (∑ x, ∑ y, D.term h t i side x y) < half a := by
  rw [total]
  exact ((D.parts i side).bound t).trans_lt hm

theorem rows [Fintype S] (hs : Safe a k 16 g j L S)
    (hb : keyWidth g j n ≤ b) (ha : b ≤ a)
    (hr : ∀ i, Loaded ro (loc i) b (D.tables h i))
    (hm : N*(2^L*B) < half a)
    (i : Fin n) (side : Bool) (x : Fin N) (s : Data a)
    (ht : Slices.Tape s k 16 (packed (z t))) (y : Word g) (hy : Countdown.Value s 8 y.val) :
    Gives ro s (D.code h loc k i side x) (D.term h t i side x y) :=
  Sums.gives h (D.parts i side) hs ht hy hb ha (hr (.inl (i,side)))
    (hm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) x

theorem answers :
    (fun i ↦ decide ((∑ x, ∑ y, D.term h t i false x y) ≤ ∑ x, ∑ y, D.term h t i true x y))
      = D.bits t := by
  funext i
  simp only [total,bits]

end Decision

open LaterScale PrimeScale VerifierSize FinalLayer

variable {H₀ H : ℕ}

theorem stack_fit (b : Room H₀ H) (hn : Small H₀ H n) :
    localSize (wordSize H) + n^4 + 128 ≤ half (wordSize H) := by
  have hh : n^4 ≤ U H :=
    (Nat.pow_le_pow_right (by have := hn.large;omega : 0 < n) (by decide : 4 ≤ 64)).trans hn.growth
  have := hn.large
  have := hn.single
  have := hn.room
  have := b.stack
  omega

end SuperlinearMcsp.WordBlock.VM.Columns
