/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMAccess
import SuperlinearMcsp.VMColumnSums

/-!
# Uniform bounds for grouped requests and their instruction counts
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open WordRead LaterScale PrimeScale VerifierSize FinalLayer RegularNetwork.Family
open scoped Classical

variable {H₀ H g d j' n a i r t : ℕ}

theorem promote (hn : 256 ≤ n) (i : ℕ) : 256 * n^i ≤ n^(i+1) := by
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ hn

theorem increase (hn : 256 ≤ n) (hi : a ≤ n^i) (he : i ≤ r) : a ≤ n^r :=
  hi.trans (Nat.pow_le_pow_right (by omega) he)

theorem product_le {b : ℕ} (ha : a ≤ n^i) (hb : b ≤ n^r) : a*b ≤ n^(i+r) :=
  (Nat.mul_le_mul ha hb).trans_eq (pow_add _ _ _).symm

theorem add_le {b : ℕ} (hn : 256 ≤ n) (ha : a ≤ n^i) (hb : b ≤ n^i) : a+b ≤ n^(i+1) := by
  have := promote hn i
  omega

theorem span_bound (hn : 256 ≤ n) (hd : d ≤ n) (hj : j' ≤ n) :
    span d j' n ≤ n^3 := by
  have hc : d*(j'+n) ≤ 2*n^2 := by
    refine le_trans (Nat.mul_le_mul hd (Nat.add_le_add_right hj n)) ?_
    exact le_of_eq (by ring)
  have he : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have : 256 * n^2 ≤ n^3 := promote hn 2
  unfold span
  omega

theorem address_bound (hn : 256 ≤ n) (ht : t ≤ n^3) :
    64*(t+1)+3 ≤ n^4 := by
  have hh : n ≤ n^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have : 256 * n^3 ≤ n^4 := promote hn 3
  omega

theorem score_bound (hn : 256 ≤ n) : 64*(n+1)+3 ≤ n^4 :=
  address_bound hn (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem bit_bound (hn : 256 ≤ n) : 1+n*(2*(64*(n+1)+16)+10) ≤ n^4 := by
  have hc : 2*(64*(n+1)+16)+10 ≤ 256*n := by omega
  have he : n*(2*(64*(n+1)+16)+10) ≤ n^3 := by
    refine le_trans (Nat.mul_le_mul_left _ hc) ?_
    rw [show n*(256*n) = 256*n^2 by ring]
    exact promote hn 2
  have hh : n ≤ n^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have : 256 * n^3 ≤ n^4 := promote hn 3
  omega

theorem key_bound (hg : g ≤ n) (hj : j' ≤ n) (hn : n ≤ U H)
    (ht : t ≤ U H) (hJ : j' = LaterScale.j H)
    (hfit : 8 * J H * U H + 8*(H.log2+1) < H/2) :
    keyWidth g j' t + (j' + (H.log2+1)) ≤ H/2 := by
  have hi : j' ≤ 2^j' := Nat.lt_two_pow_self.le
  have hx : (2^j'+j')*t ≤ 2*(J H * U H) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (by unfold J; rw [← hJ];omega) ht
  have hp : U H ≤ J H * U H := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [mul_assoc] at hfit
  unfold keyWidth
  omega

/-- All factors charged to one row, apart from the bit fields themselves. -/
structure Small (H₀ H n : ℕ) : Prop where
  large : 256 ≤ n
  degree : baseDegree H₀ + 1 ≤ n
  dimension : D H₀ ≤ n
  high : copies H ≤ n
  growth : n^64 ≤ U H
  fit : 8 * J H * U H + 8*(H.log2+1) < H/2

namespace Small

variable (b : Small H₀ H n)
include b

theorem single : n ≤ U H := (Nat.le_self_pow (by decide : 64 ≠ 0) _).trans b.growth

theorem room : U H ≤ H/2 := by
  have := b.fit
  have hp : U H ≤ J H * U H := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [mul_assoc] at this
  omega

theorem low : LaterScale.j H ≤ n :=
  le_trans (by unfold LaterScale.j copies;omega : LaterScale.j H ≤ copies H) b.high

theorem upper_le : upper H ≤ n := (Nat.sub_le _ _).trans b.high

theorem header : keyWidth (upper H) (LaterScale.j H)
    (span (baseDegree H₀) (LaterScale.j H) n) ≤ H/2 := by
  have ht := span_bound b.large (le_trans (Nat.le_succ _) b.degree) b.low
  exact le_trans (Nat.le_add_right _ _) (key_bound b.upper_le b.low b.single
    ((increase b.large ht (by decide : 3 ≤ 64)).trans b.growth) rfl b.fit)

theorem aux : keyWidth (upper H) (LaterScale.j H) n +
    (LaterScale.j H+(H.log2+1)) ≤ H/2 :=
  key_bound b.upper_le b.low b.single b.single rfl b.fit

theorem choice : keyWidth (upper H) (LaterScale.j H) n ≤ H/2 :=
  (Nat.le_add_right _ _).trans b.aux

end Small

theorem small_eventually (b : FirstScale.Fixed H₀) :
    ∃ M, ∀ H, M ≤ H → ∀ {G : PreparedInput.Repeated H₀ H} {c n},
      Column.Packed G c n → Small H₀ H n := by
  obtain ⟨M,hM⟩ := JPacking.jpack_fits_eventually 8 0 8
  refine ⟨M,?_⟩
  intro H hh G c n B
  have hl := B.large
  have hd := Column.degree_le b
  rw [high_index] at hl
  refine ⟨by omega,by omega,by omega,by omega,B.small,?_⟩
  simpa only [zero_mul,add_zero] using hM H hh

end SuperlinearMcsp.WordBlock.VM.Columns
