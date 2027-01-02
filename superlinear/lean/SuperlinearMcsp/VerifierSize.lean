/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VerifierCost

/-!
# Size of the repeated RAM block including the state and memory messages

R bounds the index length plus one. The state width, the cost of one
tick and the decoding and legality costs are all at most R times H.
Only the 195 calls to the routing test contribute to the coefficient
of its gate budget.
-/

namespace SuperlinearMcsp.VerifierSize

open ScheduledRam VerifierPanel

variable {H ℓ a R k j l c g cap : ℕ}

structure Bounds (ℓ H a R : ℕ) : Prop where
  large : 4 ≤ H
  indices : 2*ℓ+1 ≤ H
  word : a+1 ≤ 16*H
  steps : ℓ+1 ≤ R

def unit (H R : ℕ) := 2^H * (R*H)

variable (d : Bounds ℓ H a R)
include d

theorem q_le : 2^ℓ ≤ 2^H := Nat.pow_le_pow_right (by decide) (by have := d.indices; omega)

theorem h_le : H ≤ R*H := Nat.le_mul_of_pos_left _ (by have := d.steps; omega)

omit d in
theorem small : R*H ≤ unit H R := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem ell : ℓ ≤ 2^H :=
  (show ℓ ≤ H by have := d.indices; omega).trans (Nat.lt_two_pow_self.le)

theorem width : a+1 ≤ 16*(R*H) :=
  d.word.trans (Nat.mul_le_mul_left _ (h_le d))

theorem length_le : 2^H ≤ unit H R :=
  Nat.le_mul_of_pos_right _ (by have := h_le d;have := d.large;omega)

theorem run : 2^ℓ * runs ℓ H = 2^H :=
  Nat.mul_div_cancel' (pow_dvd_pow 2 (show ℓ ≤ H by have := d.indices; omega))

omit d in
theorem scaled {x y n : ℕ} (hx : x ≤ 2^H) (hy : y ≤ n*(R*H)) :
    x*y ≤ n*unit H R := by
  refine (Nat.mul_le_mul hx hy).trans_eq ?_
  unfold unit
  ac_rfl

theorem message_size (hk : k ≤ R*H) :
    connections ℓ H a k ≤ 194*unit H R := by
  have ha := width d
  have h := h_le d
  have hp := d.large
  have he := scaled (ell d) (show k ≤ 1*(R*H) by omega)
  have he' := scaled (ell d) (show 4*(a+1) ≤ 64*(R*H) by omega)
  have hs := scaled (show blockSize H ≤ 2^H from Nat.div_le_self _ _)
    (show 4*(a+1) ≤ 64*(R*H) by omega)
  have ht := scaled (le_refl (2^H)) (show 4*(a+1)+1 ≤ 65*(R*H) by omega)
  unfold connections MemoryLink.bits
  rw [← Nat.mul_assoc (runs ℓ H),Nat.mul_comm (runs ℓ H),run d]
  omega

theorem decode (hl : l ≤ R*H) :
    MemoryLink.readCost ℓ (runs ℓ H) (a+1) l ≤ 65*unit H R := by
  have ha := width d
  have he := scaled (ell d) (show l ≤ 1*(R*H) by omega)
  have ht := scaled (le_refl (2^H)) (show 4*(a+1) ≤ 64*(R*H) by omega)
  unfold MemoryLink.readCost
  rw [← Nat.mul_assoc (runs ℓ H),Nat.mul_comm (runs ℓ H),run d]
  omega

theorem service (hc : c ≤ R*H) :
    serviceCharge ℓ H c (5*(a+1)) ≤ 241*unit H R := by
  have hs := (Nat.mul_le_mul d.steps d.word).trans_eq
    (show R*(16*H) = 16*(R*H) by ring)
  have ha := width d
  have hk := scaled (ell d) (show 5*(a+1) ≤ 80*(R*H) by omega)
  have ht := scaled (le_refl (2^H))
    (show c+(ℓ+1)*(5*(a+1)) ≤ 81*(R*H) by
      rw [show (ℓ+1)*(5*(a+1)) = 5*((ℓ+1)*(a+1)) by ring]
      omega)
  unfold serviceCharge
  omega

theorem control (hk : k ≤ R*H) : BlockControl.cost ℓ k ≤ 34*unit H R := by
  have hh := h_le d
  have hi := d.indices
  have hl := d.large
  have hs := small (H := H) (R := R)
  have hu := scaled (ell d) (show 2*ℓ+2*k+2 ≤ 5*(R*H) by omega)
  unfold BlockControl.cost
  omega

theorem private_data (hj : j ≤ R*H) :
    witnessCharge ℓ H a j ≤ 500*unit H R := by
  have ha := width d
  have hp := d.large
  have hh := h_le d
  have hv := small (H := H) (R := R)
  have he := scaled (show ticks H ≤ 2^H from Nat.div_le_self _ _)
    (show a+(a+1)+1+1 ≤ 33*(R*H) by omega)
  have hs := scaled (show blockSize H ≤ 2^H from Nat.div_le_self _ _)
    (show 4*(a+1)+4 ≤ 68*(R*H) by omega)
  have hm := scaled (le_refl (2^H)) (show H+1 ≤ 2*(R*H) by omega)
  have ht := scaled (le_refl (2^H)) (show 3*(4*(a+1)+3)+2 ≤ 203*(R*H) by omega)
  have hl := (q_le d).trans (length_le d)
  unfold witnessCharge SortBlock.cost AccessPins.mapCost
  rw [doubled (by omega),Nat.mul_add (2^ℓ),← Nat.mul_assoc (2^ℓ),run d,Nat.mul_one]
  omega

theorem sort :
    SortBlock.price ℓ (blockSize H) (runs ℓ H) H (a+1) cap ≤ 750*unit H R + 195*cap := by
  have ha := width d
  have hp := d.large
  have hh := h_le d
  have hv := small (H := H) (R := R)
  have hm := scaled (le_refl (2^H)) (show 8*H+4 ≤ 12*(R*H) by omega)
  have hs := scaled (show blockSize H ≤ 2^H from Nat.div_le_self _ _)
    (show 16*(a+1)+1 ≤ 257*(R*H) by omega)
  have ht := scaled (le_refl (2^H)) (show 16*(a+1)+3 ≤ 259*(R*H) by omega)
  have hl := (q_le d).trans (length_le d)
  unfold SortBlock.price SortBlock.scans
  rw [doubled (by omega),Nat.mul_add (2^ℓ),← Nat.mul_assoc (2^ℓ),run d,Nat.mul_one]
  omega

def replay (ℓ s b : ℕ) :=
  s*(44*b+9) + ℓ*(2*ℓ+44*b+10) + 2*ℓ + 4*b + 4

theorem scan : replay ℓ (blockSize H) (a+1) ≤ 1600*unit H R := by
  have ha := width d
  have hp := d.large
  have hi := d.indices
  have hh := h_le d
  have hv := small (H := H) (R := R)
  have hs := scaled (show blockSize H ≤ 2^H from Nat.div_le_self _ _)
    (show 44*(a+1)+9 ≤ 713*(R*H) by omega)
  have he := scaled (ell d) (show 2*ℓ+44*(a+1)+10 ≤ 716*(R*H) by omega)
  unfold replay
  omega

theorem bound (hk : k ≤ R*H) (hl : l ≤ R*H) (hj : j ≤ R*H) (hc : c ≤ R*H) :
    volumeBound ℓ H a k l j c (5*(a+1)) (replay ℓ (blockSize H) (a+1)) cap ≤
      32768*unit H R + 780*cap := by
  have h1 := message_size d hk
  have h2 := decode d hl
  have h3 := service d hc
  have h4 := control d hk
  have h5 := private_data d hj
  have h6 := sort d (cap := cap)
  have h7 := scan d
  have h8 := (ell d).trans (length_le d)
  have h9 := (show given H ≤ 2^H from Nat.div_le_self _ _).trans (length_le d)
  have hp := (Nat.two_pow_pos H).trans_le (length_le d)
  unfold volumeBound XorNetwork.volume testCharge LocalVerifier.cost
  omega

end SuperlinearMcsp.VerifierSize
