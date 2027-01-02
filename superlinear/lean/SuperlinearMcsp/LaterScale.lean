/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.FirstScale
import SuperlinearMcsp.VerifierGraph

/-!
# Compatible dyadic parameters for the block graph, storage and evaluation

The parameters depend on the first length and the later length. In
particular the number of copies does not depend on the later circuit.
-/

namespace SuperlinearMcsp.LaterScale

open FirstScale Trigger

variable {H₀ H C d : ℕ}

def stages (H₀ H : ℕ) := H.log2 / denominator H₀
def low (H : ℕ) := H.log2/2 + 1
def used (H₀ H : ℕ) := consumed H₀ * stages H₀ H
def copies (H : ℕ) := 4*(H.log2+1)
def index (H₀ H : ℕ) := low H + used H₀ H + copies H
def W (H : ℕ) := 2^low H
def Y (H₀ H : ℕ) := 2^used H₀ H
def Z (H : ℕ) := 2^copies H
def Q (H₀ H : ℕ) := 2^index H₀ H
def U (H : ℕ) := 2^(H.log2/16+1)
def j (H : ℕ) := 3*H.log2/4
def J (H : ℕ) := 2^j H
def m (H₀ H : ℕ) := VerifierSize.count (denominator H₀) H
def P (H₀ H : ℕ) := m H₀ H*Y H₀ H*Z H
def groups (H₀ H : ℕ) := P H₀ H/J H

theorem product (H₀ H : ℕ) : Q H₀ H = W H * Y H₀ H * Z H := by
  simp only [Q,W,Y,Z,index,pow_add]

theorem normalized (H₀ H : ℕ) : P H₀ H * W H = m H₀ H * Q H₀ H := by
  rw [P,product]
  ac_rfl

theorem grouped (H₀ H : ℕ) : groups H₀ H * J H = P H₀ H := by
  have hd : J H ∣ Z H := pow_dvd_pow _ (by unfold j copies;omega)
  exact Nat.div_mul_cancel (dvd_mul_of_dvd_right hd _)

theorem space (H₀ H : ℕ) : Y H₀ H * 2^(4*H.log2) ≤ Q H₀ H := by
  rw [product]
  apply Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  exact Nat.pow_le_pow_right (by decide) (by unfold copies; omega)

theorem exponent (b : Fixed H₀) : 101 ≤ denominator H₀ := by
  have := b.large
  have := Nat.log2_le_self H₀
  unfold denominator
  omega

structure Ready (H₀ H C d : ℕ) : Prop where
  large : 4 ≤ H
  anyStep : 1 ≤ stages H₀ H
  consumes : 10*used H₀ H ≤ H.log2
  indexBound : index H₀ H + 1 ≤ 8*(H.log2+1)
  room : 2*index H₀ H+1 ≤ H
  rate : index H₀ H+1 ≤ VerifierSize.rate C d H
  price : 32768*VerifierSize.rate C d H ≤ 2^(H.log2/(4*denominator H₀))

theorem eventual (b : Fixed H₀) (hC : 8 ≤ C) (hd : 1 ≤ d) :
    ∃ M, ∀ H, M ≤ H → Ready H₀ H C d := by
  obtain ⟨N₀,h₀⟩ := b.eventual 0 1
  obtain ⟨N₁,h₁⟩ := VerifierSize.rate_bound C d (denominator H₀) (by have := exponent b;omega)
  obtain ⟨N₂,h₂⟩ := Growth.polylog_absorbed 16 1 1 (by decide)
  obtain ⟨N₃,h₃⟩ := ScaleTransfer.large_log (max N₀ N₂)
  refine ⟨max 4 (max N₁ N₃),?_⟩
  intro H hh
  have ht := h₃ H (by omega)
  obtain ⟨ha,hb,_⟩ := h₀ H.log2 (by omega)
  have hc : 16*(H.log2+1) ≤ H := by
    refine le_trans ?_ (Nat.log2_self_le (by omega : H ≠ 0))
    simpa using h₂ H.log2 (by omega)
  have hi : index H₀ H + 1 ≤ 8*(H.log2+1) := by
    unfold index low used stages copies
    omega
  refine ⟨by omega,ha,hb,hi,by omega,hi.trans ?_,h₁ H (by omega)⟩
  apply Nat.mul_le_mul hC
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < H.log2+1 by omega) hd

theorem storage (b : Fixed H₀) (c : ℕ) :
    ∃ M, ∀ H, M ≤ H →
      c * m H₀ H * Y H₀ H * U H * H + c*H*2^(H/2) ≤ Storage.capacity (Q H₀ H) H := by
  obtain ⟨N,hN⟩ := Storage.fits_eventually c (denominator H₀) (exponent b)
  obtain ⟨L,hL⟩ := ScaleTransfer.large_log N
  refine ⟨max L 1,?_⟩
  intro H hh
  exact hN _ H (m H₀ H) _ _ (hL H (by omega)) (Nat.log2_self_le (by omega))
    Nat.lt_log2_self le_rfl (space H₀ H) (Nat.two_pow_pos _)

end SuperlinearMcsp.LaterScale
