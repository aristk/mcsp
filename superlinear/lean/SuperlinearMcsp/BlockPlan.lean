/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockNumber
import SuperlinearMcsp.BlockCode
import SuperlinearMcsp.PreparedInput

/-!
# A plan of O(m H) bits identifies the function of a repeated graph
-/

noncomputable section

namespace SuperlinearMcsp.BlockImage

open FactorNet XorNetwork ShiftLeg Router VerifierGraph VerifierPanel
open scoped Classical

variable {X M E : Type} {ℓ H r m : ℕ}


open PreparedInput LaterScale

variable {H₀ : ℕ}

theorem order_pos (H₀ : ℕ) (hh : 4 ≤ H) : 1 ≤ LaterScale.m H₀ H := by
  unfold LaterScale.m VerifierSize.count
  have : 0 < H := by omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) this) (Nat.two_pow_pos _)

theorem order_limit (H₀ : ℕ) (hh : 4 ≤ H) : LaterScale.m H₀ H * 3 < 2 ^ (6*H) := by
  let k := H.log2 / (4 * Trigger.denominator H₀)
  have hk : k ≤ H := (Nat.div_le_self _ _).trans (Nat.log2_le_self H)
  calc
    _ ≤ 2^H * 2^H * 2^(k+1) * 2^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
        (by decide : 3 ≤ 2^2)
    _ = 2^(H+H+(k+1)+2) := by simp only [pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

variable (hh : 4 ≤ H) (hi : LaterScale.index H₀ H ≤ H)

def image (hh : 4 ≤ H) (G : Repeated H₀ H) :
    Image (LaterScale.index H₀ H) H (LaterScale.m H₀ H) :=
  ⟨⟨edges G,lt_of_le_of_lt (by have := port_bound G; omega) (order_limit H₀ hh)⟩,numbered G⟩

def plan (hh : 4 ≤ H) (hi : LaterScale.index H₀ H ≤ H) (G : Repeated H₀ H) : WordRead.Bits :=
  (code _ hh hi).put (image hh G)

theorem same {A B : Repeated H₀ H} (he : plan hh hi A = plan hh hi B) :
    A.eval = B.eval := by
  have eq := (code _ hh hi).unique he
  funext x
  let f (z : Image (LaterScale.index H₀ H) H (LaterScale.m H₀ H)) := denote z.2 (external x)
  exact (denotes A x).symm.trans ((congrArg f eq).trans (denotes B x))

theorem small (G : Repeated H₀ H) :
    (plan hh hi G).length ≤ PreparedInput.charge H₀ H 64 := by
  rw [plan,ListCode.width]
  refine (size_bound hh (order_pos H₀ hh)).trans ?_
  unfold PreparedInput.charge
  apply Nat.mul_le_mul_right
  exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

end SuperlinearMcsp.BlockImage
