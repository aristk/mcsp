/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowShape

/-!
# The two group lengths for repeated and unrepeated data
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

variable {n l g k w F t : ℕ}

/-- One more bit of description per repeated column, paid only on the list. -/
theorem lengths (hl : 1 ≤ l) (hn : 128*l ≤ n) (hg : 1 ≤ g)
    (hg' : g ≤ l) (ht : n ≤ g*2^t) (w F k : ℕ) :
    let v := n-16*l
    ∃ L U A B : ℕ,
      0 < L ∧ L ≤ 2^t ∧ 0 < U ∧ U ≤ 2^t ∧
      w ≤ A*L ∧ F/k+1 ≤ B*U ∧
      (g+1)*L ≤ v ∧ g*U ≤ v ∧
      (A+B)*k*(n-18*l) ≤ (k*w+F)*g + k*w + 2*k*n := by
  intro v
  let L := v/(g+1)
  let U := v/g
  have hp : 0 < L := Nat.div_pos (by dsimp [v]; omega) (by omega)
  have hq : 0 < U := Nat.div_pos (by dsimp [v]; omega) hg
  have hx : (g+1)*L ≤ v := Nat.mul_div_le _ _
  have hy : g*U ≤ v := Nat.mul_div_le _ _
  have hv : v ≤ n := Nat.sub_le _ _
  have hL : L ≤ 2^t :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right L (Nat.le_succ g)).trans
      (hx.trans (hv.trans ht))) hg
  have hU : U ≤ 2^t := Nat.le_of_mul_le_mul_left (hy.trans (hv.trans ht)) hg
  refine ⟨L,U,w/L+1,F/k/U+1,hp,hL,hq,hU,?_,?_,hx,hy,?_⟩
  · rw [mul_comm]
    exact (Nat.lt_mul_div_succ w hp).le
  · rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hq
  have hd (u : ℕ) (hu : 0 < u) (hu' : u ≤ l+1) : n-18*l ≤ u*(v/u) := by
    have := Nat.mod_lt v hu
    have := Nat.div_add_mod v u
    dsimp [v] at *
    omega
  have ha : w/L*k*(n-18*l) ≤ k*w*(g+1) := by
    calc
      _ ≤ w/L*k*((g+1)*L) := Nat.mul_le_mul_left _ (hd _ (by omega) (by omega))
      _ = k*(w/L*L)*(g+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  have hb : F/k/U*k*(n-18*l) ≤ F*g := by
    calc
      _ ≤ F/k/U*k*(g*U) := Nat.mul_le_mul_left _ (hd _ hg (by omega))
      _ = F/k/U*U*k*g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans
        (Nat.div_mul_le_self _ _))
  calc
    _ = w/L*k*(n-18*l) + F/k/U*k*(n-18*l) + 2*k*(n-18*l) := by ring
    _ ≤ k*w*(g+1) + F*g + 2*k*n := Nat.add_le_add (Nat.add_le_add ha hb)
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by ring

end SuperlinearMcsp.RowClass
