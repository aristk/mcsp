/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassBank
import SuperlinearMcsp.ShallowShape

/-!
# Bit budgets for the dictionary, the column address and the shared gates
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

set_option exponentiation.threshold 300

/-- Only the eventual lower bound on log n contains the large absolute constant. -/
theorem large (threshold : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 ≤ n ∧ 128*n.log2 ≤ n ∧ threshold ≤ n.log2 := by
  obtain ⟨N,h⟩ := Growth.polylog_absorbed 1 1 128 (by decide)
  refine ⟨2+N+2^threshold,?_⟩
  intro n hn
  have hn' : 2 ≤ n := le_trans (Nat.le_add_right _ _)
    ((Nat.le_add_right _ _).trans hn)
  have he := h n (le_trans (Nat.le_add_left _ _)
    ((Nat.le_add_right _ _).trans hn))
  rw [one_mul,pow_one] at he
  refine ⟨hn',?_,(Nat.le_log2 (by omega : n ≠ 0)).mpr ((Nat.le_add_left _ _).trans hn)⟩
  rw [mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 128)]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le (by omega : n ≠ 0)).trans ((Nat.le_succ n).trans he))

theorem class_bits {l : ℕ} (hl : 2^277 ≤ l) :
    ∃ d : ℕ, 1 ≤ d ∧ 2^276 ≤ 2^d ∧ 2*2^d ≤ l ∧ l < 4*2^d ∧ 2*d+1 ≤ 2^d := by
  have le : 277 ≤ l.log2 := (Nat.le_log2 (by omega : l ≠ 0)).mpr hl
  obtain ⟨d,hd⟩ : ∃ d, l.log2 = d+1 := ⟨l.log2-1,by omega⟩
  have h₁ := Nat.log2_self_le (by omega : l ≠ 0)
  have h₂ := Nat.lt_log2_self (n := l)
  rw [hd,pow_succ] at h₁
  rw [hd,pow_succ,pow_succ] at h₂
  refine ⟨d,by omega,Nat.pow_le_pow_right (by decide) (by omega),by omega,by omega,?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, d = i+2 := ⟨d-2,by omega⟩
  have := Nat.lt_two_pow_self (n := i)
  rw [pow_succ,pow_succ]
  omega

/-- The selected dictionary fits even when it indexes *all* g-bit functions.
The low t bits address every window of length at most n/g. -/
theorem dictionary {n h r w d : ℕ} (hn : 128*n.log2 ≤ n) (hp : 2 ≤ n)
    (he : h+r = n) (hgap : r ≤ 5*n.log2) (hw : n ≤ w)
    (hc : 2^h*w+2^h*w ≤ 2^n)
    (hd : 1 ≤ d) (hg : 32 ≤ 2^d) (hl : 2*2^d ≤ n.log2) (hgd : 2*d+1 ≤ 2^d) :
    ∃ t b : ℕ, height d b = h ∧ n/2 ≤ b ∧
      32 ≤ t ∧ t ≤ r ∧ r ≤ 8*t ∧ n ≤ 2^d*2^t ∧ 2^d*2^t ≤ 2*n := by
  have lo := Nat.log2_self_le (by omega : n ≠ 0)
  have hi := Nat.lt_log2_self (n := n)
  have hc' : n ≤ 2^r := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos h)
    rw [← pow_add,he]
    exact (Nat.mul_le_mul_left _ hw).trans (by omega)
  have hr := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (lo.trans hc')
  have hf : 2^d + 4 ≤ n.log2 := by omega
  have hu := (Nat.pow_le_pow_right (by decide : 0 < 2) hf).trans lo
  rw [pow_add] at hu
  have hc'' : 16*dictionarySize d ≤ n := by
    unfold dictionarySize
    omega
  let t := n.log2+1-d
  let b := h-d-dictionarySize d
  have htd : d+t = n.log2+1 := by dsimp [t]; omega
  refine ⟨t,b,by unfold height; dsimp [b]; omega,by dsimp [b]; omega,by omega,by omega,
    by omega,?_,?_⟩
  · rw [← pow_add,htd]
    exact hi.le
  · rw [← pow_add,htd,pow_succ]
    omega

theorem cost_bound {n a k w F s t A B : ℕ} (hl : 2 ≤ n.log2) (hn : 128*n.log2 ≤ n)
    (hs : A+B ≤ 2^s) (he : t+s ≤ 5*n.log2+3)
    (hc : (2^a*(A+B)+9*2^a)*n^2 ≤ (k*w+F)*n + 2*k*n^2 + 40*n.log2*2^n) :
    cost a A B t (n-16*n.log2)*n^2 ≤ (k*w+F)*n + 2*k*n^2 + 42*n.log2*2^n := by
  let v := n-16*n.log2
  have hp : 2^s*2^v*2^(t+6)*n^2 ≤ 2^n := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self.le 2)) ?_
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [v]
    omega
  have hy : 2^(t+4)*n^2 ≤ 2^n := by
    apply le_trans _ hp
    apply Nat.mul_le_mul_right
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx : (A+B)*2^v*2^(t+6)*n^2 ≤ 2^n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))).trans hp
  have hw : 2^n ≤ n.log2*2^n := Nat.le_mul_of_pos_left _ (by omega)
  calc
    _ = (A+B)*2^v*2^(t+6)*n^2 + 2^(t+4)*n^2 + (2^a*(A+B)+9*2^a)*n^2 := by
      unfold cost bankCost
      dsimp [v]
      ring
    _ ≤ n.log2*2^n + n.log2*2^n + ((k*w+F)*n + 2*k*n^2 + 40*n.log2*2^n) :=
      Nat.add_le_add (Nat.add_le_add (hx.trans hw) (hy.trans hw)) hc
    _ = _ := by ring

end SuperlinearMcsp.RowClass
