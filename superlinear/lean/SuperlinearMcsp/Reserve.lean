/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.MatchingTransfer

/-!
# Reserving a constant factor for the verifier

One can ask for the later routing test at one 1024th of the dyadic
budget. The only change in the forward reduction is a larger cutoff.
In particular the exponent of the sparse lower bound is unchanged.
-/

namespace SuperlinearMcsp.Reserve

open SingleBatch Selection

set_option exponentiation.threshold 300

variable {A H h w : ℕ}

def budget (A H : ℕ) := CompileValue.allowance A H / 1024
def cut (A : ℕ) := Transfer.cutoff (1024*MatchingBatch.constant) A

theorem transfer (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (ha : 0 < A)
    (hn : cut A ≤ (wordBits h).log2)
    {p : ParityProbe (2^h*w)} (hr : ParityProbe.Admits (2^h) w p)
    (hs : p.cost + 2^h*w ≤ 2^h*h*2^(h.log2/(8*A)+1)) :
    Nonempty (TwoScales.Test (wordBits h) (budget A (wordBits h))) := by
  obtain ⟨r,g,hsize,he⟩ := MatchingBatch.transfer hh hw hr
  apply TwoScales.test_exists
  refine ⟨r,g,?_,he⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
  rw [Nat.mul_comm _ 1024]
  apply MatchingBatch.route hh ha hn _ hs
  rw [Nat.mul_assoc 1024, Nat.mul_assoc 1024]
  exact Nat.mul_le_mul_left _ hsize

def Excludes (A : ℕ) :=
  ∃ M, ∀ H, M ≤ H → ¬ Nonempty (TwoScales.Test H (budget A H))

def Later := ∀ H₀, Admissible H₀ → Excludes (Trigger.denominator H₀)

theorem sparse (ha : 0 < A) (he : Excludes A) :
    ∃ N : ℕ, ∀ h k w : ℕ, N ≤ h → k = 2^h → 2^267*h ≤ w →
      ∀ p : ParityProbe (k*w), ParityProbe.Admits k w p →
        k*h*2^(h.log2/(8*A)+1) ≤ p.cost + k*w := by
  obtain ⟨M,hm⟩ := he
  refine ⟨max 256 (max M (2^cut A)),?_⟩
  intro h k w hn hk hw p hp
  subst k
  have hh : 256 ≤ h := by omega
  have hl := (lengths hh).2.2.1
  have hd : cut A ≤ (wordBits h).log2 :=
    (Nat.le_log2 (by omega : wordBits h ≠ 0)).mpr (by omega)
  exact le_of_not_gt fun hs ↦ hm (wordBits h) (by omega) (transfer hh hw ha hd hp hs.le)

theorem conclusions (ha : 0 < A) (he : Excludes A) : ParityProbe.Conclusions (8*A) := by
  obtain ⟨N,hN⟩ := sparse ha he
  have hu : Claims.UniformAt (↑(8*A : ℕ) : ℝ)⁻¹ := by
    refine Outer.uniform_at (h₀ := N) (by omega) ?_
    intro h k w hn hk hw R hr
    have hh := hN h k w hn hk hw _ (ParityProbe.ordinary_admits hr)
    simp only [ParityProbe.cost,ParityProbe.ordinary,zero_add] at hh
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))).trans hh
  refine ⟨⟨max 1 N,?_⟩,hu,Claims.fixed_at hu⟩
  intro h k w hn hk hw p hp
  have hh := hN h k w (by omega) hk hw p hp
  have hpos : 0 < h := by omega
  have hb := (Roots.dyadic hpos (by omega : 0 < 8*A)).2
  rw [Real.rpow_add (by positivity : 0 < (h : ℝ)),Real.rpow_one,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
  rw [Nat.pow_succ,Nat.mul_comm _ 2] at hh
  exact_mod_cast hh

theorem no_first (none : ∀ H, ¬ Admissible H) : Excludes (2^41) := by
  obtain ⟨M,hM⟩ := ScaleTransfer.no_first none
  refine ⟨M,?_⟩
  rintro H hH ⟨t⟩
  obtain ⟨r,g,hsize,he⟩ := t.feasible
  exact hM H hH ⟨r,g,hsize.trans (Nat.div_le_self _ _),he⟩

theorem conditional (later : Later) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → sigmaDenominator j = d) ∧ ParityProbe.Conclusions d := by
  obtain ⟨d,N,hd,hs,hchoice⟩ := stabilizes
  refine ⟨d,N,hd,hs,?_⟩
  rcases hchoice with ⟨rfl,h⟩ | ⟨H,h,_,rfl⟩
  · rw [show (2:ℕ)^44 = 8*2^41 by decide]
    exact conclusions (by decide : 0 < 2^41) (no_first h)
  · have hh := h.1
    have hl := Nat.log2_le_self H
    rw [show 2^27*H = 8*Trigger.denominator H by unfold Trigger.denominator; omega]
    exact conclusions (by unfold Trigger.denominator; omega) (later H h)

end SuperlinearMcsp.Reserve
