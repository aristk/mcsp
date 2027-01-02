/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ParityTransfer

/-!
# The sparse parity bound from the remaining routing exclusion

A single reciprocal exponent works for the parity lemma, the uniform
MCSP bound and its fixed-threshold specialization. The first routing
test is needed only in the second branch.
-/

noncomputable section

namespace SuperlinearMcsp.ParityProbe

open Research.B2 Claims Transfer Selection CompileValue

set_option exponentiation.threshold 300

def SparseAt (σ : ℝ) : Prop :=
  ∃ h₀ : ℕ, ∀ h k w : ℕ, h₀ ≤ h → k = 2^h → 2^267*h ≤ w →
    ∀ p : ParityProbe (k*w), Admits k w p →
      (k : ℝ) * (h : ℝ) ^ (1+σ) ≤ ((p.cost + k*w : ℕ) : ℝ)

def ordinary {n : ℕ} (R : Circuit (n+n)) : ParityProbe n := ⟨0,R⟩

theorem ordinary_eq {n : ℕ} (R : Circuit (n+n)) (x : Fin (n+n) → Bool) :
    (ordinary R).score x = TestField.value (R.eval x) := by
  have he (z : Fin 0 → Bool) : Fin.append x z = x := by
    funext j
    exact Fin.append_left x z j
  simp only [score,ordinary,he]
  refine Finset.sum_eq_single (fun _ : Fin 0 ↦ false) ?_ ?_
  · intro j _ hj
    exact (hj (Subsingleton.elim _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem ordinary_admits {k w : ℕ} {R : Circuit (k*w+k*w)} (h : Claims.Admits k w R) :
    Admits k w (ordinary R) := by
  refine ⟨fun x hx ↦ ?_,?_⟩
  · rw [ordinary_eq,h.1 x hx]
    rfl
  · have hn (b : Bool) : TestField.value b ≠ 0 ↔ b = true := by cases b <;> decide
    simpa only [accepted,ordinary_eq,hn] using h.2

theorem SparseAt.ordinary_sparse {σ : ℝ} (h : SparseAt σ) (hσ : 0 < σ) :
    Claims.Sparse := by
  obtain ⟨M,hd⟩ := h
  refine ⟨1,σ,one_pos,hσ,M,?_⟩
  intro i k w hi hk hw R hr
  simpa only [one_mul,cost,ordinary,zero_add] using hd i k w hi hk hw _ (ordinary_admits hr)

theorem sparse {A : ℕ} (ha : 0 < A) (he : Excludes A) :
    SparseAt (↑(8*A : ℕ) : ℝ)⁻¹ := by
  obtain ⟨M,hm⟩ := he
  refine ⟨max 256 (max M (2^cutoff RoutingCompiler.constant A)),?_⟩
  intro h k w hn hk hw p hp
  subst k
  have hh : 256 ≤ h := by omega
  have hl := (lengths hh).2.2.1
  have hd : cutoff RoutingCompiler.constant A ≤ (wordBits h).log2 :=
    (Nat.le_log2 (by omega : wordBits h ≠ 0)).mpr (by omega)
  have hc : 2^h*h*2^(h.log2/(8*A)+1) ≤ p.cost+2^h*w :=
    le_of_not_gt fun hs ↦ hm (wordBits h) (by omega) (one_length hh hw ha hd hp hs.le)
  have hu := (Roots.dyadic (by omega : 0 < h) (by omega : 0 < 8*A)).2
  rw [Real.rpow_add (by positivity : 0 < (h : ℝ)),Real.rpow_one,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
  rw [Nat.pow_succ,Nat.mul_comm _ 2] at hc
  exact_mod_cast hc

def Conclusions (d : ℕ) :=
  SparseAt (d : ℝ)⁻¹ ∧ UniformAt (d : ℝ)⁻¹ ∧ FixedAt (d : ℝ)⁻¹

theorem consequences {A : ℕ} (ha : 0 < A) (he : Excludes A) : Conclusions (8*A) := by
  have hu := ScaleTransfer.uniform_at RoutingCompiler.compiler ha he
  exact ⟨sparse ha he,hu,fixed_at hu⟩

theorem no_first (none : ∀ H, ¬ Admissible H) : Conclusions (2^44) := by
  rw [show (2:ℕ)^44 = 8*2^41 by decide]
  exact consequences (by decide : 0 < 2^41) (ScaleTransfer.no_first none)

theorem witnessed {H : ℕ} (h : Admissible H) (he : Excludes (Trigger.denominator H)) :
    Conclusions (2^27*H) := by
  have hh := h.1
  have hl := Nat.log2_le_self H
  rw [show 2^27*H = 8*Trigger.denominator H by unfold Trigger.denominator; omega]
  exact consequences (by unfold Trigger.denominator; omega) he

theorem conditional (later : ScaleTransfer.Later) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → sigmaDenominator j = d) ∧ Conclusions d := by
  obtain ⟨d,N,hd,hs,hchoice⟩ := stabilizes
  refine ⟨d,N,hd,hs,?_⟩
  rcases hchoice with ⟨rfl,h⟩ | ⟨H,h,_,rfl⟩
  · exact no_first h
  · exact witnessed h (later H h)

theorem reduction {P : TwoScales.EvaluatorProgram} (hi : TwoScales.Implements P)
    (hc : TwoScales.Compression P) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → sigmaDenominator j = d) ∧ Conclusions d :=
  conditional (TwoScales.later hi hc)

end SuperlinearMcsp.ParityProbe
