/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingSortCost
import SuperlinearMcsp.ParityBounds

/-!
# Proposition 9 at the least power of sixteen above h squared
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open SingleBatch ParityCost
open MatchingSort (from_support value Correct ungroup sorting)

variable {h w : ℕ}

set_option exponentiation.threshold 300
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

/-- All primary inputs are charged. The nine calls cost at most 9·31/15
times the row coefficient, followed by 512 units for sorting and two for
the primary inputs. -/
def constant := 1488000514

theorem primary (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    Router.inputs (wordBits h) ≤ 2 * batch h * (2^h*w) := by
  have := (stages hh).2
  have hu : wordBits h ≤ w := by unfold wordBits; omega
  calc
    _ ≤ 4 * (2^wordBits h * w) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hu)
    _ = 2 * (2 * 2^wordBits h) * w := by rw [← Nat.mul_assoc 2 2]; ring
    _ = _ := by rw [← (lengths hh).2.1]; ac_rfl

theorem total (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (S : ℕ) :
    Router.inputs (wordBits h) +
      (9 * budget h w (scale * (S + 2^h*w)) (levels h) + 512 * batch h * (2^h*w)) ≤
      constant * batch h * (S + 2^h*w) := by
  have hr := estimate (by omega : 2 ≤ h) (by decide : 27 ≤ scale) S w
  have hp := primary hh hw
  have hu := Nat.mul_le_mul_left (batch h) (Nat.le_add_left (2^h*w) S)
  unfold constant
  unfold scale at hr ⊢
  simp only [Nat.mul_assoc] at hp hr ⊢
  omega

theorem evaluator (D : Config h w) (p : ParityProbe (2^h*w))
    (hr : ParityProbe.Admits (2^h) w p) :
    ∃ s : MatchingSort.Lists h w, Correct D s p.weight ∧
      Computes (RouterPins.ports (wordBits h)) (value D s p.weight)
        (9 * budget h w (scale * (p.cost + 2^h*w)) (levels h) + 512 * batch h * (2^h*w)) := by
  obtain ⟨s,hs⟩ := from_support D (ParityProbe.contains hr) (ParityProbe.size_upper hr)
  refine ⟨s,hs _ _ p.supported (ParityProbe.normalized hr),?_⟩
  have hh := D.hh
  have hw := D.hw
  have ha := sorting (le_refl 512) hh hw
    (ShortCompiler.blankScans _ _ _ _ (MatchingSort.size_eq hh) (ThreeStage.block_eq hh))
    (Nat.mul_le_mul_left _ (by omega))
  exact SortGate.build ha ((build D p.weight (costs D p) (levels h) s).pull (ungroup hh))

theorem transfer (hh : 256 ≤ h) (hw : 2^267*h ≤ w) {p : ParityProbe (2^h*w)}
    (hr : ParityProbe.Admits (2^h) w p) :
    Enumeration.Feasible (Router.inputs (wordBits h))
      (constant * batch h * (p.cost + 2^h*w)) (Router.check (wordBits h)) := by
  obtain ⟨D⟩ := config hh hw
  obtain ⟨s,hcorrect,himpl⟩ := evaluator D p hr
  obtain ⟨r,g,hsize,he⟩ := himpl.output (RouterPins.read (wordBits h)) RouterPins.wired
  refine ⟨r,g,hsize.trans (total hh hw p.cost),?_⟩
  intro x hx
  apply CompileValue.boolean
  rw [he x hx,hcorrect,RouterPins.read,RouterPins.restore x hx]
  exact if_congr ((Router.check_pack _).trans (Router.check_iff _).symm) rfl rfl

theorem ordinary (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    {R : Research.B2.Circuit (2^h*w+2^h*w)} (hr : Claims.Admits (2^h) w R) :
    Enumeration.Feasible (Router.inputs (wordBits h))
      (constant * batch h * (R.cost + 2^h*w)) (Router.check (wordBits h)) := by
  simpa only [ParityProbe.cost,ParityProbe.ordinary,zero_add] using
    transfer hh hw (ParityProbe.ordinary_admits hr)

theorem route {h w S C R A : Nat} (hh : 256 ≤ h) (hA : 0 < A)
    (hn : Transfer.cutoff C A ≤ (wordBits h).log2)
    (construction : R ≤ C * batch h * (S + 2 ^ h * w))
    (small : S + 2 ^ h * w ≤ 2 ^ h * h * 2 ^ (h.log2 / (8 * A) + 1)) :
    R ≤ 2 ^ wordBits h * wordBits h * 2 ^ ((wordBits h).log2 / (4 * A)) := by
  let H := wordBits h
  let e := h.log2 / (8 * A) + 1
  obtain ⟨_, hlen, hle, _⟩ := lengths hh
  have hl : h.log2 ≤ H.log2 :=
    (Nat.le_log2 (by dsimp [H]; omega : H ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega)) hle)
  have hcost : 2 * C * 2 ^ e ≤ 2 ^ (H.log2 / (4 * A)) := by
    have hl' : e ≤ H.log2 / (8 * A) + 1 := Nat.succ_le_succ (Nat.div_le_div_right hl)
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl'))
      (Transfer.dyadic hA hn)
  calc
    R ≤ C * batch h * (2 ^ h * h * 2 ^ e) :=
      Nat.le_trans construction (Nat.mul_le_mul_left _ small)
    _ = C * (batch h * 2 ^ h) * h * 2 ^ e := by ac_rfl
    _ = 2 ^ H * h * (2 * C * 2 ^ e) := by rw [hlen]; unfold H; ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) hcost

theorem one_length {A : ℕ} (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (ha : 0 < A) (hn : Transfer.cutoff constant A ≤ (wordBits h).log2)
    {p : ParityProbe (2^h*w)} (hr : ParityProbe.Admits (2^h) w p)
    (hs : p.cost + 2^h*w ≤ 2^h*h*2^(h.log2/(8*A)+1)) :
    Enumeration.Feasible (Router.inputs (wordBits h))
      (CompileValue.allowance A (wordBits h)) (Router.check (wordBits h)) := by
  obtain ⟨r,g,hg,he⟩ := transfer hh hw hr
  exact ⟨r,g,route hh ha hn hg hs,he⟩

end SuperlinearMcsp.MatchingBatch
