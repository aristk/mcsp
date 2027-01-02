/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteSweep

/-!
# Passing the length table to the column sweep
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} {S : Spec D N M g k base frames W a f w c ro Inv}

theorem Prefix.start (S : Spec D N M g k base frames W a f w c ro Inv)
    (hi : Inv s) (h₀ : Countdown.Value s 0 (M*2^g)) (h₁ : Countdown.Value s 1 base)
    (h₂ : Countdown.Value s 2 (base+M*2^g)) (h₃ : Countdown.Value s 3 (base+2*M*2^g))
    (h₁₁ : Countdown.Value s 11 (externalBase W base))
    (hs : ∀ i (hi : i < w.shared.length), s (wordOfNat (a-1) (base+i)) =
      wordOfNat a (packetStreamLength f.positions (w.shared[i]'hi))) :
    Prefix S 0 s := by
  refine ⟨hi,S.shared.symm ▸ h₀,h₁,?_,?_,?_,hs,?_,?_,?_,?_,?_⟩
  · rw [StreamStage.ptr,S.shared]
    exact h₂
  · rw [StreamStage.buf,StreamStage.ptr,S.shared]
    rw [mul_assoc 2 M,two_mul,← add_assoc] at h₃
    exact h₃
  · simpa [cursor,externalBlockPrefix] using h₁₁
  all_goals intro q hq;omega

theorem prepared_of_length (step : RowStep S U)
    (hstack : localSize a + 3 ≤ half a) (hg : 2^g < 2^a)
    (hd : f.d = D) (hs : Inv s)
    (hlen : Effect (lengthPhase g base a c) ro (Setup.state M g base W s) T u 1)
    (ht : T ≤ lengthLimit M g U) (hp : Prefix S 0 u) (hz : Countdown.Value u 9 0) :
    (run D N M g k base frames W a c).Runs ro s (timeBound D N M g U (externalBitTotal N g f w))
      (fun v ↦ Rank.Plan v f k base frames w ∧ StreamStage.Before v base w f) := by
  obtain ⟨t,hg',hp'⟩ := group_pass step hstack hg hp hz
  exact prepared_of_passes S hstack hd hs hlen hg' ht le_rfl hp'

end SuperlinearMcsp.WordBlock.VM.Write
