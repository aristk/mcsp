/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteAdvance

/-!
# Packing an external stream without disturbing earlier groups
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

namespace Tail

variable {len rem : ℕ} {bs : Bits}

theorem preserved (hs : External.PackOutput r i p k bs Inv s t)
    (hl : 16 ≤ localSize a) (hj : j < localSize a) (hne : j ≠ 12 ∧ j ≠ 15)
    (hout : j < p ∨ p + Timeout.blocks k bs.length ≤ j) :
    t (wordOfNat (a-1) j) = s (wordOfNat (a-1) j) := by
  have he := word_val (hj.trans_le (localSize_le a))
  have hd : ∀ l < 16, j ≠ l → wordOfNat (a-1) j ≠ wordOfNat (a-1) l := by
    intro l h h' heq
    have := congrArg Fin.val heq
    rw [he,word_val ((h.trans_le hl).trans_le (localSize_le a))] at this
    exact h' this
  exact hs.2.2.2.2.2.2.2.1 _ (by rwa [he]) (hd _ (by decide) hne.1)
    (hd _ (by decide) hne.2) (by rwa [he])

theorem pack_advance (S : Spec D N M g k base frames W a f w c ro Inv)
    (hc : ExprCostBound U c) (hf : localSize a + U + 128 ≤ half a) (hg : 2^g < 2^a)
    (b : Fin N) (i : Fin (2^g)) (rem : ℕ) (s : Data a)
    (he : bs = externalBits w f (i.val+2^g*b.val))
    (hfit : p + Timeout.blocks k bs.length ≤ localSize a) (hp : S.frameStart ≤ p)
    (hlen : bs.length + a ≤ 2^a) (hs : Inv s) (h8 : Countdown.Value s 8 i.val)
    (h9 : Countdown.Value s 9 (rem+1)) (h11 : Countdown.Value s 11 p)
    (h13 : Countdown.Value s 13 p) (h14 : Countdown.Value s 14 bs.length) :
    ∃ t, Effect (External.pack k 13 14 (c.bit b) ;;ᵥ advanceRow k) ro s
        (55 + (U+72)*bs.length) t 1 ∧
      Inv t ∧ Countdown.Value t 8 (i.val+1) ∧ Countdown.Value t 9 rem ∧
      Countdown.Value t 11 (p + Timeout.blocks k bs.length) ∧ Slices.Tape t k p bs ∧
      ∀ j, j < localSize a → (j < 4 ∨ 16 ≤ j) →
        (j < p ∨ p + Timeout.blocks k bs.length ≤ j) →
        t (wordOfNat (a-1) j) = s (wordOfNat (a-1) j) := by
  subst bs
  let bs := externalBits w f (i.val+2^g*b.val)
  have hl := (Setup.bounds S).1
  have hr := S.low.trans hp
  have ht := (depth_le_cost _).trans (hc.bit b)
  obtain ⟨u,hpack,hu⟩ := External.pack_run (ro := ro) (bs := bs) k p i.val S.frameStart
    (c.bit b) Inv S.inv_stable S.width hfit S.low hp (by omega) (by omega) hs h8 h13 h14
    (fun l v hv h h₈ h₁₅ ↦ S.bit_value b i l v h h₈ hv h₁₅)
  have hu9 : Countdown.Value u 9 (rem+1) := by
    rw [Countdown.Value,preserved hu hl (by omega) (by decide) (Or.inl (by omega))]
    exact h9
  have hu11 : Countdown.Value u 11 p := by
    rw [Countdown.Value,preserved hu hl (by omega) (by decide) (Or.inl (by omega))]
    exact h11
  have hi := (Nat.succ_le_of_lt i.isLt).trans_lt hg
  have ha := advance_effect ro S.width hl (by omega) hi hu.2.1 hu9 hu11 hu.2.2.2.1 hlen hfit
  have hm := Nat.mul_le_mul_right bs.length (Nat.add_le_add_right (hc.bit b) 72)
  have hw := (hpack.prepend ha).mono (U := 55 + (U+72)*bs.length) (by
    rw [Nat.mul_comm bs.length]
    omega)
  have hrem := (Countdown.read ro (by omega) h9).lt
  obtain ⟨h₈,h₉,h₁₁⟩ := result_cells hl (hfit.trans_lt S.table_end.2.2.2.2) hi
    (by omega : rem < 2^a) u
  refine ⟨_,hw,result_inv S hu.1 _ _ _,h₈,h₉,h₁₁,⟨hfit,?_⟩,?_⟩
  · intro j hj
    rw [unchanged hl (by omega) (.inr (by omega))]
    exact hu.2.2.2.2.2.2.1.data j hj
  · intro j hj hj' hout
    rw [unchanged hl hj hj',preserved hu hl hj (by omega) hout]

end Tail

end SuperlinearMcsp.WordBlock.VM.Write
