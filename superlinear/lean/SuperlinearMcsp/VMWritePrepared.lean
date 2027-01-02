/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteAddresses

/-!
# The completed table is a valid plan for both verified suffixes
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} (S : Spec D N M g k base frames W a f w c ro Inv)

namespace Finish

variable (h : Placed S s) (ht : AgreeBelow (localSize a) (Expr.set s 8 (N*2^g)) t)
include h ht

theorem before : StreamStage.Before t base w f := by
  have hl := (Setup.bounds S).1
  refine ⟨reg ht hl (by decide) (by decide) h.count,
    reg ht hl (by decide) (by decide) h.lengths,
    reg ht hl (by decide) (by decide) h.pointers,
    reg ht hl (by decide) (by decide) h.buffer,?_⟩
  intro i hi
  have hb := S.base_low
  have hu : base + w.shared.length ≤ localSize a := S.table_end.2.2.2.1
  rw [same ht hl (by omega : base+i < localSize a) (by omega)]
  exact h.sizes i hi

theorem external (hq : q < N*2^g) :
    Rank.Source t base k w f (field D frames (q+1) 1) (.external q) := by
  have hl := (Setup.bounds S).1
  obtain ⟨_,_,hp,hs,hh⟩ := S.table_end
  obtain ⟨p,hp',h₀,h₁,h₂⟩ := h.indirect q hq
  have hi := S.line hq
  exact ⟨indirectBase W N g base + q,p,
    saved ht hl (S.address hq S.dim_pos) (h.ext q hq) (hi.2.2.trans hh),
    saved ht hl hi hp' (by omega),h₀,h₁.trans hp,tape ht hl h₀ h₂⟩

theorem port (hq : q < N*2^g) (hj : j < (Rank.item w q).endpoints.length) :
    Rank.Source t base k w f (field D frames (q+1) (j+1))
      ((Rank.item w q).endpoints[j]'hj).source := by
  cases j with
  | zero =>
    rw [S.external_endpoint q hq]
    exact external S h ht hq
  | succ j =>
    have hj' : j+1 < D := hj.trans_eq (S.endpoints q hq)
    let e : Fin (D-1) := ⟨j,by omega⟩
    have hh := S.idx_bound q hq e
    have hb : (j+1)+1 ≤ D := by omega
    change Rank.Source t base k w f (field D frames (q+1) (e.val+2))
      ((Rank.item w q).endpoints[e.val+1]'hj).source
    rw [S.shared_endpoint q hq e]
    exact ⟨hh,saved ht (Setup.bounds S).1 (S.address hq hb) (h.shared q hq e)
      (S.shared_fits hh)⟩

theorem plan (hd : f.d = D) (hinv : Inv u) : Rank.Plan t f k base frames w := by
  have hl := (Setup.bounds S).1
  obtain ⟨hr,hb,hp,hs,hh⟩ := S.table_end
  refine ⟨S.base_low,S.stop_bound,?_,?_,?_,?_⟩
  · rw [S.groups]
    unfold Countdown.Value
    rw [← ht _ (by rw [word_val (by exact lt_of_lt_of_le (by omega) (localSize_le a))];omega)]
    exact Countdown.self _ _ (by omega)
  · unfold Countdown.Value
    rw [same ht hl (by omega : 9 < localSize a) (by decide)]
    exact h.zero
  · intro q hq
    rw [S.groups] at hq
    rw [hd]
    exact saved ht hl (S.address hq (Nat.zero_le _)) (h.cache q hq) (S.cache_fits hinv hq)
  · intro q hq j hj
    rw [S.groups] at hq
    rw [hd]
    exact port S h ht hq hj

theorem correct (hd : f.d = D) (hinv : Inv u) :
    Rank.Plan t f k base frames w ∧ StreamStage.Before t base w f :=
  ⟨plan S h ht hd hinv,before S h ht⟩

end Finish

end SuperlinearMcsp.WordBlock.VM.Write
