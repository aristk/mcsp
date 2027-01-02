/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWritePrefix
import SuperlinearMcsp.VMWriteAddresses

/-!
# Resetting the row counter preserves the written prefix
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

theorem Prefix.complete (h : Prefix S (N*2^g) s) (hz : Countdown.Value s 9 0) :
    Placed S s := by
  refine ⟨h.count,h.lengths,h.pointers,h.buffer,hz,h.sizes,h.cache,h.ext,?_,h.shared⟩
  intro i hi
  obtain ⟨h₁,h₂,_⟩ := group_row_memory f w c ro Inv S ⟨i,hi⟩
  exact ⟨_,h.indirect i hi,le_trans (by decide : 10 ≤ 16) h₁,h₂,h.tape i hi⟩

theorem Prefix.reset (h : Prefix S r s) (hr : r ≤ N*2^g)
    (hj : 4 ≤ j) (hj' : j < 10) (m : ℕ) :
    Prefix S r (Expr.set s j m) := by
  obtain ⟨hl,_,_,hp,_⟩ := S.table_end
  have hh := (Setup.bounds S).1
  have hk : ∀ i, 10 ≤ i → i < localSize a → j < 10 →
      Expr.set s j m (wordOfNat (a-1) i) = s (wordOfNat (a-1) i) :=
    fun i hi hi' _ ↦ Expr.set_other s m (by omega) hi' (by omega)
  have he : Inv (Expr.set s j m) := S.inv_stable h.inv
    (fun x hx _ ↦ (set_keep _ _ (by omega : j < 16) hh x hx).symm)
  refine ⟨he,Countdown.other h.count _ (by omega) (by omega) (by omega),
    Countdown.other h.lengths _ (by omega) (by omega) (by omega),
    Countdown.other h.pointers _ (by omega) (by omega) (by omega),
    Countdown.other h.buffer _ (by omega) (by omega) (by omega),
    Countdown.other h.addr _ (by omega) (by omega) (by omega),
    ?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have := S.base_low
    unfold StreamStage.ptr at hp
    rw [hk _ (by omega) (by omega) hj', h.sizes i hi]
  · intro i hi
    have ha := S.address (hi.trans_le hr) (Nat.zero_le _)
    rw [hk _ ha.1 ha.2.2 hj', h.cache i hi]
  · intro i hi
    have ha := S.address (hi.trans_le hr) S.dim_pos
    rw [hk _ ha.1 ha.2.2 hj', h.ext i hi]
  · intro i hi
    have ha := S.line (hi.trans_le hr)
    rw [hk _ ha.1 ha.2.2 hj', h.indirect i hi]
  · intro i hi
    have h₀ : 16 ≤ cursor N g k base W f w i :=
      (group_row_memory f w c ro Inv S ⟨i,hi.trans_le hr⟩).1
    have ht := h.tape i hi
    refine ⟨ht.fits,?_⟩
    intro x hx
    rw [hk _ (by omega) (by have := ht.fits;omega) hj', ht.data x hx]
  · intro i hi l
    have ha := S.address (hi.trans_le hr) (by omega : l.val+2 ≤ D)
    rw [hk _ ha.1 ha.2.2 hj', h.shared i hi l]

end SuperlinearMcsp.WordBlock.VM.Write
