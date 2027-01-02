/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRegisterScale

/-!
# The common machine parameters are fixed before the graph and its input
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open WordRead LaterScale PrimeScale VerifierSize FinalLayer RegularNetwork.Family
open scoped Classical

variable {H₀ H c n : ℕ}

open LayoutFit Accounting

variable {d C : ℕ}

structure Settings (H₀ H d c C : ℕ) : Prop where
  size : Room H₀ H
  stream : ∀ w, Size H₀ H d c w → StreamStage.Budget H₀ H d w
  rank : Rank.Fits (format H d) H (wordIndex H) (wordSize H)
  image : inputSize H₀ H + inputSize H₀ H / wordSize H ≤ half (wordSize H)
  price : Rank.allowance H₀ H ((C+126)+Frontend.extra d) ≤ inputSize H₀ H / wordSize H

theorem settings (f : FirstScale.Fixed H₀) (d c C : ℕ) :
    ∃ M, ∀ H, M ≤ H → Settings H₀ H d c C := by
  obtain ⟨N,hN⟩ := room_eventually f
  obtain ⟨P,hP⟩ := StreamStage.eventual f c d
  obtain ⟨M,hM⟩ := Rank.eventual f c d
  obtain ⟨K,hK⟩ := Rank.storage f ((C+126)+Frontend.extra d)
  obtain ⟨L,hL⟩ := JPacking.loader_fits_eventually f
  exact ⟨N+P+M+K+L, fun H hh ↦ ⟨hN H (by omega), hP H (by omega),
    (hM H (by omega)).fits,(hL H (by omega)).2.1,hK H (by omega)⟩⟩

namespace Settings

variable (b : Settings H₀ H d c C)
include b

theorem location (K : Weighted.Kernel 2) {i m : ℕ} (h : 7*i + m ≤ Rank.allowance H₀ H C) :
    Frontend.start H₀ H d (18+i) + m ≤ half (wordSize H) := by
  have hh : 7*(18+i)+m ≤ Rank.allowance H₀ H (C+126) := by
    have hpos : 1 ≤ LaterScale.m H₀ H * Y H₀ H * U H + 2^(H/2) :=
      le_trans (Nat.two_pow_pos _) (Nat.le_add_left _ _)
    unfold Rank.allowance at h ⊢
    rw [add_mul]
    omega
  have hc := (Frontend.charge K d hh).trans b.price
  have hi := b.image
  unfold Frontend.start
  omega

theorem access {g L : ℕ} {S V E : Type} [Fintype S] [Fintype V] [Fintype E]
    {u : Column.Tape S L} {D : Bits} {w : Wiring} {h : L = g+j H}
    {R : Design V E S L (d-1) (j H) n (index H₀ H) H}
    {loc : Slot → ℕ} {ro : Data (wordSize H)}
    (hr : R.Exact h (format H d) u D w)
    (hs : Safe (wordSize H) (wordIndex H) Choices.origin g (j H) L S)
    (hm : keyWidth g (j H) (span (d-1) (j H) n) ≤ H/2)
    (hb : keyWidth g (j H) n + (j H+(H.log2+1)) ≤ H/2)
    (hw : Size H₀ H d c w)
    (hload : ∀ i, Loaded ro (loc i) (H/2) (R.tables (j H+(H.log2+1)) i))
    (hD : Image.Input ro D) (hlen : D.length = inputSize H₀ H) :
    Access (f := format H d) h R u D w (wordSize H) (wordIndex H) Choices.origin loc ro := by
  have hi := b.size.room
  have ha := b.size.word
  have hc := b.size.localSpace
  have hp := b.stream _ hw
  refine ⟨hr,hs,b.rank,hp.ready,hm,hb,by omega,by omega,?_,
    fun i hi ↦ hp.wordLength _ (List.getElem_mem hi),hload,hD,hlen,hlen.le.trans b.size.input⟩
  unfold keyWidth at hb
  omega

end Settings

end SuperlinearMcsp.WordBlock.VM.Columns
