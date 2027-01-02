/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMProducts
import SuperlinearMcsp.VMStaged

/-!
# Connecting the shared-word output arrays to the VM group frames
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open Expr ProgramISA WordRead Streams Evaluator RankedLeaves Slices
open Accounting (Wiring packetStream packetStreamLength StreamRef)
open Control (Format)
open StreamStage (After ptr buf stop)
open scoped Classical

variable {a k i H n base bank d pc frames : ℕ} {f : Format} {s t : Data a}
  {w : Wiring} {z : Bits}

theorem widths (hw : w.Valid f) (hz : z.length = w.sharedBits f) :
    SharedTape.sizes (SharedTape.assign w z).shared = SharedTape.sizes w.shared := by
  rw [Accounting.Wiring.sharedBits, Accounting.sharedStreams_eq_flatten _ _ hw,
    ← SharedTape.total_length] at hz
  exact (SharedTape.receive_exact _ _ hz).1

theorem same_group (hw : w.Valid f) (hz : z.length = w.sharedBits f) (g : Accounting.Group) :
    group g.short ((SharedTape.assign w z).inputs g) = group g.short (w.inputs g) := by
  unfold group
  rw [show ((SharedTape.assign w z).inputs g).map shape = (w.inputs g).map shape from
    SharedTape.same_shape (widths hw hz) g]

theorem same_time (hw : w.Valid f) (hz : z.length = w.sharedBits f) (H : ℕ) :
    total f H (SharedTape.assign w z) = total f H w := by
  have he : queries (SharedTape.assign w z) f H = queries w f H := by
    unfold queries
    apply congrArg List.sum
    change (w.groups.map _) = _
    apply List.map_congr_left
    intro g _
    simp only [ranks,same_group hw hz]
  rw [total,total,he]
  rfl

theorem assigned_length (hw : w.Valid f) (hz : z.length = w.sharedBits f)
    (hi : i < w.shared.length) :
    (packetStream f.positions ((SharedTape.assign w z).packet (.shared i))).length =
      packetStreamLength f.positions w.shared[i] := by
  have hs := widths hw hz
  have he := SharedTape.endpoint_equiv (w := w) hs (.shared i)
  have hc : i < (SharedTape.assign w z).shared.length := by
    rwa [SharedTape.same_size hs]
  have hv : (SharedTape.assign w z).Valid f := SharedTape.valid hs hw
  change ((SharedTape.assign w z).packet (.shared i)).map List.length =
    (w.packet (.shared i)).map List.length at he
  simp only [Wiring.packet,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hc,Option.getD_some] at he ⊢
  rw [packetStreamLength,Accounting.packetStream_eq_flatten
    (hv.sharedPacketsSized _ (List.getElem_mem hc)),Accounting.packetStream_eq_flatten
    (hw.sharedPacketsSized _ (List.getElem_mem hi)),List.length_flatten,List.length_flatten,he]

theorem last_word (hi : i < w.shared.length) (k base : ℕ) (f : Format) :
    StreamStage.start base k w f i +
        Timeout.blocks k (packetStreamLength f.positions w.shared[i]) ≤ stop base k w f := by
  let g := fun p : Accounting.Packet ↦ Timeout.blocks k (packetStreamLength f.positions p)
  have hu : ((w.shared.take i).map g).sum + g w.shared[i] ≤ (w.shared.map g).sum := by
    conv => rhs; rw [← List.take_append_drop (i+1) w.shared,List.map_append,List.sum_append,
      List.take_add_one,List.getElem?_eq_getElem hi,List.map_append,List.sum_append]
    simp
  rw [StreamStage.start,SharedStreams.streamStart,stop,add_assoc]
  exact Nat.add_le_add_left hu _

def Preserved (s : Data a) (limit i n : ℕ) : Prop := i < limit ∧ Cell s i n

def Source (s : Data a) (base k : ℕ) (w : Wiring) (f : Format) (i : ℕ) : StreamRef → Prop
  | .shared j => j < w.shared.length ∧ Preserved s (ptr base w) i (ptr base w+j)
  | .external j =>
    let bs := packetStream f.positions (w.packet (.external j))
    ∃ l p, Preserved s (ptr base w) i l ∧ Preserved s (ptr base w) l p ∧
      10 ≤ p ∧ p + Timeout.blocks k bs.length ≤ ptr base w ∧ Tape s k p bs

/-- Only stream lengths, references and external words are required here.
No shared contents have been drawn yet. -/
structure Plan (s : Data a) (f : Format) (k base frames : ℕ) (w : Wiring) : Prop where
  low : 10 ≤ base
  bound : stop base k w f ≤ localSize a
  count : Countdown.Value s 8 w.groups.length
  zero : Countdown.Value s 9 0
  cache : ∀ i, i < w.groups.length →
    Preserved s (ptr base w) (field f.d frames (i+1) 0)
      (cached f (group (item w i).short (w.inputs (item w i))))
  ports : ∀ i, i < w.groups.length → ∀ j (hj : j < (item w i).endpoints.length),
    Source s base k w f (field f.d frames (i+1) (j+1)) (item w i).endpoints[j].source

theorem Preserved.after (h : Preserved s (ptr base w) i n) (ha : After s t base k w f z) :
    Cell t i n := by
  obtain ⟨hl,lo,hi,hv,he⟩ := h
  have hu := word_val (hi.trans_le (localSize_le a))
  exact ⟨lo,hi,hv,(ha.outside _ (by rw [hu]; omega) (Or.inl (by rwa [hu]))).trans he⟩

theorem Source.after {r : StreamRef} (h : Source s base k w f i r)
    (hw : w.Valid f) (hz : z.length = w.sharedBits f) (ha : After s t base k w f z)
    (hb : 10 ≤ base) (hl : stop base k w f ≤ localSize a) :
    Port t k i (packetStream f.positions ((SharedTape.assign w z).packet r)) := by
  cases r with
  | shared j =>
    obtain ⟨hj,hi⟩ := h
    let l := StreamStage.start base k w f j
    have hu := (last_word hj k base f).trans hl
    have hptr : ptr base w + j < localSize a := by
      unfold stop buf at hl
      omega
    have hm : 10 ≤ ptr base w := by unfold ptr;omega
    have hd : 10 ≤ l := by unfold l StreamStage.start SharedStreams.streamStart buf;omega
    have hv : l < 2 ^ a := by
      have hh : localSize a < 2^a := by
        have hlow : 10 ≤ localSize a := by omega
        have hpos : 2 ≤ a := by
          by_contra! hsmall
          have h : a-2 = 0 := by omega
          simp [localSize,h] at hlow
        exact Nat.pow_lt_pow_right (by decide) (by omega : a - 2 < a)
      exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hu) hh
    refine ⟨_,l,hi.after ha,⟨by omega,hptr,hv,ha.pointers _ hj⟩,hd,?_,?_⟩
    · rw [assigned_length hw hz hj]
      exact hu
    · intro u hm
      rw [assigned_length hw hz hj] at hm
      exact ha.words j u hj hm
  | external j =>
    obtain ⟨l,p,hi,hl,hp,hend,ht⟩ := h
    refine ⟨l,p,hi.after ha,hl.after ha,hp,ht.fits,?_⟩
    intro u hu
    change u < Timeout.blocks k (packetStream f.positions (w.packet (.external j))).length at hu
    have hr := ht.fits
    have hx : p+u < localSize a := by omega
    have he := word_val (hx.trans_le (localSize_le a))
    exact (ha.outside _ (by rw [he];omega) (Or.inl (by rw [he];omega))).trans (ht.data u hu)

theorem Plan.after (h : Plan s f k base frames w)
    (hw : w.Valid f) (hz : z.length = w.sharedBits f) (ha : After s t base k w f z) :
    Stored t f k frames (SharedTape.assign w z) := by
  have hh : 10 ≤ ptr base w := by have := h.low;unfold ptr;omega
  have ht := h.bound
  have hp : ptr base w ≤ localSize a := by unfold stop buf at ht;omega
  have eq (n : ℕ) (hn : 8 ≤ n) (hn' : n < 10) :
      t (wordOfNat (a-1) n) = s (wordOfNat (a-1) n) := by
    have he := word_val (a := a-1) (n := n) ((by omega : n < localSize a).trans_le (localSize_le a))
    exact ha.outside _ (by rwa [he]) (Or.inl (by rw [he];omega))
  refine ⟨by rw [Countdown.Value,eq 8 (by decide) (by decide)]; exact h.count,
    by rw [Countdown.Value,eq 9 (by decide) (by decide)]; exact h.zero,?_⟩
  intro i hi
  change Frame t f k frames (i+1) (item w i).short ((SharedTape.assign w z).inputs (item w i))
  constructor
  · rw [same_group hw hz]
    exact (h.cache i hi).after ha
  · intro j hj
    have hj' : j < (item w i).endpoints.length := by simpa [Wiring.inputs] using hj
    simp only [Wiring.inputs,List.getElem_map]
    exact (h.ports i hi j hj').after hw hz ha h.low h.bound

end SuperlinearMcsp.WordBlock.VM.Rank
