/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMSharedStreams

/-!
# A fixed VM stage for the shared sum in the forest evaluator
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.StreamStage

open WordBlock VM Code ProgramISA WordRead Accounting Weighted WeightedForest SharedStreams
open Control (Format)
open scoped Classical

variable {a k pc base : ℕ} {w : Wiring} {f : Format} {s ro : Data a} {nxt : Word a}

def reg (a i : ℕ) : Addr a := wordOfNat (a-1) i
def work (a : ℕ) := [reg a 0, reg a 1, reg a 2, reg a 3, reg a 4, reg a 5, reg a 6, reg a 7]

theorem registers (ha : 4 ≤ a) : (work a).map Fin.val = [0,1,2,3,4,5,6,7] := by
  have he : 8 ≤ 2 ^ (a-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ a-1)
  have hr (i : ℕ) (hi : i < 8) : (reg a i).val = i := word_val (by omega)
  simp [work,hr _ (by decide : 0 < 8),hr _ (by decide : 1 < 8),
    hr _ (by decide : 2 < 8),hr _ (by decide : 3 < 8),hr _ (by decide : 4 < 8),
    hr _ (by decide : 5 < 8),hr _ (by decide : 6 < 8),hr _ (by decide : 7 < 8)]

theorem distinct (ha : 4 ≤ a) : (work a).Nodup := by
  apply List.Nodup.of_map (f := Fin.val)
  rw [registers ha]
  decide

theorem small (ha : 4 ≤ a) (r : Addr a) (hr : r ∈ work a) : r.val < 8 := by
  have h := List.mem_map_of_mem (f := Fin.val) hr
  rw [registers ha] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

def ptr (base : ℕ) (w : Wiring) := base + w.shared.length
def buf (base : ℕ) (w : Wiring) := ptr base w + w.shared.length
def stop (base k : ℕ) (w : Wiring) (f : Format) := buf base w + Timeout.storedWords w f k
def cost (k : ℕ) (w : Wiring) (f : Format) :=
  20 * Timeout.storedWords w f k + 30 * w.shared.length + 20

def program (pc k : ℕ) (nxt : Word a) :=
  guessAllStreamsProg pc k (reg a 0) (reg a 1) (reg a 2) (reg a 3) (reg a 4)
    (reg a 5) (reg a 6) (reg a 7) nxt

theorem length : (program pc k nxt).length = 27 := rfl

structure Before (s : Data a) (base : ℕ) (w : Wiring) (f : Format) : Prop where
  count : s (reg a 0) = wordOfNat a w.shared.length
  lengths : s (reg a 1) = wordOfNat a base
  pointers : s (reg a 2) = wordOfNat a (ptr base w)
  buffer : s (reg a 3) = wordOfNat a (buf base w)
  sizes : ∀ i (hi : i < w.shared.length), s (wordOfNat (a-1) (base+i)) =
    wordOfNat a (packetStreamLength f.positions (w.shared[i]'hi))

def start (base k : ℕ) (w : Wiring) (f : Format) (i : ℕ) :=
  streamStart k f.positions w.shared (buf base w) i

/-- After the draws, each pointer is an absolute word address. Registers above
7 and the rest of the scratch memory are preserved outside the two output arrays. -/
structure After (s t : Data a) (base k : ℕ) (w : Wiring) (f : Format) (z : Bits) : Prop where
  outside : ∀ j : Addr a, 8 ≤ j.val →
    (j.val < ptr base w ∨ stop base k w f ≤ j.val) → t j = s j
  pointers : ∀ i, i < w.shared.length →
    t (wordOfNat (a-1) (ptr base w + i)) = wordOfNat a (start base k w f i)
  words : ∀ i j (hi : i < w.shared.length),
    j < Timeout.blocks k (packetStreamLength f.positions (w.shared[i]'hi)) →
    t (wordOfNat (a-1) (start base k w f i + j)) =
      wordOfNat a (wordBitsAt k (packetStream f.positions
        ((SharedTape.assign w z).packet (.shared i))) j)

theorem after (ha : 4 ≤ a) (hb : 8 ≤ base) (hw : w.Valid f)
    (hf : stop base k w f ≤ half a) {z : Bits} (hz : z.length = w.sharedBits f)
    {t : Data a} (ht : ∀ j, j ∉ work a →
      t j = writeAllStreams k f.positions s (ptr base w) (buf base w) w.shared z j) :
    After s t base k w f z := by
  unfold stop at hf
  have hptr : ptr base w + w.shared.length ≤ half a := le_trans (Nat.le_add_right _ _) hf
  have outside (j : Addr a) (hj : 8 ≤ j.val) := ht j (fun h ↦ not_lt.mpr hj (small ha j h))
  have mem (n : ℕ) (hn : 8 ≤ n) (hn' : n < half a) : 8 ≤ (wordOfNat (a-1) n).val := by
    rwa [word_val hn']
  constructor
  · intro j h h'
    rw [outside j h]
    apply writeAllStreams_outside hptr hf
    · unfold stop buf at h'
      omega
    · change j.val < buf base w ∨ buf base w + Timeout.storedWords w f k ≤ j.val
      unfold stop buf at *
      omega
  · intro i hi
    rw [outside _ (mem _ (by unfold ptr;omega) (by omega))]
    apply writeAllStreams_ptr hptr hf (Or.inr (Or.inr (Or.inl le_rfl))) hi
  · intro i j hi hj
    have hu : start base k w f i + j < half a := by
      unfold start streamStart
      let g := fun p : Packet ↦ Timeout.blocks k (packetStreamLength f.positions p)
      have hd : (w.shared.take i |>.map g).sum + g w.shared[i] ≤ (w.shared.map g).sum := by
        conv => rhs; rw [← List.take_append_drop (i+1) w.shared, List.map_append,
          List.sum_append, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append]
        simp
      change j < g w.shared[i] at hj
      change buf base w + (w.shared.map g).sum ≤ half a at hf
      change buf base w + (w.shared.take i |>.map g).sum + j < half a
      omega
    rw [outside _ (mem _ (by unfold start streamStart buf ptr;omega) hu)]
    have he := writeAllStreams_word (s := s) hw hz hptr hf
      (Or.inr (Or.inr (Or.inl le_rfl))) hi hj
    simp only [Wiring.packet]
    have hz' := hz
    rw [Wiring.sharedBits, sharedStreams_eq_flatten _ _ hw, ← SharedTape.total_length] at hz'
    have hlen : (SharedTape.assign w z).shared.length = w.shared.length :=
      SharedTape.same_size (SharedTape.receive_exact _ _ hz').1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [hlen]),Option.getD_some]
    exact he

theorem sem (K : Kernel 2) (ha : 4 ≤ a) (hk : wordWidth k = a)
    (hi : Installed ro pc (program pc k nxt)) (hb : 8 ≤ base)
    (hw : w.Valid f) (hf : stop base k w f ≤ half a)
    (hsize : ∀ p ∈ w.shared, packetStreamLength f.positions p < 2 ^ a)
    (hs : Before s base w f) {T : ℕ}
    (hnext : ∀ z, z.length = w.sharedBits f → ∀ t, After s t base k w f z →
      Sem ro t nxt T (w.groups.map (leafProduct K (SharedTape.assign w z) f)).prod) :
    Sem ro s (wordOfNat a pc) (T + cost k w f) (direct K f w) := by
  rw [cost, ← Nat.add_assoc, ← Nat.add_assoc]
  have hbuf : buf base w ≤ half a := le_trans (Nat.le_add_right _ _) hf
  have hptr : ptr base w ≤ half a := le_trans (Nat.le_add_right _ _) hbuf
  apply sem_guessAllStreams ha hk (distinct ha) hi
    (cont := fun z _ ↦ (w.groups.map (leafProduct K (SharedTape.assign w z) f)).prod)
    hs.count hs.lengths hs.pointers hs.buffer hs.sizes hsize hptr hbuf hf
    (Or.inr (Or.inl le_rfl)) (Or.inr (Or.inr (Or.inl (Nat.le_add_right _ _))))
    (Or.inr (Or.inr (Or.inl le_rfl)))
  · intro r hr
    exact Or.inl (le_trans (small ha _ hr) hb)
  · intro r hr
    exact Or.inl (le_trans (small ha _ hr) (le_trans hb (Nat.le_add_right _ _)))
  · intro r hr
    exact Or.inl (le_trans (small ha _ hr)
      (le_trans hb ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  · intro z hz t ht _
    exact hnext z hz t (after ha hb hw hf hz ht)

end SuperlinearMcsp.WordBlock.VM.StreamStage
