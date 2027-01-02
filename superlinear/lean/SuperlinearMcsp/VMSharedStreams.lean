/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VMCode
import SuperlinearMcsp.WeightedForest
import SuperlinearMcsp.Timeout

/-!
# VM bytecode program for guessing all shared streams into upperBank

Each shared stream in `w.shared` is guessed in whole `a`-bit words (`a = 2^k`)
into `upperBank`, with zero-padding checks on any partial final word.
-/

set_option autoImplicit false

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.SharedStreams

open WordBlock WordBlock.VM WordBlock.VM.Code ProgramISA Execution Memory WordRead Accounting
open scoped Classical

variable {a : ℕ}

/-! ### Bit-stream to `a`-bit RAM words conversion -/

def wordBitsAt (k : ℕ) (bs : Bits) (wIdx : ℕ) : ℕ :=
  encode ((bs.drop (wIdx * wordWidth k)).take (wordWidth k))

def streamWords (k : ℕ) (bs : Bits) : List ℕ :=
  List.ofFn (fun i : Fin (Timeout.blocks k bs.length) ↦ wordBitsAt k bs i.val)

theorem streamWords_length (k : ℕ) (bs : Bits) :
    (streamWords k bs).length = Timeout.blocks k bs.length := by
  simp [streamWords]

theorem wordBitsAt_lt (k : ℕ) (bs : Bits) (i : ℕ) :
    wordBitsAt k bs i < 2 ^ wordWidth k := by
  unfold wordBitsAt
  have hlt := Packet.encode_lt ((bs.drop (i * wordWidth k)).take (wordWidth k))
  have hle : ((bs.drop (i * wordWidth k)).take (wordWidth k)).length ≤ wordWidth k :=
    List.length_take_le _ _
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)

theorem readWord_eq_wordBitsAt (k : ℕ) (bs : Bits) (wIdx : ℕ) :
    readWord bs k wIdx = wordBitsAt k bs wIdx :=
  readWord_correct bs k wIdx

theorem wordBitsAt_eq_zero_of_le (k : ℕ) (bs : Bits) {i : ℕ}
    (hi : Timeout.blocks k bs.length ≤ i) :
    wordBitsAt k bs i = 0 := by
  have hcov := Timeout.blocks_cover k bs.length
  have hle : bs.length ≤ i * wordWidth k :=
    le_trans hcov (Nat.mul_le_mul_right (wordWidth k) hi)
  simp [wordBitsAt, List.drop_eq_nil_of_le hle, encode]

theorem streamWords_getD (k : ℕ) (bs : Bits) (i : ℕ) :
    (streamWords k bs).getD i 0 = wordBitsAt k bs i := by
  by_cases hi : i < Timeout.blocks k bs.length
  · simp [streamWords, List.getD_eq_getElem?_getD, hi]
  · have hge : Timeout.blocks k bs.length ≤ i := Nat.le_of_not_lt hi
    have hlen : (streamWords k bs).length ≤ i := by
      rw [streamWords_length]
      exact hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none,
      wordBitsAt_eq_zero_of_le k bs hge]

theorem readFragment_of_streamWords (k : ℕ) (bs : Bits) (off len : ℕ) :
    readFragment bs k off len =
      if len = 0 then 0
      else
        let bitOff := off % wordWidth k
        let gap := wordWidth k - bitOff
        let low := wordBitsAt k bs (off / wordWidth k) >>> bitOff
        if len ≤ gap then low &&& wordMask len
        else low ||| ((wordBitsAt k bs (off / wordWidth k + 1) &&& wordMask (len - gap)) <<< gap) := by
  unfold readFragment fetch
  simp only [readWord_eq_wordBitsAt, wordOffset, wordAddress, wordMask, wordWidth,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem readFragment_eq_fetch_streamWords (k : ℕ) (bs : Bits) (off len : ℕ) :
    readFragment bs k off len = fetch (fun i ↦ (streamWords k bs).getD i 0) k off len := by
  unfold readFragment
  exact fetch_congr (fun i _ ↦ (readWord_eq_wordBitsAt k bs i).trans (streamWords_getD k bs i).symm)

theorem fetch_streamWords_ram {ram : ℕ → ℕ} {ptr k : ℕ} {bs : Bits} {off len : ℕ}
    (hram : ∀ i ∈ fragmentReadAddresses k off len, ram (ptr + i) = (streamWords k bs).getD i 0) :
    fetch (fun i ↦ ram (ptr + i)) k off len = readFragment bs k off len := by
  rw [readFragment_eq_fetch_streamWords]
  exact fetch_congr hram

/-! ### Helper lemmas for bits, words, and `Weighted.sumPrivate` -/

private theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem shift_right_eq_zero_iff {k : ℕ} (hk : k ≤ a) (w : Word a) :
    shift a .right w (wordOfNat a k) = 0 ↔ w.val < 2 ^ k := by
  have hk_lt : k < 2 ^ a := lt_of_le_of_lt hk (lt_two_pow_self a)
  have hkw : (wordOfNat a k).val = k := word_val hk_lt
  dsimp [shift]
  rw [hkw]
  constructor
  · intro hzero
    by_contra hge
    have hge' : 2 ^ k ≤ w.val := Nat.le_of_not_lt hge
    have hpos : 0 < w.val / 2 ^ k := Nat.div_pos hge' (Nat.two_pow_pos k)
    have hlt : w.val / 2 ^ k < 2 ^ a := lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt
    have hval : (wordOfNat a (w.val / 2 ^ k)).val = w.val / 2 ^ k := word_val hlt
    rw [hzero] at hval
    change 0 = w.val / 2 ^ k at hval
    omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt, word_zero]

private theorem sumPrivate_append (r m : ℕ) (F : Bits → ZMod 2) :
    Weighted.sumPrivate (r + m) F =
      Weighted.sumPrivate r (fun x ↦ Weighted.sumPrivate m (fun y ↦ F (x ++ y))) := by
  induction r generalizing F with
  | zero => simp [Weighted.sumPrivate]
  | succ r ih =>
    rw [Nat.succ_add, Weighted.sumPrivate, Weighted.sumPrivate,
      ih (fun x ↦ F (false :: x)), ih (fun x ↦ F (true :: x))]
    rfl

private theorem sumPrivate_eq_sum_word (n : ℕ) (F : Bits → ZMod 2) :
    Weighted.sumPrivate n F = ∑ x : Fin (2 ^ n), F (Packet.digits n x.val) := by
  induction n generalizing F with
  | zero =>
    simp [Weighted.sumPrivate, Packet.digits]
  | succ n ih =>
    rw [Weighted.sumPrivate, ih (fun bs ↦ F (false :: bs)), ih (fun bs ↦ F (true :: bs))]
    let ι₀ : Fin (2 ^ n) → Fin (2 ^ (n + 1)) := fun y ↦
      ⟨2 * y.val, by rw [pow_succ]; omega⟩
    let ι₁ : Fin (2 ^ n) → Fin (2 ^ (n + 1)) := fun y ↦
      ⟨2 * y.val + 1, by rw [pow_succ]; omega⟩
    have hι₀_inj : ∀ x ∈ (Finset.univ : Finset (Fin (2 ^ n))),
        ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ n))), ι₀ x = ι₀ y → x = y := by
      intro x _ y _ hxy
      exact Fin.ext (by have := congrArg Fin.val hxy; dsimp [ι₀] at this; omega)
    have hι₁_inj : ∀ x ∈ (Finset.univ : Finset (Fin (2 ^ n))),
        ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ n))), ι₁ x = ι₁ y → x = y := by
      intro x _ y _ hxy
      exact Fin.ext (by have := congrArg Fin.val hxy; dsimp [ι₁] at this; omega)
    have himg₀ : (Finset.univ : Finset (Fin (2 ^ n))).image ι₀ =
        Finset.univ.filter (fun x : Fin (2 ^ (n + 1)) ↦ x.val % 2 = 0) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨y, rfl⟩
        simp [ι₀]
      · intro hx
        refine ⟨⟨x.val / 2, by rw [pow_succ] at x; omega⟩, Fin.ext ?_⟩
        dsimp [ι₀]
        omega
    have himg₁ : (Finset.univ : Finset (Fin (2 ^ n))).image ι₁ =
        Finset.univ.filter (fun x : Fin (2 ^ (n + 1)) ↦ ¬ x.val % 2 = 0) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨y, rfl⟩
        simp [ι₁]
      · intro hx
        refine ⟨⟨x.val / 2, by rw [pow_succ] at x; omega⟩, Fin.ext ?_⟩
        dsimp [ι₁]
        omega
    have h0 : (∑ y : Fin (2 ^ n), F (false :: Packet.digits n y.val)) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ (n + 1)) ↦ x.val % 2 = 0),
          F (Packet.digits (n + 1) x.val) := by
      rw [← himg₀, Finset.sum_image hι₀_inj]
      refine Finset.sum_congr rfl ?_
      intro y _
      have hb : (2 * y.val).testBit 0 = false := by
        rw [Nat.testBit_zero]
        simp
      have hd : (2 * y.val) / 2 = y.val := by omega
      simp [ι₀, Packet.digits, hb, hd]
    have h1 : (∑ y : Fin (2 ^ n), F (true :: Packet.digits n y.val)) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ (n + 1)) ↦ ¬ x.val % 2 = 0),
          F (Packet.digits (n + 1) x.val) := by
      rw [← himg₁, Finset.sum_image hι₁_inj]
      refine Finset.sum_congr rfl ?_
      intro y _
      have hb : (2 * y.val + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]
        simp
      have hd : (2 * y.val + 1) / 2 = y.val := by omega
      simp [ι₁, Packet.digits, hb, hd]
    rw [h0, h1, Finset.sum_filter_add_sum_filter_not]

private theorem blocks_zero (k : ℕ) : Timeout.blocks k 0 = 0 := by
  rw [Timeout.blocks, Nat.zero_add]
  exact Nat.div_eq_of_lt (by have := Nat.two_pow_pos k; change 0 < wordWidth k at this; omega)

private theorem blocks_of_lt {k len : ℕ} (hpos : 0 < len) (hlt : len < wordWidth k) :
    Timeout.blocks k len = 1 := by
  rw [Timeout.blocks]
  have hp : 0 < wordWidth k := Nat.two_pow_pos k
  have h1 : 1 ≤ (len + (wordWidth k - 1)) / wordWidth k :=
    Nat.div_pos (by omega) hp
  have h2 : (len + (wordWidth k - 1)) / wordWidth k < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    omega
  omega

private theorem blocks_add_wordWidth (k m : ℕ) :
    Timeout.blocks k (wordWidth k + m) = Timeout.blocks k m + 1 := by
  rw [Timeout.blocks, Timeout.blocks]
  have hp : 0 < wordWidth k := Nat.two_pow_pos k
  rw [show wordWidth k + m + (wordWidth k - 1) = (m + (wordWidth k - 1)) + wordWidth k by omega]
  exact Nat.add_div_right _ hp

private theorem streamWords_short {k : ℕ} {bs : Bits} (hpos : 0 < bs.length)
    (hlt : bs.length < wordWidth k) :
    streamWords k bs = [encode bs] := by
  unfold streamWords
  rw [blocks_of_lt hpos hlt, List.ofFn_succ, List.ofFn_zero]
  simp [wordBitsAt, List.take_of_length_le (Nat.le_of_lt hlt)]

private theorem streamWords_append_word {k : ℕ} {x y : Bits} (hx : x.length = wordWidth k) :
    streamWords k (x ++ y) = encode x :: streamWords k y := by
  unfold streamWords
  rw [List.length_append, hx, blocks_add_wordWidth, List.ofFn_succ]
  congr 1
  · simp [wordBitsAt, List.take_left' hx]
  · refine congrArg List.ofFn (funext fun i ↦ ?_)
    simp only [wordBitsAt, Fin.val_succ, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (i.val * wordWidth k) (wordWidth k), ← hx, List.drop_append,
      List.drop_of_length_le (Nat.le_add_right _ _)]
    simp

/-! ### Writing word lists to `upperBank` -/

def writeStream (s : Data a) (ptr : ℕ) : List ℕ → Data a
  | [] => s
  | w :: ws =>
    writeStream (Function.update s (wordOfNat (a - 1) ptr) (wordOfNat a w)) (ptr + 1) ws

theorem writeStream_append (s : Data a) (ptr : ℕ) (ws₁ ws₂ : List ℕ) :
    writeStream s ptr (ws₁ ++ ws₂) = writeStream (writeStream s ptr ws₁) (ptr + ws₁.length) ws₂ := by
  induction ws₁ generalizing s ptr with
  | nil => simp [writeStream]
  | cons w ws₁ ih =>
    simp only [List.cons_append, writeStream, List.length_cons, ih]
    rw [Nat.add_assoc, Nat.add_comm 1 ws₁.length]

theorem writeStream_outside (s : Data a) (ptr : ℕ) (ws : List ℕ)
    (hfit : ptr + ws.length ≤ half a) {j : Addr a} (hj : j.val < ptr ∨ ptr + ws.length ≤ j.val) :
    writeStream s ptr ws j = s j := by
  induction ws generalizing s ptr with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at hfit hj
    rw [writeStream, ih _ (ptr + 1) (by omega) (by omega)]
    have hne : wordOfNat (a - 1) ptr ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [word_val (by change ptr < half a; omega)] at hv
      omega
    exact Function.update_of_ne hne.symm _ _

theorem writeStream_inside (s : Data a) (ptr : ℕ) (ws : List ℕ)
    (hfit : ptr + ws.length ≤ half a) {i : ℕ} (hi : i < ws.length) :
    writeStream s ptr ws (wordOfNat (a - 1) (ptr + i)) = wordOfNat a (ws[i]'hi) := by
  induction ws generalizing s ptr i with
  | nil => contradiction
  | cons w ws ih =>
    simp only [List.length_cons] at hfit hi
    cases i with
    | zero =>
      rw [writeStream, Nat.add_zero, writeStream_outside _ (ptr + 1) ws (by omega) (by
        have hval : (wordOfNat (a - 1) ptr).val = ptr :=
          word_val (by change ptr < half a; omega)
        exact Or.inl (by simpa only [Nat.add_zero,hval] using Nat.lt_succ_self ptr))]

      exact Function.update_self _ _ _
    | succ i =>
      rw [writeStream, show ptr + (i + 1) = (ptr + 1) + i by omega]
      exact ih _ (ptr + 1) (by omega) (by omega)

theorem writeStream_pointwise {s₁ s₂ : Data a} {ptr : ℕ} {ws : List ℕ}
    (hfit : ptr + ws.length ≤ half a) {j : Addr a} (hj : s₁ j = s₂ j) :
    writeStream s₁ ptr ws j = writeStream s₂ ptr ws j := by
  by_cases h : ptr ≤ j.val ∧ j.val < ptr + ws.length
  · have hidx : j = wordOfNat (a - 1) (ptr + (j.val - ptr)) := by
      apply Fin.ext
      rw [word_val (by have := addr_lt j; omega)]
      omega
    rw [hidx, writeStream_inside s₁ ptr ws hfit (by omega),
      writeStream_inside s₂ ptr ws hfit (by omega)]
  · have h' : j.val < ptr ∨ ptr + ws.length ≤ j.val := by omega
    rw [writeStream_outside s₁ ptr ws hfit h', writeStream_outside s₂ ptr ws hfit h', hj]

/-! ### Guessing a single shared stream -/

def guessOneStreamProg (pc : ℕ) (rPtr rCnt rRem rTmp rTmp2 : Addr a) (nxt : Word a) :
    Code.Program a :=
  ([branchLine rCnt (wordOfNat a (pc + 49)) (wordOfNat a (pc + 7)),
    drawLine rTmp (wordOfNat a (pc + 14)),
    storeLine rPtr rTmp (wordOfNat a (pc + 21)),
    immLine rTmp (wordOfNat a 1) (wordOfNat a (pc + 28)),
    binLine .plus rPtr rPtr rTmp (wordOfNat a (pc + 35)),
    immLine rTmp (wordOfNat a (2 ^ a - 1)) (wordOfNat a (pc + 42)),
    binLine .plus rCnt rCnt rTmp (wordOfNat a pc),
    branchLine rRem nxt (wordOfNat a (pc + 56)),
    drawLine rTmp (wordOfNat a (pc + 63)),
    binLine .shiftR rTmp2 rTmp rRem (wordOfNat a (pc + 70))] ++
   rejectIfNonzero (pc + 70) rTmp2 (wordOfNat a (pc + 84))) ++
  [storeLine rPtr rTmp (wordOfNat a (pc + 91)),
   immLine rTmp (wordOfNat a 1) (wordOfNat a (pc + 98)),
   binLine .plus rPtr rPtr rTmp nxt]

private theorem sem_guessOneStream_aux (ha : 4 ≤ a) {k : ℕ} (hk : wordWidth k = a)
    {ro : Data a} {pc : ℕ} {rPtr rCnt rRem rTmp rTmp2 : Addr a} {nxt : Word a}
    (hnodup : [rPtr, rCnt, rRem, rTmp, rTmp2].Nodup)
    (hinst : Installed ro pc (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt))
    (nFull : ℕ) :
    ∀ {s : Data a} {ptr rem T : ℕ} {val : Bits → ZMod 2},
      rem < a →
      s rPtr = wordOfNat a ptr →
      s rCnt = wordOfNat a nFull →
      s rRem = wordOfNat a rem →
      ptr + Timeout.blocks k (nFull * a + rem) ≤ half a →
      (∀ r ∈ [rPtr, rCnt, rRem, rTmp, rTmp2],
        r.val < ptr ∨ ptr + Timeout.blocks k (nFull * a + rem) ≤ r.val) →
      (∀ (bs : Bits), bs.length = nFull * a + rem → ∀ s' : Data a,
        (∀ j : Addr a, j ∉ [rPtr, rCnt, rRem, rTmp, rTmp2] →
          s' j = writeStream s ptr (streamWords k bs) j) →
        s' rPtr = wordOfNat a (ptr + Timeout.blocks k (nFull * a + rem)) →
        Sem ro s' nxt T (val bs)) →
      Sem ro s (wordOfNat a pc) (T + 7 * Timeout.blocks k (nFull * a + rem) + 2)
        (Weighted.sumPrivate (nFull * a + rem) val) := by
  have ha1 : 1 ≤ a := by omega
  have h_half_lt : half a < 2 ^ a := half_lt ha1
  have h_a_lt : a < 2 ^ a := lt_two_pow_self a
  have hnodup' : rPtr ≠ rCnt ∧ rPtr ≠ rRem ∧ rPtr ≠ rTmp ∧ rPtr ≠ rTmp2 ∧
      rCnt ≠ rRem ∧ rCnt ≠ rTmp ∧ rCnt ≠ rTmp2 ∧
      rRem ≠ rTmp ∧ rRem ≠ rTmp2 ∧ rTmp ≠ rTmp2 := by
    simp only [List.nodup_cons, List.mem_cons, or_false, not_or,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnodup
    exact ⟨hnodup.1.1, hnodup.1.2.1, hnodup.1.2.2.1, hnodup.1.2.2.2,
      hnodup.2.1.1, hnodup.2.1.2.1, hnodup.2.1.2.2,
      hnodup.2.2.1.1, hnodup.2.2.1.2, hnodup.2.2.2⟩
  obtain ⟨hPtrCnt, hPtrRem, hPtrTmp, hPtrTmp2, hCntRem, hCntTmp, hCntTmp2,
    hRemTmp, hRemTmp2, hTmpTmp2⟩ := hnodup'
  have hAt0 : At ro (wordOfNat a pc)
      (branchLine rCnt (wordOfNat a (pc + 49)) (wordOfNat a (pc + 7))) := by
    simpa [guessOneStreamProg] using installed_at hinst
      (by simp [guessOneStreamProg, rejectIfNonzero] :
        0 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
  have hAt1 : At ro (wordOfNat a (pc + 7)) (drawLine rTmp (wordOfNat a (pc + 14))) := by
    simpa [guessOneStreamProg] using installed_at hinst
      (by simp [guessOneStreamProg, rejectIfNonzero] :
        1 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
  have hAt2 : At ro (wordOfNat a (pc + 14)) (storeLine rPtr rTmp (wordOfNat a (pc + 21))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      2 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 2 = pc + 14 by omega] at h
    simpa [guessOneStreamProg] using h
  have hAt3 : At ro (wordOfNat a (pc + 21))
      (immLine rTmp (wordOfNat a 1) (wordOfNat a (pc + 28))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      3 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 3 = pc + 21 by omega] at h
    simpa [guessOneStreamProg] using h
  have hAt4 : At ro (wordOfNat a (pc + 28))
      (binLine .plus rPtr rPtr rTmp (wordOfNat a (pc + 35))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      4 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 4 = pc + 28 by omega] at h
    simpa [guessOneStreamProg] using h
  have hAt5 : At ro (wordOfNat a (pc + 35))
      (immLine rTmp (wordOfNat a (2 ^ a - 1)) (wordOfNat a (pc + 42))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      5 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 5 = pc + 35 by omega] at h
    simpa [guessOneStreamProg] using h
  have hAt6 : At ro (wordOfNat a (pc + 42))
      (binLine .plus rCnt rCnt rTmp (wordOfNat a pc)) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      6 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 6 = pc + 42 by omega] at h
    simpa [guessOneStreamProg] using h
  have hAt7 : At ro (wordOfNat a (pc + 49))
      (branchLine rRem nxt (wordOfNat a (pc + 56))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      7 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 7 = pc + 49 by omega] at h
    simpa [guessOneStreamProg] using h
  have hAt8 : At ro (wordOfNat a (pc + 56)) (drawLine rTmp (wordOfNat a (pc + 63))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      8 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 8 = pc + 56 by omega] at h
    simpa [guessOneStreamProg] using h
  have hAt9 : At ro (wordOfNat a (pc + 63))
      (binLine .shiftR rTmp2 rTmp rRem (wordOfNat a (pc + 70))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      9 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 9 = pc + 63 by omega] at h
    simpa [guessOneStreamProg] using h
  have hRej : Installed ro (pc + 70) (rejectIfNonzero (pc + 70) rTmp2 (wordOfNat a (pc + 84))) := by
    have h1 := installed_append_left hinst
    have h2 := installed_append_right h1
    simpa using h2
  have hAt12 : At ro (wordOfNat a (pc + 84))
      (storeLine rPtr rTmp (wordOfNat a (pc + 91))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      12 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 12 = pc + 84 by omega] at h
    simpa [guessOneStreamProg,rejectIfNonzero] using h
  have hAt13 : At ro (wordOfNat a (pc + 91))
      (immLine rTmp (wordOfNat a 1) (wordOfNat a (pc + 98))) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      13 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 13 = pc + 91 by omega] at h
    simpa [guessOneStreamProg,rejectIfNonzero] using h
  have hAt14 : At ro (wordOfNat a (pc + 98)) (binLine .plus rPtr rPtr rTmp nxt) := by
    have h := installed_at hinst (by simp [guessOneStreamProg, rejectIfNonzero] :
      14 < (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 14 = pc + 98 by omega] at h
    simpa [guessOneStreamProg,rejectIfNonzero] using h
  induction nFull with
  | zero =>
    intro s ptr rem T val hrem_lt hptr hcnt hrem hfit hdisj hcont
    simp only [Nat.zero_mul, Nat.zero_add] at hfit hdisj hcont ⊢
    have hcnt0 : s rCnt = 0 := by rw [hcnt, word_zero]
    by_cases hrem0 : rem = 0
    · subst hrem0
      rw [blocks_zero, Nat.mul_zero, Nat.add_zero]
      have hrem_zero : s rRem = 0 := by rw [hrem, word_zero]
      rw [show T + 2 = (T + 1) + 1 by omega]
      refine sem_branch hAt0 ?_
      rw [ite_eq_left hcnt0]
      refine sem_branch hAt7 ?_
      rw [ite_eq_left hrem_zero]
      exact hcont [] rfl s (by simp [streamWords,blocks_zero,writeStream]) (by simpa only [blocks_zero,Nat.add_zero])
    · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
      have hrem_lt_w : rem < wordWidth k := hk.symm ▸ hrem_lt
      have hbl : Timeout.blocks k rem = 1 := blocks_of_lt hrem_pos hrem_lt_w
      rw [hbl] at hfit hdisj hcont ⊢
      have hrem_nz : s rRem ≠ 0 := by
        intro hz
        have hv := congrArg Fin.val hz
        rw [hrem, word_val (lt_trans hrem_lt h_a_lt)] at hv
        change rem = 0 at hv
        omega
      rw [show T + 7 * 1 + 2 = (((T + 7) + 1) + 1) by omega]
      refine sem_branch hAt0 ?_
      rw [ite_eq_left hcnt0]
      refine sem_branch hAt7 ?_
      rw [ite_eq_right hrem_nz]
      have hsum : Weighted.sumPrivate rem val =
          ∑ x : Fin (2 ^ rem), val (Packet.digits rem x.val) :=
        sumPrivate_eq_sum_word rem val
      let g : Word a → ZMod 2 := fun w ↦
        if w.val < 2 ^ rem then val (Packet.digits rem w.val) else 0
      have h2r_le : 2 ^ rem ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (le_of_lt hrem_lt)
      let ι : Fin (2 ^ rem) → Word a := fun x ↦ wordOfNat a x.val
      have hι_inj : ∀ x ∈ (Finset.univ : Finset (Fin (2 ^ rem))),
          ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ rem))), ι x = ι y → x = y := by
        intro x _ y _ hxy
        have hxv : (ι x).val = x.val := word_val (lt_of_lt_of_le x.isLt h2r_le)
        have hyv : (ι y).val = y.val := word_val (lt_of_lt_of_le y.isLt h2r_le)
        exact Fin.ext (by rw [← hxv, ← hyv, hxy])
      have himg : (Finset.univ : Finset (Fin (2 ^ rem))).image ι =
          Finset.univ.filter (fun w : Word a ↦ w.val < 2 ^ rem) := by
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨x, rfl⟩
          rw [word_val (lt_of_lt_of_le x.isLt h2r_le)]
          exact x.isLt
        · intro hw
          exact ⟨⟨w.val, hw⟩, word_equal w⟩
      have hsum_g : (∑ w : Word a, g w) = Weighted.sumPrivate rem val := by
        rw [hsum]
        have h1_sum : (∑ w : Word a, g w) =
            ∑ w ∈ Finset.univ.filter (fun w : Word a ↦ w.val < 2 ^ rem),
              val (Packet.digits rem w.val) := by
          rw [← Finset.sum_filter]
        rw [h1_sum, ← himg, Finset.sum_image hι_inj]
        refine Finset.sum_congr rfl ?_
        intro x _
        congr 2
        change (wordOfNat a x.val).val = x.val
        exact word_val (lt_of_lt_of_le x.isLt h2r_le)
      rw [← hsum_g, show T + 7 = (T + 6) + 1 by omega]
      refine sem_draw hAt8 ?_
      intro w
      rw [show T + 6 = (T + 5) + 1 by omega]
      refine sem_mkLine hAt9 (by decide) (by decide) ?_
      dsimp [binLine, mkLine, Action.update]
      simp only [Function.update_self, Function.update_of_ne hRemTmp]
      rw [hrem, show T + 5 = (T + 3) + 2 by omega]
      refine sem_rejectIfNonzero hRej ?_ ?_
      · intro hnz
        simp only [Function.update_self] at hnz
        have hnot : ¬ w.val < 2 ^ rem :=
          fun hlt ↦ hnz ((shift_right_eq_zero_iff (le_of_lt hrem_lt) w).mpr hlt)
        simp [g, hnot]
      · intro hz
        have hzw : shift a .right w (wordOfNat a rem) = 0 := by
          simpa [Function.update_self] using hz
        have hlt : w.val < 2 ^ rem := (shift_right_eq_zero_iff (le_of_lt hrem_lt) w).mp hzw
        have hgx : g w = val (Packet.digits rem w.val) := by simp [g, hlt]
        rw [hgx, show T + 3 = ((T + 1) + 1) + 1 by omega]
        refine sem_mkLine hAt12 (by decide) (by decide) ?_
        refine sem_mkLine hAt13 (by decide) (by decide) ?_
        refine sem_mkLine hAt14 (by decide) (by decide) ?_
        dsimp [storeLine, immLine, binLine, mkLine, Action.update]
        have hptr_lt : ptr < half a := by omega
        have hlow_ptr : lower (wordOfNat a ptr) = wordOfNat (a - 1) ptr := by
          apply Fin.ext
          change ptr % 2 ^ a % 2 ^ (a - 1) = ptr % 2 ^ (a - 1)
          rw [Nat.mod_eq_of_lt (lt_trans hptr_lt h_half_lt)]
        have hlow_ptr_ne : ∀ r ∈ [rPtr, rCnt, rRem, rTmp, rTmp2],
            wordOfNat (a - 1) ptr ≠ r := by
          intro r hr heq
          have hv := congrArg Fin.val heq
          rw [word_val hptr_lt] at hv
          have hr' := hdisj r hr
          omega
        have hnp_ptr := hlow_ptr_ne rPtr (by simp)
        simp only [Function.update_self, Function.update_of_ne hPtrTmp2,
          Function.update_of_ne hPtrTmp, Function.update_of_ne hTmpTmp2,
          Function.update_of_ne hnp_ptr.symm, hptr, hlow_ptr, word_add]

        let bs := Packet.digits rem w.val
        have hbs_len : bs.length = rem := Packet.digits_length rem w.val
        have hbs_words : streamWords k bs = [w.val] := by
          rw [streamWords_short (by rw [hbs_len]; exact hrem_pos)
            (by rw [hbs_len]; exact hrem_lt_w), Packet.encode_digits hlt]
        refine hcont bs hbs_len _ ?_ ?_
        · intro j hj
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hj
          obtain ⟨hj1, _, _, hj4, hj5⟩ := hj
          rw [hbs_words, writeStream, writeStream]
          simp only [Function.update_of_ne hj1, Function.update_of_ne hj4, word_equal]
          by_cases hj : j = wordOfNat (a - 1) ptr <;> simp [hj,hj4,hj5]
        · exact Function.update_self _ _ _
  | succ m ih =>
    intro s ptr rem T val hrem_lt hptr hcnt hrem hfit hdisj hcont
    let len' := m * a + rem
    have hlen_eq : (m + 1) * a + rem = a + len' := by rw [Nat.succ_mul]; unfold len'; omega
    have hbl_eq : Timeout.blocks k ((m + 1) * a + rem) = Timeout.blocks k len' + 1 := by
      rw [hlen_eq, ← hk, blocks_add_wordWidth]
    have hm_le_bl : m + 1 ≤ Timeout.blocks k ((m + 1) * a + rem) := by
      have hcov := Timeout.blocks_cover k ((m + 1) * a + rem)
      rw [hk] at hcov
      nlinarith
    have hm1_lt : m + 1 < 2 ^ a := lt_of_le_of_lt (le_trans hm_le_bl (by omega)) h_half_lt
    have hcnt_nz : s rCnt ≠ 0 := by
      intro hz
      have hv := congrArg Fin.val hz
      rw [hcnt, word_val hm1_lt] at hv
      change m + 1 = 0 at hv
      omega
    have hsum_split : Weighted.sumPrivate ((m + 1) * a + rem) val =
        ∑ w : Word a, Weighted.sumPrivate len' (fun y ↦ val (Packet.digits a w.val ++ y)) := by
      rw [hlen_eq, sumPrivate_append, sumPrivate_eq_sum_word]
    rw [hsum_split, hbl_eq,
      show T + 7 * (Timeout.blocks k len' + 1) + 2 =
        (((((((T + 7 * Timeout.blocks k len' + 2) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
    refine sem_branch hAt0 ?_
    rw [ite_eq_right hcnt_nz]
    refine sem_draw hAt1 ?_
    intro w
    refine sem_mkLine hAt2 (by decide) (by decide) ?_
    refine sem_mkLine hAt3 (by decide) (by decide) ?_
    refine sem_mkLine hAt4 (by decide) (by decide) ?_
    refine sem_mkLine hAt5 (by decide) (by decide) ?_
    refine sem_mkLine hAt6 (by decide) (by decide) ?_
    dsimp [storeLine, immLine, binLine, mkLine, Action.update]
    have hptr_lt : ptr < half a := by omega
    have hlow_ptr : lower (wordOfNat a ptr) = wordOfNat (a - 1) ptr := by
      apply Fin.ext
      change ptr % 2 ^ a % 2 ^ (a - 1) = ptr % 2 ^ (a - 1)
      rw [Nat.mod_eq_of_lt (lt_trans hptr_lt h_half_lt)]
    have hlow_ptr_ne : ∀ r ∈ [rPtr, rCnt, rRem, rTmp, rTmp2],
        wordOfNat (a - 1) ptr ≠ r := by
      intro r hr heq
      have hv := congrArg Fin.val heq
      rw [word_val hptr_lt] at hv
      have hr' := hdisj r hr
      omega
    have hnp_ptr := hlow_ptr_ne rPtr (by simp)
    have hnp_cnt := hlow_ptr_ne rCnt (by simp)
    have hm_sub : wordOfNat a (m + 1 + (2 ^ a - 1)) = wordOfNat a m := by
      rw [show m + 1 + (2 ^ a - 1) = m + 2 ^ a by have := Nat.two_pow_pos a; omega]
      exact Fin.ext (Nat.add_mod_right m (2^a))
    simp only [Function.update_self, Function.update_of_ne hPtrTmp,
      Function.update_of_ne hCntTmp, Function.update_of_ne hPtrCnt.symm,
      Function.update_of_ne hnp_ptr.symm, Function.update_of_ne hnp_cnt.symm,
      hptr,hcnt,hlow_ptr,word_add,hm_sub]
    refine ih (ptr := ptr+1) hrem_lt
      (by simp only [Function.update_of_ne hPtrCnt,Function.update_of_ne hPtrTmp,Function.update_self])
      (Function.update_self _ _ _)
      (by
        have hn := hlow_ptr_ne rRem (by simp)
        simp only [Function.update_of_ne hCntRem.symm, Function.update_of_ne hRemTmp,
          Function.update_of_ne hPtrRem.symm, Function.update_of_ne hn.symm,hrem])
      (by rw [hbl_eq] at hfit; unfold len' at hfit; omega) (by

      intro r hr
      have hr' := hdisj r hr
      rw [hbl_eq] at hr'
      unfold len' at hr'; omega) ?_
    intro y hy s' hs'_agree hs'_ptr
    let bs := Packet.digits a w.val ++ y
    have hbs_len : bs.length = (m + 1) * a + rem := by
      rw [List.length_append, Packet.digits_length, hy, hlen_eq]
    have hbs_words : streamWords k bs = w.val :: streamWords k y := by
      rw [streamWords_append_word (by rw [Packet.digits_length, hk]), Packet.encode_digits w.isLt]
    refine hcont bs hbs_len s' ?_ (by rw [hs'_ptr, hbl_eq]; unfold len'; congr 1; omega)
    intro j hj
    have hj' := hs'_agree j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hj
    obtain ⟨hj1, hj2, _, hj4, _⟩ := hj
    rw [hj', hbs_words, writeStream]
    refine writeStream_pointwise
      (by rw [hbl_eq] at hfit; unfold len' at hfit; rw [streamWords_length,hy]; omega) ?_
    simp only [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj4,word_equal]
    by_cases hj : j = wordOfNat (a - 1) ptr <;> simp [hj,hj4]

theorem sem_sumOneStream (ha : 4 ≤ a) {k : ℕ} (hk : wordWidth k = a)
    {ro : Data a} {pc : ℕ} {rPtr rCnt rRem rTmp rTmp2 : Addr a} {nxt : Word a}
    (hnodup : [rPtr, rCnt, rRem, rTmp, rTmp2].Nodup)
    (hinst : Installed ro pc (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt))
    {s : Data a} {ptr len T : ℕ} {cont : Bits → ZMod 2}
    (hptr : s rPtr = wordOfNat a ptr)
    (hcnt : s rCnt = wordOfNat a (len / a))
    (hrem : s rRem = wordOfNat a (len % a))
    (hfit : ptr + Timeout.blocks k len ≤ half a)
    (hdisj : ∀ r ∈ [rPtr, rCnt, rRem, rTmp, rTmp2], r.val < ptr ∨ ptr + Timeout.blocks k len ≤ r.val)
    (hcont : ∀ (bs : Bits), bs.length = len → ∀ s' : Data a,
      (∀ j : Addr a, j ∉ [rPtr, rCnt, rRem, rTmp, rTmp2] →
        s' j = writeStream s ptr (streamWords k bs) j) →
      s' rPtr = wordOfNat a (ptr + Timeout.blocks k len) →
      Sem ro s' nxt T (cont bs)) :
    Sem ro s (wordOfNat a pc) (T + 10 * Timeout.blocks k len + 15)
      (Weighted.sumPrivate len cont) := by
  have ha_pos : 0 < a := by omega
  have hdiv : len / a * a + len % a = len := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod len a
  have hsem := sem_guessOneStream_aux ha hk hnodup hinst (len / a)
    (s := s) (ptr := ptr) (rem := len % a) (T := T)
    (val := cont)
    (Nat.mod_lt len ha_pos) hptr hcnt hrem
    (by rw [hdiv]; exact hfit) (by rw [hdiv]; exact hdisj) (by rw [hdiv]; exact hcont)
  rw [hdiv] at hsem
  exact Sem.mono hsem (by omega)

theorem sem_guessOneStream (ha : 4 ≤ a) {k : ℕ} (hk : wordWidth k = a)
    {ro : Data a} {pc : ℕ} {rPtr rCnt rRem rTmp rTmp2 : Addr a} {nxt : Word a}
    (hnodup : [rPtr, rCnt, rRem, rTmp, rTmp2].Nodup)
    (hinst : Installed ro pc (guessOneStreamProg pc rPtr rCnt rRem rTmp rTmp2 nxt))
    {s : Data a} {ptr len T : ℕ} {cont : Data a → ZMod 2}
    (hptr : s rPtr = wordOfNat a ptr)
    (hcnt : s rCnt = wordOfNat a (len / a))
    (hrem : s rRem = wordOfNat a (len % a))
    (hfit : ptr + Timeout.blocks k len ≤ half a)
    (hdisj : ∀ r ∈ [rPtr, rCnt, rRem, rTmp, rTmp2], r.val < ptr ∨ ptr + Timeout.blocks k len ≤ r.val)
    (hcont : ∀ (bs : Bits), bs.length = len → ∀ s' : Data a,
      (∀ j : Addr a, j ∉ [rPtr, rCnt, rRem, rTmp, rTmp2] →
        s' j = writeStream s ptr (streamWords k bs) j) →
      s' rPtr = wordOfNat a (ptr + Timeout.blocks k len) →
      Sem ro s' nxt T (cont (writeStream s ptr (streamWords k bs)))) :
    Sem ro s (wordOfNat a pc) (T + 10 * Timeout.blocks k len + 15)
      (Weighted.sumPrivate len (fun bs ↦ cont (writeStream s ptr (streamWords k bs)))) := by
  exact sem_sumOneStream ha hk hnodup hinst hptr hcnt hrem hfit hdisj
    (cont := fun bs ↦ cont (writeStream s ptr (streamWords k bs))) hcont

/-! ### Guessing all shared streams in `w.shared` -/

def guessAllStreamsProg (pc k : ℕ)
    (rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 : Addr a) (nxt : Word a) :
    Code.Program a :=
  [branchLine rIdx nxt (wordOfNat a (pc + 7)),
   storeLine rPtrTbl rPtr (wordOfNat a (pc + 14)),
   loadLine rTmp rLenPtr (wordOfNat a (pc + 21)),
   immLine rTmp2 (wordOfNat a k) (wordOfNat a (pc + 28)),
   binLine .shiftR rCnt rTmp rTmp2 (wordOfNat a (pc + 35)),
   immLine rTmp2 (wordOfNat a (wordMask k)) (wordOfNat a (pc + 42)),
   binLine .mask rRem rTmp rTmp2 (wordOfNat a (pc + 49)),
   immLine rTmp (wordOfNat a 1) (wordOfNat a (pc + 56)),
   binLine .plus rLenPtr rLenPtr rTmp (wordOfNat a (pc + 63)),
   binLine .plus rPtrTbl rPtrTbl rTmp (wordOfNat a (pc + 70)),
   immLine rTmp (wordOfNat a (2 ^ a - 1)) (wordOfNat a (pc + 77)),
   binLine .plus rIdx rIdx rTmp (wordOfNat a (pc + 84))] ++
  guessOneStreamProg (pc + 84) rPtr rCnt rRem rTmp rTmp2 (wordOfNat a pc)

def streamStart (k positions : ℕ) (ps : List Packet) (dataBuf i : ℕ) : ℕ :=
  dataBuf + ((ps.take i).map (fun p ↦ Timeout.blocks k (packetStreamLength positions p))).sum

def writeAllStreams (k positions : ℕ) (s : Data a) (ptrBuf dataBuf : ℕ) :
    List Packet → Bits → Data a
  | [], _ => s
  | p :: ps, z =>
    let len := packetStreamLength positions p
    let bs := z.take len
    let s1 := Function.update s (wordOfNat (a - 1) ptrBuf) (wordOfNat a dataBuf)
    let s2 := writeStream s1 dataBuf (streamWords k bs)
    writeAllStreams k positions s2 (ptrBuf + 1) (dataBuf + Timeout.blocks k len) ps (z.drop len)

private def blocksList (k positions : ℕ) (ps : List Packet) : ℕ :=
  (ps.map (fun p ↦ Timeout.blocks k (packetStreamLength positions p))).sum

private def bitsList (positions : ℕ) (ps : List Packet) : ℕ :=
  (ps.map (packetStreamLength positions)).sum

theorem writeAllStreams_pointwise {k positions : ℕ} {s₁ s₂ : Data a}
    {ptrBuf dataBuf : ℕ} {ps : List Packet} {z : Bits}
    (hdata : dataBuf + blocksList k positions ps ≤ half a)
    {j : Addr a} (hj : s₁ j = s₂ j) :
    writeAllStreams k positions s₁ ptrBuf dataBuf ps z j =
      writeAllStreams k positions s₂ ptrBuf dataBuf ps z j := by
  induction ps generalizing s₁ s₂ ptrBuf dataBuf z with
  | nil => exact hj
  | cons p ps ih =>
    simp only [blocksList, List.map_cons, List.sum_cons] at hdata
    rw [writeAllStreams, writeAllStreams]
    apply ih (by unfold blocksList; omega)
    apply writeStream_pointwise
    · rw [streamWords_length]
      have hlen : (z.take (packetStreamLength positions p)).length ≤ packetStreamLength positions p :=
        List.length_take_le _ _
      have hmon : Timeout.blocks k (z.take (packetStreamLength positions p)).length ≤
          Timeout.blocks k (packetStreamLength positions p) := by
        unfold Timeout.blocks
        exact Nat.div_le_div_right (by omega)
      omega
    · simp only [Function.update]
      split_ifs <;> simp [hj]

theorem writeAllStreams_outside {k positions : ℕ} {s : Data a}
    {ptrBuf dataBuf : ℕ} {ps : List Packet} {z : Bits}
    (hptr : ptrBuf + ps.length ≤ half a)
    (hdata : dataBuf + blocksList k positions ps ≤ half a)
    {j : Addr a}
    (hjp : j.val < ptrBuf ∨ ptrBuf + ps.length ≤ j.val)
    (hjd : j.val < dataBuf ∨ dataBuf + blocksList k positions ps ≤ j.val) :
    writeAllStreams k positions s ptrBuf dataBuf ps z j = s j := by
  induction ps generalizing s ptrBuf dataBuf z with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons, blocksList, List.map_cons, List.sum_cons] at hptr hdata hjp hjd
    rw [writeAllStreams]
    have h1 : j.val < ptrBuf + 1 ∨ ptrBuf + 1 + ps.length ≤ j.val := by omega
    have h2 : j.val < dataBuf + Timeout.blocks k (packetStreamLength positions p) ∨
        dataBuf + Timeout.blocks k (packetStreamLength positions p) +
          blocksList k positions ps ≤ j.val := by
      unfold blocksList; omega
    have hlen_le : (z.take (packetStreamLength positions p)).length ≤ packetStreamLength positions p :=
      List.length_take_le _ _
    have hmon : Timeout.blocks k (z.take (packetStreamLength positions p)).length ≤
        Timeout.blocks k (packetStreamLength positions p) := by
      unfold Timeout.blocks
      exact Nat.div_le_div_right (by omega)
    rw [ih (by omega) (by unfold blocksList; omega) h1 h2, writeStream_outside _ _ _
      (by rw [streamWords_length]; omega) (by rw [streamWords_length]; omega)]
    have hne : wordOfNat (a - 1) ptrBuf ≠ j := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [word_val (by change ptrBuf < half a; omega)] at hv
      omega
    exact Function.update_of_ne hne.symm _ _

theorem writeAllStreams_ptr {k positions : ℕ} {s : Data a}
    {ptrBuf dataBuf : ℕ} {ps : List Packet} {z : Bits}
    (hptr : ptrBuf + ps.length ≤ half a)
    (hdata : dataBuf + blocksList k positions ps ≤ half a)
    (hdisj : ps.length = 0 ∨ blocksList k positions ps = 0 ∨
      ptrBuf + ps.length ≤ dataBuf ∨ dataBuf + blocksList k positions ps ≤ ptrBuf)
    {i : ℕ} (hi : i < ps.length) :
    writeAllStreams k positions s ptrBuf dataBuf ps z (wordOfNat (a - 1) (ptrBuf + i)) =
      wordOfNat a (streamStart k positions ps dataBuf i) := by
  induction ps generalizing s ptrBuf dataBuf z i with
  | nil => contradiction
  | cons p ps ih =>
    simp only [List.length_cons, blocksList, List.map_cons, List.sum_cons] at hptr hdata hdisj hi
    cases i with
    | zero =>
      rw [writeAllStreams, Nat.add_zero, streamStart, List.take_zero, List.map_nil, List.sum_nil,
        Nat.add_zero]
      have hptr_lt : ptrBuf < half a := by omega
      have hval : (wordOfNat (a - 1) ptrBuf).val = ptrBuf := word_val hptr_lt
      have hne_d : ptrBuf < dataBuf ∨ dataBuf + blocksList k positions (p :: ps) ≤ ptrBuf := by
        simp only [blocksList,List.map_cons,List.sum_cons]
        omega

      have hlen_le : (z.take (packetStreamLength positions p)).length ≤ packetStreamLength positions p :=
        List.length_take_le _ _
      have hmon : Timeout.blocks k (z.take (packetStreamLength positions p)).length ≤
          Timeout.blocks k (packetStreamLength positions p) := by
        unfold Timeout.blocks
        exact Nat.div_le_div_right (by omega)
      simp only [blocksList,List.map_cons,List.sum_cons] at hne_d
      simp only [Nat.add_zero]
      rw [writeAllStreams_outside (by omega) (by unfold blocksList; omega)
        (by rw [hval]; omega) (by rw [hval]; unfold blocksList; omega),
        writeStream_outside _ _ _ (by rw [streamWords_length]; omega)
        (by rw [streamWords_length,hval]; omega)]

      exact Function.update_self _ _ _
    | succ i =>
      rw [writeAllStreams, show ptrBuf + (i + 1) = (ptrBuf + 1) + i by omega,
        streamStart, List.take_succ_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc]
      exact ih (by omega) (by unfold blocksList; omega) (by unfold blocksList; omega) (by omega)

private theorem receive_length (ps : List Packet) (z : Bits) :
    (SharedTape.receive (SharedTape.sizes ps) z).length = ps.length := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    change (_ :: SharedTape.receive (SharedTape.sizes ps) (z.drop (p.map List.length).sum)).length = _
    rw [List.length_cons,ih,List.length_cons]

private theorem receive_packetStream_getElem (positions : ℕ) (ps : List Packet)
    (hp : ∀ p ∈ ps, p.length = positions) (z : Bits)
    (hz : z.length = bitsList positions ps) :
    (SharedTape.receive (SharedTape.sizes ps) z).length = ps.length ∧
      ∀ (i : ℕ) (hi : i < ps.length),
        packetStream positions
          ((SharedTape.receive (SharedTape.sizes ps) z)[i]'(by rw [receive_length]; exact hi)) =
          (z.drop (bitsList positions (ps.take i))).take (packetStreamLength positions (ps[i]'hi)) := by
  induction ps generalizing z with
  | nil =>
    simp [SharedTape.sizes, SharedTape.receive]
  | cons p ps ih =>
    have hp0 : p.length = positions := hp p (by simp)
    have hps : ∀ q ∈ ps, q.length = positions := fun q hq ↦ hp q (by simp [hq])
    have hlen_p : packetStreamLength positions p = (p.map List.length).sum := by
      rw [packetStreamLength, packetStream_eq_flatten hp0, List.length_flatten]
    simp only [bitsList, List.map_cons, List.sum_cons] at hz
    have hsum_le : (p.map List.length).sum ≤ z.length := by omega
    obtain ⟨hmap, hflat⟩ := SharedTape.unpack_exact (p.map List.length) z hsum_le
    have hpk_len : (Packet.unpack (p.map List.length) z).length = positions := by
      have := congrArg List.length hmap
      simpa [List.length_map, hp0] using this
    have hz' : (z.drop (p.map List.length).sum).length = bitsList positions ps := by
      rw [List.length_drop,bitsList]
      omega
    obtain ⟨_, ih_get⟩ := ih hps (z.drop (p.map List.length).sum) hz'
    refine ⟨receive_length _ _,?_⟩
    intro i hi
    have Hsz : SharedTape.sizes (p :: ps) = p.map List.length :: SharedTape.sizes ps := rfl
    simp only [Hsz, SharedTape.receive]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, bitsList, List.map_nil, List.sum_nil,
        List.drop_zero, packetStream_eq_flatten hpk_len, hflat, hlen_p]
    | succ i =>
      have h := ih_get i (by simpa using hi)
      simp only [List.getElem_cons_succ,List.take_succ_cons,bitsList,List.map_cons,List.sum_cons,
        hlen_p,List.drop_drop] at h ⊢
      exact h

theorem writeAllStreams_word {w : Wiring} {f : Control.Format} (hw : w.Valid f)
    {k : ℕ} {s : Data a} {ptrBuf dataBuf : ℕ} {z : Bits}
    (hz : z.length = w.sharedBits f)
    (hptr : ptrBuf + w.shared.length ≤ half a)
    (hdata : dataBuf + Timeout.storedWords w f k ≤ half a)
    (hdisj : w.shared.length = 0 ∨ Timeout.storedWords w f k = 0 ∨
      ptrBuf + w.shared.length ≤ dataBuf ∨ dataBuf + Timeout.storedWords w f k ≤ ptrBuf)
    {i j : ℕ} (hi : i < w.shared.length)
    (hj : j < Timeout.blocks k (packetStreamLength f.positions (w.shared[i]'hi))) :
    writeAllStreams k f.positions s ptrBuf dataBuf w.shared z
        (wordOfNat (a - 1) (streamStart k f.positions w.shared dataBuf i + j)) =
      wordOfNat a (wordBitsAt k (packetStream f.positions
        ((SharedTape.assign w z).shared[i]'(by
          change i < (SharedTape.receive (SharedTape.sizes w.shared) z).length
          rw [receive_length]
          exact hi))) j) := by

  have hz_bits : z.length = bitsList f.positions w.shared := by
    simp only [Wiring.sharedBits,Wiring.sharedStreams,List.length_flatten,List.map_map] at hz
    exact hz
  have hr_get := (receive_packetStream_getElem f.positions w.shared hw.sharedPacketsSized z hz_bits).2
  erw [hr_get i hi]
  clear hr_get hz hw

  have hdata' : dataBuf + blocksList k f.positions w.shared ≤ half a := hdata
  have hdisj' : w.shared.length = 0 ∨ blocksList k f.positions w.shared = 0 ∨
      ptrBuf + w.shared.length ≤ dataBuf ∨
      dataBuf + blocksList k f.positions w.shared ≤ ptrBuf := hdisj
  clear hdata hdisj
  generalize w.shared = ps at *
  induction ps generalizing s ptrBuf dataBuf z i with
  | nil => contradiction
  | cons p ps ih =>
    simp only [List.length_cons, blocksList, List.map_cons, List.sum_cons,
      bitsList] at hptr hdata' hdisj' hz_bits hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, bitsList, List.map_nil, List.sum_nil,
        List.drop_zero] at hj ⊢
      rw [writeAllStreams, streamStart, List.take_zero, List.map_nil, List.sum_nil]
      simp only [Nat.add_zero]
      let len := packetStreamLength f.positions p
      have hlen_bs : (z.take len).length = len := List.length_take_of_le (by unfold len; omega)
      have hj_lt : j < (streamWords k (z.take len)).length := by
        rw [streamWords_length, hlen_bs]
        exact hj
      have haddr_lt : dataBuf + j < half a := by omega
      have haddr_val : (wordOfNat (a - 1) (dataBuf + j)).val = dataBuf + j := word_val haddr_lt
      have hne_p : dataBuf + j < ptrBuf ∨ ptrBuf + 1 + ps.length ≤ dataBuf + j := by
        rcases hdisj' with h0 | h0 | h1 | h2
        · omega
        · omega
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      rw [writeAllStreams_outside (by omega) (by unfold blocksList; omega) (by rw [haddr_val]; omega)
        (by rw [haddr_val]; left; omega)]
      rw [writeStream_inside _ dataBuf _ (by rw [streamWords_length, hlen_bs]; unfold len; omega) hj_lt]
      simp [streamWords,len]
    | succ i =>
      simp only [List.getElem_cons_succ, List.take_succ_cons, bitsList, List.map_cons,
        List.sum_cons] at hj ⊢

      rw [writeAllStreams, streamStart, List.take_succ_cons, List.map_cons, List.sum_cons,
        ← Nat.add_assoc]
      have hz_drop : (z.drop (packetStreamLength f.positions p)).length = bitsList f.positions ps := by
        rw [List.length_drop, bitsList]
        omega
      rw [← List.drop_drop]
      apply ih (ptrBuf := ptrBuf + 1) (i := i)
        (dataBuf := dataBuf + Timeout.blocks k (packetStreamLength f.positions p))
        (z := z.drop (packetStreamLength f.positions p)) <;> first | assumption | unfold blocksList; omega | omega

private theorem stepOuter (ha : 4 ≤ a) {k : ℕ} (hk : wordWidth k = a)
    {ro : Data a} {pc : ℕ}
    {rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 : Addr a} {nxt : Word a}
    (hnodup : [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2].Nodup)
    (hinst : Installed ro pc
      (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt))
    {s : Data a} {m lenBuf ptrBuf dataBuf len T : ℕ} {v : ZMod 2}
    (hm : m + 1 < 2 ^ a)
    (hlenBuf : lenBuf < half a)
    (hptrBuf : ptrBuf < half a)
    (_hdataBuf : dataBuf < 2 ^ a)
    (hlen : len < 2 ^ a)
    (hptr_ne_len : ptrBuf ≠ lenBuf)
    (hptr_ne_regs : ∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
      r.val ≠ ptrBuf)
    (hidx : s rIdx = wordOfNat a (m + 1))
    (hlenPtr : s rLenPtr = wordOfNat a lenBuf)
    (hptrTbl : s rPtrTbl = wordOfNat a ptrBuf)
    (hptr : s rPtr = wordOfNat a dataBuf)
    (hlenVal : s (wordOfNat (a - 1) lenBuf) = wordOfNat a len)
    (hnext : ∀ s_mid : Data a,
      s_mid rIdx = wordOfNat a m →
      s_mid rLenPtr = wordOfNat a (lenBuf + 1) →
      s_mid rPtrTbl = wordOfNat a (ptrBuf + 1) →
      s_mid rPtr = wordOfNat a dataBuf →
      s_mid rCnt = wordOfNat a (len / a) →
      s_mid rRem = wordOfNat a (len % a) →
      (∀ j : Addr a, j ∉ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2] →
        s_mid j = Function.update s (wordOfNat (a - 1) ptrBuf) (wordOfNat a dataBuf) j) →
      Sem ro s_mid (wordOfNat a (pc + 84)) T v) :
    Sem ro s (wordOfNat a pc) (T + 12) v := by
  have ha1 : 1 ≤ a := by omega
  have h_half_lt : half a < 2 ^ a := half_lt ha1
  have h_a_lt : a < 2 ^ a := lt_two_pow_self a
  have hk_lt_a : k < a := by
    rw [← hk]
    exact lt_two_pow_self k
  have hk_lt_2a : k < 2 ^ a := lt_trans hk_lt_a h_a_lt
  have hmask_lt_2a : wordMask k < 2 ^ a := by
    change wordWidth k - 1 < 2 ^ a
    rw [hk]
    omega
  have hnodup' : rIdx ≠ rLenPtr ∧ rIdx ≠ rPtrTbl ∧ rIdx ≠ rPtr ∧ rIdx ≠ rCnt ∧ rIdx ≠ rRem ∧
      rIdx ≠ rTmp ∧ rIdx ≠ rTmp2 ∧
      rLenPtr ≠ rPtrTbl ∧ rLenPtr ≠ rPtr ∧ rLenPtr ≠ rCnt ∧ rLenPtr ≠ rRem ∧
      rLenPtr ≠ rTmp ∧ rLenPtr ≠ rTmp2 ∧
      rPtrTbl ≠ rPtr ∧ rPtrTbl ≠ rCnt ∧ rPtrTbl ≠ rRem ∧ rPtrTbl ≠ rTmp ∧ rPtrTbl ≠ rTmp2 ∧
      rPtr ≠ rCnt ∧ rPtr ≠ rRem ∧ rPtr ≠ rTmp ∧ rPtr ≠ rTmp2 ∧
      rCnt ≠ rRem ∧ rCnt ≠ rTmp ∧ rCnt ≠ rTmp2 ∧
      rRem ≠ rTmp ∧ rRem ≠ rTmp2 ∧
      rTmp ≠ rTmp2 := by
    simp only [List.nodup_cons, List.mem_cons, or_false, not_or,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnodup
    rcases hnodup with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2,
      h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2,
      h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
      h5.1, h5.2.1, h5.2.2,
      h6.1, h6.2, h7⟩
  obtain ⟨hIdxLen, hIdxTbl, hIdxPtr, hIdxCnt, hIdxRem, hIdxTmp, hIdxTmp2,
    hLenTbl, hLenPtr, hLenCnt, hLenRem, hLenTmp, hLenTmp2,
    hTblPtr, hTblCnt, hTblRem, hTblTmp, hTblTmp2,
    hPtrCnt, hPtrRem, hPtrTmp, hPtrTmp2,
    hCntRem, hCntTmp, hCntTmp2,
    hRemTmp, hRemTmp2,
    hTmpTmp2⟩ := hnodup'
  have hAt0 : At ro (wordOfNat a pc) (branchLine rIdx nxt (wordOfNat a (pc + 7))) := by
    simpa [guessAllStreamsProg] using installed_at hinst
      (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
        0 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
  have hAt1 : At ro (wordOfNat a (pc + 7)) (storeLine rPtrTbl rPtr (wordOfNat a (pc + 14))) := by
    simpa [guessAllStreamsProg] using installed_at hinst
      (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
        1 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
  have hAt2 : At ro (wordOfNat a (pc + 14)) (loadLine rTmp rLenPtr (wordOfNat a (pc + 21))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      2 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 2 = pc + 14 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt3 : At ro (wordOfNat a (pc + 21))
      (immLine rTmp2 (wordOfNat a k) (wordOfNat a (pc + 28))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      3 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 3 = pc + 21 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt4 : At ro (wordOfNat a (pc + 28))
      (binLine .shiftR rCnt rTmp rTmp2 (wordOfNat a (pc + 35))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      4 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 4 = pc + 28 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt5 : At ro (wordOfNat a (pc + 35))
      (immLine rTmp2 (wordOfNat a (wordMask k)) (wordOfNat a (pc + 42))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      5 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 5 = pc + 35 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt6 : At ro (wordOfNat a (pc + 42))
      (binLine .mask rRem rTmp rTmp2 (wordOfNat a (pc + 49))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      6 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 6 = pc + 42 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt7 : At ro (wordOfNat a (pc + 49))
      (immLine rTmp (wordOfNat a 1) (wordOfNat a (pc + 56))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      7 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 7 = pc + 49 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt8 : At ro (wordOfNat a (pc + 56))
      (binLine .plus rLenPtr rLenPtr rTmp (wordOfNat a (pc + 63))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      8 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 8 = pc + 56 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt9 : At ro (wordOfNat a (pc + 63))
      (binLine .plus rPtrTbl rPtrTbl rTmp (wordOfNat a (pc + 70))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      9 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 9 = pc + 63 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt10 : At ro (wordOfNat a (pc + 70))
      (immLine rTmp (wordOfNat a (2 ^ a - 1)) (wordOfNat a (pc + 77))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      10 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 10 = pc + 70 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hAt11 : At ro (wordOfNat a (pc + 77))
      (binLine .plus rIdx rIdx rTmp (wordOfNat a (pc + 84))) := by
    have h := installed_at hinst (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
      11 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
    rw [show pc + 7 * 11 = pc + 77 by omega] at h
    simpa [guessAllStreamsProg] using h
  have hidx_nz : s rIdx ≠ 0 := by
    intro hz
    have hv := congrArg Fin.val hz
    rw [hidx, word_val hm] at hv
    change m + 1 = 0 at hv
    omega
  have hlow_ptr : lower (wordOfNat a ptrBuf) = wordOfNat (a - 1) ptrBuf := by
    apply Fin.ext
    change ptrBuf % 2 ^ a % 2 ^ (a - 1) = ptrBuf % 2 ^ (a - 1)
    rw [Nat.mod_eq_of_lt (lt_trans hptrBuf h_half_lt)]
  have hlow_len : lower (wordOfNat a lenBuf) = wordOfNat (a - 1) lenBuf := by
    apply Fin.ext
    change lenBuf % 2 ^ a % 2 ^ (a - 1) = lenBuf % 2 ^ (a - 1)
    rw [Nat.mod_eq_of_lt (lt_trans hlenBuf h_half_lt)]
  have hptr_addr_ne : ∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
      wordOfNat (a - 1) ptrBuf ≠ r := by
    intro r hr heq
    have hv := congrArg Fin.val heq
    rw [word_val hptrBuf] at hv
    exact hptr_ne_regs r hr hv.symm
  have hp_idx := hptr_addr_ne rIdx (by simp)
  have hp_len := hptr_addr_ne rLenPtr (by simp)
  have hp_tbl := hptr_addr_ne rPtrTbl (by simp)
  have hp_ptr := hptr_addr_ne rPtr (by simp)

  have hp_lenBuf : wordOfNat (a - 1) ptrBuf ≠ wordOfNat (a - 1) lenBuf := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [word_val hptrBuf, word_val hlenBuf] at hv
    exact hptr_ne_len hv
  rw [show T + 12 = (((((((((((T + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
  refine sem_branch hAt0 ?_
  rw [ite_eq_right hidx_nz]
  refine sem_mkLine hAt1 (by decide) (by decide) ?_
  refine sem_mkLine hAt2 (by decide) (by decide) ?_
  refine sem_mkLine hAt3 (by decide) (by decide) ?_
  refine sem_mkLine hAt4 (by decide) (by decide) ?_
  refine sem_mkLine hAt5 (by decide) (by decide) ?_
  refine sem_mkLine hAt6 (by decide) (by decide) ?_
  refine sem_mkLine hAt7 (by decide) (by decide) ?_
  refine sem_mkLine hAt8 (by decide) (by decide) ?_
  refine sem_mkLine hAt9 (by decide) (by decide) ?_
  refine sem_mkLine hAt10 (by decide) (by decide) ?_
  refine sem_mkLine hAt11 (by decide) (by decide) ?_
  dsimp [storeLine, loadLine, immLine, binLine, mkLine, Action.update]
  simp (disch := first | assumption | apply Ne.symm; assumption) only
    [Function.update_self,Function.update_of_ne,hidx,hlenPtr,hptrTbl,hptr,hlow_ptr,hlow_len,hlenVal]

  have hshift_eq : shift a .right (wordOfNat a len) (wordOfNat a k) = wordOfNat a (len / a) := by
    dsimp [shift]
    rw [word_val hlen, word_val hk_lt_2a, show 2^k = a from hk]

  have hmask_eq : bitwise a .and (wordOfNat a len) (wordOfNat a (wordMask k)) =
      wordOfNat a (len % a) := by
    dsimp [bitwise]
    rw [word_val hlen, word_val hmask_lt_2a, wordMask, Nat.and_two_pow_sub_one_eq_mod, ← hk,
      wordWidth]
  have hlen_inc : add a (wordOfNat a lenBuf) (wordOfNat a 1) = wordOfNat a (lenBuf + 1) := by
    rw [word_add]
  have hptr_inc : add a (wordOfNat a ptrBuf) (wordOfNat a 1) = wordOfNat a (ptrBuf + 1) := by
    rw [word_add]
  have hm_dec : add a (wordOfNat a (m + 1)) (wordOfNat a (2 ^ a - 1)) = wordOfNat a m :=
    word_dec a m
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Function.update_self]; exact hm_dec
  · simp only [Function.update_of_ne hIdxLen.symm,Function.update_of_ne hLenTmp,
      Function.update_of_ne hLenTbl,Function.update_self,hlen_inc]
  · simp only [Function.update_of_ne hIdxTbl.symm,Function.update_of_ne hTblTmp,
      Function.update_self,hptr_inc]
  · simp (disch := first | assumption | apply Ne.symm; assumption) only
      [Function.update_of_ne,hptr]
  · simp only [Function.update_of_ne hIdxCnt.symm,Function.update_of_ne hCntTmp,
      Function.update_of_ne hTblCnt.symm,Function.update_of_ne hLenCnt.symm,Function.update_of_ne hCntRem,
      Function.update_of_ne hCntTmp2,Function.update_self,hshift_eq]
  · simp only [Function.update_of_ne hIdxRem.symm,Function.update_of_ne hRemTmp,
      Function.update_of_ne hTblRem.symm,Function.update_of_ne hLenRem.symm,Function.update_self,hmask_eq]

  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hj
    obtain ⟨hj1, hj2, hj3, _, hj5, hj6, hj7, hj8⟩ := hj
    simp only [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3,
      Function.update_of_ne hj5, Function.update_of_ne hj6, Function.update_of_ne hj7,
      Function.update_of_ne hj8]

set_option maxHeartbeats 1300000 in
private theorem sem_guessAllStreams_aux (ha : 4 ≤ a) {k : ℕ} (hk : wordWidth k = a)
    {ro : Data a} {pc : ℕ}
    {rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 : Addr a} {nxt : Word a}
    (hnodup : [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2].Nodup)
    (hinst : Installed ro pc
      (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt))
    {positions : ℕ} (ps : List Packet) :
    ∀ {s : Data a} {lenBuf ptrBuf dataBuf T : ℕ} {val : Bits → ZMod 2},
      s rIdx = wordOfNat a ps.length →
      s rLenPtr = wordOfNat a lenBuf →
      s rPtrTbl = wordOfNat a ptrBuf →
      s rPtr = wordOfNat a dataBuf →
      (∀ (i : ℕ) (hi : i < ps.length),
        s (wordOfNat (a - 1) (lenBuf + i)) =
          wordOfNat a (packetStreamLength positions (ps[i]'hi))) →
      (∀ p ∈ ps, packetStreamLength positions p < 2 ^ a) →
      lenBuf + ps.length ≤ half a →
      ptrBuf + ps.length ≤ half a →
      dataBuf + blocksList k positions ps ≤ half a →
      (ps.length = 0 ∨ lenBuf + ps.length ≤ ptrBuf ∨ ptrBuf + ps.length ≤ lenBuf) →
      (ps.length = 0 ∨ blocksList k positions ps = 0 ∨
        lenBuf + ps.length ≤ dataBuf ∨ dataBuf + blocksList k positions ps ≤ lenBuf) →
      (ps.length = 0 ∨ blocksList k positions ps = 0 ∨
        ptrBuf + ps.length ≤ dataBuf ∨ dataBuf + blocksList k positions ps ≤ ptrBuf) →
      (∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
        r.val < lenBuf ∨ lenBuf + ps.length ≤ r.val) →
      (∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
        r.val < ptrBuf ∨ ptrBuf + ps.length ≤ r.val) →
      (∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
        r.val < dataBuf ∨ dataBuf + blocksList k positions ps ≤ r.val) →
      (∀ (z : Bits), z.length = bitsList positions ps → ∀ s' : Data a,
        (∀ j : Addr a, j ∉ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2] →
          s' j = writeAllStreams k positions s ptrBuf dataBuf ps z j) →
        s' rPtr = wordOfNat a (dataBuf + blocksList k positions ps) →
        Sem ro s' nxt T (val z)) →
      Sem ro s (wordOfNat a pc)
        (T + 7 * blocksList k positions ps + 14 * ps.length + 1)
        (Weighted.sumPrivate (bitsList positions ps) val) := by
  have ha1 : 1 ≤ a := by omega
  have h_half_lt : half a < 2 ^ a := half_lt ha1
  have hAt0 : At ro (wordOfNat a pc) (branchLine rIdx nxt (wordOfNat a (pc + 7))) := by
    simpa [guessAllStreamsProg] using installed_at hinst
      (by simp [guessAllStreamsProg, guessOneStreamProg, rejectIfNonzero] :
        0 < (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt).length)
  have hInstOne : Installed ro (pc + 84)
      (guessOneStreamProg (pc + 84) rPtr rCnt rRem rTmp rTmp2 (wordOfNat a pc)) := by
    have h := installed_append_right hinst
    rw [show pc + 7 * 12 = pc + 84 by omega] at h
    exact h
  have hnodup_one : [rPtr, rCnt, rRem, rTmp, rTmp2].Nodup :=
    hnodup.tail.tail.tail
  induction ps with
  | nil =>
    intro s lenBuf ptrBuf dataBuf T val hidx _ _ hptr _ _ _ _ _ _ _ _ _ _ _ hcont
    simp only [List.length_nil, blocksList, bitsList, List.map_nil, List.sum_nil,
      Nat.mul_zero, Nat.add_zero] at hcont ⊢
    have hidx0 : s rIdx = 0 := by simpa only [List.length_nil,word_zero] using hidx
    rw [Weighted.sumPrivate]
    refine sem_branch hAt0 ?_
    rw [ite_eq_left hidx0]
    exact hcont [] rfl s (fun _ _ ↦ rfl) hptr
  | cons p ps ih =>
    intro s lenBuf ptrBuf dataBuf T val hidx hlenPtr hptrTbl hptr hlens hlenBound
      hlenFit hptrFit hdataFit hdisjLP hdisjLD hdisjPD hdisjRL hdisjRP hdisjRD hcont
    let len := packetStreamLength positions p
    let b := Timeout.blocks k len
    have hblocks : blocksList k positions (p :: ps) = b + blocksList k positions ps := rfl
    have hbits : bitsList positions (p :: ps) = len + bitsList positions ps := rfl
    simp only [List.length_cons,hblocks,hbits] at hlenFit hptrFit hdataFit hdisjLP hdisjLD hdisjPD hdisjRL hdisjRP hdisjRD hcont ⊢
    have hlen_lt : len < 2 ^ a := hlenBound p (by simp)
    have hm_lt : ps.length + 1 < 2 ^ a := lt_of_le_of_lt (by omega) h_half_lt
    have hlenBuf_lt : lenBuf < half a := by omega
    have hptrBuf_lt : ptrBuf < half a := by omega
    have hdataBuf_lt : dataBuf < 2 ^ a := lt_of_le_of_lt (by omega) h_half_lt
    have hptr_ne_len : ptrBuf ≠ lenBuf := by omega

    have hptr_ne_regs : ∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
        r.val ≠ ptrBuf := by
      intro r hr heq
      have hr' := hdisjRP r hr
      omega
    have hlen0 : s (wordOfNat (a - 1) lenBuf) = wordOfNat a len := by
      exact hlens 0 (Nat.succ_pos _)
    have hsum_split : Weighted.sumPrivate (len + bitsList positions ps) val =
        Weighted.sumPrivate len (fun bs ↦
          Weighted.sumPrivate (bitsList positions ps) (fun z_rem ↦ val (bs ++ z_rem))) :=
      sumPrivate_append len (bitsList positions ps) val
    rw [hsum_split]
    have hsteps : T + 7 * (b + blocksList k positions ps) + 14 * (ps.length + 1) + 1 =
        (T + 7 * blocksList k positions ps + 14 * ps.length + 1 + 7 * b + 2) + 12 := by
      omega
    rw [hsteps]
    refine stepOuter ha hk hnodup hinst hm_lt hlenBuf_lt hptrBuf_lt hdataBuf_lt hlen_lt
      hptr_ne_len hptr_ne_regs hidx hlenPtr hptrTbl hptr hlen0 ?_
    intro s_mid hs_idx hs_lenPtr hs_ptrTbl hs_ptr hs_cnt hs_rem hs_agree
    have hdisj_one : ∀ r ∈ [rPtr, rCnt, rRem, rTmp, rTmp2],
        r.val < dataBuf ∨ dataBuf + b ≤ r.val := by
      intro r hr
      have hr' := hdisjRD r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      omega
    have hdiv : len / a * a + len % a = len := by rw [Nat.mul_comm]; exact Nat.div_add_mod len a
    have H := sem_guessOneStream_aux ha hk hnodup_one hInstOne (len / a)
      (s := s_mid) (ptr := dataBuf) (rem := len % a)
      (T := T + 7 * blocksList k positions ps + 14 * ps.length + 1)
      (val := fun bs ↦ Weighted.sumPrivate (bitsList positions ps) (fun z_rem ↦ val (bs ++ z_rem)))
      (Nat.mod_lt len (by omega)) hs_ptr hs_cnt hs_rem
    rw [hdiv] at H
    refine H (by change dataBuf + b ≤ half a; omega) hdisj_one ?_
    · intro bs hbs s' hs'_agree hs'_ptr

      let s1 := Function.update s (wordOfNat (a - 1) ptrBuf) (wordOfNat a dataBuf)
      let s2 := writeStream s1 dataBuf (streamWords k bs)
      have hbs_words_len : (streamWords k bs).length = b := by
        rw [streamWords_length, hbs]
      have hs'_agree_all : ∀ j : Addr a,
          j ∉ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2] → s' j = s2 j := by
        intro j hj
        have hj_one : j ∉ [rPtr, rCnt, rRem, rTmp, rTmp2] := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hj ⊢
          exact ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩
        rw [hs'_agree j hj_one]
        exact writeStream_pointwise (by rw [hbs_words_len]; omega) (hs_agree j hj)
      have hnodup_outer : rIdx ∉ [rPtr, rCnt, rRem, rTmp, rTmp2] ∧
          rLenPtr ∉ [rPtr, rCnt, rRem, rTmp, rTmp2] ∧
          rPtrTbl ∉ [rPtr, rCnt, rRem, rTmp, rTmp2] := by
        simp only [List.nodup_cons, List.mem_cons, or_false, not_or,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnodup ⊢
        rcases hnodup with ⟨h1, h2, h3, _⟩
        exact ⟨⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩,
          ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩,
          ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩⟩
      have hs'_idx : s' rIdx = wordOfNat a ps.length := by
        rw [hs'_agree rIdx hnodup_outer.1, writeStream_outside _ _ _
          (by rw [hbs_words_len]; omega) (by rw [hbs_words_len]; exact hdisjRD rIdx (by simp) |> fun h ↦ by omega)]
        exact hs_idx
      have hs'_lenPtr : s' rLenPtr = wordOfNat a (lenBuf + 1) := by
        rw [hs'_agree rLenPtr hnodup_outer.2.1, writeStream_outside _ _ _
          (by rw [hbs_words_len]; omega) (by rw [hbs_words_len]; exact hdisjRD rLenPtr (by simp) |> fun h ↦ by omega)]
        exact hs_lenPtr
      have hs'_ptrTbl : s' rPtrTbl = wordOfNat a (ptrBuf + 1) := by
        rw [hs'_agree rPtrTbl hnodup_outer.2.2, writeStream_outside _ _ _
          (by rw [hbs_words_len]; omega) (by rw [hbs_words_len]; exact hdisjRD rPtrTbl (by simp) |> fun h ↦ by omega)]
        exact hs_ptrTbl
      have hs'_lens : ∀ (i : ℕ) (hi : i < ps.length),
          s' (wordOfNat (a - 1) (lenBuf + 1 + i)) =
            wordOfNat a (packetStreamLength positions (ps[i]'hi)) := by
        intro i hi
        let addr := wordOfNat (a - 1) (lenBuf + 1 + i)
        have haddr_val : addr.val = lenBuf + 1 + i := word_val (by change lenBuf + 1 + i < half a; omega)
        have haddr_not_regs : addr ∉ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2] := by
          intro hmem
          have hr := hdisjRL addr hmem
          omega
        have haddr_ne_ptr : addr ≠ wordOfNat (a - 1) ptrBuf := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [haddr_val, word_val hptrBuf_lt] at hv
          rcases hdisjLP with h0 | h1 | h2 <;> omega
        have haddr_out_data : addr.val < dataBuf ∨ dataBuf + b ≤ addr.val := by
          rcases hdisjLD with h0 | h0 | h1 | h2 <;> omega
        rw [hs'_agree_all addr haddr_not_regs]
        unfold s2
        rw [writeStream_outside _ _ _ (by rw [hbs_words_len]; omega) (by rw [hbs_words_len]; exact haddr_out_data)]
        unfold s1
        rw [Function.update_of_ne haddr_ne_ptr]
        unfold addr
        rw [show lenBuf + 1 + i = lenBuf + (i + 1) by omega]
        exact hlens (i + 1) (by simp [hi])
      refine ih hs'_idx hs'_lenPtr hs'_ptrTbl hs'_ptr hs'_lens
        (fun q hq ↦ hlenBound q (by simp [hq])) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)

        (fun r hr ↦ by have := hdisjRL r hr; omega)
        (fun r hr ↦ by have := hdisjRP r hr; omega)
        (fun r hr ↦ by have := hdisjRD r hr; omega) ?_
      intro z_rem hz_rem s'' hs''_agree hs''_ptr
      have hz_len : (bs ++ z_rem).length = len + bitsList positions ps := by
        rw [List.length_append, hbs, hz_rem]
      refine hcont (bs ++ z_rem) hz_len s'' ?_ (by rw [hs''_ptr, Nat.add_assoc])
      intro j hj
      rw [hs''_agree j hj, writeAllStreams]
      dsimp only
      unfold len at hbs
      rw [List.take_left' hbs, List.drop_left' hbs]
      exact writeAllStreams_pointwise (by change dataBuf + b + blocksList k positions ps ≤ half a; omega) (hs'_agree_all j hj)

theorem sem_guessAllStreams (ha : 4 ≤ a) {k : ℕ} (hk : wordWidth k = a)
    {ro : Data a} {pc : ℕ}
    {rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 : Addr a} {nxt : Word a}
    (hnodup : [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2].Nodup)
    (hinst : Installed ro pc
      (guessAllStreamsProg pc k rIdx rLenPtr rPtrTbl rPtr rCnt rRem rTmp rTmp2 nxt))
    {w : Wiring} {f : Control.Format}
    {s : Data a} {lenBuf ptrBuf dataBuf T : ℕ} {cont : Bits → Data a → ZMod 2}
    (hidx : s rIdx = wordOfNat a w.shared.length)
    (hlenPtr : s rLenPtr = wordOfNat a lenBuf)
    (hptrTbl : s rPtrTbl = wordOfNat a ptrBuf)
    (hptr : s rPtr = wordOfNat a dataBuf)
    (hlens : ∀ (i : ℕ) (hi : i < w.shared.length),
      s (wordOfNat (a - 1) (lenBuf + i)) =
        wordOfNat a (packetStreamLength f.positions (w.shared[i]'hi)))
    (hlenBound : ∀ p ∈ w.shared, packetStreamLength f.positions p < 2 ^ a)
    (hlenFit : lenBuf + w.shared.length ≤ half a)
    (hptrFit : ptrBuf + w.shared.length ≤ half a)
    (hdataFit : dataBuf + Timeout.storedWords w f k ≤ half a)
    (hdisjLenPtr : w.shared.length = 0 ∨
      lenBuf + w.shared.length ≤ ptrBuf ∨ ptrBuf + w.shared.length ≤ lenBuf)
    (hdisjLenData : w.shared.length = 0 ∨ Timeout.storedWords w f k = 0 ∨
      lenBuf + w.shared.length ≤ dataBuf ∨ dataBuf + Timeout.storedWords w f k ≤ lenBuf)
    (hdisjPtrData : w.shared.length = 0 ∨ Timeout.storedWords w f k = 0 ∨
      ptrBuf + w.shared.length ≤ dataBuf ∨ dataBuf + Timeout.storedWords w f k ≤ ptrBuf)
    (hdisjRegsLen : ∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
      r.val < lenBuf ∨ lenBuf + w.shared.length ≤ r.val)
    (hdisjRegsPtr : ∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
      r.val < ptrBuf ∨ ptrBuf + w.shared.length ≤ r.val)
    (hdisjRegsData : ∀ r ∈ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2],
      r.val < dataBuf ∨ dataBuf + Timeout.storedWords w f k ≤ r.val)
    (hcont : ∀ (z : Bits), z.length = w.sharedBits f → ∀ s' : Data a,
      (∀ j : Addr a, j ∉ [rIdx, rLenPtr, rPtrTbl, rPtr, rCnt, rRem, rTmp, rTmp2] →
        s' j = writeAllStreams k f.positions s ptrBuf dataBuf w.shared z j) →
      s' rPtr = wordOfNat a (dataBuf + Timeout.storedWords w f k) →
      Sem ro s' nxt T
        (cont z (writeAllStreams k f.positions s ptrBuf dataBuf w.shared z))) :
    Sem ro s (wordOfNat a pc)
      (T + 20 * Timeout.storedWords w f k + 30 * w.shared.length + 20)
      (Weighted.sumPrivate (w.sharedBits f)
        (fun z ↦ cont z (writeAllStreams k f.positions s ptrBuf dataBuf w.shared z))) := by
  have hbits_eq : bitsList f.positions w.shared = w.sharedBits f := by
    simp only [bitsList, Wiring.sharedBits, Wiring.sharedStreams, List.length_flatten, List.map_map]
    rfl
  have hblocks_eq : blocksList k f.positions w.shared = Timeout.storedWords w f k := rfl
  have hsem := sem_guessAllStreams_aux ha hk hnodup hinst w.shared
    (positions := f.positions) (s := s) (lenBuf := lenBuf) (ptrBuf := ptrBuf)
    (dataBuf := dataBuf) (T := T)
    (val := fun z ↦ cont z (writeAllStreams k f.positions s ptrBuf dataBuf w.shared z))
    hidx hlenPtr hptrTbl hptr hlens hlenBound hlenFit hptrFit
    (by rw [hblocks_eq]; exact hdataFit)
    hdisjLenPtr (by rw [hblocks_eq]; exact hdisjLenData)
    (by rw [hblocks_eq]; exact hdisjPtrData)
    hdisjRegsLen hdisjRegsPtr (by rw [hblocks_eq]; exact hdisjRegsData)
    (by rw [hbits_eq, hblocks_eq]; exact hcont)
  rw [hbits_eq, hblocks_eq] at hsem
  exact Sem.mono hsem (by omega)

end SuperlinearMcsp.WordBlock.VM.SharedStreams
