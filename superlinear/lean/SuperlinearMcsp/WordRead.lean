/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

/-!
# Reading packed fragments across word boundaries
-/

set_option autoImplicit false

namespace SuperlinearMcsp.WordRead

abbrev Bits := List Bool

def encode : Bits → Nat
  | [] => 0
  | bit :: rest => bit.toNat + 2 * encode rest

theorem encode_testBit (bits : Bits) (index : Nat) :
    (encode bits).testBit index = bits.getD index false := by
  induction bits generalizing index with
  | nil => simp [encode]
  | cons bit rest ih =>
    cases index with
    | zero =>
      cases bit <;> simp [encode, Nat.testBit_eq_decide_div_mod_eq]
    | succ index =>
      simp only [encode, List.getD_cons_succ, Nat.testBit_succ]
      have hdiv : (bit.toNat + 2 * encode rest) / 2 = encode rest := by
        cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add] <;> omega
      rw [hdiv]
      exact ih index

/-- A word has a power of two bits, with k bits selecting the within-word offset. -/
def wordWidth (k : Nat) : Nat := 2 ^ k

def wordMask (n : Nat) : Nat := 2 ^ n - 1

def wordOffset (k start : Nat) : Nat := start &&& wordMask k

def wordAddress (k start : Nat) : Nat := start >>> k

theorem encode_slice_testBit (bits : Bits) (start length index : Nat) :
    (encode ((bits.drop start).take length)).testBit index =
      if index < length then (encode bits).testBit (start + index) else false := by
  rw [encode_testBit, encode_testBit]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  split <;> simp_all

def readWord (bits : Bits) (k address : Nat) : Nat :=
  (encode bits >>> (address <<< k)) &&& wordMask (wordWidth k)

@[simp] theorem readWord_testBit (bits : Bits) (k address index : Nat) :
    (readWord bits k address).testBit index =
      if index < wordWidth k then
        (encode bits).testBit (address * wordWidth k + index)
      else false := by
  by_cases hi : index < 2 ^ k <;>
    simp [readWord, wordMask, wordWidth, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hi]

theorem readWord_correct (bits : Bits) (k address : Nat) :
    readWord bits k address =
      encode ((bits.drop (address * wordWidth k)).take (wordWidth k)) := by
  apply Nat.eq_of_testBit_eq
  intro index
  rw [readWord_testBit, encode_slice_testBit]

theorem encode_testBit_outside (bits : Bits) (index : Nat)
    (outside : bits.length ≤ index) : (encode bits).testBit index = false := by
  rw [encode_testBit]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none outside]

theorem readWord_zeroPadding (bits : Bits) (k address index : Nat)
    (insideWord : index < wordWidth k)
    (pastEnd : bits.length ≤ address * wordWidth k + index) :
    (readWord bits k address).testBit index = false := by
  rw [readWord_testBit]
  simp [insideWord, encode_testBit_outside bits _ pastEnd]

/-- A word right-shift and mask within the stream, with one additional masked read
only when the fragment straddles the boundary. -/
def fetch (ram : Nat → Nat) (k start length : Nat) : Nat :=
  if length = 0 then 0 else
  let off := wordOffset k start
  let addr := wordAddress k start
  let gap := wordWidth k - off
  let low := ram addr >>> off
  if length ≤ gap then low &&& wordMask length
  else low ||| ((ram (addr + 1) &&& wordMask (length - gap)) <<< gap)

def readFragment (bits : Bits) (k start length : Nat) :=
  fetch (readWord bits k) k start length

/-- Empty fragments need no allocated word, even if they end on a boundary. -/
def fragmentReadAddresses (k start length : Nat) : List Nat :=
  if length = 0 then [] else
  let addr := wordAddress k start
  if length ≤ wordWidth k - wordOffset k start then [addr] else [addr, addr + 1]

theorem fragmentReadAddresses_length_le_two (k start length : Nat) :
    (fragmentReadAddresses k start length).length ≤ 2 := by
  unfold fragmentReadAddresses
  split
  · decide
  · dsimp only
    split <;> simp

theorem fetch_congr {a b : Nat → Nat} {k start length : Nat}
    (h : ∀ i ∈ fragmentReadAddresses k start length, a i = b i) :
    fetch a k start length = fetch b k start length := by
  by_cases hz : length = 0
  · simp [fetch, hz]
  by_cases hc : length ≤ wordWidth k - wordOffset k start
  · simp only [fragmentReadAddresses, hz, hc, ite_true, ite_false, List.mem_singleton] at h
    simp [fetch, hz, hc, h _ rfl]
  · simp [fragmentReadAddresses, hz, hc] at h
    simp [fetch, hz, hc, h.1, h.2]

@[simp] theorem readFragment_zero (bits : Bits) (k start : Nat) :
    readFragment bits k start 0 = 0 := by simp [readFragment, fetch]

theorem wordAddress_offset (k start : Nat) :
    wordAddress k start * wordWidth k + wordOffset k start = start := by
  rw [wordAddress, wordWidth, wordOffset, wordMask, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm, Nat.div_add_mod]

theorem offset_lt (k start : Nat) : wordOffset k start < wordWidth k := by
  rw [wordOffset, wordMask, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem readFragment_testBit (bits : Bits) (k start length index : Nat)
    (length_le : length ≤ wordWidth k) :
    (readFragment bits k start length).testBit index =
      if index < length then (encode bits).testBit (start + index) else false := by
  have hoff := offset_lt k start
  have haddr := wordAddress_offset k start
  have hfirst : wordAddress k start * wordWidth k + (wordOffset k start + index) =
      start + index := by omega
  by_cases hz : length = 0
  · simp [hz]
  unfold readFragment fetch
  rw [ite_eq_right hz]
  dsimp only
  split
  · rw [wordMask, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
      readWord_testBit, hfirst]
    split <;> split <;> simp_all <;> omega
  · rw [Nat.testBit_or, Nat.testBit_shiftRight, readWord_testBit, hfirst,
      Nat.testBit_shiftLeft, Nat.testBit_and, wordMask, Nat.testBit_two_pow_sub_one,
      readWord_testBit, Nat.succ_mul]
    by_cases h : wordOffset k start + index < wordWidth k
    · have hnot : ¬ wordWidth k - wordOffset k start ≤ index := by omega
      rw [ite_eq_left h, ite_eq_left (by omega), decide_eq_false hnot]
      simp [show index < length by omega]
    · have hnext : wordWidth k - wordOffset k start ≤ index := by omega
      rw [ite_eq_right h, decide_eq_true hnext, Bool.true_and, Bool.false_or]
      by_cases hl : index < length
      · have heq : wordAddress k start * wordWidth k + wordWidth k +
            (index - (wordWidth k - wordOffset k start)) = start + index := by omega
        rw [ite_eq_left hl, ite_eq_left (by omega), heq, decide_eq_true (by omega), Bool.and_true]
      · rw [ite_eq_right hl, decide_eq_false (by omega), Bool.and_false]

theorem readFragment_correct (bits : Bits) (k start length : Nat)
    (length_le : length ≤ wordWidth k) :
    readFragment bits k start length = encode ((bits.drop start).take length) := by
  apply Nat.eq_of_testBit_eq
  intro index
  rw [readFragment_testBit bits k start length index length_le,
    encode_slice_testBit bits start length index]

end SuperlinearMcsp.WordRead
