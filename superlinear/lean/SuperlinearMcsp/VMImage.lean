/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMCode

/-!
# Loading a program and its read-only words after the original bit input
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Image

open ProgramISA WordRead TableBank WordBlock.Block
open scoped Classical

variable {a k cap : ℕ}

/-- A contiguous bank of read-only machine words. -/
def Bank (ro : Data a) (base : ℕ) (xs : List ℕ) :=
  ∀ i (hi : i < xs.length),
    ro (wordOfNat (a-1) (base+i)) = wordOfNat a xs[i]

/-- Word loads at addresses below the program still see the raw input bits. -/
def Input (ro : Data a) (D : Bits) :=
  ∀ i, i < D.length →
    ro (wordOfNat (a-1) i) = wordOfNat a (Initialization.startMem D i)

theorem Bank.append {ro : Data a} {base : ℕ} {xs ys : List ℕ} (h : Bank ro base (xs ++ ys)) :
    Bank ro base xs ∧ Bank ro (base + xs.length) ys := by
  constructor
  · intro i hi
    have hh := h i (by simp only [List.length_append]; omega)
    rw [List.getElem_append_left hi] at hh
    exact hh
  · intro i hi
    have hh := h (xs.length+i) (by simp only [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left, ← Nat.add_assoc] using hh

theorem loaded_bank (D : Bits) (xs : List ℕ) (h : cap + xs.length ≤ half a) :
    Bank (loadedRO a cap D xs) cap xs := by
  intro i hi
  have hw : (wordOfNat (a-1) (cap+i)).val = cap+i :=
    word_val (show cap+i < half a by omega)
  simp only [loadedRO, hw, Nat.le_add_right, Nat.add_lt_add_iff_left, hi,
    and_self, dite_true, Nat.add_sub_cancel_left]

theorem loaded_input {D : Bits} (xs : List ℕ) (h : D.length ≤ cap) (h' : cap ≤ half a) :
    Input (loadedRO a cap D xs) D := by
  intro i hi
  have hw : (wordOfNat (a-1) i).val = i := word_val (show i < half a by omega)
  simp only [loadedRO, hw, show ¬ cap ≤ i by omega, false_and, dite_false]

def padded (k cap : ℕ) (xs : List ℕ) :=
  xs ++ List.replicate (cap / wordWidth k - xs.length) 0

def bits (k cap : ℕ) (xs : List ℕ) : Bits :=
  wordBits k (padded k cap xs) ++ List.replicate (cap % wordWidth k) false

theorem padded_length {xs : List ℕ} (h : xs.length ≤ cap / wordWidth k) :
    (padded k cap xs).length = cap / wordWidth k := by
  simp only [padded, List.length_append, List.length_replicate]
  omega

theorem bits_length {xs : List ℕ} (h : xs.length ≤ cap / wordWidth k) :
    (bits k cap xs).length = cap := by
  rw [bits, List.length_append, size, padded_length h, List.length_replicate,
    Nat.mul_comm, Nat.div_add_mod]

theorem fits {xs : List ℕ} (ha : 4 ≤ wordWidth k)
    (hcap : cap + cap / wordWidth k ≤ half (wordWidth k))
    (h : xs.length ≤ cap / wordWidth k) (hx : ∀ i ∈ xs, i < 2 ^ wordWidth k) :
    Loader.Fits (wordWidth k) cap (bits k cap xs) (padded k cap xs) := by
  refine ⟨Loader.source _ _ ?_, (bits_length h).le, ?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with h' | h'
    · exact hx _ h'
    · have he := (List.mem_replicate.mp h').2
      subst i
      exact Nat.two_pow_pos _
  · rw [padded_length h]
    exact hcap.trans_lt (half_lt (by omega))

def words (P : Code.Program a) (payload : List ℕ) := P.flatMap Line.words ++ payload

theorem words_size (P : Code.Program a) (payload : List ℕ) :
    (words P payload).length = 7 * P.length + payload.length := by
  rw [words, List.length_append, Code.words_length]

/-- The entry address and number of words to load are independent of the program.
The input is given its prescribed length even if the payload ends early. -/
theorem launch (P : Code.Program (wordWidth k)) (payload : List ℕ)
    (ha : 4 ≤ wordWidth k) (hpos : 0 < cap)
    (hcap : cap + cap / wordWidth k ≤ half (wordWidth k))
    (hsize : 7 * P.length + payload.length ≤ cap / wordWidth k)
    (hp : ∀ v ∈ payload, v < 2 ^ wordWidth k)
    (F : Bits → ZMod 2) (T : ℕ)
    (exec : ∀ (D : Bits) (ro : Data (wordWidth k)), D.length = cap →
      Code.Installed ro cap P → Bank ro (cap + 7 * P.length) payload → Input ro D →
      Sem ro (fun _ ↦ 0) (wordOfNat (wordWidth k) cap) T (F D)) :
    ∃ D : Bits, D.length = cap ∧ machine.Weight
      ⟨initialRegs (wordWidth k) cap (cap / wordWidth k) (wordOfNat (wordWidth k) cap),
        Initialization.startMem D⟩
      (Loader.cost (wordWidth k) (cap / wordWidth k) + (stepTicks+1)*T + 2) (F D) := by
  let xs := words P payload
  have hs : xs.length ≤ cap / wordWidth k := (words_size P payload).trans_le hsize
  have hn := padded_length hs
  have hl := bits_length hs
  have hf := fits ha hcap hs (by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact Code.words_lt ha P i h
    · exact hp i h)
  let D := bits k cap xs
  let ro := loadedRO (wordWidth k) cap D (padded k cap xs)
  have he : cap + (padded k cap xs).length ≤ half (wordWidth k) := by omega
  have hbank : Bank ro cap (padded k cap xs) := loaded_bank D _ he
  have hpre : Bank ro cap (P.flatMap Line.words ++ payload) := hbank.append.1
  obtain ⟨hc, hd⟩ := hpre.append
  rw [Code.words_length] at hd
  have hi := Code.installed_of_words ha hpos (by omega : cap + 7 * P.length ≤ _) hc
  have hm := exec D ro hl hi hd (loaded_input _ hl.le (by omega))
  have hr := machine_weight ha hf he hm
  rw [hn] at hr
  exact ⟨D, hl, hr⟩

end SuperlinearMcsp.WordBlock.VM.Image
