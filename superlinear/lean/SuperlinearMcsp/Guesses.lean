/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SharedTape

/-!
# From whole-word guesses to the parity of the compressed sum

A layout is represented by a fixed-length string. Its decoder may reject invalid
strings. Each valid layout specifies a wiring and is evaluated with the same
table. The simulation makes independent whole-word guesses for each shared
stream, enforcing zeroes in all its unused bits.
-/

namespace SuperlinearMcsp.Guesses

open WordRead Accounting Evaluator SharedTape Parity Timeout
open Control (Format)
open Forest (Ready evaluateAll)

def padding (k n : Nat) := blocks k n * wordWidth k - n

/-- Each stream occupies an integer number of words, including an empty stream. -/
theorem rounded (k n : Nat) : n + padding k n = blocks k n * wordWidth k :=
  Nat.add_sub_of_le (blocks_cover k n)

def guess (k : Nat) : List Nat → (Bits → Bool) → Bool
  | [], F => F []
  | n :: ns, F =>
    sumBits (n + padding k n) fun u ↦
      (u.drop n == List.replicate (padding k n) false) &&
      guess k ns (fun z ↦ F (u.take n ++ z))

theorem guess_eq (k : Nat) (ns : List Nat) (F : Bits → Bool) :
    guess k ns F = sumBits ns.sum F := by
  induction ns generalizing F with
  | nil => rfl
  | cons n ns ih =>
    rw [guess, padded_word n _ (fun x ↦ guess k ns (fun z ↦ F (x ++ z))),
      List.sum_cons, sum_append]
    exact sum_congr fun x _ ↦ ih (fun z ↦ F (x ++ z))

variable {f : Format} {w : Wiring} {H k : Nat}

theorem count_words (k : Nat) (hw : w.Valid f) :
    ((lengths (sizes w.shared)).map (blocks k)).sum = storedWords w f k := by
  simp only [lengths, sizes, storedWords, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [packetStreamLength, packetStream_eq_flatten (hw.sharedPacketsSized p hp),
    List.length_flatten]

def run (rule : Rule) (f : Format) (H k : Nat) (w : Wiring) :=
  guess k (lengths (sizes w.shared)) fun z ↦ (evaluateAll rule (assign w z) f H k).value

def direct (rule : Rule) (f : Format) (w : Wiring) :=
  sumBits (w.sharedBits f) fun z ↦ w.groups.all (Forest.direct rule (assign w z) f)

theorem run_correct (rule : Rule) (hf : Fits f H) (hw : Ready w f H)
    (hk : H / 4 ≤ wordWidth k) : run rule f H k w = direct rule f w := by
  have he : (lengths (sizes w.shared)).sum = w.sharedBits f := by
    rw [total_length, Wiring.sharedBits, sharedStreams_eq_flatten _ _ hw.shape]
  rw [run, guess_eq, he, direct]
  apply sum_congr
  intro z hz
  exact (Forest.evaluation rule hf (ready hw hz) hk).correct

/-- The decoder returns none for invalid strings, which contribute zero. -/
def layouts (width : Nat) (decode : Bits → Option Wiring) (value : Wiring → Bool) :=
  sumBits width (fun a ↦ ((decode a).map value).getD false)

theorem layouts_correct (rule : Rule) (width : Nat) (decode : Bits → Option Wiring)
    (hf : Fits f H) (hk : H / 4 ≤ wordWidth k)
    (ok : ∀ a, a.length = width → ∀ w, decode a = some w → Ready w f H) :
    layouts width decode (run rule f H k) = layouts width decode (direct rule f) := by
  apply sum_congr
  intro a ha
  cases hd : decode a with
  | none => rfl
  | some w => exact run_correct rule hf (ok a ha w hd) hk

/-- A fixed point returning its own complement is impossible. -/
theorem contradiction (rule : Rule) (width : Nat) (decode : Bits → Option Wiring)
    (hf : Fits f H) (hk : H / 4 ≤ wordWidth k)
    (ok : ∀ a, a.length = width → ∀ w, decode a = some w → Ready w f H)
    (h : layouts width decode (run rule f H k) = !layouts width decode (direct rule f)) :
    False := by
  rw [layouts_correct rule width decode hf hk ok] at h
  cases hv : layouts width decode (direct rule f) <;> rw [hv] at h <;> contradiction

end SuperlinearMcsp.Guesses
