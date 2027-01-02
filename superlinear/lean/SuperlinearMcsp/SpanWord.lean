/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Spans

/-!
# Reading the offset reply with word operations

Each port occupies two fields, both of length `j + b`. Scanning the reply uses
two masks and two right shifts per port, independent of the number of copies.
-/

namespace SuperlinearMcsp.Streams

open Control Bisection WordRead Packet

theorem low_append (xs ys : Bits) :
    encode (xs ++ ys) &&& wordMask xs.length = encode xs := by
  rw [wordMask, Nat.and_two_pow_sub_one_eq_mod, encode_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (encode_lt xs), Nat.shiftLeft_eq,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (encode_lt xs)]

theorem high_append (xs ys : Bits) :
    encode (xs ++ ys) >>> xs.length = encode ys := by
  rw [Nat.shiftRight_eq_div_pow, encode_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (encode_lt xs), Nat.shiftLeft_eq,
    Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (encode_lt xs), Nat.zero_add]

def decodePairs (b : Nat) : Nat → Nat → List Span
  | 0, _ => []
  | n + 1, word =>
    let rest := word >>> b
    ⟨word &&& wordMask b, rest &&& wordMask b⟩ :: decodePairs b n (rest >>> b)

def offsets (f : Format) (word : Nat) := decodePairs (f.j + f.b) f.d word

@[simp] theorem decodePairs_length (b n word : Nat) : (decodePairs b n word).length = n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih => simp [decodePairs, ih]

theorem decode_encode_pairs (b : Nat) (ss : List Span)
    (hs : ∀ s ∈ ss, s.offset < 2 ^ b ∧ s.len < 2 ^ b) :
    decodePairs b ss.length (encode (ss.map (spanBits b)).flatten) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨ho, hl⟩ := hs s List.mem_cons_self
    have low (x : Nat) (h : x < 2 ^ b) (ys : Bits) :
        encode (digits b x ++ ys) &&& wordMask b = x := by
      simpa only [digits_length, encode_digits h] using low_append (digits b x) ys
    have high (x : Nat) (ys : Bits) :
        encode (digits b x ++ ys) >>> b = encode ys := by
      simpa only [digits_length] using high_append (digits b x) ys
    simp only [List.map_cons, List.flatten_cons, spanBits, List.append_assoc,
      List.length_cons, decodePairs, low _ ho, low _ hl, high]
    exact congrArg (List.cons s) (ih (fun t ht ↦ hs t (List.mem_cons_of_mem _ ht)))

theorem offsets_correct {f : Format} {I : Interval} {g : Group}
    (hi : Within f I) (hg : g.Valid f) :
    offsets f (encode (encodeSpans f (g.ports.map (locate I)))) =
      g.ports.map (locate I) := by
  have hc : (g.ports.map (locate I)).length = f.d := by rw [List.length_map, hg.count]
  rw [offsets, ← hc, encodeSpans]
  apply decode_encode_pairs
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  exact locate_bounds hi (hg.ports p hp)

end SuperlinearMcsp.Streams
