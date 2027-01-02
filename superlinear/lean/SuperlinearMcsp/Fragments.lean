/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Spans

/-!
# From streams in memory to the payload word

A port views a stream with one field per position, in order at the first endpoint.
A second endpoint uses its low XOR mask. The external data stream uses mask zero.
-/

namespace SuperlinearMcsp.Streams

open Control Bisection WordRead Packet XorInterval

/-- Two ports may name the same stream. A mask changes record order only. -/
structure Input where
  mask : Nat
  fields : List Bits
  deriving Repr, DecidableEq

def shape (x : Input) : Port := ⟨x.mask, x.fields.map List.length⟩

def field (x : Input) (i : Nat) : Bits := x.fields.getD i []

def view (i : Nat) (x : Input) := field x (i ^^^ x.mask)

def stream (f : Format) (x : Input) := fieldStream (field x) f.positions

def fragment (I : Interval) (x : Input) :=
  intervalFragment (field x) (moved I x.mask) (2 ^ I.logSize)

def restore (I : Interval) (i : Nat) (p : Port) (part : Bits) : Bits :=
  let base := moved I p.mask
  let pos := i ^^^ p.mask
  (part.drop (widthSum (width p) base (pos - base))).take (width p pos)

theorem shape_width (x : Input) : width (shape x) = fun i ↦ (field x i).length := by
  funext i
  simp only [width, shape, field, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x.fields[i]? <;> rfl

theorem fragment_length (I : Interval) (x : Input) :
    (fragment I x).length = (locate I (shape x)).len := by
  simp only [fragment, intervalFragment, streamFrom_length, locate, shape_width]
  rfl

theorem fragment_lengths (I : Interval) (xs : List Input) :
    (xs.map (fragment I)).map List.length = ((xs.map shape).map (locate I)).map Span.len := by
  simp only [List.map_map, Function.comp_def, fragment_length]

theorem payload_length {I : Interval} (ha : I.start % 2 ^ I.logSize = 0) (xs : List Input) :
    (xs.map (fragment I)).flatten.length =
      intervalMass (positionWidth (xs.map shape)) I.start I.logSize := by
  rw [List.length_flatten, fragment_lengths, sum_locations ha]

/-- Every port recovers the right field, with no side condition on its width. -/
theorem restore_field {I : Interval} {i : Nat} (ha : I.start % 2 ^ I.logSize = 0)
    (hi : i ∈ indices I) (x : Input) :
    restore I i (shape x) (fragment I x) = view i x := by
  have hx : dyadicInterval (moved I x.mask) I.logSize (i ^^^ x.mask) :=
    xor_dyadic_interval_forward ha (List.mem_range'_1.mp hi)
  let base := moved I x.mask
  have heq : base + ((i ^^^ x.mask) - base) = i ^^^ x.mask := Nat.add_sub_of_le hx.1
  have hlt : (i ^^^ x.mask) - base < 2 ^ I.logSize := by
    change base ≤ _ ∧ _ < base + _ at hx
    omega
  have h := readFieldFromInterval_eq (field x) base _ _ hlt
  rw [readFieldFromInterval, heq, streamFrom_length] at h
  simp only [restore, shape_width]
  exact h

theorem restore_fields {I : Interval} {i : Nat} (ha : I.start % 2 ^ I.logSize = 0)
    (hi : i ∈ indices I) (xs : List Input) :
    List.zipWith (restore I i) (xs.map shape) (xs.map (fragment I)) = xs.map (view i) := by
  rw [List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun x _ ↦ restore_field ha hi x

theorem read_one {f : Format} {I : Interval} {x : Input} (hi : Within f I)
    (hp : (shape x).Valid f) {k : Nat} (hw : (locate I (shape x)).len ≤ wordWidth k) :
    readFragment (stream f x) k (locate I (shape x)).offset (locate I (shape x)).len =
      encode (fragment I x) := by
  rw [readFragment_correct _ _ _ _ hw]
  have hs := intervalFragment_is_contiguous_slice (field x) f.positions (moved I x.mask)
    (2 ^ I.logSize) (moved_range hi hp.low)
  rw [streamFrom_length] at hs
  rw [← fragment_length, locate, shape_width]
  exact congrArg encode hs

/-- RAM operation on words. The first stream occupies the least significant bits.
The list arguments are the constant-size span reply and the stream pointers. -/
def assemble (k : Nat) : List Span → List Bits → Nat
  | s :: ss, source :: rest =>
    (assemble k ss rest <<< s.len) ||| readFragment source k s.offset s.len
  | _, _ => 0

/-- This counts word reads bounding each individual extraction by two. -/
def maxReads : List Span → List Bits → Nat
  | _ :: ss, _ :: rest => 2 + maxReads ss rest
  | _, _ => 0

theorem maxReads_le (ss : List Span) (sources : List Bits) :
    maxReads ss sources ≤ 2 * ss.length := by
  induction ss generalizing sources with
  | nil => simp [maxReads]
  | cons s ss ih =>
    cases sources with
    | nil => simp [maxReads]
    | cons x xs =>
      rw [maxReads, List.length_cons]
      have := ih xs
      omega

theorem assemble_correct {f : Format} {I : Interval} {xs : List Input} {k : Nat}
    (hi : Within f I) (hports : ∀ p ∈ xs.map shape, p.Valid f)
    (hfit : (xs.map (fragment I)).flatten.length ≤ wordWidth k) :
    assemble k ((xs.map shape).map (locate I)) (xs.map (stream f)) =
      encode (xs.map (fragment I)).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append] at hfit
    have hc : (locate I (shape x)).len ≤ wordWidth k := by
      rw [← fragment_length]
      omega
    have ht : ∀ p ∈ xs.map shape, p.Valid f :=
      fun p hp ↦ hports p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, assemble, List.flatten_cons]
    rw [read_one hi (hports _ (by simp)) hc, ih ht (by omega), encode_append,
      fragment_length]

end SuperlinearMcsp.Streams
