/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Control
import SuperlinearMcsp.Bisection
import SuperlinearMcsp.XorInterval

/-!
# Offsets and lengths derived from the control word

For every port the table returns one span in stream order. The order of the fields
inside a span can differ from their order at the referring endpoint.
-/

namespace SuperlinearMcsp.Streams

open Control Bisection WordRead Packet XorInterval

structure Span where
  offset : Nat
  len : Nat
  deriving Repr, DecidableEq

def indices (I : Interval) := List.range' I.start (2 ^ I.logSize)

def moved (I : Interval) (mask : Nat) :=
  ((I.start ^^^ mask) / 2 ^ I.logSize) * 2 ^ I.logSize

def width (p : Port) (x : Nat) := p.widths.getD x 0

def locate (I : Interval) (p : Port) : Span :=
  let base := moved I p.mask
  ⟨widthSum (width p) 0 base, widthSum (width p) base (2 ^ I.logSize)⟩

def positionWidth (ports : List Port) (i : Nat) :=
  (ports.map (fun p ↦ width p (i ^^^ p.mask))).sum

/-- An interval contained in the group. -/
structure Within (f : Format) (I : Interval) : Prop where
  aligned : I.start % 2 ^ I.logSize = 0
  stop : I.start + 2 ^ I.logSize ≤ f.positions

theorem moved_range {f : Format} {I : Interval} (hi : Within f I) {mask : Nat}
    (hm : mask < f.positions) :
    moved I mask + 2 ^ I.logSize ≤ f.positions := by
  let last := moved I mask + 2 ^ I.logSize - 1
  have hp := Nat.two_pow_pos I.logSize
  have hlast : last ∈ List.range' (moved I mask) (2 ^ I.logSize) := by
    rw [List.mem_range'_1]
    dsimp [last]
    omega
  have hperm := xor_dyadic_range_perm I.start I.logSize mask hi.aligned
  obtain ⟨i, hmem, heq⟩ := List.mem_map.mp (hperm.mem_iff.mpr hlast)
  have hi' := List.mem_range'_1.mp hmem
  have hi'' := Nat.lt_of_lt_of_le hi'.2 hi.stop
  have hl : last < f.positions := heq ▸ Nat.xor_lt_two_pow hi'' hm
  dsimp only [last] at hl
  omega

theorem widthSum_eq (w : Nat → Nat) (a n : Nat) :
    widthSum w a n = ((List.range' a n).map w).sum := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [widthSum, List.range'_succ, List.map_cons, List.sum_cons, ih]

theorem locate_length {I : Interval} (ha : I.start % 2 ^ I.logSize = 0) (p : Port) :
    (locate I p).len = ((indices I).map (fun i ↦ width p (i ^^^ p.mask))).sum := by
  have h := ((xor_dyadic_range_perm I.start I.logSize p.mask ha).map (width p)).sum_nat
  rw [List.map_map] at h
  exact (widthSum_eq ..).trans h.symm

theorem sum_distrib {α : Type} (l : List α) (a b : α → Nat) :
    (l.map (fun x ↦ a x + b x)).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- The bisection criterion uses the exact number of bits in all spans. -/
theorem sum_locations {I : Interval} (ha : I.start % 2 ^ I.logSize = 0)
    (ps : List Port) :
    ((ps.map (locate I)).map Span.len).sum =
      intervalMass (positionWidth ps) I.start I.logSize := by
  change _ = ((indices I).map (positionWidth ps)).sum
  induction ps with
  | nil =>
    have hz : positionWidth [] = (fun _ ↦ 0) := by funext i; rfl
    simp [hz, List.map_const', List.sum_replicate_nat]
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, locate_length ha]
    exact (sum_distrib (indices I) (fun i ↦ width p (i ^^^ p.mask))
      (positionWidth ps)).symm

theorem bounded_widthSum {f : Format} {p : Port} (hp : p.Valid f) {n : Nat}
    (hn : n ≤ f.positions) (a : Nat) : widthSum (width p) a n < 2 ^ (f.j + f.b) := by
  have hw (i : Nat) : width p i ≤ 2 ^ f.b - 1 := by
    rw [width, List.getD_eq_getElem?_getD]
    cases he : p.widths[i]? with
    | none => exact Nat.zero_le _
    | some w => exact Nat.le_sub_one_of_lt (hp.widthsFit w (List.mem_of_getElem? he))
  have hs (m x : Nat) : widthSum (width p) x m ≤ m * (2 ^ f.b - 1) := by
    induction m generalizing x with
    | zero => simp [widthSum]
    | succ m ih =>
      rw [widthSum, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih _) (hw _)
  rw [Nat.pow_add]
  refine Nat.lt_of_le_of_lt (Nat.le_trans (hs n a) (Nat.mul_le_mul_right _ hn)) ?_
  exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)

theorem locate_bounds {f : Format} {I : Interval} {p : Port} (hi : Within f I)
    (hp : p.Valid f) :
    (locate I p).offset < 2 ^ (f.j + f.b) ∧ (locate I p).len < 2 ^ (f.j + f.b) := by
  have hm := moved_range hi hp.low
  have := Nat.two_pow_pos I.logSize
  exact ⟨bounded_widthSum hp (n := moved I p.mask) (by omega) _,
    bounded_widthSum hp (n := 2 ^ I.logSize) (by omega) _⟩

/-- Each component is read using a fixed-width field. -/
def spanBits (b : Nat) (s : Span) : Bits := digits b s.offset ++ digits b s.len

def parseSpan (b : Nat) (xs : Bits) : Span :=
  ⟨encode (xs.take b), encode (xs.drop b)⟩

def encodeSpans (f : Format) (spans : List Span) : Bits :=
  (spans.map (spanBits (f.j + f.b))).flatten

def replyBits (f : Format) := f.d * (2 * (f.j + f.b))

def parseSpans (f : Format) (answer : Nat) : List Span :=
  let b := f.j + f.b
  (unpack (List.replicate f.d (2 * b)) (digits (replyBits f) answer)).map (parseSpan b)

theorem span_length (b : Nat) (s : Span) : (spanBits b s).length = 2 * b := by
  simp [spanBits, Nat.two_mul]

theorem reply_length {f : Format} {spans : List Span} (h : spans.length = f.d) :
    (encodeSpans f spans).length = replyBits f :=
  Control.rows_length h (fun s _ ↦ span_length _ s)

theorem parse_locations {f : Format} {I : Interval} {g : Group}
    (hi : Within f I) (hg : g.Valid f) :
    parseSpans f (encode (encodeSpans f (g.ports.map (locate I)))) =
      g.ports.map (locate I) := by
  have hc : (g.ports.map (locate I)).length = f.d := by rw [List.length_map, hg.count]
  have hrow (s : Span) (hs : s ∈ g.ports.map (locate I)) :
      parseSpan (f.j + f.b) (spanBits (f.j + f.b) s) = s := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    have hh := locate_bounds hi (hg.ports p hp)
    rw [parseSpan, spanBits, List.take_left' (digits_length ..), List.drop_left' (digits_length ..),
      encode_digits hh.1, encode_digits hh.2]
  have h := rows_decode hc (fun s _ ↦ span_length (f.j + f.b) s) hrow []
  rw [List.append_nil] at h
  simp only [parseSpans, ← reply_length hc, digits_encode]
  exact h

end SuperlinearMcsp.Streams
