/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Packet

/-!
# A fixed layout for the control part of a lookup

The format is common to the entire table for a given H. Each of the d incident port
records (including the external one) stores a low XOR mask and J widths in stream
order. After them comes the short record including all ancestor data. Only the tag
and two interval coordinates change when the program visits another tree node.
-/

namespace SuperlinearMcsp.Control

open WordRead Packet

/-- All sizes are in bits except the number of ports and the number of positions. -/
structure Format where
  b : Nat
  d : Nat
  j : Nat
  shortBits : Nat
  deriving Repr

def Format.positions (f : Format) := 2 ^ f.j
def Format.rowBits (f : Format) := (f.positions + 1) * f.b
def Format.cacheBits (f : Format) := f.d * f.rowBits + f.shortBits
def Format.headerBits (f : Format) := 1 + f.b + f.b + f.cacheBits

structure Port where
  mask : Nat
  widths : List Nat
  deriving Repr, DecidableEq

structure Group where
  ports : List Port
  short : Bits
  deriving Repr, DecidableEq

/-- The mask belongs to the low j bits. The widths have a common encoding width b. -/
structure Port.Valid (p : Port) (f : Format) : Prop where
  size : p.widths.length = f.positions
  low : p.mask < f.positions
  fits : p.mask < 2 ^ f.b
  widthsFit : ∀ w ∈ p.widths, w < 2 ^ f.b

structure Group.Valid (g : Group) (f : Format) : Prop where
  count : g.ports.length = f.d
  lengths : g.short.length = f.shortBits
  ports : ∀ p ∈ g.ports, p.Valid f

/-- The Boolean tag distinguishes the offset query from the product query. -/
structure Header where
  product : Bool
  start : Nat
  level : Nat
  group : Group
  deriving Repr, DecidableEq

structure Header.Valid (r : Header) (f : Format) : Prop where
  startFits : r.start < 2 ^ f.b
  levelFits : r.level < 2 ^ f.b
  group : r.group.Valid f

def row (f : Format) (p : Port) : Bits :=
  digits f.b p.mask ++ (p.widths.map (digits f.b)).flatten

def cache (f : Format) (g : Group) : Bits := (g.ports.map (row f)).flatten ++ g.short

def tag (f : Format) (r : Header) : Bits :=
  [r.product] ++ digits f.b r.start ++ digits f.b r.level

def header (f : Format) (r : Header) : Bits := tag f r ++ cache f r.group

def parseRow (f : Format) (xs : Bits) : Port :=
  ⟨encode (xs.take f.b),
    (unpack (List.replicate f.positions f.b) (xs.drop f.b)).map encode⟩

def parseCache (f : Format) (xs : Bits) : Group :=
  ⟨(unpack (List.replicate f.d f.rowBits) xs).map (parseRow f),
    (xs.drop (f.d * f.rowBits)).take f.shortBits⟩

def parseHeader (f : Format) (xs : Bits) : Header :=
  let rest := xs.drop 1
  ⟨xs.headD false, encode (rest.take f.b), encode ((rest.drop f.b).take f.b),
    parseCache f ((rest.drop f.b).drop f.b)⟩

section FixedRows

variable {α : Type} {xs : List α} {fn : α → Bits} {n b : Nat}

theorem widths_eq (hl : xs.length = n) (hw : ∀ x ∈ xs, (fn x).length = b) :
    (xs.map fn).map List.length = List.replicate n b := by
  rw [List.map_map, ← hl, List.map_eq_replicate_iff]
  exact hw

theorem rows_length (hl : xs.length = n) (hw : ∀ x ∈ xs, (fn x).length = b) :
    (xs.map fn).flatten.length = n * b := by
  rw [List.length_flatten, widths_eq hl hw, List.sum_replicate_nat]

theorem rows_decode (hl : xs.length = n) (hw : ∀ x ∈ xs, (fn x).length = b)
    {read : Bits → α} (hr : ∀ x ∈ xs, read (fn x) = x) (tail : Bits) :
    (unpack (List.replicate n b) ((xs.map fn).flatten ++ tail)).map read = xs := by
  rw [← widths_eq hl hw, unpack_flatten, List.map_map]
  exact List.map_congr_left (g := id) (fun x hx ↦ hr x hx) |>.trans (List.map_id _)

end FixedRows

variable {f : Format} {p : Port} {g : Group} {r : Header}

theorem row_length (h : p.Valid f) : (row f p).length = f.rowBits := by
  rw [row, List.length_append, digits_length, rows_length h.size
    (fun w _ ↦ digits_length _ w), Format.rowBits, Nat.succ_mul, Nat.add_comm]

theorem parse_row (h : p.Valid f) : parseRow f (row f p) = p := by
  have hw := rows_decode (fn := digits f.b) h.size (fun w _ ↦ digits_length _ w)
    (read := encode) (fun w hw ↦ encode_digits (h.widthsFit w hw)) []
  rw [List.append_nil] at hw
  rw [parseRow, row, List.take_left' (digits_length ..), List.drop_left' (digits_length ..),
    encode_digits h.fits, hw]

theorem cache_length (h : g.Valid f) : (cache f g).length = f.cacheBits := by
  rw [cache, List.length_append, rows_length h.count (fun p hp ↦ row_length (h.ports p hp)),
    h.lengths, Format.cacheBits]

theorem parse_cache (h : g.Valid f) (tail : Bits) :
    parseCache f (cache f g ++ tail) = g := by
  have hw : ∀ p ∈ g.ports, (row f p).length = f.rowBits :=
    fun p hp ↦ row_length (h.ports p hp)
  rw [parseCache, cache, List.append_assoc, rows_decode h.count hw
    (fun p hp ↦ parse_row (h.ports p hp)), List.drop_left' (rows_length h.count hw),
    List.take_left' h.lengths]

theorem header_length (h : r.Valid f) : (header f r).length = f.headerBits := by
  simp only [header, tag, List.length_append, List.length_singleton, digits_length,
    cache_length h.group, Format.headerBits]

theorem parse_header (h : r.Valid f) (tail : Bits) : parseHeader f (header f r ++ tail) = r := by
  simp only [parseHeader, header, tag, List.append_assoc, List.cons_append, List.nil_append,
    List.drop_succ_cons, List.drop_zero, List.headD_cons]
  rw [List.take_left' (digits_length ..), List.drop_left' (digits_length ..),
    List.take_left' (digits_length ..), List.drop_left' (digits_length ..),
    encode_digits h.startFits, encode_digits h.levelFits, parse_cache h.group]

/-- At each visit to the tree only the two small coordinates and the tag change.
The cached group word can be used as is, with no traversal of its entries. -/
theorem reuse_cache (f : Format) (r : Header) :
    encode (header f r) =
      (encode (cache f r.group) <<< (1 + f.b + f.b)) ||| encode (tag f r) := by
  rw [header, encode_append]
  simp only [tag, List.length_append, List.length_singleton, digits_length]

theorem parse_request (h : r.Valid f) (H : Nat) (fragments : List Bits) :
    parseHeader f (request H (header f r) fragments) = r := by
  rw [request, pad, List.append_assoc, parse_header h]

end SuperlinearMcsp.Control
