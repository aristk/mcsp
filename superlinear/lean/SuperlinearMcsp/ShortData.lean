/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Control
import SuperlinearMcsp.Dependencies
import SuperlinearMcsp.XorInterval

/-!
# Gathering and reusing a group's short data (§§9.3 and 13.3)

The plan uses absolute vertex and stage addresses. A table request stores only rows of
local data, each containing a low shift, the rule bits and a whole column of short values.
The rules may include the color matrices, ordinal references and local alternatives.
-/

namespace SuperlinearMcsp.ShortData

open WordRead Packet Dependencies

/-- A column is addressed by stage, base vertex and copy index, in that order. -/
abbrev Memory := Nat → Nat → Nat → Bits

structure Layout where
  j : Nat
  ruleBits : Nat
  valueBits : Nat
  deriving Repr

def Layout.J (a : Layout) := 2 ^ a.j

def Layout.stride (a : Layout) := a.j + a.ruleBits + a.J * a.valueBits

structure Valid (a : Layout) (rule : Node → Bits) (mem : Memory) : Prop where
  rules : ∀ n, (rule n).length = a.ruleBits
  values : ∀ s v i, (mem s v i).length = a.valueBits

def groupBase (a : Layout) (t : Nat) (n : Node) : Nat :=
  (t ^^^ (n.ref.mask / a.J)) * a.J

/-- All J consecutive entries can be fetched together from a single source group. -/
def column (a : Layout) (t : Nat) (mem : Memory) (n : Node) : List Bits :=
  (List.range' (groupBase a t n) a.J).map (mem n.stage n.ref.vertex)

def row (a : Layout) (t : Nat) (rule : Node → Bits) (mem : Memory) (n : Node) : Bits :=
  digits a.j (n.ref.mask % a.J) ++ rule n ++ (column a t mem n).flatten

/-- Padding keeps the size of the short part fixed over all layouts. -/
def gather (cap : Nat) (a : Layout) (t : Nat) (rule : Node → Bits) (mem : Memory)
    (nodes : List Node) : Bits :=
  pad cap (nodes.map (row a t rule mem)).flatten

/-- Use a source's ordinal. The decoder never receives a global address or the memory. -/
def select (a : Layout) (i ordinal : Nat) (xs : Bits) : Bits × Bits :=
  let r := (xs.drop (ordinal * a.stride)).take a.stride
  let lo := encode (r.take a.j)
  let rest := r.drop a.j
  let col := unpack (List.replicate a.J a.valueBits) (rest.drop a.ruleBits)
  (rest.take a.ruleBits, col.getD (i ^^^ lo) [])

variable {a : Layout} {rule : Node → Bits} {mem : Memory}

theorem column_length (ok : Valid a rule mem) (t : Nat) (n : Node) :
    (column a t mem n).flatten.length = a.J * a.valueBits := by
  exact Control.rows_length List.length_range' (fun i _ ↦ ok.values _ _ i)

theorem row_length (ok : Valid a rule mem) (t : Nat) (n : Node) :
    (row a t rule mem n).length = a.stride := by
  simp only [row, List.length_append, digits_length, ok.rules, column_length ok,
    Layout.stride]

theorem gather_length {b s cap : Nat} {src : Sources} (ok : Valid a rule mem)
    (branch : ∀ u v, (src u v).length ≤ b) (room : (b + 1)^s * a.stride ≤ cap)
    (t : Nat) (here : Ref) :
    (gather cap a t rule mem (expand src s here)).length = cap := by
  apply pad_length
  rw [Control.rows_length rfl (fun n _ ↦ row_length ok t n)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (expand_length branch s here)) room

theorem read_row {α : Type} {fn : α → Bits} {size : Nat}
    (hw : ∀ x, (fn x).length = size) (xs : List α) (tail : Bits)
    (i : Nat) {x : α} (hi : xs[i]? = some x) :
    (((xs.map fn).flatten ++ tail).drop (i * size)).take size = fn x := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      rw [hi, Nat.zero_mul, List.drop_zero, List.take_left' (hw x)]
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw y)]
      exact ih i hi

theorem column_entry (a : Layout) (mem : Memory) (t i : Nat) (n : Node) (hi : i < a.J) :
    (column a t mem n).getD (i ^^^ (n.ref.mask % a.J)) [] =
      mem n.stage n.ref.vertex ((t * a.J + i) ^^^ n.ref.mask) := by
  have he := Nat.mod_lt n.ref.mask (Nat.two_pow_pos a.j)
  have hlo : i ^^^ (n.ref.mask % a.J) < a.J := Nat.xor_lt_two_pow hi he
  have heq := XorInterval.xor_group_index a.j t i (n.ref.mask / a.J) (n.ref.mask % a.J) hi he
  have hd : n.ref.mask / a.J * 2 ^ a.j + n.ref.mask % a.J = n.ref.mask := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  rw [hd] at heq
  change ((t * a.J + i) ^^^ n.ref.mask) =
    groupBase a t n + (i ^^^ (n.ref.mask % a.J)) at heq
  rw [column, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hlo,
    Nat.one_mul, heq]
  rfl

theorem select_correct {src : Sources} {s : Nat} {here : Ref} {n : Node}
    (ok : Valid a rule mem) (cap t i : Nat) (hi : i < a.J) (hn : Needs src s here n) :
    let nodes := expand src s here
    select a i (nodes.idxOf n) (gather cap a t rule mem nodes) =
      (rule n, mem n.stage n.ref.vertex ((t * a.J + i) ^^^ n.ref.mask)) := by
  have hm := mem_expand.mpr hn
  have hidx := List.idxOf_lt_length_of_mem hm
  have hi' := (List.getElem?_eq_getElem hidx).trans (congrArg some (List.getElem_idxOf hidx))
  have hcols : (column a t mem n).map List.length = List.replicate a.J a.valueBits :=
    Control.widths_eq List.length_range' (fun j _ ↦ ok.values _ _ j)
  have hu := unpack_flatten (column a t mem n) []
  rw [hcols, List.append_nil] at hu
  dsimp only [select, gather, pad]
  rw [read_row (row_length ok t) _ _ _ hi', row, List.append_assoc,
    List.take_left' (digits_length ..), List.drop_left' (digits_length ..),
    List.take_left' (ok.rules n), List.drop_left' (ok.rules n), hu,
    encode_digits (x := n.ref.mask % a.J) (Nat.mod_lt _ (Nat.two_pow_pos _)), column_entry a mem t i n hi]

end SuperlinearMcsp.ShortData
