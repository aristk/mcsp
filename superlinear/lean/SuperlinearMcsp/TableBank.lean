/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Storage
import SuperlinearMcsp.ShortData
import SuperlinearMcsp.Lookup

/-!
# Reading a table bank from the self-description

The table is a bit string immediately following the plan. It can start at any
bit offset. Reading the entry at i needs a shift and an addition to form the
bit address and at most two word reads. A trailing bank or padding is harmless.
-/

namespace SuperlinearMcsp.TableBank

open Storage WordRead Packet Control Evaluator

/-- All entries are padded to the machine word length. -/
def wordBits (k : Nat) (xs : List Nat) : Bits :=
  (xs.map (digits (wordWidth k))).flatten

theorem size (k : Nat) (xs : List Nat) :
    (wordBits k xs).length = xs.length * wordWidth k :=
  rows_length rfl fun _ _ ↦ digits_length ..

def offset (k start i : Nat) := start + (i <<< k)

def read (data : Bits) (k start i : Nat) :=
  readFragment data k (offset k start i) (wordWidth k)

theorem read_bound (k start i : Nat) :
    (fragmentReadAddresses k (offset k start i) (wordWidth k)).length ≤ 2 :=
  fragmentReadAddresses_length_le_two ..

theorem read_correct (k : Nat) (front back : Bits) (xs : List Nat)
    {i v : Nat} (hi : xs[i]? = some v) (hv : v < 2 ^ wordWidth k) :
    read (front ++ (wordBits k xs ++ back)) k front.length i = v := by
  have he : offset k front.length i = front.length + i * wordWidth k :=
    by rw [offset, Nat.shiftLeft_eq, wordWidth]
  rw [read, he, readFragment_correct _ _ _ _ (Nat.le_refl _), ← List.drop_drop,
    List.drop_left, wordBits, ShortData.read_row (digits_length _) _ _ _ hi,
    encode_digits hv]

def contents (H k : Nat) (fn : Bits → Nat) := wordBits k (compile H fn)

theorem bank_length (H k : Nat) (fn : Bits → Nat) :
    (contents H k fn).length = 2 ^ (H / 2) * wordWidth k := by
  rw [contents, size, compile_length]

/-- The list indexes the physical read function. Each entry is read on demand. -/
def view (H k : Nat) (data : Bits) (start : Nat) :=
  List.ofFn fun i : Fin (2 ^ (H / 2)) ↦ read data k start i.val

variable {H k : Nat} {fn : Bits → Nat}

theorem view_eq (h : ∀ key, fn key < 2 ^ wordWidth k) (front back : Bits) :
    view H k (front ++ (contents H k fn ++ back)) front.length = compile H fn := by
  unfold view
  apply congrArg (@List.ofFn Nat (2 ^ (H / 2)))
  funext i
  apply read_correct _ _ _ (compile H fn) _ (h _)
  rw [compile, List.getElem?_ofFn, dite_eq_left i.isLt]

theorem load_bank (Q : Nat) (plan other : Bits) (h : ∀ key, fn key < 2 ^ wordWidth k) :
    view H k (image Q H plan (contents H k fn ++ other)) plan.length = compile H fn := by
  unfold image pad
  rw [List.append_assoc, List.append_assoc, view_eq h]

/-- One complete self-description fits at the exact input length and supplies
every query of the evaluator. The allowance for the other banks is separate. -/
theorem stored (Q : Nat) (plan other : Bits) (h : ∀ key, fn key < 2 ^ wordWidth k)
    (room : plan.length + (2 ^ (H / 2) * wordWidth k + other.length) ≤ capacity Q H) :
    ∃ data : Bits, data.length = capacity Q H ∧ data.take plan.length = plan ∧
      view H k data plan.length = compile H fn := by
  rw [← bank_length H k fn, ← List.length_append] at room
  have he := Storage.load Q H plan _ room
  exact ⟨_, he.1, he.2.1, load_bank Q plan other h⟩

theorem boolean_bank (Q : Nat) (plan other : Bits) (f : Format) (rule : Rule)
    (h : Streams.replyBits f + 1 ≤ wordWidth k) :
    view H k (image Q H plan (contents H k (answer rule f H) ++ other)) plan.length =
      table rule f H :=
  load_bank Q plan other fun key ↦ Nat.lt_of_lt_of_le (answer_bound rule f H key)
    (Nat.pow_le_pow_right (by decide) h)

end SuperlinearMcsp.TableBank
