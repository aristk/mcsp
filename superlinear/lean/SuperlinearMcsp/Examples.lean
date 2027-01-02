/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Router
import SuperlinearMcsp.Lookup

/-!
# Small instances of the actual encoders, predicates and lookup

The bank contains 2^256 entries in the last example. The two query theorems
avoid constructing the bank during reduction. The right sides do compute
the answers on the given fields.
-/

namespace SuperlinearMcsp.Examples

open WordRead Packet Control Bisection Streams Evaluator

/-- At offset six in an eight-bit word, four bits cross the word boundary.
The answer consists of bits 1, 0, 1, 1 in increasing address order. -/
theorem crossing :
    fragmentReadAddresses 3 6 4 = [0, 1] ∧
    fragmentReadAddresses 3 8 0 = [] ∧
    readFragment (List.replicate 6 false ++ [true, false, true, true]) 3 6 4 = 13 := by
  decide

/-- The budget charges the primary input. A zero-gate output wire can
copy a single bit, but it cannot negate it. -/
theorem single_input :
    Enumeration.search 1 1 (fun xs ↦ xs.getD 0 false) = true ∧
    Enumeration.search 1 1 (fun xs ↦ !(xs.getD 0 false)) = false := by
  decide

def perm : Router.Bank 2 := fun i ↦ ⟨3 - i.val, by change 3 - i.val < 4; omega⟩

def good : Router.Instance 2 := ⟨perm, perm, id, perm⟩

theorem routing :
    Router.check 2 (Router.pack good) = true ∧
    Router.check 2 (Router.pack {good with y := id}) = false ∧
    Router.check 2 (Router.pack {good with p := fun _ ↦ 0}) = false := by
  decide

def fmt : Format := ⟨10, 2, 2, 3⟩
def window : Interval := ⟨0, 1⟩
def shared : List Bits := [[true, false], [], [false], [true, true, false]]
def ports : List Input := [⟨3, shared⟩, ⟨0, shared⟩]
def short : Bits := [true, false, true]

/-- At position zero both fields are nonempty. At position one the second
field is empty. The private bit must be true, leaving one accepted choice. -/
def rule : Rule where
  privateWidth := fun _ _ ↦ 1
  test := fun info i xs y ↦ info == short && y == [true] &&
    xs == (if i == 0 then [[true, true, false], [true, false]] else [[false], []])

theorem valid : (group short ports).Valid fmt := by
  refine ⟨rfl, rfl, ?_⟩
  intro p h
  change p ∈ [shape ⟨3, shared⟩, shape ⟨0, shared⟩] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨rfl, by decide, by decide, by decide⟩

theorem fits : Fits fmt 513 := ⟨by decide, by decide⟩
theorem inside : Within fmt window := ⟨rfl, by decide⟩

theorem offset_answer :
    askSpans fmt 513 (table rule fmt 513) (encode (cache fmt (group short ports)))
      window = [⟨2, 4⟩, ⟨0, 2⟩] := by
  rw [askSpans_correct rule fits inside valid]
  decide

theorem product_answer :
    askProduct fmt 513 10 (table rule fmt 513) (encode (cache fmt (group short ports)))
      (ports.map (stream fmt)) window [⟨2, 4⟩, ⟨0, 2⟩] = true := by
  have he : [⟨2, 4⟩, ⟨0, 2⟩] = (ports.map shape).map (locate window) := by decide
  rw [he, askProduct_correct rule fits inside valid (by decide) (by decide)]
  decide

end SuperlinearMcsp.Examples
