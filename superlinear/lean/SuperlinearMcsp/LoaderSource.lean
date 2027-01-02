/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WordBlock
import SuperlinearMcsp.TableBank
import SuperlinearMcsp.Initialization

/-!
# Bit addresses and whole-word reads agree on a padded program image
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Loader

open WordRead Packet TableBank

structure Source (a : ℕ) (D : Bits) (xs : List ℕ) : Prop where
  length : xs.length*a ≤ D.length
  atWord : ∀ i, ∀ h : i < xs.length, encode ((D.drop (i*a)).take a) = xs[i]

theorem source {k : ℕ} (xs : List ℕ) (tail : Bits)
    (hb : ∀ v ∈ xs, v < 2 ^ wordWidth k) :
    Source (wordWidth k) (wordBits k xs ++ tail) xs := by
  constructor
  · rw [List.length_append,size]
    omega
  · intro i hi
    have hh := List.getElem?_eq_getElem hi
    rw [wordBits,ShortData.read_row (digits_length _) _ _ _ hh]
    exact encode_digits (hb _ (List.getElem_mem _))

theorem input_bit (D : Bits) (s a j : ℕ)
    (hj : j < ((D.drop s).take a).length) :
    Initialization.startMem D (s+j) = ((D.drop s).take a)[j].toNat := by
  have ha := List.length_take_le a (D.drop s)
  have he := List.getElem?_eq_getElem hj
  rw [List.getElem?_take,ite_eq_left (show j < a by omega),List.getElem?_drop] at he
  rw [Initialization.startMem,List.getD_eq_getElem?_getD,he]
  rfl

end Loader

end SuperlinearMcsp.WordBlock
