/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

/-!
# Gate count of a column layout

The row address has a+b bits and the column address has r. One lookup computes
the permutation, another stores the selected columns. The flag, multiplexer
and output selector account for the remaining gates.
-/

namespace SuperlinearMcsp.ColumnCost

def bank (a b g l outputs : Nat) :=
  2 * 2 ^ a + 2 * 2 ^ b + (g + 1) * 2 ^ l + outputs * (2 ^ a * (g + 1) + 2 ^ a)

def total (a b g l r w F : Nat) :=
  bank a b g l (a + b) + (4 * 2 ^ r + 4) + (a + b) * 3 +
    bank a b g l (w + F / 2 ^ (a + b) + 1) + (2 * 2 ^ r + 2 ^ r + 2 ^ r)

end SuperlinearMcsp.ColumnCost
