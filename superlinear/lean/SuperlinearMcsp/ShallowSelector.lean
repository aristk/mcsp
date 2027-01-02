/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBatch

/-!
# Parallel row selection after redirection
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler
open scoped Classical

variable {n h r : ℕ} {k c d : ℕ} {A : Wires n}

def selector (π : Equiv.Perm (Fin k)) (u : Bits n → Fin k) (flag : Table n)
    (j : Fin k) (x : Bits n) : Bool :=
  decide ((if flag x then π (u x) else u x) = j)

/-- Three gates suffice for a row selector because a negated input can
be absorbed into the corresponding binary gate. -/
theorem Make.selector (π : Equiv.Perm (Fin k)) (u : Bits n → Fin k) (flag : Table n)
    (hf : Make A flag d 0) (hu : ∀ i, Make A (fun x ↦ decide (u x = i)) d 0)
    (j : Fin k) : Make A (Shallow.selector π u flag j) (d+2) 3 := by
  refine (Make.gate (· || ·) (Make.gate (fun b t ↦ !b && t) hf (hu j))
    (Make.gate (· && ·) hf (hu (π.symm j)))).congr ?_
  intro x
  cases he : flag x <;> simp [Shallow.selector,he,Equiv.eq_symm_apply]

/-- Selector and data depend on separate shared wires. Only the last AND
and the disjunction of the rows lie on the critical path after the data. -/
theorem Bank.read_selected (hA : Bank A c) (π : Equiv.Perm (Fin (2^h)))
    (u : Bits n → Fin (2^h)) (flag : Table n) (data : Fin (2^h) → Table n)
    (hf : Make A flag (r+4) 0)
    (hu : ∀ i, Make A (fun x ↦ decide (u x = i)) (r+4) 0)
    (hd : ∀ i, (data i,r+7) ∈ A) :
    small (fun x ↦ data (if flag x then π (u x) else u x) x)
      (r+8+h) (c+5*2^h) := by
  let f := fun (i : Fin (2^h)) (x : Bits n) ↦ selector π u flag i x && data i x
  have ha (j : Fin (2^h)) : Make A (f j) (r+8) 4 :=
    Make.gate (· && ·) ((Make.selector π u flag hf hu j).mono (by omega) le_rfl)
      (Make.input (hd j))
  have hs := Make.any_of_card (l := h) f (by simp) ha
  have ht := hs.mono le_rfl (show Fintype.card (Fin (2^h))*4 +
      (Fintype.card (Fin (2^h))-1) ≤ 5*2^h by rw [Fintype.card_fin]; omega)
  have hout : Make A (fun x ↦ data (if flag x then π (u x) else u x) x)
      (r+8+h) (5*2^h) := ht.congr (by intro x; simp [f,selector])
  exact (hout (Set.Subset.refl _) hA).finish (Set.mem_insert _ _)

end SuperlinearMcsp.Shallow
