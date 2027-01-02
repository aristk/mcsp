/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnBank
import SuperlinearMcsp.ColumnLayout

/-!
# Inner circuits for the permuted lists and filler bits

No division circuit is needed in this gate-count proof. The wiring uses the
chosen row/column order throughout. The only address transformation is an
h-output table on the h row inputs, guarded by a function of the column.
-/

namespace SuperlinearMcsp.ColumnCircuit

open Research.B2 Research.LookupBank DenseMcsp ColumnBank ColumnCost
open ColumnLayout (address columns redirect read)
open scoped Classical

variable {h a b g l r w F : ℕ}

def rows (h r : ℕ) (i : Fin h) : Table (h + r) := xin (h + r) (i.castAdd r)
def cols (h r : ℕ) (i : Fin r) : Table (h + r) := xin (h + r) (Fin.natAdd h i)

def fields (h r : ℕ) : Filler.Bits (h + r) ≃ Filler.Bits h × Filler.Bits r where
  toFun x := (vector (rows h r) x, vector (cols h r) x)
  invFun z := Fin.append z.1 z.2
  left_inv x := (append_split x).symm
  right_inv := by
    rintro ⟨u, v⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · exact Fin.append_left u v i
    · exact Fin.append_right u v j

noncomputable def grid (h r : ℕ) : Filler.Bits (h + r) ≃ Fin (2 ^ h) × Fin (2 ^ r) :=
  (fields h r).trans (Equiv.prodCongr (Filler.index h).symm (Filler.index r).symm)

noncomputable def index (hc : ColumnLayout.Capacity (2 ^ h) (2 ^ r) w F) :
    Fin (2 ^ h * 2 ^ r) ≃ Filler.Bits (h + r) :=
  ((grid h r).trans (ColumnLayout.equiv (Nat.two_pow_pos _) hc)).symm

noncomputable def output (π : Equiv.Perm (Fin (2 ^ h)))
    (data : Fin (columns (2 ^ h) w F) → Fin (2 ^ h) → Bool) (x : Filler.Bits (h + r)) :=
  read (w := w) (F := F) data π ((grid h r x).1) ((grid h r x).2.val)

theorem column_mcsp (room : 2 ^ b ≤ (g + 1) * l)
    (π : Equiv.Perm (Fin (2 ^ (a + b))))
    (data : Fin (columns (2 ^ (a + b)) w F) → Fin (2 ^ (a + b)) → Bool) :
    MCSP (output (r := r) (w := w) (F := F) π data) (total a b g l r w F) := by
  let h := a + b
  let R := rows h r
  let J := cols h r
  let er := (Filler.index h).symm
  let ec := (Filler.index r).symm
  let perm := fun z ↦ er.symm (π (er z))
  let flag := fun z ↦ decide (redirect w (ec z).val)
  let info := fun j y ↦ data j (er y)
  let value := fun j x ↦ info j (updated R J perm flag x)
  let Z := fun j : Fin (2 ^ r) ↦
    if ht : address w j.val < columns (2 ^ h) w F then value ⟨_, ht⟩ else fun _ ↦ false
  have hs : Store (Set.range (xin (h + r))) 0 := start (h + r)
  have he := selected hs R J (fun i ↦ xin_mem _ _) (fun i ↦ xin_mem _ _) perm flag room info
  have hj := select_store (he.constant false) J
    (fun i ↦ Set.mem_insert_of_mem _ (Or.inr (xin_mem _ _))) ec Z (by
      intro j
      dsimp only [Z]
      split
      · exact Set.mem_insert_of_mem _ (Or.inl ⟨_, rfl⟩)
      · exact Set.mem_insert _ _)
  have ht := hj.finish (Set.mem_insert _ _)
  have hv : (fun x ↦ decide (Z (ec (vector J x)) x = true)) =
      output (r := r) (w := w) (F := F) π data := by
    funext x
    let j := ec (vector J x)
    change decide (Z j x = true) = read (w := w) (F := F) data π (er (vector R x)) j.val
    have hu : er (updated R J perm flag x) =
        if redirect w j.val then π (er (vector R x)) else er (vector R x) := by
      have hh : flag (vector J x) = true ↔ redirect w j.val := by
        simp [flag, j]
      unfold updated
      by_cases hg : redirect w j.val
      · rw [ite_eq_left (hh.mpr hg), ite_eq_left hg]
        exact er.apply_symm_apply _
      · rw [ite_eq_right (fun k ↦ hg (hh.mp k)), ite_eq_right hg]
    simp only [Z, ColumnLayout.read]
    split <;> simp [value, info, hu]
  change MCSP (fun x ↦ decide (Z (ec (vector J x)) x = true)) _ at ht
  rw [hv, zero_add] at ht
  exact ht

/-- The order on table inputs is independent of every guessed permutation
and of all the data entries. -/
theorem low (room : 2 ^ b ≤ (g + 1) * l)
    (hc : ColumnLayout.Capacity (2 ^ (a + b)) (2 ^ r) w F) :
    Filler.LowOnPermutations (index hc) (2 ^ (a + b)) w F (total a b g l r w F) := by
  intro f x hp
  obtain ⟨π, hπ⟩ := hp
  have he : Filler.table (index hc) (2 ^ (a + b) * w) f x =
      output (w := w) (F := F) π (ColumnLayout.column f x) := by
    funext u
    exact ColumnLayout.read_pin (Nat.two_pow_pos _) hc f x π hπ
      ((grid _ _ u).1) ((grid _ _ u).2)
  rw [he]
  exact column_mcsp room π _

end SuperlinearMcsp.ColumnCircuit
