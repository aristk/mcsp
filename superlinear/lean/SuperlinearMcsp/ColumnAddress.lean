/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnLayout

/-!
# Bit-masked address redirection for a column-major table

The y bank occupies `[0,T)`, the filler occupies `[T,T+F)`, the x bank
occupies `[T+F,T+F+T)`, and every later address is zero. In the x bank, the
low `h` address bits select a row. Redirection replaces those bits by a
permuted row index and leaves the column bits unchanged.
-/

set_option autoImplicit false

namespace SuperlinearMcsp.ColumnAddress

open Filler

def rows (h : Nat) : Nat := 2 ^ h

def blockSize (h w : Nat) : Nat := rows h * w

def fillerStart (h w : Nat) : Nat := blockSize h w

def targetStart (h w F : Nat) : Nat := blockSize h w + F

/-- The exact mask for the low `h` bits. -/
def lowMask (h : Nat) : Nat := 2 ^ h - 1

/-- The row number encoded in the low `h` bits of an address offset. -/
def lowRow (h offset : Nat) : Nat := offset &&& lowMask h

theorem lowRow_eq_mod (h offset : Nat) : lowRow h offset = offset % 2 ^ h := by
  rw [lowRow, lowMask, Nat.and_two_pow_sub_one_eq_mod]

/-- Clear the low `h` bits, preserving the column portion of the offset. -/
def clearLowRow (h offset : Nat) : Nat := offset - lowRow h offset

theorem clearLowRow_eq_shift (h offset : Nat) :
    clearLowRow h offset = (offset >>> h) <<< h := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, clearLowRow, lowRow_eq_mod]
  have hd := Nat.div_add_mod offset (2 ^ h)
  rw [Nat.mul_comm (2 ^ h) (offset / 2 ^ h)] at hd
  omega

/-- Replace the low `h` bits of an offset by `π` of the encoded row. -/
def replaceLowRow (h : Nat) (π : Fin (rows h) ≃ Fin (rows h)) (offset : Nat) : Nat :=
  clearLowRow h offset + (π ⟨lowRow h offset, by
    rw [lowRow, lowMask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos h)⟩).val

/-- Redirect the x bank to the y bank; addresses outside the x bank are fixed. -/
def redirect (h w F : Nat) (π : Fin (rows h) ≃ Fin (rows h)) (address : Nat) : Nat :=
  if targetStart h w F ≤ address ∧ address < targetStart h w F + blockSize h w then
    replaceLowRow h π (address - targetStart h w F)
  else address

/-- Column-major address of row `i` and column `j`. -/
def cell (h w : Nat) (j : Fin w) (i : Fin (rows h)) : Fin (blockSize h w) :=
  ⟨j.val * rows h + i.val, by
    have hstep : (j.val + 1) * rows h ≤ w * rows h :=
      Nat.mul_le_mul_right (rows h) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hstep
    have hmul : j.val * rows h + rows h ≤ blockSize h w := by
      simpa [blockSize, Nat.mul_comm] using hstep
    omega⟩

theorem lowRow_cell (h j : Nat) (i : Fin (rows h)) :
    lowRow h (j * rows h + i.val) = i.val := by
  rw [lowRow, lowMask, Nat.and_two_pow_sub_one_eq_mod]
  change Fin (2 ^ h) at i
  simp only [rows]
  change (j * 2 ^ h + i.val) % 2 ^ h = i.val
  rw [Nat.add_comm (j * 2 ^ h) i.val, Nat.mul_comm j (2 ^ h),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

theorem clearLowRow_cell (h j : Nat) (i : Fin (rows h)) :
    clearLowRow h (j * rows h + i.val) = j * rows h := by
  rw [clearLowRow, lowRow_cell]
  omega

theorem replaceLowRow_cell (h w : Nat) (π : Fin (rows h) ≃ Fin (rows h))
    (j : Fin w) (i : Fin (rows h)) :
    replaceLowRow h π (j.val * rows h + i.val) = j.val * rows h + (π i).val := by
  have hi : (⟨lowRow h (j.val * rows h + i.val), by
      rw [lowRow, lowMask, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos h)⟩ : Fin (rows h)) = i :=
    Fin.ext (lowRow_cell h j.val i)
  simp [replaceLowRow, clearLowRow_cell, hi]

/-- Euclidean division exposes the column and the low-bit row of an offset. -/
theorem cell_decompose (h w : Nat) {offset : Nat} (hoff : offset < blockSize h w) :
    ∃ j : Fin w, ∃ i : Fin (rows h), offset = (cell h w j i).val := by
  have hk : 0 < rows h := Nat.two_pow_pos h
  have hdiv : offset / rows h < w := by
    apply (Nat.div_lt_iff_lt_mul hk).2
    simpa [blockSize, rows, Nat.mul_comm] using hoff
  have hmod : offset % rows h < rows h := Nat.mod_lt _ hk
  let j : Fin w := ⟨offset / rows h, hdiv⟩
  let i : Fin (rows h) := ⟨offset % rows h, hmod⟩
  have hdivmod := Nat.div_add_mod offset (rows h)
  rw [Nat.mul_comm (rows h) (offset / rows h)] at hdivmod
  refine ⟨j, i, ?_⟩
  change offset = j.val * rows h + i.val
  simpa [j, i] using hdivmod.symm

/-- Every offset in the bank can be written uniquely as a column and row. -/
theorem replaceLowRow_decompose (h w : Nat) (π : Fin (rows h) ≃ Fin (rows h))
    {offset : Nat} (hoff : offset < blockSize h w) :
    ∃ j : Fin w, ∃ i : Fin (rows h),
      offset = (cell h w j i).val ∧
      replaceLowRow h π offset = (cell h w j (π i)).val := by
  obtain ⟨j, i, hdecomp⟩ := cell_decompose h w hoff
  refine ⟨j, i, hdecomp, ?_⟩
  have hdecomp' : offset = j.val * rows h + i.val := by
    simpa [cell] using hdecomp
  rw [hdecomp', replaceLowRow_cell]
  rfl

theorem replaceLowRow_lt (h w : Nat) (π : Fin (rows h) ≃ Fin (rows h))
    {offset : Nat} (hoff : offset < blockSize h w) :
    replaceLowRow h π offset < blockSize h w := by
  obtain ⟨j, i, _, he⟩ := replaceLowRow_decompose h w π hoff
  rw [he]
  exact (cell h w j (π i)).isLt

theorem redirect_lt (h w F N : Nat) (π : Fin (rows h) ≃ Fin (rows h))
    (hroom : targetStart h w F + blockSize h w ≤ N) {address : Nat}
    (ha : address < N) : redirect h w F π address < N := by
  unfold redirect
  split
  · rename_i hin
    have hoff : address - targetStart h w F < blockSize h w := by
      have hsub := Nat.sub_add_cancel hin.1
      have hupper := hin.2
      rw [← hsub] at hupper
      omega
    have := replaceLowRow_lt h w π hoff
    have hT : blockSize h w ≤ N := by
      unfold targetStart at hroom
      omega
    exact lt_of_lt_of_le this hT
  · exact ha

theorem redirect_cell (h w F : Nat) (π : Fin (rows h) ≃ Fin (rows h))
    (j : Fin w) (i : Fin (rows h)) :
    redirect h w F π (targetStart h w F + (cell h w j i).val) =
      (cell h w j (π i)).val := by
  have hcell := (cell h w j i).isLt
  have hin : targetStart h w F ≤ targetStart h w F + (cell h w j i).val ∧
      targetStart h w F + (cell h w j i).val <
        targetStart h w F + blockSize h w := by omega
  simp only [redirect, ite_eq_left hin]
  rw [show targetStart h w F + (cell h w j i).val - targetStart h w F =
    (cell h w j i).val by omega]
  exact replaceLowRow_cell h w π j i

theorem redirect_formula (h w F : Nat) (π : Fin (rows h) ≃ Fin (rows h))
    (j : Fin w) (i : Fin (rows h)) :
    redirect h w F π
        (targetStart h w F + j.val * rows h + i.val) =
      j.val * rows h + (π i).val := by
  rw [Nat.add_assoc]
  simpa [cell] using redirect_cell h w F π j i

/-- One zero-padded bank, with a possibly unaligned filler interval. -/
def bank (T F : Nat) (y : Bits T) (f : Bits F) (x : Bits T) (address : Nat) : Bool :=
  if hy : address < T then y ⟨address, hy⟩
  else if hf : address < T + F then f ⟨address - T, by omega⟩
  else if hx : address < T + F + T then x ⟨address - (T + F), by omega⟩
  else false

theorem bank_y (T F : Nat) (y : Bits T) (f : Bits F) (x : Bits T) (i : Fin T) :
    bank T F y f x i.val = y i := by
  simp [bank, i.isLt]

theorem bank_filler (T F : Nat) (y : Bits T) (f : Bits F) (x : Bits T) (i : Fin F) :
    bank T F y f x (T + i.val) = f i := by
  simp [bank, i.isLt]

theorem bank_x (T F : Nat) (y : Bits T) (f : Bits F) (x : Bits T) (i : Fin T) :
    bank T F y f x (T + F + i.val) = x i := by
  have h1 : ¬ T + F + i.val < T := by omega
  have h2 : ¬ T + F + i.val < T + F := by omega
  have h3 : T + F + i.val < T + F + T := by omega
  simp [bank, h1, h2, h3]

theorem bank_zero (T F : Nat) (y : Bits T) (f : Bits F) (x : Bits T)
    {address : Nat} (ha : T + F + T ≤ address) : bank T F y f x address = false := by
  simp [bank, show ¬ address < T by omega, show ¬ address < T + F by omega,
    show ¬ address < T + F + T by omega]

/-- If each x row is its permuted y row, redirecting every address preserves the
whole zero-padded bank, including every filler address. -/
theorem bank_redirect (h w F : Nat) (π : Fin (rows h) ≃ Fin (rows h))
    (y x : Bits (blockSize h w)) (f : Bits F)
    (hxy : ∀ j : Fin w, ∀ i : Fin (rows h), x (cell h w j i) = y (cell h w j (π i)))
    (address : Nat) :
    bank (blockSize h w) F y f x (redirect h w F π address) =
      bank (blockSize h w) F y f x address := by
  let T := blockSize h w
  let M := targetStart h w F
  by_cases hy : address < T
  · have hout : ¬ (M ≤ address ∧ address < M + T) := by
      intro hin
      have hM : blockSize h w + F ≤ address := by simpa [M, targetStart, T] using hin.1
      omega
    simp [bank, redirect, T, M, hout, hy]
  · by_cases hf : address < T + F
    · have hout : ¬ (M ≤ address ∧ address < M + T) := by
        intro hin
        have hM : T + F ≤ address := by simpa [M, targetStart] using hin.1
        omega
      simp [bank, redirect, T, M, hout, hy, hf]
    · by_cases hx : address < T + F + T
      · have hmle : M ≤ address := by simpa [M, targetStart, T] using le_of_not_gt hf
        have hupper : address < M + T := by simpa [M, targetStart, T] using hx
        have hoff : address - M < T := by
          have hsub := Nat.sub_add_cancel hmle
          rw [← hsub] at hupper
          omega
        obtain ⟨j, i, hsrc, hrep⟩ := replaceLowRow_decompose h w π hoff
        have hin : targetStart h w F ≤ address ∧
            address < targetStart h w F + blockSize h w := by
          refine ⟨le_of_not_gt hf, ?_⟩
          simpa [targetStart, blockSize, T] using hx
        have hred : redirect h w F π address = (cell h w j (π i)).val := by
          unfold redirect
          rw [ite_eq_left hin, hrep]
        rw [hred]
        rw [bank_y]
        rw [show address = targetStart h w F + (cell h w j i).val by
          rw [← hsrc]
          omega]
        rw [show targetStart h w F + (cell h w j i).val =
          blockSize h w + F + (cell h w j i).val by rfl]
        rw [bank_x]
        exact (hxy j i).symm
      · have hout : ¬ (M ≤ address ∧ address < M + T) := by
          intro hin
          have hM : T + F ≤ address := by simpa [M, targetStart] using hin.1
          have hX : address < T + F + T := by simpa [M, T, targetStart, blockSize] using hin.2
          omega
        simp [bank, redirect, T, M, hout, hy, hf, hx]

/-- The row-major indexing used by `ColumnLayout`. -/
def rowCellEquiv (h w : Nat) : Fin (rows h) × Fin w ≃ Fin (blockSize h w) :=
  finProdFinEquiv

/-- The column-major indexing used by the masked address construction. -/
def columnCellEquiv (h w : Nat) : Fin (rows h) × Fin w ≃ Fin (blockSize h w) :=
  (Equiv.prodComm _ _).trans
    ((finProdFinEquiv).trans (finCongr (Nat.mul_comm w (rows h))))

/-- A block-index equivalence from the row-major order of `ColumnLayout` to
the column-major order used above. -/
def rowToColumn (h w : Nat) : Fin (blockSize h w) ≃ Fin (blockSize h w) :=
  (rowCellEquiv h w).symm.trans (columnCellEquiv h w)

theorem rowToColumn_cell (h w : Nat) (j : Fin w) (i : Fin (rows h)) :
    rowToColumn h w (rowCellEquiv h w (i, j)) = cell h w j i := by
  simp only [rowToColumn, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  change ((finCongr (Nat.mul_comm w (rows h)) (finProdFinEquiv (j, i))).val) =
    j.val * rows h + i.val
  rw [finCongr_apply_coe, finProdFinEquiv_apply_val]
  simp [Nat.add_comm, Nat.mul_comm]

/-- Reindex a row-major list into column-major addresses. -/
def columnReindex (h w : Nat) (values : Bits (blockSize h w)) : Bits (blockSize h w) :=
  fun address ↦ values ((rowToColumn h w).symm address)

@[simp] theorem columnReindex_cell (h w : Nat) (values : Bits (blockSize h w))
    (j : Fin w) (i : Fin (rows h)) :
    columnReindex h w values (cell h w j i) = values (rowCellEquiv h w (i, j)) := by
  rw [← rowToColumn_cell h w j i]
  simp [columnReindex]

/-- Move addresses in each `T`-sized data block to column-major order, fixing
the filler interval and all zero-padding addresses. -/
def reorderAddress (h w F : Nat) (address : Nat) : Nat :=
  if hy : address < blockSize h w then
    (rowToColumn h w ⟨address, hy⟩).val
  else if hf : address < targetStart h w F then address
  else if hx : address < targetStart h w F + blockSize h w then
    targetStart h w F + (rowToColumn h w ⟨address - targetStart h w F, by omega⟩).val
  else address

/-- Reordering both data blocks and their addresses preserves every table bit.
The filler and the zero suffix stay at the same physical addresses. -/
theorem bank_reindexed (h w F : Nat) (y x : Bits (blockSize h w)) (f : Bits F)
    (address : Nat) :
    bank (blockSize h w) F (columnReindex h w y) f (columnReindex h w x)
      (reorderAddress h w F address) = bank (blockSize h w) F y f x address := by
  by_cases hy : address < blockSize h w
  · let i : Fin (blockSize h w) := ⟨address, hy⟩
    have haddr : reorderAddress h w F address = (rowToColumn h w i).val := by
      simp [reorderAddress, hy, i]
    rw [haddr]
    rw [bank_y]
    rw [show i = ⟨address, hy⟩ by rfl]
    simp [columnReindex]
    simp [bank, hy]
  · by_cases hf : address < targetStart h w F
    · have haddr : reorderAddress h w F address = address := by
        simp [reorderAddress, hy, hf]
      rw [haddr]
      have hf' : address < blockSize h w + F := by simpa [targetStart] using hf
      simp [bank, hy, hf']
    · by_cases hx : address < targetStart h w F + blockSize h w
      · have hmle : targetStart h w F ≤ address := le_of_not_gt hf
        have hidx : address - targetStart h w F < blockSize h w := by
          have hsub := Nat.sub_add_cancel hmle
          rw [← hsub] at hx
          omega
        let i : Fin (blockSize h w) := ⟨address - targetStart h w F, hidx⟩
        have haddr : reorderAddress h w F address =
            targetStart h w F + (rowToColumn h w i).val := by
          simp [reorderAddress, hy, hf, hx, i]
        rw [haddr]
        have hleft : bank (blockSize h w) F (columnReindex h w y) f
            (columnReindex h w x) (targetStart h w F + (rowToColumn h w i).val) =
            columnReindex h w x (rowToColumn h w i) := by
          rw [show targetStart h w F + (rowToColumn h w i).val =
            blockSize h w + F + (rowToColumn h w i).val by rfl]
          exact bank_x _ _ _ _ _ _
        have hsource : address = targetStart h w F + i.val := by
          calc
            address = (address - targetStart h w F) + targetStart h w F :=
              (Nat.sub_add_cancel hmle).symm
            _ = targetStart h w F + (address - targetStart h w F) := Nat.add_comm _ _
            _ = targetStart h w F + i.val := by rfl
        have hright : bank (blockSize h w) F y f x address = x i := by
          rw [hsource, show targetStart h w F + i.val =
            blockSize h w + F + i.val by rfl]
          exact bank_x _ _ _ _ _ _
        rw [hleft, hright]
        simp [columnReindex]
      · have haddr : reorderAddress h w F address = address := by
          simp [reorderAddress, hy, hf, hx]
        rw [haddr]
        have hzero : blockSize h w + F + blockSize h w ≤ address := by
          change ¬ address < blockSize h w + F + blockSize h w at hx
          exact le_of_not_gt hx
        rw [bank_zero (blockSize h w) F (columnReindex h w y) f
          (columnReindex h w x) hzero]
        exact (bank_zero (blockSize h w) F y f x hzero).symm

end SuperlinearMcsp.ColumnAddress
