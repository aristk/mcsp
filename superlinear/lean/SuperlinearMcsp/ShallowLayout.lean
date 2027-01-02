/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowCompose
import SuperlinearMcsp.ShallowParity

/-!
# Column-major order and the actual permutation promise
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler ColumnBank ColumnCircuit
open ColumnLayout (address columns redirect read)

variable {n h r k w F : ℕ}

def ZeroAfter (a : ℕ) (X : Table n) := ∀ x, a ≤ (code n x).val → X x = false

/-- The two lists use column-major offsets in the ordinary binary order
of the truth table. There is no condition on the F bits after the lists. -/
def Lists (k w F : ℕ) (X : Table n) : Prop :=
  (∃ π : Equiv.Perm (Fin k), ∀ (i : Fin k) (j : Fin w) (x y : Bits n),
    (code n x).val = k*w+(i.val+k*j.val) → (code n y).val = (π i).val+k*j.val →
    X x = X y) ∧
  ZeroAfter (k*w+k*w+F) X

/-- A permutation on the shorter columns acts in parallel on all four
quarters of the original columns. -/
theorem Lists.quarters {X : Table n} (hx : Lists k (4*w) F X) :
    Lists (4*k) w F X := by
  obtain ⟨⟨π,hπ⟩,hz⟩ := hx
  let e : Fin 4 × Fin k ≃ Fin (4*k) := finProdFinEquiv
  let σ := (e.symm.trans ((Equiv.refl (Fin 4)).prodCongr π)).trans e
  refine ⟨⟨σ,?_⟩,?_⟩
  · intro i j x y hx hy
    obtain ⟨⟨q,u⟩,rfl⟩ := e.surjective i
    have he : σ (e (q,u)) = e (q,π u) := by simp [σ]
    rw [he] at hy
    let j' : Fin (4*w) := ⟨q.val+4*j.val,by omega⟩
    refine hπ u j' x y (hx.trans ?_) (hy.trans ?_) <;>
      simp only [e,finProdFinEquiv,Equiv.coe_fn_mk,j'] <;> ring
  · intro x hx
    apply hz x
    rwa [show k*(4*w) = 4*k*w by ring]

/-- Low row bits and high column bits are contiguous in the binary code. -/
theorem code_grid (x : Bits (h+r)) :
    (code (h+r) x).val = (grid h r x).1.val + 2^h*(grid h r x).2.val := by
  change _ = (code h (fun i ↦ x (Fin.castAdd r i))).val +
    2^h*(code r (fun j ↦ x (Fin.natAdd h j))).val
  induction r with
  | zero =>
    have he : (fun i : Fin h ↦ x (Fin.castAdd 0 i)) = x := rfl
    have hz : (code 0 (fun j ↦ x (Fin.natAdd h j))).val = 0 := by
      have := (code 0 (fun j ↦ x (Fin.natAdd h j))).isLt
      omega
    rw [he,hz,mul_zero]
    rfl
  | succ r ih =>
    change (code (h+r+1) x).val = _
    rw [code_succ_val (h+r),code_succ_val r,ih]
    simp only [Fin.castSucc_castAdd, Fin.natAdd_castSucc,Fin.natAdd_last,pow_add]
    ring

private theorem grid_eq (x : Bits (h+r)) (i : Fin (2^h)) (j : ℕ)
    (hx : (code (h+r) x).val = i.val+2^h*j) :
    (grid h r x).1 = i ∧ (grid h r x).2.val = j := by
  rw [code_grid] at hx
  have hp := Nat.two_pow_pos h
  have he : (grid h r x).1.val = i.val := by
    calc
      _ = ((grid h r x).1.val + 2^h*(grid h r x).2.val) % 2^h :=
        ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (grid h r x).1.isLt)).symm
      _ = (i.val+2^h*j) % 2^h := congrArg (· % 2^h) hx
      _ = _ := (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt)
  rw [he] at hx
  exact ⟨Fin.ext he,Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hx)⟩

private theorem copies (π : Equiv.Perm (Fin k))
    (data : Fin (columns k w F) → Fin k → Bool) (i : Fin k) (j : Fin w) :
    read (w := w) (F := F) data π i (w+j.val) = read (w := w) (F := F) data π (π i) j.val := by
  have hh : ¬ w+j.val < w := by omega
  have hr : redirect w (w+j.val) := by unfold redirect; omega
  have hl : ¬ redirect w j.val := by unfold redirect; omega
  simp only [ColumnLayout.read,address,j.isLt,hh,ite_false,ite_true,Nat.add_sub_cancel_left,hr,hl]

private theorem tail_bound (i : Fin k) (j : ℕ) (hj : k*w+k*w+F ≤ i.val+k*j) :
    w+w ≤ j ∧ F ≤ i.val+k*(j-w-w) := by
  have h : w+w ≤ j := by
    by_contra! h
    have hb := Nat.mul_le_mul_left k (by omega : j+1 ≤ w+w)
    rw [Nat.mul_add k w w,Nat.mul_succ] at hb
    omega
  have ht : F ≤ i.val+k*(j-w-w) := by
    have eq : k*j = k*w+k*w+k*(j-w-w) := by
      conv => lhs; rw [show j = w+w+(j-w-w) by omega]
      rw [Nat.mul_add,Nat.mul_add]
    omega
  exact ⟨h,ht⟩

private theorem trailing (π : Equiv.Perm (Fin k)) (f : Bits F) (z : Bits (k*w+k*w))
    (i : Fin k) (j : ℕ) (hj : k*w+k*w+F ≤ i.val+k*j) :
    read (w := w) (F := F) (ColumnLayout.column f z) π i j = false := by
  obtain ⟨h,ht⟩ := tail_bound i j hj
  have hr : ¬redirect w j := by unfold redirect; omega
  simp only [ColumnLayout.read,address,show ¬j < w by omega,ite_false,hr]
  split
  · simp [ColumnLayout.column,show ¬j-w < w by omega,not_lt.mpr ht]
  · rfl

theorem lists_lookup (π : Equiv.Perm (Fin (2^h))) (f : Bits F)
    (z : Bits (2^h*w+2^h*w)) :
    Lists (2^h) w F (lookup r (w := w) (F := F) π (ColumnLayout.column f z)) := by
  refine ⟨⟨π,?_⟩,?_⟩
  · intro i j x y hx hy
    obtain ⟨hi,hj⟩ := grid_eq x i (w+j.val) (hx.trans (by ring))
    obtain ⟨hi',hj'⟩ := grid_eq y (π i) j.val hy
    unfold lookup
    rw [hi,hj,hi',hj']
    exact copies _ _ _ _
  · intro x hx
    rw [code_grid] at hx
    exact trailing π f z (grid h r x).1 _ hx

theorem raw_suffix (i : Fin k) (j : ℕ) (hj : k*w+k*w+F ≤ i.val+k*j) :
    k*w+F+k*w ≤ ColumnLayout.raw i j w F := by
  obtain ⟨h,ht⟩ := tail_bound i j hj
  rw [Nat.sub_sub] at ht
  simp only [ColumnLayout.raw,show ¬j < w by omega,not_lt.mpr h,ite_false,not_lt.mpr ht]
  omega

/-- The order on the truth-table inputs is fixed before choosing a
permutation, the two lists or the filler. -/
theorem low_of_lookup {a : ℕ} (hn : h+r = n)
    (hc : 2^h*w+F+2^h*w ≤ 2^n)
    (hs : ∀ (π : Equiv.Perm (Fin (2^h))) (data : Fin (columns (2^h) w F) → Fin (2^h) → Bool),
      small (lookup r (w := w) (F := F) π data) (h+r+8) a) :
    ∃ idx : Fin (2^n) ≃ Bits n, Low idx (2^h) w F a (Lists (2^h) w F)
      (ZeroAfter (2^h*w+2^h*w+F)) := by
  subst n
  rw [pow_add] at hc ⊢
  let g := grid h r
  have room : ColumnLayout.Capacity (2^h) (2^r) w F := hc
  let idx := (g.trans (ColumnLayout.equiv (Nat.two_pow_pos _) room)).symm
  refine ⟨idx,?_⟩
  intro f x
  constructor
  · intro y hy
    rw [code_grid] at hy
    have ht : 2^h*w+F+2^h*w ≤ (idx.symm y).val :=
      raw_suffix (g y).1 (g y).2.val hy
    simpa only [Equiv.apply_symm_apply] using suffix idx f x (idx.symm y) ht
  intro hp
  obtain ⟨π,hπ⟩ := hp
  have he : table idx (2^h*w) f x =
      lookup r (w := w) (F := F) π (ColumnLayout.column f x) := by
    funext u
    exact ColumnLayout.read_pin (Nat.two_pow_pos _) room f x π hπ (g u).1 (g u).2
  rw [he]
  exact ⟨hs π _,lists_lookup π f x⟩

end SuperlinearMcsp.Shallow
