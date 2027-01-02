/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Compare
import SuperlinearMcsp.LogCheck

/-!
# Gate cost of comparing adjacent memory accesses

Access addresses and timestamps use fixed-width fields. Their lexicographic
comparison is the order relation used by `Memory.Sorted`.
-/

noncomputable section

namespace SuperlinearMcsp.Memory

open Research.B2 Research.LookupBank Research.WireBuild Wires
open SuperlinearMcsp.Compare
open scoped Classical

variable {n H : ℕ} {A : Set (Table n)}

/-- The live bits of an access's address and timestamp fields. -/
def OrderBits (H : ℕ) (x : Bits n → Access) : Prop :=
  ∀ i < H, (fun b ↦ (x b).addr.testBit i) ∈ A ∧ (fun b ↦ (x b).time.testBit i) ∈ A

/-- The live bits of every numeric field in an access. -/
def AccessBits (H : ℕ) (x : Bits n → Access) : Prop :=
  ∀ i < H, (fun b ↦ (x b).addr.testBit i) ∈ A ∧
    (fun b ↦ (x b).time.testBit i) ∈ A ∧
    (fun b ↦ (x b).before.testBit i) ∈ A ∧
    (fun b ↦ (x b).after.testBit i) ∈ A

/-- Numeric fields in a fixed-width access fit in the width used by the
comparison circuit. -/
def AccessBound (H : ℕ) (e : Access) : Prop :=
  e.addr < 2 ^ H ∧ e.time < 2 ^ H ∧ e.before < 2 ^ H ∧ e.after < 2 ^ H

/-- All access fields in a vector are available as circuit inputs. -/
def VectorAccessBits (H M : ℕ) (x : Bits n → Fin (M + 1) → Access) : Prop :=
  ∀ i, AccessBits (A := A) H (fun b ↦ x b i)

/-- Every field in the access vector is represented by its advertised number
of bits. -/
def VectorAccessBounds (H M : ℕ) (x : Bits n → Fin (M + 1) → Access) : Prop :=
  ∀ b i, AccessBound H (x b i)

/-- The local memory check between a previous record and the current one. -/
def NeighborAfter (prev curr : Access) : Prop :=
  curr.before = if curr.addr = prev.addr then prev.after else 0

def zeroMem : Mem := fun _ ↦ 0

private def memOfPrev : Option Access → Mem
  | none => zeroMem
  | some e => write zeroMem e

private def NeighborChain : Option Access → List Access → Prop
  | none, [] => True
  | none, e :: es => e.before = 0 ∧ NeighborChain (some e) es
  | some _, [] => True
  | some prev, e :: es => NeighborAfter prev e ∧ NeighborChain (some e) es

private theorem adjacent_neighborChain (prev : Option Access) (xs : List Access) :
    adjacent zeroMem (memOfPrev prev) xs ↔ NeighborChain prev xs := by
  induction xs generalizing prev with
  | nil => cases prev <;> simp [adjacent, NeighborChain]
  | cons e es ih =>
      cases prev with
      | none =>
        change (e.before = 0 ∧ adjacent zeroMem (write zeroMem e) es) ↔
          (e.before = 0 ∧ NeighborChain (some e) es)
        exact and_congr_right (fun _ ↦ ih (some e))
      | some p =>
        change (e.before = (write zeroMem p) e.addr ∧ adjacent zeroMem (write zeroMem e) es) ↔
          (NeighborAfter p e ∧ NeighborChain (some e) es)
        constructor
        · rintro ⟨h₁, h₂⟩
          refine ⟨?_, (ih (some e)).mp h₂⟩
          simpa [NeighborAfter, write, zeroMem] using h₁
        · rintro ⟨h₁, h₂⟩
          refine ⟨?_, (ih (some e)).mpr h₂⟩
          simpa [NeighborAfter, write, zeroMem] using h₁

private theorem neighborChain_some_iff (e : Access) (xs : List Access) :
    NeighborChain (some e) xs ↔ List.IsChain NeighborAfter (e :: xs) := by
  induction xs generalizing e with
  | nil => simp [NeighborChain]
  | cons f xs ih =>
      simp only [NeighborChain, List.isChain_cons_cons]
      exact and_congr_right (fun _ ↦ ih f)

/-- Replay from zero checks the first `before` value against zero and every
neighbor's `before` value against the previous record's `after` at the same
address, or against zero at a new address. -/
theorem adjacent_iff_neighborChain (xs : List Access) :
    adjacent zeroMem zeroMem xs ↔ NeighborChain none xs :=
  adjacent_neighborChain none xs

private theorem neighborChain_cons_iff (e : Access) (xs : List Access) :
    NeighborChain none (e :: xs) ↔
      e.before = 0 ∧ List.IsChain NeighborAfter (e :: xs) := by
  change (e.before = 0 ∧ NeighborChain (some e) xs) ↔
    (e.before = 0 ∧ List.IsChain NeighborAfter (e :: xs))
  exact and_congr_right (fun _ ↦ neighborChain_some_iff e xs)

private theorem sorted_iff_chain (xs : List Access) :
    Sorted xs ↔ List.IsChain precedes xs := by
  have htrans : ∀ a b c : Access, precedes a b → precedes b c → precedes a c := by
    intro a b c hab hbc
    unfold precedes at *
    omega
  let _ : Trans precedes precedes precedes := ⟨fun hab hbc ↦ htrans _ _ _ hab hbc⟩
  simpa only [Sorted] using (List.isChain_iff_pairwise (R := precedes) (l := xs)).symm

private theorem chain_iff_adjacent {α : Type} (R : α → α → Prop) (xs : List α) :
    List.IsChain R xs ↔ ∀ i, ∀ h : i + 1 < xs.length, R xs[i] xs[i + 1] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      rw [List.isChain_cons_cons]
      constructor
      · rintro ⟨hab, htail⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ i =>
          have hsmall : i + 1 < (b :: xs).length := by
            simp only [List.length_cons] at hi ⊢
            omega
          have h := (ih.mp htail) i hsmall
          simpa using h
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h 0 (by simp)
        · apply ih.mpr
          intro i hi
          have hbig : (i + 1) + 1 < (a :: b :: xs).length := by
            simp only [List.length_cons] at hi ⊢
            omega
          have h' := h (i + 1) hbig
          simpa using h'

private theorem chain_ofFn_iff {M : ℕ} (R : Access → Access → Prop)
    (x : Fin (M + 1) → Access) :
    List.IsChain R (List.ofFn x) ↔
      ∀ i : Fin M, R (x i.castSucc) (x i.succ) := by
  rw [chain_iff_adjacent]
  constructor
  · intro h i
    have hi : i.val + 1 < M + 1 := by omega
    have hh := h i.val (by simpa only [List.length_ofFn] using hi)
    have h0 : (⟨i.val, by omega⟩ : Fin (M + 1)) = i.castSucc := Fin.ext rfl
    have h1 : (⟨i.val + 1, by omega⟩ : Fin (M + 1)) = i.succ := Fin.ext rfl
    rw [List.getElem_ofFn, List.getElem_ofFn] at hh
    rw [h0, h1] at hh
    exact hh
  · intro h i hi
    have hi' : i + 1 < M + 1 := by simpa only [List.length_ofFn] using hi
    have hj : i < M := by omega
    have hh := h ⟨i, hj⟩
    have h0 : (⟨i, by omega⟩ : Fin (M + 1)) = (⟨i, hj⟩ : Fin M).castSucc := Fin.ext rfl
    have h1 : (⟨i + 1, by omega⟩ : Fin (M + 1)) = (⟨i, hj⟩ : Fin M).succ := Fin.ext rfl
    rw [List.getElem_ofFn, List.getElem_ofFn, h0, h1]
    exact hh

private theorem chain_cons_ofFn_iff {M : ℕ} (R : Access → Access → Prop)
    (x : Fin (M + 1) → Access) :
    List.IsChain R (x 0 :: List.ofFn (fun i : Fin M ↦ x i.succ)) ↔
      ∀ i : Fin M, R (x i.castSucc) (x i.succ) := by
  have h : List.ofFn x = x 0 :: List.ofFn (fun i : Fin M ↦ x i.succ) :=
    List.ofFn_succ
  rw [← h]
  exact chain_ofFn_iff R x

/-- A fixed-size access vector is sorted exactly when each neighboring pair is
ordered by address and then timestamp. -/
theorem sorted_iff_local {M : ℕ} (x : Fin (M + 1) → Access) :
    Sorted (List.ofFn x) ↔
      ∀ i : Fin M, precedes (x i.castSucc) (x i.succ) := by
  rw [sorted_iff_chain, chain_ofFn_iff]

/-- Replaying from zero on a fixed-size vector checks zero at the first access,
then checks each adjacent pair locally. -/
theorem adjacent_iff_local {M : ℕ} (x : Fin (M + 1) → Access) :
    adjacent zeroMem zeroMem (List.ofFn x) ↔
      (x 0).before = 0 ∧
        ∀ i : Fin M, NeighborAfter (x i.castSucc) (x i.succ) := by
  rw [adjacent_iff_neighborChain, List.ofFn_succ, neighborChain_cons_iff]
  exact and_congr_right (fun _ ↦ chain_cons_ofFn_iff NeighborAfter x)

private theorem field_le_build (x y : Bits n → ℕ)
    (hbound : ∀ b, x b < 2 ^ H ∧ y b < 2 ^ H)
    (hx : ∀ i < H, (fun b ↦ (x b).testBit i) ∈ A)
    (hy : ∀ i < H, (fun b ↦ (y b).testBit i) ∈ A) :
    Build A (fun b ↦ decide (x b ≤ y b)) (4 * H) := by
  simpa only [Compare.decideWith_true, Nat.zero_add] using
    (Compare.word_build x y (fun _ ↦ true) hbound hx hy (constant true))

private theorem field_eq_build (x y : Bits n → ℕ)
    (hbound : ∀ b, x b < 2 ^ H ∧ y b < 2 ^ H)
    (hx : ∀ i < H, (fun b ↦ (x b).testBit i) ∈ A)
    (hy : ∀ i < H, (fun b ↦ (y b).testBit i) ∈ A) :
    Build A (fun b ↦ decide (x b = y b)) (8 * H + 1) := by
  have hxy := field_le_build x y hbound hx hy
  have hyx := field_le_build y x (fun b ↦ ⟨(hbound b).2, (hbound b).1⟩) hy hx
  have hc := gate hxy hyx (· && ·)
  have he (u v : ℕ) : decide (u = v) = (decide (u ≤ v) && decide (v ≤ u)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hres : (fun b ↦ decide (x b = y b)) =
      (fun b ↦ decide (x b ≤ y b) && decide (y b ≤ x b)) :=
    funext fun b ↦ he (x b) (y b)
  rw [hres]
  exact Build_mono hc (by omega)

private theorem field_zero_build (x : Bits n → ℕ)
    (hbound : ∀ b, x b < 2 ^ H)
    (hx : ∀ i < H, (fun b ↦ (x b).testBit i) ∈ A) :
    Build A (fun b ↦ decide (x b = 0)) (4 * H) := by
  apply Wires.with_constants
  intro B hAB hc
  have hxB : ∀ i < H, (fun b ↦ (x b).testBit i) ∈ B := fun i hi ↦ hAB (hx i hi)
  have hyB : ∀ i < H, (fun b ↦ ((0 : ℕ).testBit i)) ∈ B := by
    intro i hi
    have he : (fun _ : Bits n ↦ ((0 : ℕ).testBit i)) = fun _ ↦ false := by
      funext b
      simp
    rw [he]
    exact hc false
  have hcmp := field_le_build (A := B) x (fun _ ↦ 0)
    (fun b ↦ ⟨hbound b, by simp⟩) hxB hyB
  have he : (fun b ↦ decide (x b = 0)) = (fun b ↦ decide (x b ≤ 0)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [he]
  exact hcmp

/-- Compare two accesses by `(address, time)` using `4H` gates per field. -/
theorem precedes_build (x y : Bits n → Access)
    (hbound : ∀ b, (x b).addr < 2 ^ H ∧ (x b).time < 2 ^ H ∧
      (y b).addr < 2 ^ H ∧ (y b).time < 2 ^ H)
    (hx : OrderBits (A := A) H x) (hy : OrderBits (A := A) H y) :
    Build A (fun b ↦ decide (precedes (x b) (y b))) (8 * H) := by
  let timeCmp : Table n := fun b ↦ decideWith (x b).time (y b).time false
  have htime : Build A timeCmp (4 * H) := by
    simpa [timeCmp] using Compare.word_build (fun b ↦ (x b).time) (fun b ↦ (y b).time)
      (fun _ ↦ false) (fun b ↦ ⟨(hbound b).2.1, (hbound b).2.2.2⟩)
      (fun i hi ↦ (hx i hi).2) (fun i hi ↦ (hy i hi).2) (constant false)
  have hcmp₀ : Build A
      (fun b ↦ decideWith (x b).addr (y b).addr (timeCmp b)) (4 * H + 4 * H) := by
    exact Compare.word_build (fun b ↦ (x b).addr) (fun b ↦ (y b).addr) timeCmp
      (fun b ↦ ⟨(hbound b).1, (hbound b).2.2.1⟩)
      (fun i hi ↦ (hx i hi).1) (fun i hi ↦ (hy i hi).1) htime
  have hcmp : Build A
      (fun b ↦ decideWith (x b).addr (y b).addr (timeCmp b)) (8 * H) :=
    Build_mono hcmp₀ (by omega)
  have he (e f : Access) :
      decideWith e.addr f.addr (decideWith e.time f.time false) = decide (precedes e f) := by
    simp [Compare.decideWith, precedes]
  have hresult : (fun b ↦ decide (precedes (x b) (y b))) =
      (fun b ↦ decideWith (x b).addr (y b).addr (timeCmp b)) := by
    funext b
    exact (he (x b) (y b)).symm
  rw [hresult]
  exact Build_mono hcmp (by omega)

/-- One adjacent-value check costs at most `28H + 7` gates. The same-address
case compares `before` with the previous `after`; a new address requires zero. -/
theorem neighborAfter_build (prev curr : Bits n → Access)
    (hbound : ∀ b, AccessBound H (prev b) ∧ AccessBound H (curr b))
    (hp : AccessBits (A := A) H prev) (hc : AccessBits (A := A) H curr) :
    Build A (fun b ↦ decide (NeighborAfter (prev b) (curr b))) (28 * H + 7) := by
  have hsame := field_eq_build (fun b ↦ (curr b).addr) (fun b ↦ (prev b).addr)
    (fun b ↦ ⟨(hbound b).2.1, (hbound b).1.1⟩)
    (fun i hi ↦ (hc i hi).1) (fun i hi ↦ (hp i hi).1)
  have hequal := field_eq_build (fun b ↦ (curr b).before) (fun b ↦ (prev b).after)
    (fun b ↦ ⟨(hbound b).2.2.2.1, (hbound b).1.2.2.2⟩)
    (fun i hi ↦ (hc i hi).2.2.1) (fun i hi ↦ (hp i hi).2.2.2)
  have hzero := field_zero_build (fun b ↦ (curr b).before)
    (fun b ↦ (hbound b).2.2.2.1) (fun i hi ↦ (hc i hi).2.2.1)
  have hnot := gate hsame (constant true) (fun a _ ↦ !a)
  have hleft := gate hnot hequal (· || ·)
  have hright := gate hsame hzero (· || ·)
  have hresult := gate hleft hright (· && ·)
  have he (p c : Access) :
      decide (NeighborAfter p c) =
        ((!decide (c.addr = p.addr) || decide (c.before = p.after)) &&
          (decide (c.addr = p.addr) || decide (c.before = 0))) := by
    by_cases h : c.addr = p.addr <;> simp [NeighborAfter, h]
  rw [funext fun b ↦ he (prev b) (curr b)]
  exact Build_mono hresult (by omega)

/-- A fixed-size access vector is sorted by checking each adjacent pair. The
all-edge gate bound is linear in the vector length and field width. -/
theorem sorted_build {M : ℕ} (x : Bits n → Fin (M + 1) → Access)
    (hbound : VectorAccessBounds H M x)
    (hbits : VectorAccessBits (A := A) H M x) :
    Build A (fun b ↦ decide (Sorted (List.ofFn (x b)))) (M * (8 * H + 1)) := by
  have hedge (i : Fin M) :
      Build A (fun b ↦ decide (precedes (x b i.castSucc) (x b i.succ))) (8 * H) := by
    apply precedes_build
    · intro b
      exact ⟨(hbound b i.castSucc).1, (hbound b i.castSucc).2.1,
        (hbound b i.succ).1, (hbound b i.succ).2.1⟩
    · intro j hj
      exact ⟨(hbits i.castSucc j hj).1, (hbits i.castSucc j hj).2.1⟩
    · intro j hj
      exact ⟨(hbits i.succ j hj).1, (hbits i.succ j hj).2.1⟩
  have hall := Wires.all_gates
    (fun (i : Fin M) b ↦ decide (precedes (x b i.castSucc) (x b i.succ))) hedge
  have heq : (fun b ↦ decide (Sorted (List.ofFn (x b)))) =
      (fun b ↦ decide (∀ i : Fin M, precedes (x b i.castSucc) (x b i.succ))) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (sorted_iff_local (x b))
  rw [heq]
  have hbool : (fun b ↦ decide (∀ i : Fin M,
      precedes (x b i.castSucc) (x b i.succ))) =
      (fun b ↦ @decide (∀ i : Fin M,
        decide (precedes (x b i.castSucc) (x b i.succ)) = true)
        Fintype.decidableForallFintype) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  rw [hbool]
  simpa only [Fintype.card_fin] using hall

/-- Full-vector replay from zero checks the first `before` field against zero
and each later record against its predecessor. -/
theorem adjacent_build {M : ℕ} (x : Bits n → Fin (M + 1) → Access)
    (hbound : VectorAccessBounds H M x)
    (hbits : VectorAccessBits (A := A) H M x) :
    Build A (fun b ↦ decide (adjacent zeroMem zeroMem (List.ofFn (x b))))
      ((M + 1) * (28 * H + 8)) := by
  have hfirst := field_zero_build (fun b ↦ (x b 0).before)
    (fun b ↦ (hbound b 0).2.2.1)
    (fun i hi ↦ (hbits 0 i hi).2.2.1)
  have hedge (i : Fin M) :
      Build A (fun b ↦ decide (NeighborAfter (x b i.castSucc) (x b i.succ)))
        (28 * H + 7) :=
    neighborAfter_build (fun b ↦ x b i.castSucc) (fun b ↦ x b i.succ)
      (fun b ↦ ⟨hbound b i.castSucc, hbound b i.succ⟩)
      (hbits i.castSucc) (hbits i.succ)
  have hall := Wires.all_gates
    (fun (i : Fin M) b ↦ decide (NeighborAfter (x b i.castSucc) (x b i.succ))) hedge
  rw [Fintype.card_fin] at hall
  have hresult := gate hfirst hall (· && ·)
  have heq : (fun b ↦ decide (adjacent zeroMem zeroMem (List.ofFn (x b)))) =
      (fun b ↦ decide ((x b 0).before = 0 ∧
        ∀ i : Fin M, NeighborAfter (x b i.castSucc) (x b i.succ))) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (adjacent_iff_local (x b))
  rw [heq]
  have hresult' : (fun b ↦ decide ((x b 0).before = 0 ∧
      ∀ i : Fin M, NeighborAfter (x b i.castSucc) (x b i.succ))) =
      (fun b ↦ decide ((x b 0).before = 0) &&
        @decide (∀ i : Fin M,
          decide (NeighborAfter (x b i.castSucc) (x b i.succ)) = true)
          Fintype.decidableForallFintype) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hresult']
  apply Build_mono hresult
  calc
    4 * H + M * (28 * H + 8) + 1 ≤ M * (28 * H + 8) + (28 * H + 8) := by omega
    _ = (M + 1) * (28 * H + 8) := by simp [Nat.add_mul]


end SuperlinearMcsp.Memory
