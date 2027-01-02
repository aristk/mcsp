/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Color

/-!
# Choosing bilinear color parameters

The greedy theorem below chooses the vertex offsets for any ordered list of
base-edge constraints whose earlier-neighbor degree is smaller than the
available vector-color space.  The loop-map theorem is developed alongside it.
-/

namespace SuperlinearMcsp.ColorChoice

open SuperlinearMcsp.Color

abbrev Incoming (k n : Nat) := (i : Fin k) → Finset (Fin i.val × Vec n)

def sourceAt {k : Nat} (i : Fin k) (u : Fin i.val) : Fin k :=
  ⟨u.val, Nat.lt_trans u.isLt i.isLt⟩

theorem vec_card (n : Nat) : Fintype.card (Vec n) = 2 ^ n := by
  simp [Vec, F2]

theorem vec_add_add_eq_zero_iff {n : Nat} (a b c : Vec n) :
    a + b + c = 0 ↔ a = b + c := by
  have hself : ∀ x : Vec n, x + x = 0 := by
    intro x
    ext i
    exact ZModModule.add_self (x i)
  constructor
  · intro h
    calc
      a = a + 0 := by simp
      _ = a + ((b + c) + (b + c)) := by rw [hself (b + c)]
      _ = (a + b + c) + (b + c) := by
        ext i
        simp [add_comm, add_left_comm]
      _ = b + c := by rw [h]; simp
  · intro h
    rw [h]
    calc
      (b + c) + b + c = (b + b) + (c + c) := by
        ext i
        simp [add_comm, add_left_comm]
      _ = 0 := by rw [hself b, hself c]; simp

abbrev RowMatrix (m n : Nat) := Fin n → Vec m

def rowsLinear {m n : Nat} (A : RowMatrix m n) : LinearVec m n where
  toFun := fun x i ↦ dot (A i) x
  map_zero := by
    funext i
    simp [dot]
  map_add := by
    intro x y
    ext i
    exact dot_add_right (A i) x y

def matrixEval {m n : Nat} (A : RowMatrix m n) (δ : Vec m) : Vec n :=
  rowsLinear A δ

def MatrixFiber {m n : Nat} (δ : Vec m) (y : Vec n) :=
  {A : RowMatrix m n // matrixEval A δ = y}

noncomputable instance matrixFiberFintype {m n : Nat} (δ : Vec m) (y : Vec n) :
    Fintype (MatrixFiber δ y) := Subtype.fintype _

def matrixTranslate {m n : Nat} (y z : Vec n) (e : Vec m)
    (A : RowMatrix m n) : RowMatrix m n :=
  fun i ↦ if y i = z i then A i else A i + e

theorem matrixTranslate_involutive {m n : Nat} (y z : Vec n) (e : Vec m)
    (A : RowMatrix m n) : matrixTranslate y z e (matrixTranslate y z e A) = A := by
  funext i
  by_cases h : y i = z i
  · simp [matrixTranslate, h]
  · simp only [matrixTranslate, ite_eq_right h]
    ext j
    exact add_add_cancel (A i j) (e j)

theorem add_one_of_ne (a b : F2) (h : a ≠ b) : a + 1 = b := by
  rcases eq_zero_or_one a with ha | ha
  · rcases eq_zero_or_one b with hb | hb
    · exact (h (ha.trans hb.symm)).elim
    · simp [ha, hb]
  · rcases eq_zero_or_one b with hb | hb
    · simpa [ha, hb] using (ZModModule.add_self (1 : F2))
    · exact (h (ha.trans hb.symm)).elim

theorem matrixTranslate_eval {m n : Nat} (δ : Vec m) (y z : Vec n) (A : RowMatrix m n)
    (hδ : δ ≠ 0) (hA : matrixEval A δ = y) :
    matrixEval (matrixTranslate y z (witness δ) A) δ = z := by
  ext i
  by_cases h : y i = z i
  · calc
      matrixEval (matrixTranslate y z (witness δ) A) δ i = matrixEval A δ i := by
        simp [matrixEval, rowsLinear, matrixTranslate, h]
      _ = y i := congrFun hA i
      _ = z i := h
  · calc
      matrixEval (matrixTranslate y z (witness δ) A) δ i =
          dot (A i + witness δ) δ := by simp [matrixEval, rowsLinear, matrixTranslate, h]
      _ = dot (A i) δ + 1 := by
        calc
          dot (A i + witness δ) δ = dot (A i) δ + dot (witness δ) δ :=
            dot_add_left _ _ _
          _ = dot (A i) δ + 1 := by
            have hw : dot (witness δ) δ = 1 := by
              rw [dot_comm]
              exact witness_dot δ hδ
            rw [hw]
      _ = y i + 1 := by
        have hi : dot (A i) δ = y i := by
          simpa [matrixEval, rowsLinear] using congrFun hA i
        rw [hi]
      _ = z i := add_one_of_ne (y i) (z i) h

noncomputable def matrixFiberEquiv {m n : Nat} (δ : Vec m) (y z : Vec n) (hδ : δ ≠ 0) :
    MatrixFiber δ y ≃ MatrixFiber δ z := by
  let e := witness δ
  let f : MatrixFiber δ y → MatrixFiber δ z := fun A ↦
    ⟨matrixTranslate y z e A.1, by
      simpa [e] using matrixTranslate_eval δ y z A.1 hδ A.2⟩
  exact
    { toFun := f
      invFun := fun A ↦ ⟨matrixTranslate y z e A.1, by
        have htrans : matrixTranslate y z e A.1 = matrixTranslate z y e A.1 := by
          funext i
          by_cases h : y i = z i <;> simp [matrixTranslate, h, eq_comm]
        rw [htrans]
        exact matrixTranslate_eval δ z y A.1 hδ A.2⟩
      left_inv := fun A ↦ by
        apply Subtype.ext
        exact matrixTranslate_involutive y z e A.1
      right_inv := fun A ↦ by
        apply Subtype.ext
        exact matrixTranslate_involutive y z e A.1 }

theorem matrix_eval_card {m n : Nat} (δ : Vec m) (y : Vec n) (hδ : δ ≠ 0) :
    Fintype.card (MatrixFiber δ y) = Fintype.card (MatrixFiber δ (0 : Vec n)) :=
  Fintype.card_congr (matrixFiberEquiv δ y (0 : Vec n) hδ)

theorem matrix_fiber_partition {m n : Nat} (δ : Vec m) (hδ : δ ≠ 0) :
    Fintype.card (RowMatrix m n) =
      Fintype.card (Vec n) * Fintype.card (MatrixFiber δ (0 : Vec n)) := by
  classical
  let e : RowMatrix m n ≃ Σ y : Vec n, MatrixFiber δ y :=
    { toFun := fun A ↦ ⟨matrixEval A δ, ⟨A, rfl⟩⟩
      invFun := fun A ↦ A.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun A ↦ by
        rcases A with ⟨y, ⟨M, hM⟩⟩
        subst y
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  calc
    (∑ y : Vec n, Fintype.card (MatrixFiber δ y)) =
        ∑ y : Vec n, Fintype.card (MatrixFiber δ (0 : Vec n)) := by
          apply Finset.sum_congr rfl
          intro y _
          exact matrix_eval_card δ y hδ
    _ = Fintype.card (Vec n) * Fintype.card (MatrixFiber δ (0 : Vec n)) := by simp

theorem matrixFiber_zero_nonempty {m n : Nat} (δ : Vec m) :
    0 < Fintype.card (MatrixFiber δ (0 : Vec n)) := by
  have hnonempty : Nonempty (MatrixFiber δ 0) :=
    ⟨⟨(0 : RowMatrix m n), by ext i; simp [matrixEval, rowsLinear, dot]⟩⟩
  exact Fintype.card_pos_iff.mpr hnonempty

abbrev LoopConstraints (ℓ m n : Nat) := Fin ℓ → Mask n m

theorem exists_linear_map_avoiding_loops (ℓ m n d : Nat)
    (loops : LoopConstraints ℓ m n) (hcount : ℓ ≤ d) (hsize : 2 ^ n = 2 * d)
    (hzero : ∀ j, (loops j).r = 0 → (loops j).index = 0 → (loops j).s ≠ 0) :
    ∃ T : LinearVec m n,
      ∀ j, (loops j).r ≠ 0 ∨
        ((loops j).r = 0 ∧ (loops j).s + T (loops j).index ≠ 0) := by
  classical
  by_cases hm : m = 0
  · subst m
    refine ⟨rowsLinear (fun _ ↦ 0), ?_⟩
    intro j
    by_cases hr : (loops j).r ≠ 0
    · exact Or.inl hr
    · have hr0 : (loops j).r = 0 := by simpa using hr
      have hδ : (loops j).index = 0 := Subsingleton.elim _ _
      have hs := hzero j hr0 hδ
      right
      refine ⟨hr0, ?_⟩
      have hT : rowsLinear (fun _ : Fin n ↦ (0 : Vec 0)) (loops j).index = 0 := by
        ext i
        simp [rowsLinear, dot]
      rw [hT]
      simpa using hs
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let δ₀ : Vec m := fun i ↦ if i.val = 0 then 1 else 0
    have hδ₀ : δ₀ ≠ 0 := by
      intro hz
      have h0 := congrFun hz ⟨0, hmpos⟩
      simp [δ₀] at h0
    let q := Fintype.card (MatrixFiber δ₀ (0 : Vec n))
    have hpart₀ := matrix_fiber_partition (n := n) δ₀ hδ₀
    have htotal : Fintype.card (RowMatrix m n) = (2 * d) * q := by
      calc
        Fintype.card (RowMatrix m n) =
            Fintype.card (Vec n) * Fintype.card (MatrixFiber δ₀ 0) := hpart₀
        _ = (2 * d) * q := by simp [hsize, q]
    have hq : 0 < q := by
      dsimp [q]
      exact matrixFiber_zero_nonempty δ₀
    let badAt (j : Fin ℓ) : Finset (RowMatrix m n) :=
      if (loops j).r ≠ 0 then ∅ else
        if (loops j).index = 0 then ∅ else
          Finset.univ.filter fun A ↦
            matrixEval A (loops j).index = (loops j).s
    let bad := Finset.univ.biUnion badAt
    have hbad : bad.card ≤ ℓ * q := by
      calc
        bad.card ≤ ∑ j : Fin ℓ, (badAt j).card := by
          simpa [bad] using
            (Finset.card_biUnion_le (s := Finset.univ) (t := badAt))
        _ ≤ ∑ _j : Fin ℓ, q := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hr : (loops j).r = 0
          · by_cases hδ : (loops j).index = 0
            · simp [badAt, hr, hδ]
            · simp [badAt, hr, hδ]
              have hp := matrix_fiber_partition (n := n) (loops j).index hδ
              have hqeq : Fintype.card (MatrixFiber (loops j).index (0 : Vec n)) = q := by
                have hpos : 0 < Fintype.card (Vec n) := by
                  rw [vec_card]
                  exact Nat.pow_pos (by omega)
                apply Nat.mul_left_cancel hpos
                calc
                  Fintype.card (Vec n) * Fintype.card (MatrixFiber (loops j).index (0 : Vec n)) =
                      Fintype.card (RowMatrix m n) := hp.symm
                  _ = Fintype.card (Vec n) * q := by
                      simpa [q] using hpart₀
              have hy : Fintype.card (MatrixFiber (loops j).index (loops j).s) = q :=
                (matrix_eval_card (loops j).index (loops j).s hδ).trans hqeq
              change (Finset.univ.filter fun A : RowMatrix m n =>
                matrixEval A (loops j).index = (loops j).s).card ≤ q
              rw [← Fintype.card_subtype (fun A : RowMatrix m n =>
                matrixEval A (loops j).index = (loops j).s)]
              exact hy.le
          · simp [badAt, hr]
        _ = ℓ * q := by simp
    have hsmall : bad.card < Fintype.card (RowMatrix m n) := by
      rw [htotal]
      have hd : 0 < d := by
        by_contra hn
        have hd0 : d = 0 := Nat.eq_zero_of_not_pos hn
        subst d
        simp at hsize
      have hprod : 0 < d * q := Nat.mul_pos hd hq
      have hscale : d * q < (2 * d) * q := by
        calc
          d * q < d * q + d * q := by omega
          _ = (2 * d) * q := by
            rw [← Nat.add_mul]
            congr 1; omega
      have hle : ℓ * q ≤ d * q := Nat.mul_le_mul_right q hcount
      omega
    have hnotAll : ∃ A : RowMatrix m n, A ∉ bad := by
      by_contra h
      have hsub : (Finset.univ : Finset (RowMatrix m n)) ⊆ bad := by
        intro A hA'
        by_contra hmem
        exact h ⟨A, hmem⟩
      have hcard : Fintype.card (RowMatrix m n) ≤ bad.card := by
        simpa using Finset.card_le_card hsub
      omega
    obtain ⟨A, hA⟩ := hnotAll
    refine ⟨rowsLinear A, ?_⟩
    intro j
    by_cases hr : (loops j).r ≠ 0
    · exact Or.inl hr
    · have hr0 : (loops j).r = 0 := by simpa using hr
      right
      refine ⟨hr0, ?_⟩
      by_cases hδ : (loops j).index = 0
      · have hs := hzero j hr0 hδ
        have hT : rowsLinear A (loops j).index = (0 : Vec n) := by
          rw [hδ]
          exact (rowsLinear A).map_zero
        rw [hT]
        simpa using hs
      · intro hsum
        have heq : matrixEval A (loops j).index = (loops j).s := by
          have hzero' : (loops j).s + matrixEval A (loops j).index + (0 : Vec n) = 0 := by
            simpa [rowsLinear, matrixEval] using hsum
          simpa using ((vec_add_add_eq_zero_iff _ _ _).mp hzero').symm
        have hmem : A ∈ bad := by
          apply Finset.mem_biUnion.mpr
          refine ⟨j, Finset.mem_univ _, ?_⟩
          simp [badAt, hr0, hδ, heq]
        exact hA hmem

theorem exists_vertex_offsets (k n d : Nat) (incoming : Incoming k n)
    (hdegree : ∀ i, (incoming i).card ≤ d) (hcolors : d < 2 ^ n) :
    ∃ c : Fin k → Vec n,
      ∀ (i : Fin k) (p : Fin i.val × Vec n), p ∈ incoming i →
        c (sourceAt i p.1) + c i + p.2 ≠ 0 := by
  induction k with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      intro i
      exact Fin.elim0 i
  | succ k ih =>
      let oldIncoming : Incoming k n := fun i ↦ incoming i.castSucc
      have hOld : ∀ i, (oldIncoming i).card ≤ d := by
        intro i
        exact hdegree i.castSucc
      obtain ⟨cOld, hOldGood⟩ := ih oldIncoming hOld
      let newIncoming := incoming (Fin.last k)
      let forbidden : Finset (Vec n) :=
        newIncoming.image (fun p ↦ cOld p.1 + p.2)
      have hforbidden : forbidden.card ≤ d := by
        calc
          forbidden.card ≤ newIncoming.card := Finset.card_image_le
          _ ≤ d := hdegree (Fin.last k)
      have hnotAll : ∃ z : Vec n, z ∉ forbidden := by
        by_contra h
        push Not at h
        have hsub : (Finset.univ : Finset (Vec n)) ⊆ forbidden := by
          intro z hz
          exact h z
        have hcard : Fintype.card (Vec n) ≤ forbidden.card := by
          simpa using Finset.card_le_card hsub
        rw [vec_card] at hcard
        omega
      obtain ⟨z, hz⟩ := hnotAll
      let c : Fin (k + 1) → Vec n := Fin.lastCases z cOld
      refine ⟨c, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · intro p hp hzero
        have hpnot : z ≠ cOld p.1 + p.2 := by
          intro heq
          apply hz
          exact Finset.mem_image.mpr ⟨p, hp, heq.symm⟩
        have hsrc : sourceAt (Fin.last k) p.1 = Fin.castSucc p.1 := by
          ext
          rfl
        have hzero' : z + cOld p.1 + p.2 = 0 := by
          simpa [c, hsrc, add_assoc, add_comm, add_left_comm] using hzero
        have heq : z = cOld p.1 + p.2 :=
          (vec_add_add_eq_zero_iff z (cOld p.1) p.2).mp hzero'
        exact hpnot heq
      · intro p hp hzero
        have hsrc : sourceAt i.castSucc p.1 = Fin.castSucc (sourceAt i p.1) := by
          ext
          rfl
        have hprev : cOld (sourceAt i p.1) + cOld i + p.2 ≠ 0 := hOldGood i p hp
        apply hprev
        simpa [c, hsrc] using hzero

theorem exists_global_mask_parameters (k n m d ℓ : Nat)
    (incoming : Incoming k n)
    (hdegree : ∀ i, (incoming i).card ≤ d)
    (loops : LoopConstraints ℓ m n) (hloopCount : ℓ ≤ d)
    (hsize : 2 ^ n = 2 * d)
    (hzero : ∀ j, (loops j).r = 0 → (loops j).index = 0 → (loops j).s ≠ 0) :
    ∃ c : Fin k → Vec n, ∃ T : LinearVec m n,
      (∀ (i : Fin k) (p : Fin i.val × Vec n), p ∈ incoming i →
        c (sourceAt i p.1) + c i + p.2 ≠ 0) ∧
      (∀ j, (loops j).r ≠ 0 ∨
        ((loops j).r = 0 ∧ (loops j).s + T (loops j).index ≠ 0)) := by
  have hd : 0 < d := by
    by_contra hn
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hn
    subst d
    simp at hsize
  have hcolors : d < 2 ^ n := by
    rw [hsize]
    omega
  obtain ⟨c, hc⟩ := exists_vertex_offsets k n d incoming hdegree hcolors
  obtain ⟨T, hT⟩ :=
    exists_linear_map_avoiding_loops ℓ m n d loops hloopCount hsize hzero
  exact ⟨c, T, hc, hT⟩

end SuperlinearMcsp.ColorChoice
