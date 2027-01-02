/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlankScan
import SuperlinearMcsp.Compare
import SuperlinearMcsp.Switch

/-!
# Gate cost of checking stable blank order

The circuit scans all slots in order.  It keeps the preceding blank's source
index, updates that index only at a blank, and accumulates the comparisons.
-/

noncomputable section

namespace SuperlinearMcsp.Padding

open Research.B2 Research.LookupBank Research.WireBuild
open SuperlinearMcsp.Wires SuperlinearMcsp.Compare
open scoped Classical

variable {α : Type*} [LinearOrder α] {n N h : ℕ} {A : Set (Table n)}

def castWord (hn : N = 2 ^ h) (x : Fin N) : Fin (2 ^ h) :=
  ⟨x.val, by rw [← hn]; exact x.isLt⟩

@[simp] theorem castWord_val (hn : N = 2 ^ h) (x : Fin N) :
    (castWord hn x).val = x.val := rfl

def blankAt (y : Bits n → Row N α) (i : Fin N) : Table n :=
  fun b ↦ decide (y b i = ⊤)

def prevAfter (y : Bits n → Row N α) (p : Bits n → Fin N → Fin N)
    (prev : Bits n → Fin N) (i : Fin N) : Bits n → Fin N :=
  fun b ↦ if blankAt y i b then p b i else prev b

def okAfter (y : Bits n → Row N α) (p : Bits n → Fin N → Fin N)
    (prev : Bits n → Fin N) (ok : Table n) (i : Fin N) : Table n :=
  fun b ↦ ok b && (!blankAt y i b || decide (prev b ≤ p b i))

def scanRun (y : Bits n → Row N α) (p : Bits n → Fin N → Fin N)
    (prev : Bits n → Fin N) (ok : Table n) : List (Fin N) → Bits n → Fin N × Bool
  | [], b => (prev b, ok b)
  | i :: is, b => scanRun y p (prevAfter y p prev i) (okAfter y p prev ok i) is b

private def scanBlankState (p : Fin N → Fin N) (prev : Fin N) (ok : Bool) :
    List (Fin N) → Fin N × Bool
  | [] => (prev, ok)
  | i :: is => scanBlankState p (p i) (ok && decide (prev ≤ p i)) is

private def scanFrom (p : Fin N → Fin N) : Option (Fin N) → List (Fin N) → Bool
  | _, [] => true
  | prev, i :: is =>
      (match prev with
      | none => true
      | some j => decide (j ≤ p i)) && scanFrom p (some (p i)) is

private theorem scanBlankState_ok (p : Fin N → Fin N) (prev : Fin N) (ok : Bool)
    (is : List (Fin N)) :
    (scanBlankState p prev ok is).2 = true ↔
      ok = true ∧ scanFrom p (some prev) is = true := by
  induction is generalizing prev ok with
  | nil => simp [scanBlankState, scanFrom]
  | cons i is ih =>
      simp [scanBlankState, scanFrom, Bool.and_eq_true, decide_eq_true_eq,
        ih, and_assoc]

private theorem scanFrom_after (p : Fin N → Fin N) (prev : Fin N)
    (is : List (Fin N)) :
    scanFrom p (some (p prev)) is =
      SuperlinearMcsp.Padding.scanBlankIndices p (prev :: is) := by
  induction is generalizing prev with
  | nil => simp [scanFrom, SuperlinearMcsp.Padding.scanBlankIndices]
  | cons i is ih =>
      simp only [scanFrom, SuperlinearMcsp.Padding.scanBlankIndices]
      rw [ih i]

private theorem scanFrom_zero_eq_scanBlankIndices (p : Fin N → Fin N) (hN : 0 < N)
    (is : List (Fin N)) :
    scanFrom p (some (⟨0, hN⟩ : Fin N)) is =
      SuperlinearMcsp.Padding.scanBlankIndices p is := by
  cases is with
  | nil => simp [scanFrom, SuperlinearMcsp.Padding.scanBlankIndices]
  | cons i is =>
      have hzero : (⟨0, hN⟩ : Fin N) ≤ p i := Fin.le_def.mpr (Nat.zero_le _)
      cases is with
      | nil => simp [scanFrom, SuperlinearMcsp.Padding.scanBlankIndices, hzero]
      | cons j rest =>
          change (decide ((⟨0, hN⟩ : Fin N) ≤ p i) &&
            scanFrom p (some (p i)) (j :: rest)) =
              SuperlinearMcsp.Padding.scanBlankIndices p (i :: j :: rest)
          rw [scanFrom_after p i (j :: rest)]
          simp [hzero]

private theorem scanRun_ok_eq_blankScan (y : Bits n → Row N α)
    (p : Bits n → Fin N → Fin N) (b : Bits n) (hN : 0 < N) :
    (scanRun y p (fun _ ↦ ⟨0, hN⟩) (fun _ ↦ true) (List.finRange N) b).2 =
      blankScan (y b) (p b) := by
  have hfilter (prev : Bits n → Fin N) (ok : Table n) (xs : List (Fin N)) :
    scanRun y p prev ok xs b =
      scanBlankState (p b) (prev b) (ok b)
        (xs.filter (fun i ↦ decide (y b i = ⊤))) := by
    induction xs generalizing prev ok with
    | nil => rfl
    | cons i xs ih =>
        by_cases hi : y b i = ⊤
        · have hkeep : (i :: xs).filter (fun j ↦ decide (y b j = ⊤)) =
              i :: xs.filter (fun j ↦ decide (y b j = ⊤)) := by
              simp [hi]
          calc
            scanRun y p prev ok (i :: xs) b =
                scanRun y p (prevAfter y p prev i) (okAfter y p prev ok i) xs b := rfl
            _ = scanBlankState (p b) ((prevAfter y p prev i) b)
                ((okAfter y p prev ok i) b)
                (xs.filter (fun j ↦ decide (y b j = ⊤))) :=
                  ih (prevAfter y p prev i) (okAfter y p prev ok i)
            _ = scanBlankState (p b) (p b i)
                (ok b && decide (prev b ≤ p b i))
                (xs.filter (fun j ↦ decide (y b j = ⊤))) := by
                  simp [prevAfter, okAfter, blankAt, hi]
            _ = scanBlankState (p b) (prev b) (ok b)
                (i :: xs.filter (fun j ↦ decide (y b j = ⊤))) := by
                  rfl
            _ = scanBlankState (p b) (prev b) (ok b)
                ((i :: xs).filter (fun j ↦ decide (y b j = ⊤))) := by
                  rw [hkeep]
        · have hdrop : (i :: xs).filter (fun j ↦ decide (y b j = ⊤)) =
              xs.filter (fun j ↦ decide (y b j = ⊤)) := by
              simp [hi]
          calc
            scanRun y p prev ok (i :: xs) b =
                scanRun y p (prevAfter y p prev i) (okAfter y p prev ok i) xs b := rfl
            _ = scanBlankState (p b) ((prevAfter y p prev i) b)
                ((okAfter y p prev ok i) b)
                (xs.filter (fun j ↦ decide (y b j = ⊤))) :=
                  ih (prevAfter y p prev i) (okAfter y p prev ok i)
            _ = scanBlankState (p b) (prev b) (ok b)
                (xs.filter (fun j ↦ decide (y b j = ⊤))) := by
                  simp [prevAfter, okAfter, blankAt, hi]
            _ = scanBlankState (p b) (prev b) (ok b)
                (xs.filter (fun j ↦ decide (y b j = ⊤))) := rfl
            _ = scanBlankState (p b) (prev b) (ok b)
                ((i :: xs).filter (fun j ↦ decide (y b j = ⊤))) := by
                  rw [hdrop]
  apply Bool.eq_iff_iff.mpr
  have hstate := scanBlankState_ok (p b) ⟨0, hN⟩ true
    ((List.finRange N).filter (fun i ↦ decide (y b i = ⊤)))
  rw [hfilter (fun _ ↦ ⟨0, hN⟩) (fun _ ↦ true) (List.finRange N)]
  change ((scanBlankState (p b) ⟨0, hN⟩ true
    ((List.finRange N).filter (fun i ↦ decide (y b i = ⊤)))).2 = true) ↔
      (blankScan (y b) (p b) = true)
  rw [hstate]
  simp only [true_and]
  unfold blankScan blankIndices
  rw [scanFrom_zero_eq_scanBlankIndices (p b) hN]

private def wordBits (hn : N = 2 ^ h) (x : Bits n → Fin N) : Bundle n (Fin h) :=
  fun b j ↦ Compare.bits h (castWord hn (x b)) j

private def blankSelector (y : Bits n → Row N α) (i : Fin N) : Bundle n (Fin h) :=
  fun b _ ↦ val (blankAt y i b)

private theorem build_trans {f g : Table n} {a c : ℕ}
    (hf : Build A f a) (hg : Build (insert f A) g c) : Build A g (a + c) := by
  intro C j hAC hstore
  have hfirst := hf C j hAC hstore
  have hsecond := hg (insert f C) (j + a) (Set.insert_subset_insert hAC) hfirst
  exact hsecond.keep (Set.insert_subset_insert (Set.subset_insert f C)) (by omega)

private theorem build_more {f : Table n} {a : ℕ} {B : Set (Table n)}
    (hf : Build A f a) (hAB : A ⊆ B) : Build B f a := by
  intro C j hBC hstore
  exact hf C j (hAB.trans hBC) hstore

private theorem scanRun_build (xs : List (Fin N)) (hn : N = 2 ^ h)
    (y : Bits n → Row N α) (p : Bits n → Fin N → Fin N)
    (A : Set (Table n))
    (hy : ∀ i, blankAt y i ∈ A)
    (hp : ∀ (i : Fin N) (j : Fin h),
      (fun b ↦ (p b i).val.testBit j.val) ∈ A)
    (prev : Bits n → Fin N) (ok : Table n)
    (hprev : Ready A (wordBits hn prev)) (hok : ok ∈ A) :
    Build A (fun b ↦ (scanRun y p prev ok xs b).2) (xs.length * (8 * h + 4)) := by
  induction xs generalizing A hy prev ok with
  | nil =>
      simpa [scanRun] using (ready hok : Build A ok 0)
  | cons i xs ih =>
      have hblank : Ready A (blankSelector (h := h) y i) := by
        intro j
        have he : encoded (blankSelector (h := h) y i) j = blankAt y i := by
          funext b
          simp [encoded, blankSelector, Research.WireBuild.right]
        exact he ▸ hy i
      have hpWord : Ready A (wordBits hn (fun b ↦ p b i)) := by
        intro j
        have he : encoded (wordBits hn (fun b ↦ p b i)) j =
            (fun b ↦ (p b i).val.testBit j.val) := by
          funext b
          simp [encoded, wordBits, Compare.bits, castWord, Research.WireBuild.right]
        exact he ▸ hp i j
      have hcmp : Build A (fun b ↦ decide (prev b ≤ p b i)) (4 * h) := by
        exact Compare.Available.le (Compare.available_bits h) hprev hpWord
      have himp : Build A (fun b ↦ !blankAt y i b || decide (prev b ≤ p b i))
          (4 * h + 1) := by
        simpa using gate (ready (hy i)) hcmp (fun m c ↦ !m || c)
      have hokNext : Build A (okAfter y p prev ok i) (4 * h + 2) := by
        change Build A
          (fun b ↦ ok b && (!blankAt y i b || decide (prev b ≤ p b i))) (4 * h + 2)
        exact Build_mono (gate (ready hok) himp (· && ·)) (by omega)
      have hmix : Cost A
          (fun b ↦ Splice.mix (Splice.support (blankSelector (h := h) y i b))
            (wordBits hn (fun b ↦ p b i) b) (wordBits hn prev b)) (h * 3) := by
        simpa using Wires.Ready.mix hblank hpWord hprev
      have hmixEq : (fun b ↦ Splice.mix (Splice.support (blankSelector (h := h) y i b))
          (wordBits hn (fun b ↦ p b i) b) (wordBits hn prev b)) =
            wordBits hn (prevAfter y p prev i) := by
        funext b j
        have hmem : j ∈ Splice.support (blankSelector (h := h) y i b) ↔
            blankAt y i b = true := by
          by_cases hh : y b i = ⊤ <;>
            simp [Splice.support, blankSelector, blankAt, Research.WireBuild.val, hh]
        cases hb : blankAt y i b <;>
          simp [Splice.mix, hmem, wordBits, Compare.bits, castWord, prevAfter, hb]
      have hprevNext : Cost A (wordBits hn (prevAfter y p prev i)) (h * 3) := by
        rw [← hmixEq]
        exact hmix
      have htotal := Wires.Cost.use hprevNext (fun B hAB hready ↦ by
        have hokBuild : Build B (okAfter y p prev ok i) (4 * h + 2) :=
          build_more hokNext hAB
        let C := insert (okAfter y p prev ok i) B
        have hprevC : Ready C (wordBits hn (prevAfter y p prev i)) :=
          hready.more (Set.subset_insert _ _)
        have hyC : ∀ j, blankAt y j ∈ C := fun j ↦ Or.inr (hAB (hy j))
        have hpC : ∀ (j : Fin N) (k : Fin h),
            (fun b ↦ (p b j).val.testBit k.val) ∈ C :=
          fun j k ↦ Or.inr (hAB (hp j k))
        have hrec := ih C hyC hpC (prevAfter y p prev i)
          (okAfter y p prev ok i) hprevC (Set.mem_insert _ _)
        exact build_trans hokBuild hrec)
      rw [show (fun b ↦ (scanRun y p prev ok (i :: xs) b).2) =
          (fun b ↦ (scanRun y p (prevAfter y p prev i) (okAfter y p prev ok i) xs b).2)
          from rfl]
      exact Build_mono htotal (by
        simp only [List.length_cons, Nat.succ_mul]
        omega)

/-- Build the stable-order test from the slot and source-index wires. -/
theorem blanks_build (hn : N = 2 ^ h) (y : Bits n → Row N α)
    (p : Bits n → Fin N → Fin N)
    (hy : ∀ i, (fun b ↦ decide (y b i = ⊤)) ∈ A)
    (hp : ∀ (i : Fin N) (j : Fin h),
      (fun b ↦ (p b i).val.testBit j.val) ∈ A) :
    Build A (fun b ↦ decide (Blanks (y b) (p b))) (N * (8 * h + 4)) := by
  have hN : 0 < N := by rw [hn]; positivity
  apply Wires.with_constants
  intro B hAB hc
  have hyB : ∀ i, blankAt y i ∈ B := fun i ↦ hAB (hy i)
  have hpB : ∀ (i : Fin N) (j : Fin h),
      (fun b ↦ (p b i).val.testBit j.val) ∈ B :=
    fun i j ↦ hAB (hp i j)
  let zeroWord : Bits n → Fin N := fun _ ↦ ⟨0, hN⟩
  have hprev : Ready B (wordBits hn zeroWord) := by
    intro j
    have he : encoded (wordBits hn zeroWord) j = fun _ ↦ false := by
      funext b
      simp [encoded, wordBits, Compare.bits, castWord, zeroWord,
        Research.WireBuild.right]
    rw [he]
    exact hc false
  have hok : (fun _ ↦ true) ∈ B := hc true
  have hrun := scanRun_build (List.finRange N) hn y p B hyB hpB zeroWord
    (fun _ ↦ true) hprev hok
  have he : (fun b ↦ decide (Blanks (y b) (p b))) =
      (fun b ↦ (scanRun y p zeroWord (fun _ ↦ true) (List.finRange N) b).2) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [scanRun_ok_eq_blankScan y p b hN]
    simpa only [decide_eq_true_eq] using (blankScan_iff_blanks (y b) (p b)).symm
  rw [he]
  simpa using hrun
