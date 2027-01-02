/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Padding

/-!
# A deterministic scan for the order of blank slots

The scan visits slots in index order, skips real records, and retains the
previous blank slot.  At each new blank it checks that the supplied source
index has not gone backwards.
-/

namespace SuperlinearMcsp.Padding

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The blank slots in their deterministic left-to-right scan order. -/
def blankIndices (y : Row n α) : List (Fin n) :=
  (List.finRange n).filter (fun i ↦ decide (y i = ⊤))

/-- Check adjacent entries while carrying the current entry as the next
previous blank index. -/
def scanBlankIndices (p : Fin n → Fin n) : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | i :: j :: rest => decide (p i ≤ p j) && scanBlankIndices p (j :: rest)

/-- Scan the blanks in index order and check that their source indices rise. -/
def blankScan (y : Row n α) (p : Fin n → Fin n) : Bool :=
  scanBlankIndices p (blankIndices y)

theorem scanBlankIndices_eq_true_iff (p : Fin n → Fin n) (xs : List (Fin n)) :
    scanBlankIndices p xs = true ↔ List.Pairwise (fun i j ↦ p i ≤ p j) xs := by
  induction xs with
  | nil => simp [scanBlankIndices]
  | cons a xs ih =>
      cases xs with
      | nil => simp [scanBlankIndices]
      | cons b rest =>
          simp only [scanBlankIndices, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hab, htail⟩
            have hp : List.Pairwise (fun i j ↦ p i ≤ p j) (b :: rest) := ih.mp htail
            apply List.pairwise_cons.mpr
            constructor
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hab
              · have hbz := (List.pairwise_cons.mp hp).1 z hz
                exact le_trans hab hbz
            · exact hp
          · intro hp
            rcases List.pairwise_cons.mp hp with ⟨hall, htail⟩
            have hab : p a ≤ p b := hall b (by simp)
            exact ⟨hab, ih.mpr htail⟩

theorem blankScan_iff_blanks (y : Row n α) (p : Fin n → Fin n) :
    blankScan y p = true ↔ Blanks y p := by
  constructor
  · intro hscan i j hij hblanki hblankj
    have hpairs : List.Pairwise (fun a b : Fin n ↦ p a ≤ p b) (blankIndices y) :=
      (scanBlankIndices_eq_true_iff p (blankIndices y)).mp hscan
    have hbase : List.Pairwise
        (fun a b : Fin n ↦
          decide (y a = ⊤) = true → decide (y b = ⊤) = true → p a ≤ p b)
        (List.finRange n) := by
      simpa only [blankIndices] using (List.pairwise_filter.mp hpairs)
    have hbaseFn : List.Pairwise
        (fun a b : Fin n ↦
          decide (y a = ⊤) = true → decide (y b = ⊤) = true → p a ≤ p b)
        (List.ofFn (fun i : Fin n ↦ i)) := by
      exact hbase
    have hpoint := (List.pairwise_ofFn.mp hbaseFn)
    by_cases heq : i = j
    · subst j
      exact le_rfl
    · have hlt : i < j := Fin.lt_def.mpr (by
        have hne : i.val ≠ j.val := fun hv ↦ heq (Fin.ext hv)
        omega)
      apply hpoint hlt
      · exact decide_eq_true hblanki
      · exact decide_eq_true hblankj
  · intro hblanks
    have hbaseFn : List.Pairwise
        (fun a b : Fin n ↦
          decide (y a = ⊤) = true → decide (y b = ⊤) = true → p a ≤ p b)
        (List.ofFn (fun i : Fin n ↦ i)) := by
      apply List.pairwise_ofFn.mpr
      intro i j hij hblanki hblankj
      apply hblanks
      · exact le_of_lt (Fin.lt_def.mp hij)
      · exact of_decide_eq_true hblanki
      · exact of_decide_eq_true hblankj
    have hbase : List.Pairwise
        (fun a b : Fin n ↦
          decide (y a = ⊤) = true → decide (y b = ⊤) = true → p a ≤ p b)
        (List.finRange n) := by
      change List.Pairwise _ (List.ofFn (fun i : Fin n ↦ i))
      exact hbaseFn
    have hpairs : List.Pairwise (fun a b : Fin n ↦ p a ≤ p b) (blankIndices y) := by
      simpa only [blankIndices] using (List.pairwise_filter.mpr hbase)
    exact (scanBlankIndices_eq_true_iff p (blankIndices y)).mpr hpairs

end SuperlinearMcsp.Padding
