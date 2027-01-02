/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassGroups

/-!
# Every column has the correct shared description in its selected class
-/

noncomputable section

namespace SuperlinearMcsp.RowClass.Book

open Research.B2 Filler Shallow
open ColumnLayout (address redirect columns)
open scoped Classical

variable {h a d r w F A B L U : ℕ} (C : Book h a d r)
  (π : Equiv.Perm (Fin (2^a)))
  (data : Fin (columns (2^h) w F) → Fin (2^h) → Bool)
  (s : Fin (2^a))

local notation "target" => lookup r (w := w) (F := F) (perm C.rows π) data
local notation "col" => column h r

theorem list_exists (start L : ℕ) :
    ∃ f : Fin L → Tag d × Bool, ∀ x, C.owner π w x = s →
      (C.listGroup w start f x = true ↔
        let j := address w (col x)
        (start ≤ j ∧ j < start+L ∧ j < w) ∧ target x = true) := by
  let e := fun i : Fin L ↦ C.entry (w := w) (F := F) data s (start+i.val)
  choose pol hp using fun i ↦ C.pair s (π.symm s) (e i)
  let f := fun i ↦ (C.encode s (e i),pol i)
  refine ⟨f,fun x hs ↦ ?_⟩
  have he := C.read_entry π data x s hs
  have hh (i : Fin L) (hi : start+i.val = address w (col x)) :
      e i (C.rows (grid h r x).1).2 = target x := by
    unfold e
    rw [hi]
    exact he.symm
  simp only [listGroup,window,Bool.or_eq_true]
  by_cases hl : start ≤ col x ∧ col x < start+min L (w-start)
  · have hy : col x < w := by omega
    have hz : ¬ (w+start ≤ col x ∧ col x < w+start+min L (w-start)) := by omega
    have hr : ¬redirect w (col x) := by unfold redirect; omega
    have hx : (C.rows (grid h r x).1).1 = s := by simpa [owner,hr] using hs
    let i := (⟨col x-start,by omega⟩ : Fin L)
    have haddr : address w (col x) = col x := ite_eq_left hy
    have eq := (C.read s (e i) x hx).trans (hh i (by dsimp [i]; omega))
    rw [dite_eq_left hl,dite_eq_right hz]
    change (C.bit (C.encode s (e i)) x = true ∨ false = true) ↔ _
    rw [eq,haddr]
    simp [hl.1,show col x < start+L by omega,hy]
  rw [dite_eq_right hl]
  by_cases hr : w+start ≤ col x ∧ col x < w+start+min L (w-start)
  · have hy : w ≤ col x := by omega
    have hw : redirect w (col x) := by unfold redirect; omega
    have hx : (C.rows (grid h r x).1).1 = π.symm s := by
      rw [Equiv.eq_symm_apply]
      simpa [owner,hw] using hs
    let i := (⟨col x-(w+start),by omega⟩ : Fin L)
    have haddr : address w (col x) = col x-w := ite_eq_right (not_lt.mpr hy)
    have eq := (hp i x hx).trans (hh i (by dsimp [i]; omega))
    rw [dite_eq_left hr]
    change (false = true ∨ (C.bit (C.encode s (e i)) x ^^ pol i) = true) ↔ _
    rw [eq,haddr]
    simp [show start ≤ col x-w by omega,show col x-w < start+L by omega,
      show col x-w < w by omega]
  rw [dite_eq_right hr]
  simp only [Bool.false_eq_true,or_self,false_iff,not_and,address]
  split <;> intros <;> omega

theorem fill_exists (start U : ℕ) :
    ∃ f : Fin U → Tag d, ∀ x, C.owner π w x = s →
      (C.fillGroup w start f x = true ↔
        (w+w+start ≤ col x ∧ col x < w+w+start+U) ∧ target x = true) := by
  let e := fun i : Fin U ↦ C.entry (w := w) (F := F) data s (w+start+i.val)
  refine ⟨fun i ↦ C.encode s (e i),fun x hs ↦ ?_⟩
  unfold fillGroup window
  by_cases hy : w+w+start ≤ col x ∧ col x < w+w+start+U
  · have hr : ¬redirect w (col x) := by unfold redirect; omega
    have hx : (C.rows (grid h r x).1).1 = s := by simpa [owner,hr] using hs
    let i := (⟨col x-(w+w+start),by omega⟩ : Fin U)
    have haddr : w+start+i.val = address w (col x) := by
      dsimp [address,i]
      split <;> omega
    have he : e i (C.rows (grid h r x).1).2 = target x := by
      unfold e
      rw [haddr]
      exact (C.read_entry π data x s hs).symm
    rw [dite_eq_left hy]
    exact (iff_of_eq (congrArg (· = true) ((C.read s (e i) x hx).trans he))).trans
      (and_iff_right hy).symm
  · simp [hy]

private theorem group_index {u z l : ℕ} (hl : 0 < l) (hz : z < u*l) :
    ∃ j : Fin u, j.val*l ≤ z ∧ z < j.val*l+l := by
  refine ⟨⟨z/l,(Nat.div_lt_iff_lt_mul hl).mpr hz⟩,Nat.div_mul_le_self z l,?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)

theorem choices (hl : 0 < L) (hu : 0 < U)
    (hy : w ≤ A*L) (hf : F / 2^h + 1 ≤ B*U) :
    ∃ ch : Fin A ⊕ Fin B → Choice d L U A B, ∀ x, C.owner π w x = s →
      ((∃ i, C.output w (ch i) x = true) ↔ target x = true) := by
  choose Y hY using fun i : Fin A ↦ C.list_exists π data s (i.val*L) L
  choose Z hZ using fun i : Fin B ↦ C.fill_exists π data s (i.val*U) U
  refine ⟨Sum.elim (fun i ↦ .inl (i,Y i)) (fun i ↦ .inr (i,Z i)),fun x hx ↦ ?_⟩
  constructor
  · rintro ⟨i|i,h⟩
    · exact ((hY i x hx).mp h).2
    · exact ((hZ i x hx).mp h).2
  · intro ht
    by_cases hw : address w (col x) < w
    · obtain ⟨j,h₁,h₂⟩ := group_index hl (hw.trans_le hy)
      exact ⟨.inl j,(hY j x hx).mpr ⟨⟨h₁,h₂,hw⟩,ht⟩⟩
    have hc : address w (col x) < columns (2^h) w F := by
      by_contra hn
      rw [C.read_entry π data x s hx] at ht
      simp [entry,padded,hn] at ht
    have hj : w+w ≤ col x ∧ col x-(w+w) < B*U := by
      unfold address at hw hc
      unfold columns at hc
      split at hw <;> split at hc <;> omega
    obtain ⟨j,h₁,h₂⟩ := group_index hu hj.2
    exact ⟨.inr j,(hZ j x hx).mpr ⟨by omega,ht⟩⟩

end SuperlinearMcsp.RowClass.Book
