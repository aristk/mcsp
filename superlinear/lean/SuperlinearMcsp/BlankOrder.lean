/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingColumns
import SuperlinearMcsp.BlankCost

/-!
# All-zero blanks and the same inverse-map scan as in the three-stage sort
-/

noncomputable section

namespace SuperlinearMcsp.BlankOrder

open Finset DirectMatching LookupRows SingleBatch RoutedFields
open scoped Classical

variable {m q b : ℕ} {W L : Type}

/-- The right array supplies one Boolean flag per slot. -/
def flags (t : Places m q) : Padding.Row q ℕ :=
  fun j ↦ if t j = none then ⊤ else ↑(0 : ℕ)

@[simp] theorem flag (t : Places m q) (j : Fin q) : flags t j = ⊤ ↔ t j = none := by
  by_cases h : t j = none <;> simp [flags,h]

/-- An increasing bijection preserves the number of earlier blanks.
The cardinalities occur only in this proof. -/
theorem rank_eq {r t : Places m q} (e : Equiv.Perm (Fin q))
    (hf : ∀ i, r (e i) = none ↔ t i = none)
    (hs : Padding.Blanks (flags t) e) {j : Fin q} (hj : t j = none) :
    rank r (e j) = rank t j := by
  symm
  unfold rank
  apply card_bij (fun i _ ↦ e i)
  · intro i hi
    obtain ⟨hb,hl⟩ := mem_filter.mp hi
    have hu := (mem_blanks t i).mp hb
    exact mem_filter.mpr ⟨(mem_blanks r _).mpr ((hf i).mpr hu),
      lt_of_le_of_ne (hs hl.le ((flag _ _).mpr hu) ((flag _ _).mpr hj)) (e.injective.ne hl.ne)⟩
  · exact fun _ _ _ _ he ↦ e.injective he
  · intro k hk
    obtain ⟨i,rfl⟩ := e.surjective k
    obtain ⟨hb,hl⟩ := mem_filter.mp hk
    have hu := (hf i).mp ((mem_blanks r _).mp hb)
    refine ⟨i,mem_filter.mpr ⟨(mem_blanks t i).mpr hu,?_⟩,rfl⟩
    exact lt_of_not_ge fun h ↦ hl.not_ge (hs h ((flag _ _).mpr hj) ((flag _ _).mpr hu))

theorem words (e : Equiv.Perm (Fin q)) (f g : Fin m → L) (r t : Places m q) :
    (∀ i, word f r (e i) = word g t i) ↔
      Padding.Blanks (flags t) e ∧ ∀ i, (r (e i)).map f = (t i).map g := by
  constructor
  · intro h
    have he (i) (hi : t i = none) : r (e i) = none ∧ rank r (e i) = rank t i := by
      have hh := h i
      cases hu : r (e i) <;> simp [word,hi,hu] at hh ⊢
      exact hh
    constructor
    · intro i j hij hi hj
      rcases hij.eq_or_lt with rfl | hij
      · exact le_rfl
      obtain ⟨_,ei⟩ := he i ((flag _ _).mp hi)
      obtain ⟨hj',ej⟩ := he j ((flag _ _).mp hj)
      by_contra! hji
      have hh := rank_mono hj' hji
      rw [ei,ej] at hh
      exact hh.not_ge (rank_mono ((flag _ _).mp hi) hij).le
    · intro i
      have hh := h i
      cases hx : r (e i) <;> cases hy : t i <;> simp [word,hx,hy] at hh ⊢
      exact hh
  · rintro ⟨hs,h⟩ i
    have hf (j) : r (e j) = none ↔ t j = none := by
      have hh := h j
      cases hx : r (e j) <;> cases hy : t j <;> simp [hx,hy] at hh ⊢
    have hh := h i
    cases hy : t i with
    | none => simp [word,hy,(hf i).mpr hy,rank_eq e hf hs hy]
    | some j =>
      cases hx : r (e i) <;> simp [word,hx,hy] at hh ⊢
      exact hh

variable [Zero W]

def field (pack : Tag m ↪ W) (f : Fin m → Row m W) (r : Places m q) (j : Fin q) :
    Fin 4 → W :=
  match r j with
  | none => 0
  | some i => ![pack (true,(f i).1,(f i).2.1),(f i).2.2.1,(f i).2.2.2.1,(f i).2.2.2.2]

variable (pack : Tag m ↪ W) (live : ∀ x y, pack (true,x,y) ≠ 0)

include live in
theorem fields (f g : Fin m → Row m W) (r t : Places m q) (i j : Fin q) :
    (∀ l, field pack f r i l = field pack g t j l) ↔ (r i).map f = (t j).map g := by
  cases hi : r i <;> cases hj : t j <;>
    simp [field,hi,hj,Fin.forall_fin_succ,Prod.ext_iff,and_assoc,live,Ne.symm (live _ _)]

def checked (p : Collector m q) (b : ℕ) (z : Job m W) (v : Raw m q) :=
  v.1.card ≤ b ∧ Padding.Blanks (flags (p z.s)) v.2.2 ∧
    ∀ l, routed v.2.1 v.2.2
      (fun i ↦ field pack (entryTag z.a z.B) (p v.1) i l)
      (fun j ↦ field pack (requestTag z.d z.C) (p z.s) j l)

/- Each pair of guessed maps gives the same answer, including guesses
that do not describe permutations and subsets with no real entries. -/
include live in
theorem equivalent (small : q < m) (p : Collector m q) (z : Job m W) (v : Raw m q) :
    checked pack p b z v ↔ RoutedFields.checked small pack p b z v := by
  by_cases h : Function.LeftInverse v.2.1 v.2.2
  · let e := Equiv.ofBijective v.2.2 ⟨h.injective,Finite.surjective_of_injective h.injective⟩
    have he : both (v.1,e) = v := by
      refine Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl)
      change e.symm j = v.2.1 j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact (e.symm_apply_apply i).trans (h i).symm
    rw [← he,RoutedFields.checked_iff]
    unfold accepts
    rw [words]
    refine and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ ⟨?_,?_⟩))
    · intro hr j
      exact (fields pack live _ _ _ _ _ _).mp fun l ↦ (hr l j).2
    · intro hr l j
      exact ⟨e.symm_apply_apply j,(fields pack live _ _ _ _ _ _).mpr (hr j) l⟩
  · exact iff_of_false (fun h' ↦ h (fun i ↦ (h'.2.2 0 i).1))
      (fun h' ↦ h (fun i ↦ (h'.2 0 i).1))

/-- In a concrete tag the bit above the two addresses is one, even for
an entry whose two addresses and three payloads are all zero. -/
theorem real_ne_zero {r w : ℕ} (hm : m = 2^r) (hw : 2*(m*m) ≤ 2^w) (ht : r+r < w)
    (x y : Fin m) : MatchingBatch.pack hw (true,x,y) ≠ 0 := by
  intro he
  have hh := congrArg Research.WireBuild.bit (congrFun he ⟨r+r,ht⟩)
  change Research.WireBuild.bit (Research.WireBuild.val
    ((tagIndex m (true,x,y)).val.testBit (r+r))) = false at hh
  rw [Research.WireBuild.right,MatchingBatch.tag_bit hm,ite_eq_right (by omega),
    ite_eq_right (by omega),Nat.sub_self] at hh
  contradiction

theorem concrete {r w : ℕ} (hm : m = 2^r) (hw : 2*(m*m) ≤ 2^w) (ht : r+r < w)
    (small : q < m) (p : Collector m q) (z : Job m (Disagreements.Binary (Fin w))) (v : Raw m q) :
    checked (MatchingBatch.pack hw) p b z v ↔
      RoutedFields.checked small (MatchingBatch.pack hw) p b z v :=
  equivalent _ (real_ne_zero hm hw ht) small p z v

end SuperlinearMcsp.BlankOrder
