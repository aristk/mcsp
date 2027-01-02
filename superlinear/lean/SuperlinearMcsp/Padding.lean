/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Stable
import Mathlib.Order.WithBot

/-!
# Uniqueness of both address maps when blanks are interspersed

Real records carry their original indices and occur at most once.
Blanks can occur even between two runs. Their preimages must increase
over the whole output. Only the order of the preimages of blanks is
checked, so real records can move between arbitrary slots.
-/

noncomputable section

namespace SuperlinearMcsp.Padding

open Finset

variable {α : Type*} {n : ℕ}

abbrev Row (n : ℕ) (α : Type*) := Fin n → WithTop α

def Once (x : Row n α) : Prop :=
  ∀ ⦃i j⦄, x i = x j → x i ≠ ⊤ → i = j

def Same (x y : Row n α) : Prop :=
  ∀ t, t ≠ ⊤ → ((∃ i, x i = t) ↔ ∃ j, y j = t)

variable {x y : Row n α}

theorem Once.pre (h : Once x) (p : Equiv.Perm (Fin n)) : Once (x ∘ p) :=
  fun _ _ he hn ↦ p.injective (h he hn)

theorem Same.pre (h : Same x y) (p q : Equiv.Perm (Fin n)) : Same (x ∘ p) (y ∘ q) := by
  intro t ht
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (h t ht).mp ⟨p i,hi⟩
    exact ⟨q.symm j, by simpa using hj⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (h t ht).mpr ⟨q i,hi⟩
    exact ⟨p.symm j, by simpa using hj⟩

variable [LinearOrder α]

theorem Same.count (h : Same x y) (hx : Once x) (hy : Once y) (t : WithTop α) :
    #{i | x i ≤ t} = #{i | y i ≤ t} := by
  by_cases ht : t = ⊤
  · simp [ht]
  have hi {z : Row n α} (hz : Once z) :
      Set.InjOn z (↑(univ.filter fun i ↦ z i ≤ t) : Set (Fin n)) := by
    intro i hi j _ he
    exact hz he (ne_top_of_le_ne_top ht (mem_filter.mp hi).2)
  rw [← card_image_of_injOn (hi hx),← card_image_of_injOn (hi hy)]
  congr 1
  ext u
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩ := (h _ (ne_top_of_le_ne_top ht hi)).mp ⟨i,rfl⟩
    exact ⟨j,hj.trans_le hi,hj⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩ := (h _ (ne_top_of_le_ne_top ht hi)).mpr ⟨i,rfl⟩
    exact ⟨j,hj.trans_le hi,hj⟩

theorem Same.sorted (h : Same x y) (hx : Once x) (hy : Once y)
    (mx : Monotone x) (my : Monotone y) : x = y := by
  funext i
  have cmp (t : WithTop α) : x i ≤ t ↔ y i ≤ t := by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone mx,
      ← Tuple.lt_card_le_iff_apply_le_of_monotone my,h.count hx hy t]
  exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

def Blanks (y : Row n α) (p : Fin n → Fin n) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → y i = ⊤ → y j = ⊤ → p i ≤ p j

def shuffle (x y : Row n α) : Equiv.Perm (Fin n) :=
  (Tuple.sort y).symm.trans (Tuple.sort x)

theorem shuffle_spec (h : Same x y) (hx : Once x) (hy : Once y) :
    x ∘ shuffle x y = y ∧ Blanks y (shuffle x y) := by
  let a := Tuple.sort x
  let b := Tuple.sort y
  have he : x ∘ a = y ∘ b :=
    (h.pre a b).sorted (hx.pre a) (hy.pre b) (Tuple.monotone_sort _) (Tuple.monotone_sort _)
  have he' (i : Fin n) : x (shuffle x y i) = y i :=
    (congrFun he (b.symm i)).trans (congrArg y (b.apply_symm_apply i))
  refine ⟨funext he',?_⟩
  intro i j hij hi hj
  have hle : b.symm i ≤ b.symm j := by
    by_contra! hji
    have hh : b (b.symm j) ≤ b (b.symm i) :=
      Tuple.isStable_sort y hji.le (by simp [b,hi,hj])
    simp only [Equiv.apply_symm_apply] at hh
    exact hji.ne (congrArg b.symm (le_antisymm hh hij))
  exact Tuple.isStable_sort x hle ((he' i).trans (hi.trans (hj.symm.trans (he' j).symm)))

theorem forced (hy : Once y) {p : Equiv.Perm (Fin n)}
    (he : x ∘ p = y) (hb : Blanks y p) : p = shuffle x y := by
  let b := Tuple.sort y
  have hs : b.trans p = Tuple.sort x := by
    rw [Tuple.eq_sort_iff]
    change Monotone ((x ∘ p) ∘ b) ∧ _
    refine ⟨he.symm ▸ Tuple.monotone_sort y,?_⟩
    intro i j hij ht
    change (x ∘ p) (b i) = (x ∘ p) (b j) at ht
    rw [he] at ht
    by_cases hi : y (b i) = ⊤
    · exact hb (Tuple.isStable_sort y hij ht) hi (ht.symm.trans hi)
    · exact (congrArg p (hy ht hi)).le
  unfold shuffle
  rw [← hs]
  exact (by ext i; simp [b])

structure Maps (n : ℕ) where
  a : Fin n → Fin n
  p : Fin n → Fin n

def Links (x y : Row n α) (m : Maps n) : Prop :=
  Stable.Transfer m.a m.p x y ∧ Blanks y m.p

theorem unique (h : Same x y) (hx : Once x) (hy : Once y) :
    ∃! m, Links x y m := by
  obtain ⟨he,hb⟩ := shuffle_spec h hx hy
  let q := shuffle x y
  refine ⟨⟨q.symm,q⟩,⟨fun j ↦ ⟨q.symm_apply_apply j,congrFun he j⟩,hb⟩,?_⟩
  rintro ⟨a,p⟩ ⟨ht,hs⟩
  let e : Equiv.Perm (Fin n) := ⟨p,a,fun j ↦ (ht j).1,ht.inverse⟩
  have hp : e = q := forced hy (funext fun j ↦ (ht j).2) hs
  change Maps.mk e.symm e = Maps.mk q.symm q
  rw [hp]

end SuperlinearMcsp.Padding
