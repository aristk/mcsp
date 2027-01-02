/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Basic

/-!
# Stable sorting certificates with explicit address maps

The original slot index breaks every tie, including ties on blanks.
Two address maps are supplied as functions and checked by the transfer
predicate. No permutation is taken on trust.
-/

noncomputable section

namespace SuperlinearMcsp.Stable

variable {K Z V I : Type*}

def Transfer (a p : K → K) (x y : K → Z) := ∀ j, a (p j) = j ∧ x (p j) = y j

variable {a p : K → K} {x y : K → Z}

theorem Transfer.map (t : Transfer a p x y) (f : Z → V) :
    Transfer a p (f ∘ x) (f ∘ y) :=
  fun j ↦ ⟨(t j).1, congrArg f (t j).2⟩

theorem fields [Nonempty I] {u v : K → I → V} :
    (∀ i, Transfer a p (fun j ↦ u j i) (fun j ↦ v j i)) ↔ Transfer a p u v := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨fun h j ↦ ⟨(h i j).1, funext fun l ↦ (h l j).2⟩,
    fun h l ↦ h.map (fun v ↦ v l)⟩

theorem Transfer.inverse [Finite K] (t : Transfer a p x y) : ∀ i, p (a i) = i := by
  have ha : Function.LeftInverse a p := fun i ↦ (t i).1
  exact ha.rightInverse_of_surjective (Finite.surjective_of_injective ha.injective)

theorem Transfer.back [Finite K] (t : Transfer a p x y) : Transfer p a y x := by
  intro j
  have hx := (t (a j)).2
  rw [t.inverse j] at hx
  exact ⟨t.inverse j, hx.symm⟩

structure Certificate (n : ℕ) (Z : Type*) where
  a : Fin n → Fin n
  p : Fin n → Fin n
  rows : Fin n → Z

variable {n : ℕ} {α : Type*} [LinearOrder α]

def Adjacent (f : Fin n → α) (p : Fin n → Fin n) :=
  ∀ i j : Fin n, i.val + 1 = j.val →
    f i < f j ∨ (f i = f j ∧ p i < p j)

theorem ordered {f : Fin n → α} {σ : Equiv.Perm (Fin n)} :
    Adjacent (f ∘ σ) σ ↔ σ = Tuple.sort f := by
  rw [Tuple.eq_sort_iff']
  cases n with
  | zero =>
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ]
    constructor
    · exact fun h i ↦ Prod.Lex.toLex_lt_toLex.mpr (h i.castSucc i.succ rfl)
    · intro h i j he
      let k : Fin n := ⟨i.val,by omega⟩
      have hi : i = k.castSucc := rfl
      have hj : j = k.succ := Fin.ext he.symm
      rw [hi,hj]
      exact Prod.Lex.toLex_lt_toLex.mp (h k)

def valid (key : Z → α) (x : Fin n → Z) (c : Certificate n Z) :=
  Transfer c.a c.p x c.rows ∧ Adjacent (key ∘ c.rows) c.p

def canonical (key : Z → α) (x : Fin n → Z) : Certificate n Z :=
  let σ := Tuple.sort (key ∘ x)
  ⟨σ.symm, σ, x ∘ σ⟩

theorem valid_iff {key : Z → α} {x : Fin n → Z} {c : Certificate n Z} :
    valid key x c ↔ c = canonical key x := by
  constructor
  · rcases c with ⟨a,p,y⟩
    rintro ⟨ht,hs⟩
    have ha : Function.LeftInverse a p := fun i ↦ (ht i).1
    let σ : Equiv.Perm (Fin n) := ⟨p,a,ha,ht.inverse⟩
    have hy : y = x ∘ σ := funext fun j ↦ (ht j).2.symm
    have he : σ = Tuple.sort (key ∘ x) := by
      apply ordered.mp
      change Adjacent (key ∘ y) p at hs
      rw [hy] at hs
      exact hs
    unfold canonical
    rw [← he, hy]
    rfl
  · rintro rfl
    exact ⟨fun i ↦ ⟨(Tuple.sort (key ∘ x)).symm_apply_apply i,rfl⟩,
      (ordered (f := key ∘ x)).mpr rfl⟩

theorem unique (key : Z → α) (x : Fin n → Z) : ∃! c, valid key x c :=
  ⟨canonical key x, valid_iff.mpr rfl, fun _ h ↦ valid_iff.mp h⟩

/-- Sorting by the claimed destination and comparing every field
gives the exact routing predicate, even on arbitrary address inputs. -/
theorem by_address (a p : Fin n → Fin n) (x y : Fin n → Z) :
    Transfer a p x y ↔ ∀ j,
      (a (Tuple.sort a j), Tuple.sort a j, x (Tuple.sort a j)) = (j,p j,y j) := by
  constructor
  · intro ht
    let σ : Equiv.Perm (Fin n) := ⟨a,p,ht.inverse,fun i ↦ (ht i).1⟩
    have he : Tuple.sort a = σ.symm := Tuple.sort_perm σ
    rw [he]
    exact fun j ↦ Prod.ext (ht j).1 (Prod.ext rfl (ht j).2)
  · intro h j
    obtain ⟨he,hp,hx⟩ := (show a (Tuple.sort a j) = j ∧ Tuple.sort a j = p j ∧
        x (Tuple.sort a j) = y j by simpa only [Prod.mk.injEq] using h j)
    rw [← hp]
    exact ⟨he,hx⟩

end SuperlinearMcsp.Stable
