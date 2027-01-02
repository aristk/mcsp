/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Coarea

/-!
# Weighted paths and the operation of prepending one edge

The test functions pay arbitrary amounts for the first vertex, last vertex
and each occurrence of an edge. Equality for every such test specifies all
marginals and all edge loads, including those of length-zero paths.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

variable {V E I : Type*} {g : Graph V E}

inductive Walk (g : Graph V E) : V → V → List E → Prop
  | nil (i : V) : Walk g i i []
  | cons {j : V} {l : List E} (e : E) (p : Walk g (g.dst e) j l) :
      Walk g (g.src e) j (e :: l)

structure Path (g : Graph V E) where
  first : V
  last : V
  edges : List E
  chain : Walk g first last edges

def stay (g : Graph V E) (i : V) : Path g := ⟨i, i, [], .nil i⟩

def prepend (e : E) (p : Path g) (h : p.first = g.dst e) : Path g :=
  ⟨g.src e, p.last, e :: p.edges, .cons e (h ▸ p.chain)⟩

def value (x y : V → ℝ) (z : E → ℝ) (p : Path g) : ℝ :=
  x p.first + y p.last + (p.edges.map z).sum

theorem value_prepend (x y : V → ℝ) (z : E → ℝ) (e : E) (p : Path g)
    (h : p.first = g.dst e) :
    value x y z (prepend e p h) =
      value x y z p + (x (g.src e) - x (g.dst e) + z e) := by
  simp only [value, prepend, List.map_cons, List.sum_cons, h]
  ring

structure Routes (g : Graph V E) (I : Type*) where
  path : I → Path g
  amount : I → ℝ
  nonneg : ∀ i, 0 ≤ amount i

def extend (P : Routes g I) (e : E) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Routes g (I × Bool) where
  path s :=
    if s.2 then
      if h : (P.path s.1).first = g.dst e then prepend e (P.path s.1) h else P.path s.1
    else P.path s.1
  amount s :=
    let q := if (P.path s.1).first = g.dst e then t else 0
    P.amount s.1 * (if s.2 then q else 1 - q)
  nonneg s := by
    refine mul_nonneg (P.nonneg _) ?_
    split_ifs <;> linarith

def adjust (g : Graph V E) (e : E) (t : ℝ) (x : V → ℝ) (z : E → ℝ) (i : V) :=
  x i + if i = g.dst e then t * (x (g.src e) - x (g.dst e) + z e) else 0

def charge (P : Routes g I) (x y : V → ℝ) (z : E → ℝ) (i : I) :=
  P.amount i * value x y z (P.path i)

theorem split_charge (P : Routes g I) (e : E) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (x y : V → ℝ) (z : E → ℝ) (i : I) :
    (∑ b : Bool, charge (extend P e ht hu) x y z (i, b)) =
      charge P (adjust g e t x z) y z i := by
  rw [Fintype.sum_bool]
  by_cases he : (P.path i).first = g.dst e
  · simp only [charge, extend, he, dite_true, Bool.false_eq_true, ite_false, ite_true]
    rw [value_prepend]
    simp only [value, adjust, he, ite_true]
    ring
  · simp [charge, extend, he, value, adjust]

variable [Fintype I]

def fees (P : Routes g I) (x y : V → ℝ) (z : E → ℝ) := ∑ i, charge P x y z i

theorem fees_extend (P : Routes g I) (e : E) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (x y : V → ℝ) (z : E → ℝ) :
    fees (extend P e ht hu) x y z = fees P (adjust g e t x z) y z := by
  unfold fees
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ ↦ split_charge P e ht hu x y z i

variable [Fintype V] [Fintype E]

def Supplies (P : Routes g I) (a b : V → ℝ) (w : E → ℝ) :=
  ∀ (x y : V → ℝ) (z : E → ℝ), fees P x y z =
    (∑ i, a i * x i) + (∑ i, b i * y i) + ∑ e, w e * z e

def unitPaths (g : Graph V E) (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) : Routes g V :=
  ⟨stay g, a, ha⟩

omit [Fintype I] in
theorem stationary_routes (g : Graph V E) (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Supplies (unitPaths g a ha) a a (fun _ ↦ 0) := by
  intro x y z
  simp [fees, charge, value, unitPaths, stay, mul_add, sum_add_distrib]

def erase (w : E → ℝ) (e : E) (j : E) := if j = e then 0 else w j

def advance (g : Graph V E) (a : V → ℝ) (w : E → ℝ) (e : E) (i : V) :=
  a i - (if i = g.src e then w e else 0) + (if i = g.dst e then w e else 0)

omit [Fintype V] in
theorem erase_sum (w z : E → ℝ) (e : E) :
    (∑ j, erase w e j * z j) = (∑ j, w j * z j) - w e * z e := by
  have he (j : E) : erase w e j * z j = w j * z j - if j = e then w j * z j else 0 := by
    by_cases h : j = e <;> simp [h, erase]
  simp only [he, sum_sub_distrib]
  simp

omit [Fintype E] in
theorem advance_sum (g : Graph V E) (a x : V → ℝ) (w : E → ℝ) (e : E) :
    (∑ i, advance g a w e i * x i) =
      (∑ i, a i * x i) - w e * x (g.src e) + w e * x (g.dst e) := by
  simp [advance, add_mul, sub_mul, ite_mul, sum_add_distrib, sum_sub_distrib]

theorem supplies_extend {P : Routes g I} {a b : V → ℝ} {w : E → ℝ} {e : E}
    (hs : Supplies P (advance g a w e) b (erase w e))
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (he : advance g a w e (g.dst e) * t = w e) :
    Supplies (extend P e ht hu) a b w := by
  intro x y z
  rw [fees_extend, hs]
  have hadj (u : V → ℝ) :
      (∑ i, u i * adjust g e t x z i) = (∑ i, u i * x i) +
        u (g.dst e) * t * (x (g.src e) - x (g.dst e) + z e) := by
    simp [adjust, mul_add, mul_ite, sum_add_distrib, mul_assoc]
  rw [hadj, advance_sum, erase_sum, he]
  ring

end SuperlinearMcsp.Flow
