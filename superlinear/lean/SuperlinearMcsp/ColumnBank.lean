/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Dense
import SuperlinearMcsp.ColumnCost

/-!
# Shared lookup and address multiplexers over the full binary basis

The width-r guard selects between the original row address and a permutation
of that address. All columns of the data are produced from the *same* selected
address by one application of the companion paper's multi-output lookup.
-/

namespace SuperlinearMcsp.ColumnBank

open Research.B2 Research.LookupBank DenseMcsp ColumnCost

variable {n h r a b g l u d : ℕ} {A : Set (Table n)}

def vector (X : Fin h → Table n) (x : Fin n → Bool) : Fin h → Bool := fun i ↦ X i x

theorem store_many (hs : Store A u) (X : Fin (a + b) → Table n) (hx : ∀ i, X i ∈ A)
    (room : 2 ^ b ≤ (g + 1) * l) (data : Fin d → Table (a + b)) :
    Store (Set.range (fun j x ↦ data j (vector X x)) ∪ A) (u + bank a b g l d) := by
  have h := lookup_bits hs X hx room data
  rw [Fintype.card_fin] at h
  exact h

theorem flag (hs : Store A u) (J : Fin r → Table n) (hj : ∀ i, J i ∈ A)
    (test : Table r) :
    Store (insert (fun x ↦ test (vector J x)) A) (u + (4 * 2 ^ r + 4)) := by
  have he := store_many (a := r) (b := 0) (g := 0) (l := 1) (d := 1) hs J hj
    (by decide) (fun _ ↦ test)
  refine he.keep ?_ ?_
  · rintro y (rfl | hy)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr hy
  · simp only [bank, pow_zero, pow_one, Nat.zero_add, Nat.one_mul, Nat.mul_one]
    omega

def mux (c x y : Table n) : Table n := fun a ↦ if c a then x a else y a

theorem mux_store (hs : Store A u) {c x y : Table n} (hc : c ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) :
    Store (insert (mux c x y) A) (u + 3) := by
  have hp := hs.gate (fun b v ↦ b && v) hc hx
  have hq := hp.gate (fun b v ↦ !b && v) (Set.mem_insert_of_mem _ hc)
    (Set.mem_insert_of_mem _ hy)
  have he := hq.gate (fun p q ↦ p || q) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _)
  have hm : mux c x y = fun a ↦ (c a && x a) || (!c a && y a) := by
    funext a
    cases hv : c a <;> simp [mux, hv]
  rw [hm]
  refine he.keep ?_ (by omega)
  rintro z (rfl | hz)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))

theorem mux_all (hs : Store A u) {c : Table n} (hc : c ∈ A)
    (x y : Fin h → Table n) (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A) :
    Store (Set.range (fun i ↦ mux c (x i) (y i)) ∪ A) (u + h * 3) := by
  simpa only [Fintype.card_fin] using
    hs.bulk (fun i ↦ mux c (x i) (y i)) 3 (fun i _ _ sub hB ↦
      mux_store hB (sub hc) (sub (hx i)) (sub (hy i)))

def updated (R : Fin h → Table n) (J : Fin r → Table n)
    (π : (Fin h → Bool) → (Fin h → Bool)) (test : Table r) (x : Fin n → Bool) :=
  if test (vector J x) then π (vector R x) else vector R x

theorem selected (hs : Store A u) (R : Fin (a + b) → Table n) (J : Fin r → Table n)
    (hr : ∀ i, R i ∈ A) (hj : ∀ i, J i ∈ A)
    (π : (Fin (a + b) → Bool) → (Fin (a + b) → Bool)) (test : Table r)
    (room : 2 ^ b ≤ (g + 1) * l) (data : Fin d → Table (a + b)) :
    Store (Set.range (fun j x ↦ data j (updated R J π test x)) ∪ A)
      (u + bank a b g l (a + b) + (4 * 2 ^ r + 4) + (a + b) * 3 + bank a b g l d) := by
  let P := fun i x ↦ π (vector R x) i
  let c := fun x ↦ test (vector J x)
  let M := fun i ↦ mux c (P i) (R i)
  have hp := store_many hs R hr room (fun i y ↦ π y i)
  have hf := flag hp J (fun i ↦ Or.inr (hj i)) test
  have hm := mux_all hf (Set.mem_insert _ _) P R
    (fun i ↦ Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
    (fun i ↦ Set.mem_insert_of_mem _ (Or.inr (hr i)))
  have he (x : Fin n → Bool) : updated R J π test x = vector M x := by
    funext i
    unfold updated
    change (if c x then π (vector R x) else vector R x) i = mux c (P i) (R i) x
    cases hv : c x <;> simp [mux, hv, P, vector]
  have ht := store_many hm M (fun i ↦ Or.inl ⟨i, rfl⟩) room data
  simp only [he]
  refine ht.keep ?_ (le_refl _)
  rintro y (hy | hy)
  · exact Or.inl hy
  · exact Or.inr (Or.inr (Set.mem_insert_of_mem _ (Or.inr hy)))

end SuperlinearMcsp.ColumnBank
