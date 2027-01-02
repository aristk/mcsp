/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Filler
import SuperlinearMcsp.Verifier

/-!
# A gate lower bound from unread table bits

Label each original signal by the table coordinate it reads, if any. Computed
signals and the fixed witness have no labels. The cylinder through an all-zero
YES instance must avoid the entire NO set when the counts are separated.
-/

namespace SuperlinearMcsp.Support

open Research.B2 Tables Finset

variable {N n m r : ℕ}

def operand (σ : Fin m → Option (Fin N)) : Wire m → Finset (Fin N)
  | .const _ => ∅
  | .input i => (σ i).toFinset

def used : {m : ℕ} → (Fin m → Option (Fin N)) → Circuit m → Finset (Fin N)
  | _, σ, .output w => operand σ w
  | _, σ, .gate _ a b next =>
    (operand σ a ∪ operand σ b) ∪ used (fun i ↦ Fin.cases none σ i) next

theorem operand_bound (σ : Fin m → Option (Fin N)) (w : Wire m) :
    (operand σ w).card ≤ 1 := by
  cases w with
  | const _ => simp [operand]
  | input i => cases h : σ i <;> simp [operand, h]

theorem used_bound (σ : Fin m → Option (Fin N)) (c : Circuit m) :
    (used σ c).card ≤ 2 * c.cost + 1 := by
  induction c with
  | output w => exact operand_bound σ w
  | gate _ a b next ih =>
    rw [used, Circuit.cost]
    apply (card_union_le ..).trans
    have := (card_union_le (operand σ a) (operand σ b)).trans
      (Nat.add_le_add (operand_bound σ a) (operand_bound σ b))
    have := ih (Fin.cases none σ)
    omega

def Agree (σ : Fin m → Option (Fin N)) (s : Finset (Fin N)) (x y : Fin m → Bool) :=
  ∀ i, (σ i).toFinset ⊆ s → x i = y i

theorem on_wire {σ : Fin m → Option (Fin N)} {x y : Fin m → Bool} {s : Finset (Fin N)}
    (h : Agree σ s x y) (w : Wire m) (hw : operand σ w ⊆ s) :
    w.eval x = w.eval y := by
  cases w with
  | const b => rfl
  | input i => exact h i hw

theorem on_circuit (σ : Fin m → Option (Fin N)) (c : Circuit m)
    (x y : Fin m → Bool) (h : Agree σ (used σ c) x y) :
    c.eval x = c.eval y := by
  induction c with
  | output w => exact on_wire h w (Subset.refl _)
  | gate g a b next ih =>
    rw [used] at h
    have ha := on_wire h a (subset_union_left.trans subset_union_left)
    have hb := on_wire h b (subset_union_right.trans subset_union_left)
    rw [Circuit.eval, Circuit.eval, ha, hb]
    apply ih (Fin.cases none σ)
    intro i hi
    revert hi
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    simp only [Fin.cases_succ]
    exact fun hj ↦ h j (hj.trans subset_union_right)

/-- The first N wires read the table. The remaining r wires read the witness. -/
def source (N r : ℕ) (i : Fin (N + r)) : Option (Fin N) :=
  if hi : i.val < N then some ⟨i.val, hi⟩ else none

def assignment (x : Filler.Bits N) (z : WordRead.Bits) (i : Fin (N + r)) :=
  if hi : i.val < N then x ⟨i.val, hi⟩ else z.getD (i.val - N) false

def multiplicity (N r : ℕ) (c : Circuit (N + r)) (x : Filler.Bits N) :=
  Verifier.count r fun z ↦ c.eval (assignment (r := r) x z)

theorem same_count (c : Circuit (N + r)) (x y : Filler.Bits N)
    (h : ∀ i ∈ used (source N r) c, x i = y i) :
    multiplicity N r c x = multiplicity N r c y := by
  apply congrArg (Verifier.count r)
  funext z
  apply on_circuit (source N r) c
  intro i hi
  by_cases ht : i.val < N
  · have hm := hi (x := ⟨i.val, ht⟩) (by simp [source, ht])
    simpa [assignment, ht] using h _ hm
  · simp [assignment, ht]

def cylinder (s : Finset (Fin N)) (bits : ↥(sᶜ : Finset (Fin N)) → Bool) (i : Fin N) :=
  if h : i ∈ sᶜ then bits ⟨i, h⟩ else false

theorem injective (s : Finset (Fin N)) : Function.Injective (cylinder s) := by
  intro x y he
  funext i
  have := congrFun he i.val
  simpa only [cylinder, dite_eq_left i.property] using this

/-- It suffices that every table of the same count as the all-zero table
has cost at most b. Both strict separation and disjoint residues imply it. -/
theorem counted (idx : Fin N ≃ Filler.Bits n) (c : Circuit (N + r)) (b : ℕ)
    (sep : ∀ x : Table n, multiplicity N r c (fun i ↦ x (idx i)) =
      multiplicity N r c (fun _ ↦ false) → MCSP x b) :
    2 ^ (N - (used (source N r) c).card) ≤ (smallTables n b).card := by
  classical
  let s := used (source N r) c
  let domain := (univ : Finset (↥(sᶜ : Finset (Fin N)) → Bool))
  let lift := fun x ↦ (fun j ↦ cylinder s x (idx.symm j))
  have card : domain.card = 2 ^ (N - s.card) := by
    simp [domain]
  change 2 ^ (N - s.card) ≤ _
  rw [← card]
  apply card_le_card_of_injOn lift
  · intro x _
    refine mem_filter.mpr ⟨mem_univ _, sep _ (same_count c _ _ ?_)⟩
    intro i hi
    have his : i ∈ s := hi
    simp [lift, cylinder, his]
  · intro x _ y _ he
    apply injective s
    funext i
    simpa [lift] using congrFun he (idx i)

theorem input_bound (idx : Fin N ≃ Filler.Bits n) (c : Circuit (N + r)) (b : ℕ)
    (sep : ∀ x : Table n, multiplicity N r c (fun i ↦ x (idx i)) =
      multiplicity N r c (fun _ ↦ false) → MCSP x b)
    (hn : 0 < n) (hl : n + 2 ≤ b) (h₀ : 7 ≤ b) (hcap : b * n ≤ 2 ^ n) :
    N ≤ 2 * c.cost + 1 + (n + 8) * b := by
  have he := (counted idx c b sep).trans (count_le n b hn hl h₀ hcap)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  rw [Nat.add_mul, Nat.mul_comm n]
  have := used_bound (source N r) c
  omega

end SuperlinearMcsp.Support
