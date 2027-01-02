/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Dense

/-!
# A common filler for every gap completion

The free pair is presented to the restricted circuit as x followed by y.
Its specialization writes y, the filler, x and the zero suffix into the table.
The filler is chosen using only the upper bound on the number of small tables.
-/

namespace SuperlinearMcsp.Filler

open Research.B2 Tables Finset
open scoped Classical

abbrev Bits (n : ℕ) := Fin n → Bool

variable {N n F T : ℕ}

theorem size (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

noncomputable def index (n : ℕ) : Fin (2 ^ n) ≃ Bits n :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, size])

/-- The suffix uses constant zero. All other positions are wires or fixed bits. -/
def pin (T : ℕ) (f : Bits F) (i : Fin N) : Wire (T + T) :=
  if hy : i.val < T then .input ⟨T + i.val, by omega⟩
  else if hf : i.val < T + F then .const (f ⟨i.val - T, by omega⟩)
  else if hx : i.val < T + F + T then .input ⟨i.val - (T + F), by omega⟩
  else .const false

def table (idx : Fin N ≃ Bits n) (T : ℕ) (f : Bits F) (x : Bits (T + T)) : Table n :=
  fun i ↦ (pin T f (idx.symm i)).eval x

theorem at_pos (idx : Fin N ≃ Bits n) (T : ℕ) (f : Bits F) (x : Bits (T + T)) (i : Fin N) :
    table idx T f x (idx i) = (pin T f i).eval x := by simp [table]

variable (idx : Fin N ≃ Bits n) (room : T + F + T ≤ N)
include room

theorem at_right (f : Bits F) (x : Bits (T + T)) (i : Fin T) :
    table idx T f x (idx ⟨i.val, by omega⟩) = x ⟨T + i.val, by omega⟩ := by
  rw [at_pos]
  simp [pin, i.isLt, Wire.eval]

theorem at_filler (f : Bits F) (x : Bits (T + T)) (i : Fin F) :
    table idx T f x (idx ⟨T + i.val, by omega⟩) = f i := by
  rw [at_pos]
  simp [pin, i.isLt, Wire.eval]

theorem at_left (f : Bits F) (x : Bits (T + T)) (i : Fin T) :
    table idx T f x (idx ⟨T + F + i.val, by omega⟩) = x ⟨i.val, by omega⟩ := by
  rw [at_pos]
  have hi : ¬ T + F + i.val < T := by omega
  simp [pin, hi, i.isLt, Wire.eval]

theorem injective : Function.Injective
    (fun z : Bits F × Bits (T + T) ↦ table idx T z.1 z.2) := by
  rintro ⟨f, x⟩ ⟨g, y⟩ (he : table idx T f x = table idx T g y)
  apply Prod.ext
  · funext i
    exact (at_filler idx room f x i).symm.trans
      ((congrFun he _).trans (at_filler idx room g y i))
  · funext i
    by_cases h : i.val < T
    · exact (at_left idx room f x ⟨i.val, h⟩).symm.trans
        ((congrFun he _).trans (at_left idx room g y ⟨i.val, h⟩))
    · let j : Fin T := ⟨i.val - T, by omega⟩
      have eq : (⟨T + j.val, by omega⟩ : Fin (T + T)) = i := by
        ext
        dsimp [j]
        omega
      have hxy := (at_right idx room f x j).symm.trans
        ((congrFun he _).trans (at_right idx room g y j))
      rw [eq] at hxy
      exact hxy

omit room in
theorem suffix (f : Bits F) (x : Bits (T + T)) (i : Fin N) (hi : T + F + T ≤ i.val) :
    table idx T f x (idx i) = false := by
  rw [at_pos]
  simp [pin, show ¬ i.val < T by omega, show ¬ i.val < T + F by omega,
    show ¬ i.val < T + F + T by omega, Wire.eval]

/-- Maximal relation independent of the completion in the gap. -/
noncomputable def allowed (T b : ℕ) (f : Bits F) : Finset (Bits (T + T)) :=
  univ.filter fun x ↦ MCSP (table idx T f x) b

theorem total (b : ℕ) : (∑ f : Bits F, (allowed idx T b f).card) ≤
    (smallTables n b).card := by
  let code := fun z : Bits F × Bits (T + T) ↦ table idx T z.1 z.2
  let both := (univ ×ˢ univ).filter fun z ↦ MCSP (code z) b
  have he : both.card = ∑ f : Bits F, (allowed idx T b f).card := by
    simp only [both, card_filter, sum_product, allowed, code]
  rw [← he]
  apply card_le_card_of_injOn code
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  · exact (injective idx room).injOn

theorem choose {b L : ℕ} (h : (smallTables n b).card ≤ 2 ^ F * L) :
    ∃ f : Bits F, (allowed idx T b f).card ≤ L := by
  by_contra! hbad
  have hlt : (∑ _f : Bits F, L) < ∑ f : Bits F, (allowed idx T b f).card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun f _ ↦ hbad f)
  rw [sum_const, card_univ, size, smul_eq_mul] at hlt
  exact hlt.not_ge ((total idx room b).trans h)

theorem choose_counted {b ℓ : ℕ} (hn : 0 < n) (hl : n + 2 ≤ b) (h₀ : 7 ≤ b)
    (hcap : b * n ≤ 2 ^ n) (hvol : b * n + 8 * b ≤ F + ℓ) :
    ∃ f : Bits F, (allowed idx T b f).card ≤ 2 ^ ℓ := by
  apply choose idx room
  rw [← pow_add]
  exact (count_le n b hn hl h₀ hcap).trans (Nat.pow_le_pow_right (by decide) hvol)

omit room

theorem restrict_eval (T : ℕ) (f : Bits F) (outer : Circuit N) (x : Bits (T + T)) :
    (outer.specialize (pin T f)).eval x =
      outer.eval (fun i ↦ table idx T f x (idx i)) := by
  rw [Circuit.eval_specialize]
  simp only [at_pos]

def Permuted (k w : ℕ) (x : Bits (k * w + k * w)) :=
  ∃ π : Equiv.Perm (Fin k), ∀ i j,
    x ((finProdFinEquiv (i, j)).castAdd (k * w)) =
      x (Fin.natAdd (k * w) (finProdFinEquiv (π i, j)))

/-- The inner upper bound needed from the address-redirection construction. -/
def LowOnPermutations (k w F a : ℕ) :=
  ∀ (f : Bits F) (x : Bits (k * w + k * w)),
    Permuted k w x → MCSP (table idx (k * w) f x) a

/-- One filler works for all permissible deterministic completions at once.
The only input about positive examples is the inner-circuit upper bound. -/
theorem projection {k w a b ℓ : ℕ} (hroom : k * w + F + k * w ≤ N)
    (hn : 0 < n) (hl : n + 2 ≤ b) (h₀ : 7 ≤ b)
    (hcap : b * n ≤ 2 ^ n) (hvol : b * n + 8 * b ≤ F + ℓ)
    (hlow : LowOnPermutations idx k w F a) :
    ∃ f : Bits F, (allowed idx (k * w) b f).card ≤ 2 ^ ℓ ∧
      ∀ outer : Circuit N, SolvesGap idx outer a b →
        ∃ R : Circuit (k * w + k * w), R.cost ≤ outer.cost ∧
          (∀ x, Permuted k w x → R.eval x = true) ∧
          (univ.filter fun x ↦ R.eval x = true) ⊆ allowed idx (k * w) b f := by
  obtain ⟨f, hf⟩ := choose_counted idx hroom hn hl h₀ hcap hvol
  refine ⟨f, hf, ?_⟩
  intro outer ho
  refine ⟨outer.specialize (pin (k * w) f), restrict_cost outer _, ?_, ?_⟩
  · intro x hx
    rw [restrict_eval idx]
    exact (ho _).1 (hlow _ _ hx)
  · intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, (ho _).2 ?_⟩
    rw [← restrict_eval idx]
    exact (mem_filter.mp hx).2

end SuperlinearMcsp.Filler
