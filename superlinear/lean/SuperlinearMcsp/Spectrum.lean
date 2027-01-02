/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SmallPrime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Interpolation on the acceptance counts of a verifier

Only the numbers of distinct counts on the two mandatory slices matter. The
interpolant is written in nested form, so each node has just one occurrence of
the count variable and just one recursive call. Sample collisions within a
slice are harmless. A common prime is chosen for two different lengths.
-/

namespace SuperlinearMcsp.Spectrum

section Interpolation

variable {F : Type} [Field F]

inductive Formula (F : Type) where
  | zero
  | node (anchor value : F) (rest : Formula F)

def Formula.eval (x : F) : Formula F → F
  | .zero => 0
  | .node a b t => b + (x - a) * t.eval x

def Formula.calls : Formula F → ℕ
  | .zero => 0
  | .node _ _ t => 1 + t.calls

def Functional (data : List (F × F)) : Prop :=
  ∀ x y z, (x, y) ∈ data → (x, z) ∈ data → y = z

def reduce (a b : F) (q : F × F) : F × F := (q.1, (q.2 - b) / (q.1 - a))

theorem reduce_functional {data : List (F × F)} (h : Functional data) (a b : F) :
    Functional (data.map (reduce a b)) := by
  intro x y z hy hz
  obtain ⟨⟨u, v⟩, huv, he⟩ := List.mem_map.mp hy
  obtain ⟨⟨s, t⟩, hst, hf⟩ := List.mem_map.mp hz
  simp only [reduce, Prod.mk.injEq] at he hf
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := hf
  rw [h _ _ _ huv hst]

theorem interpolate (data : List (F × F)) (h : Functional data) :
    ∃ t : Formula F, t.calls = data.length ∧
      ∀ x y, (x, y) ∈ data → t.eval x = y := by
  suffices ∀ n : ℕ, ∀ qs : List (F × F), qs.length = n → Functional qs →
      ∃ t : Formula F, t.calls = qs.length ∧ ∀ x y, (x, y) ∈ qs → t.eval x = y from
    this _ _ rfl h
  intro n
  induction n with
  | zero =>
    intro qs hn _
    have := List.eq_nil_of_length_eq_zero hn
    subst qs
    exact ⟨.zero, rfl, by simp⟩
  | succ n ih =>
    rintro (_ | ⟨⟨a, b⟩, qs⟩) hn h
    · simp at hn
    · have hlen : qs.length = n := by simpa using hn
      have hq : Functional qs := fun x y z hy hz ↦
        h x y z (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hz)
      obtain ⟨t, hl, ht⟩ := ih (qs.map (reduce a b)) (by simp [hlen]) (reduce_functional hq a b)
      refine ⟨.node a b t, by simp [Formula.calls, hl, Nat.add_comm], ?_⟩
      intro x y hxy
      rw [Formula.eval]
      by_cases he : x = a
      · subst x
        rw [h a y b hxy List.mem_cons_self]
        simp
      · have hm : (x, y) ∈ qs := (List.mem_cons.mp hxy).resolve_left (by simp [he])
        have hx := ht x ((y - b) / (x - a))
          (List.mem_map.mpr ⟨(x, y), hm, rfl⟩)
        rw [hx, mul_div_cancel₀ _ (sub_ne_zero.mpr he), add_sub_cancel]

end Interpolation

/-- Counts on the two mandatory slices. The two sets may interleave. -/
structure Samples where
  yes : Finset ℕ
  no : Finset ℕ

def Samples.Bounded (s : Samples) (r : ℕ) := ∀ t ∈ s.yes ∪ s.no, t ≤ 2 ^ r

/-- Absolute difference in the natural numbers. -/
def gap (y z : ℕ) := y - z + (z - y)

def Samples.diff (s : Samples) := ∏ y ∈ s.yes, ∏ z ∈ s.no, gap y z

def Samples.size (s : Samples) := s.yes.card + s.no.card

theorem positive {s : Samples} (hs : Disjoint s.yes s.no) : 0 < s.diff := by
  apply Finset.prod_pos
  intro y hy
  apply Finset.prod_pos
  intro z hz
  have hn : y ≠ z := fun e ↦ Finset.disjoint_left.mp hs hy (e.symm ▸ hz)
  unfold gap
  omega

theorem diff_bound {s : Samples} {r : ℕ} (h : s.Bounded r) :
    s.diff ≤ 2 ^ (r * s.no.card * s.yes.card) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  apply Finset.prod_le_pow_card
  intro y hy
  apply Finset.prod_le_pow_card
  intro z hz
  have hy' := h y (Finset.mem_union.mpr (Or.inl hy))
  have hz' := h z (Finset.mem_union.mpr (Or.inr hz))
  unfold gap
  omega

theorem separated {s : Samples} {p : ℕ} (hp : ¬ p ∣ s.diff)
    {y z : ℕ} (hy : y ∈ s.yes) (hz : z ∈ s.no) : (y : ZMod p) ≠ z := by
  intro he
  have hd : p ∣ gap y z := by
    rcases le_total z y with h | h
    · rw [gap, Nat.sub_eq_zero_of_le h, Nat.add_zero]
      exact (Nat.modEq_iff_dvd' h).mp ((ZMod.natCast_eq_natCast_iff z y p).mp he.symm)
    · rw [gap, Nat.sub_eq_zero_of_le h, Nat.zero_add]
      exact (Nat.modEq_iff_dvd' h).mp ((ZMod.natCast_eq_natCast_iff y z p).mp he)
  exact hp (hd.trans ((Finset.dvd_prod_of_mem (gap y) hz).trans
    (Finset.dvd_prod_of_mem (fun u ↦ ∏ t ∈ s.no, gap u t) hy)))

def Represents {p : ℕ} [Fact p.Prime] (s : Samples) (t : Formula (ZMod p)) :=
  t.calls = s.size ∧
    (∀ y ∈ s.yes, t.eval (y : ZMod p) = 1) ∧ (∀ z ∈ s.no, t.eval (z : ZMod p) = 0)

theorem normalize {s : Samples} {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ s.diff) : ∃ t : Formula (ZMod p), Represents s t := by
  let data : List (ZMod p × ZMod p) :=
    s.yes.toList.map (fun (y : ℕ) ↦ ((y : ZMod p), (1 : ZMod p))) ++
      s.no.toList.map (fun (z : ℕ) ↦ ((z : ZMod p), (0 : ZMod p)))
  have mem (x a : ZMod p) : (x, a) ∈ data ↔
      (∃ y ∈ s.yes, (y : ZMod p) = x ∧ 1 = a) ∨ (∃ z ∈ s.no, (z : ZMod p) = x ∧ 0 = a) := by
    simp only [data, List.mem_append, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  have hf : Functional data := by
    intro x u v hu hv
    rcases (mem x u).mp hu with ⟨y, hy, hx, rfl⟩ | ⟨z, hz, hx, rfl⟩ <;>
      rcases (mem x v).mp hv with ⟨w, hw, hx', rfl⟩ | ⟨w, hw, hx', rfl⟩
    · rfl
    · exact (separated hp hy hw (hx.trans hx'.symm)).elim
    · exact (separated hp hw hz (hx'.trans hx.symm)).elim
    · rfl
  obtain ⟨t, ht, he⟩ := interpolate data hf
  exact ⟨t, by simpa [data, Samples.size] using ht,
    fun y hy ↦ he _ _ ((mem _ _).mpr (.inl ⟨y, hy, rfl, rfl⟩)),
    fun z hz ↦ he _ _ ((mem _ _).mpr (.inr ⟨z, hz, rfl, rfl⟩))⟩

/-- A common field suffices for the routing templates of the earlier length
and the actual transfer test of the later length. -/
theorem simultaneous {s₀ s : Samples} {r₀ r a : ℕ}
    (ho₀ : Disjoint s₀.yes s₀.no) (ho : Disjoint s.yes s.no)
    (hy₀ : s₀.Bounded r₀) (hy : s.Bounded r)
    (hsize : r₀ * s₀.no.card * s₀.yes.card + r * s.no.card * s.yes.card ≤ 2 ^ a) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, p ≤ 2 ^ (2 * a + 5) ∧
      (∃ t₀ : Formula (ZMod p), @Represents p hp s₀ t₀) ∧
      (∃ t : Formula (ZMod p), @Represents p hp s t) := by
  have hd : s₀.diff * s.diff ≤ 2 ^ (2 ^ a) := by
    refine (Nat.mul_le_mul (diff_bound hy₀) (diff_bound hy)).trans ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hsize
  obtain ⟨p, hp, hb, hn⟩ := SmallPrime.avoiding
    (Nat.mul_pos (positive ho₀) (positive ho)) hd
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p, inferInstance, hb, normalize (fun h ↦ hn (dvd_mul_of_dvd_left h _)),
    normalize (fun h ↦ hn (dvd_mul_of_dvd_right h _))⟩

end SuperlinearMcsp.Spectrum
