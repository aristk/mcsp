/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortLog
import SuperlinearMcsp.Subcalls

/-!
# Exact routing from the sorting certificate on three word fields

Payloads are carried with their records. For the linear order used in
the proof, the third comparison never affects the sorted answer, since
the second field is the original position.
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open ShiftLeg Router Padding Subcalls
open scoped Classical

variable {n ℓ s t : ℕ}

abbrev Triple (n : ℕ) := Fin n ×ₗ (Fin n ×ₗ Fin n)
abbrev Request (n : ℕ) := Call (Fin n) (Fin n)

def triple (a i x : Fin n) : Triple n := toLex (a,toLex (i,x))
def before (c : Request n) : Fin n → Triple n := fun i ↦ triple (c.a i) i (c.x i)
def after (c : Request n) : Fin n → Triple n := fun i ↦ triple i (c.p i) (c.y i)

theorem before_inj (c : Request n) : Function.Injective (before c) :=
  fun _ _ h ↦ congrArg (fun z : Triple n ↦ (ofLex (ofLex z).2).1) h

theorem before_sort (c : Request n) : Tuple.sort (before c) = Tuple.sort c.a := by
  symm
  have hm : StrictMono (before c ∘ Tuple.sort c.a) := by
    intro i j hij
    have hu := (Tuple.eq_sort_iff' (σ := Tuple.sort c.a) (f := c.a)).mp rfl hij
    have he : toLex (c.a (Tuple.sort c.a i),Tuple.sort c.a i) <
        toLex (c.a (Tuple.sort c.a j),Tuple.sort c.a j) := hu
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases Prod.Lex.toLex_lt_toLex.mp he with h|⟨h,h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,Prod.Lex.toLex_lt_toLex.mpr (Or.inl h')⟩
  exact Tuple.eq_sort_iff.mpr ⟨hm.monotone,fun _ _ _ h ↦ ((before_inj c) h).le⟩

theorem sorted_route (c : Request n) :
    after c = before c ∘ Tuple.sort (before c) ↔ Good c := by
  rw [before_sort, funext_iff, Good, Stable.by_address]
  exact forall_congr' fun _ ↦ eq_comm

def routed (e : Slots ℓ s t) (c : Request (2^ℓ*s))
    (w : Witness ℓ s t (Triple (2^ℓ*s))) := Checks e (before c) (after c) w

theorem route_sum (R : Type*) [Semiring R] (e : Slots ℓ s t) (c : Request (2^ℓ*s))
    (hsize : 2^ℓ * 2^ℓ ≤ s) (ht : 2*s / 2^ℓ ≤ t) :
    (∑ w, if routed e c w then (1 : R) else 0) = if Good c then 1 else 0 := by
  unfold routed
  exact (check_sum R e (before_inj c) (after c) hsize ht).trans (if_congr (sorted_route c) rfl rfl)

end SuperlinearMcsp.ThreeStage
