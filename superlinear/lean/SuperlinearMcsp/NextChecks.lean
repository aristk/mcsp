/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CompactGuess

/-!
# Neighbor comparisons and the order on a padded row
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {U : Type} {a n : ℕ} {P : Ports U}

theorem Checks.neighbors {p : U → U → Prop}
    (h : Checks (P.pair P) (fun u ↦ p u.1 u.2) a) (n : ℕ) :
    Checks (P.family (Fin n)) (fun v ↦ ∀ i j : Fin n, i.val+1 = j.val → p (v i) (v j))
      (n*(a+1)) := by
  cases n with
  | zero =>
    rw [zero_mul]
    intro m A x _
    convert constant (A := A) true using 1
    funext b
    exact @decide_eq_true _ (Classical.propDecidable _) (fun i ↦ Fin.elim0 i)
  | succ n =>
    have he (i : Fin n) : Checks (P.family (Fin (n+1)))
        (fun v ↦ p (v i.castSucc) (v i.succ)) a := by
      have hf : Prepares (P.family (Fin (n+1))) (P.pair P)
          (fun v ↦ (v i.castSucc,v i.succ)) 0 :=
        Prepares.free (fun hx ↦ ⟨hx _,hx _⟩)
      exact h.free hf
    have hh := Checks.all he
    rw [Fintype.card_fin] at hh
    apply (hh.mono (Nat.mul_le_mul_right _ (Nat.le_succ n))).congr
    intro v
    constructor
    · intro h' i j hij
      let k : Fin n := ⟨i.val,by omega⟩
      have h₁ : k.castSucc = i := rfl
      have h₂ : k.succ = j := Fin.ext hij
      simpa only [h₁,h₂] using h' k
    · exact fun h' i ↦ h' _ _ rfl

variable [LinearOrder U]

theorem top_le_iff (d : U) (x y : WithTop U) :
    x ≤ y ↔ blank y = true ∨ (blank x = false ∧ x.untopD d ≤ y.untopD d) := by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe <;>
    simp [blank]

theorem Checks.marked_le (h : Checks (P.pair P) (fun u ↦ u.1 ≤ u.2) a) (d : U) :
    Checks ((P.marked d).pair (P.marked d)) (fun u ↦ u.1 ≤ u.2) (a+2) := by
  intro n A x hx
  have hh := h (fun b ↦ ((x b).1.untopD d,(x b).2.untopD d)) ⟨hx.1.2,hx.2.2⟩
  have hu := gate (gate hh (ready hx.1.1) (fun q b ↦ q && !b)) (ready hx.2.1) (· || ·)
  convert hu using 1
  funext b
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Function.comp_apply,top_le_iff d]
  exact or_comm.trans (or_congr_left and_comm)

end SuperlinearMcsp.ParityCost
