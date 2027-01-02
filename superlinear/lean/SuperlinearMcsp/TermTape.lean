/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.TermBudget

/-!
# Exactly one binary choice per pair, with a fixed tape length for the entire iteration
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

/-- Each new term is the old term and a fixed number of fresh decisions.
The length is paid for by the decrease in the number of positions. -/
def Extends (Y : Type) (m : ℕ) (X : Type) (n : ℕ) : Prop :=
  ∃ l : ℕ, l + m ≤ n ∧ Nonempty (Y ≃ X × (Fin l → Bool))

namespace Extends

variable {X Y Z : Type} {m n k : ℕ}

theorem same (X : Type) (h : m ≤ n) : Extends X m X n :=
  ⟨0, by omega, ⟨⟨fun x ↦ (x, Fin.elim0), Prod.fst, fun _ ↦ rfl, by
    rintro ⟨x, b⟩
    exact Prod.ext rfl (funext fun i ↦ Fin.elim0 i)⟩⟩⟩

theorem refl (X : Type) (m : ℕ) : Extends X m X m := same X le_rfl

/-- Append the new decisions after those of the previous rounds. -/
def append (r s : ℕ) : ((Fin r → Bool) × (Fin s → Bool)) ≃ (Fin (r + s) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin r) (Fin s) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

theorem trans (h : Extends Z k Y m) (g : Extends Y m X n) : Extends Z k X n := by
  obtain ⟨s, hs, ⟨e⟩⟩ := h
  obtain ⟨r, hr, ⟨f⟩⟩ := g
  refine ⟨r + s, by omega, ⟨?_⟩⟩
  exact e.trans ((Equiv.prodCongr f (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl X) (append r s))))

theorem from_unit (h : Extends Y m Unit n) :
    ∃ l : ℕ, l + m ≤ n ∧ Nonempty (Y ≃ (Fin l → Bool)) := by
  obtain ⟨l, hl, ⟨e⟩⟩ := h
  exact ⟨l, hl, ⟨e.trans ⟨Prod.snd, fun v ↦ ((), v), fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩

theorem credit_le [Fintype X] [Fintype Y] (h : Extends Y m X n) :
    Fintype.card Y * 2 ^ m ≤ Fintype.card X * 2 ^ n := by
  obtain ⟨l, hl, ⟨e⟩⟩ := h
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)

end Extends

variable {V E R : Type} {p q n g t d : ℕ} [Fintype V] [Fintype E]
variable (A : Family R V E p d)

theorem grouped_tape {h : p = q + samples n} (C : ∀ l, (A.graph l).Paint h)
    (u : q = g + t) (hd : 2^t = d) (v : ℕ) (he : 2 ∣ d)
    (S : A.Term → Decisions g d V → Factor g (nextDegree d) V R) (hd₀ : 4 ≤ d)
    (hs : 2^n = 2*d) :
    Extends (A.grouped C u hd v he S).Term (A.grouped C u hd v he S).positions
      A.Term A.positions := by
  have hp : A.positions = Fintype.card (Group g V) * groupFactor d := by
    rw [positions,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      h,u,samples,pow_add,pow_add (2:ℕ) g,pow_add (2:ℕ) 1,pow_add (2:ℕ) n,hd,hs,groupFactor_eq]
    ring
  let I := PairKey (Group g V) d
  refine ⟨Fintype.card I, ?_, ⟨Equiv.prodCongr (Equiv.refl A.Term)
    (Equiv.arrowCongr (Fintype.equivFin I) (Equiv.refl Bool))⟩⟩
  rw [hp]
  change Fintype.card I + Fintype.card (Group g V) ≤ _
  simpa only [I, PairKey, Nat.mul_add, Nat.mul_one, Fintype.card_prod] using
    Nat.mul_le_mul_left (Fintype.card (Group g V)) (pairs_le d hd₀)

end SuperlinearMcsp.RegularNetwork.Family
