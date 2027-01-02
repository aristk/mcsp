/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BinaryRelation
import SuperlinearMcsp.QueryCost

/-!
# A gate-level implementation of the few-error predicate

Every call is an ordinary binary circuit on the joined pair. The cost
is explicit even when the word encoder is supplied with a nonoptimal
gate bound. Every copy can share all the original inputs.
-/

noncomputable section

namespace SuperlinearMcsp.Wires

open Research.B2 Research.WireBuild Splice Records Disagreements
open scoped Classical

variable {m n a : ℕ} {A : Set (Table n)} {z : Env n → Pair (Fin m)}

theorem PairCost.call (h : PairCost A z a) (R : Circuit (m+m)) :
    Build A (fun x ↦ R.eval (BinaryRelation.join (z x))) (a + (a + R.cost)) := by
  apply h.l.use
  intro B hB hl
  apply (h.r.more hB).use
  intro C hC hr
  apply copy_circuit R (fun x ↦ BinaryRelation.join (z x))
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [BinaryRelation.join_fst]
    exact hC (hl j)
  · simp only [BinaryRelation.join_snd]
    exact hr j

def queryBudget (k m a S : ℕ) := 730 * (2 * (k * a + m * 3) + S + 1)

variable {K W : Type} [Fintype K] {addr : K ↪ Binary W} {code : Code (Binary W) W}
  {u : Env n → Base (Fin m) K} {t : Env n → Lists (Fin m)}

theorem Available.check (h : Available A addr u) (ht : Supplied A t) (hc : Encoder code a)
    (e : Fin m ≃ K × W) (τ : Fin 48 → Equiv.Perm W) (R : Circuit (m+m)) :
    Build A (fun x ↦ decide (Accepts (BinaryRelation.pairs R) e addr τ code (u x) (t x)))
      (queryBudget (Fintype.card K) m a R.cost) := by
  let f (i : Visit) (x : Env n) := R.eval (BinaryRelation.join (visits e addr τ code (u x) (t x) i))
  have hh := all_gates f (fun i ↦ (h.query (e := e) (τ := τ) ht hc i).call R)
  have he : (fun x ↦ decide (∀ i, f i x = true)) =
      (fun x ↦ decide (Accepts (BinaryRelation.pairs R) e addr τ code (u x) (t x))) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← visits_iff, BinaryRelation.mem_pairs, f]
  rw [he, visit_count, Fintype.card_fin] at hh
  exact Build_mono hh (by unfold queryBudget; omega)

theorem queryBudget_le {k w S C : ℕ} (h : a ≤ C * w) (hpos : 1 ≤ k*w) :
    queryBudget k (k*w) a S ≤ 730 * (2*C + 7) * (S + k*w) := by
  have hh : k*a ≤ C*(k*w) := (Nat.mul_le_mul_left k h).trans_eq (by ring)
  unfold queryBudget
  rw [mul_assoc 730, mul_add (2*C+7), add_mul (2*C) 7 (k*w), mul_assoc 2 C]
  have hs : S ≤ (2*C+7)*S := Nat.le_mul_of_pos_left S (by omega)
  omega

end SuperlinearMcsp.Wires
