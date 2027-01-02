/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RecordPins

/-!
# An actual single-output circuit on the record inputs

Use the arbitrary-index store only while assembling the gates. The final
circuit is in the same full binary basis as the outer MCSP circuit.
-/

noncomputable section

namespace SuperlinearMcsp.RecordPins

open Research.B2 Splice Records Wires Disagreements
open scoped Classical

variable {h w : ℕ}

def primary (n : ℕ) := Set.range (fun i : Fin n ↦ fun x : Env n ↦ x i)

variable {A : Set (Table (count h w))}

theorem primary_pin (x : Env (count h w)) (i : Pins h w) :
    x (Fintype.equivFin _ i) = put (take h w x) i := by
  have he := congrFun ((packing h w).apply_symm_apply x) (Fintype.equivFin _ i)
  simpa only [take, packing, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply]
    using he.symm

theorem strings (hi : primary (count h w) ⊆ A) (l : Fin 7) :
    Ready A (fun x ↦ bank (take h w x) l) := by
  intro i
  apply hi
  refine ⟨Fintype.equivFin (Pins h w) (.inr (l,i)),?_⟩
  funext x
  exact primary_pin x (.inr (l,i))

theorem names (hw : h ≤ w) (hi : primary (count h w) ⊆ A) (hc : Constants A)
    (b : Bool) (i : Key h) :
    Ready A (fun x ↦ labels h w hw
      (if b then (take h w x).1.a i else (take h w x).1.p i)) := by
  intro j
  by_cases hj : j.val < h
  · apply hi
    let l : Pins h w := .inl (b,i,⟨j.val,hj⟩)
    refine ⟨Fintype.equivFin (Pins h w) l,?_⟩
    funext x
    exact primary_pin x l
  · have he (k : Key h) : k.val.testBit j.val = false := by
      rw [← Nat.mod_eq_of_lt k.isLt, Nat.testBit_mod_two_pow]
      simp [hj]
    have eq (k : Key h) : Research.WireBuild.bit (labels h w hw k j) = false := by
      change Research.WireBuild.bit (Research.WireBuild.val _) = false
      rw [Research.WireBuild.right]
      exact he k
    exact (show encoded (fun x ↦ labels h w hw
      (if b then (take h w x).1.a i else (take h w x).1.p i)) j = fun _ ↦ false from
        funext fun _ ↦ eq _).symm ▸ hc false

def placed (seed : Cube (Pos h w)) (x : Env (count h w)) : Base (Pos h w) (Key h) :=
  fill (take h w x).1 seed (take h w x).2

def extra (q : Prescribed (Pos h w)) (x : Env (count h w)) : Lists (Pos h w) :=
  aux q (take h w x).2

theorem placed_ready (hw : h ≤ w) (hi : primary (count h w) ⊆ A) (hc : Constants A)
    (seed : Cube (Pos h w)) : Available A (labels h w hw) (placed seed) :=
  ⟨hc, names hw hi hc true, names hw hi hc false, ⟨strings hi 0,strings hi 1⟩,
    ⟨hc.fixed seed,strings hi 2⟩⟩

theorem extra_ready (hi : primary (count h w) ⊆ A) (hc : Constants A)
    (q : Prescribed (Pos h w)) : Supplied A (extra q) :=
  ⟨⟨hc.fixed q.1,strings hi 3⟩,⟨hc.fixed q.2.1,strings hi 4⟩,
    ⟨strings hi 5,hc.fixed q.2.2.1⟩,⟨strings hi 6,hc.fixed q.2.2.2⟩⟩

theorem circuit {code : Code (Binary (Fin w)) (Fin w)} {a : ℕ} (hc : Encoder code a)
    (hw : h ≤ w) (τ : Fin 48 → Equiv.Perm (Fin w))
    (R : Circuit (2^h*w + 2^h*w)) (seed : Cube (Pos h w)) (q : Prescribed (Pos h w)) :
    ∃ G : Circuit (count h w), G.cost ≤ queryBudget (2^h) (2^h*w) a R.cost ∧
      ∀ d : Data h w, G.eval (packing h w d) = true ↔
        Accepts (BinaryRelation.pairs R) (BinaryRelation.layout (2^h) w)
          (labels h w hw) τ code (fill d.1 seed d.2) (aux q d.2) := by
  let f (x : Env (count h w)) :=
    decide (Accepts (BinaryRelation.pairs R) (BinaryRelation.layout (2^h) w)
      (labels h w hw) τ code (placed seed x) (extra q x))
  have hg : MCSP f (queryBudget (2^h) (2^h*w) a R.cost) := by
    apply finish
    apply with_constants
    intro B hB hb
    have hh := (placed_ready hw hB hb seed).check (extra_ready hB hb q) hc
      (BinaryRelation.layout (2^h) w) τ R
    rw [show Fintype.card (Key h) = 2^h from Fintype.card_fin _] at hh
    exact hh
  obtain ⟨G,he,hcost⟩ := hg
  refine ⟨G,hcost,?_⟩
  intro d
  rw [he]
  simp only [f, placed, extra, take, Equiv.symm_apply_apply, decide_eq_true_eq]

end SuperlinearMcsp.RecordPins
