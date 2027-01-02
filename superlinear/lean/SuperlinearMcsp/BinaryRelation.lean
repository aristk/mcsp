/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Claims
import SuperlinearMcsp.ExactRecords
import SuperlinearMcsp.Wires

/-!
# Boolean inputs of a sparse-relation circuit

Join the two strings in the same order as in the restriction of the
outer circuit. The permutation used in that restriction maps senders
to receivers. Its inverse maps receivers to senders in the records.
-/

noncomputable section

namespace SuperlinearMcsp.BinaryRelation

open Research.B2 Splice Records Neighbors Finset
open scoped Classical

variable {n k w : ℕ}

def join (z : Pair (Fin n)) : Filler.Bits (n+n) :=
  Fin.append (Research.WireBuild.bit ∘ z.1) (Research.WireBuild.bit ∘ z.2)

@[simp] theorem join_fst (z : Pair (Fin n)) (i : Fin n) :
    join z (i.castAdd n) = Research.WireBuild.bit (z.1 i) := by
  simp [join, Fin.append_left]

@[simp] theorem join_snd (z : Pair (Fin n)) (i : Fin n) :
    join z (Fin.natAdd n i) = Research.WireBuild.bit (z.2 i) := by
  rw [join, Fin.append_right]
  rfl

theorem join_injective : Function.Injective (join (n := n)) := by
  have hb : Function.Injective Research.WireBuild.bit :=
    Function.LeftInverse.injective Research.WireBuild.left
  intro x y he
  refine Prod.ext (funext fun i ↦ hb ?_) (funext fun i ↦ hb ?_)
  · rw [← join_fst, ← join_fst, he]
  · rw [← join_snd, ← join_snd, he]

def pairs (R : Circuit (n+n)) := univ.filter (fun z ↦ R.eval (join z) = true)

@[simp] theorem mem_pairs {R : Circuit (n+n)} {z : Pair (Fin n)} :
    z ∈ pairs R ↔ R.eval (join z) = true := by simp [pairs]

def asWeight (R : Circuit (n+n)) (z : Pair (Fin n)) :=
  Research.WireBuild.val (R.eval (join z))

theorem supported (R : Circuit (n+n)) : Supported (pairs R) (asWeight R) := by
  intro v hv
  rw [mem_pairs]
  by_contra hf
  exact hv (by simp [asWeight, Research.WireBuild.val, hf])

abbrev layout (k w : ℕ) : Fin (k*w) ≃ Fin k × Fin w := finProdFinEquiv.symm

theorem permuted {p : Fin k → Fin k} {z : Pair (Fin (k*w))}
    (hp : Function.Bijective p) (hz : Wordwise (layout k w) p z) :
    Filler.Permuted k w (join z) := by
  let π := Equiv.ofBijective p hp
  refine ⟨π.symm, ?_⟩
  intro i j
  rw [join_fst, join_snd]
  have he : z.1 (finProdFinEquiv (π (π.symm i),j)) =
      z.2 (finProdFinEquiv (π.symm i,j)) := congrFun (hz (π.symm i)) j
  rw [π.apply_symm_apply] at he
  rw [he]

variable {R : Circuit (k*w+k*w)}

theorem contains (h : Claims.Admits k w R) : Contains (layout k w) (pairs R) :=
  fun _ hp _ hz ↦ mem_pairs.mpr (h.1 _ (permuted hp hz))

theorem normalized (h : Claims.Admits k w R) : Normalized (layout k w) (asWeight R) := by
  intro p hp z hz
  rw [asWeight, h.1 _ (permuted hp hz)]
  rfl

theorem size_lower {K W : Type} {S : Finset (Pair (Fin n))}
    {e : Fin n ≃ K × W} (h : Contains e S) : 2 ^ n ≤ S.card := by
  let f : Bits n → Pair (Fin n) := fun x ↦ (x,x)
  have he : Function.Injective f := fun _ _ he ↦ congrArg Prod.fst he
  have hs : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact h id Function.bijective_id _ (fun _ ↦ rfl)
  have := card_le_card hs
  rw [card_image_of_injective _ he, card_univ, show Fintype.card (Bits n) = 2 ^ n from
    Nearest.card_V n] at this
  exact this

set_option exponentiation.threshold 300

theorem size_upper (h : Claims.Admits k w R) :
    (pairs R).card ≤ 2 ^ (k*w) * 2 ^ allowance (k*w) := by
  have hs : (pairs R).image join ⊆ univ.filter (fun x ↦ R.eval x = true) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, mem_pairs.mp hz⟩
  rw [← pow_add, ← card_image_of_injective _ join_injective]
  exact (card_le_card hs).trans h.2

end SuperlinearMcsp.BinaryRelation
