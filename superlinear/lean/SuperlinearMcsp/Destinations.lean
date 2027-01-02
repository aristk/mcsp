/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RunLoad
import SuperlinearMcsp.ShiftLeg

/-!
# Global rank after local sorting and the two XOR shifts
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open ShiftLeg Router Finset

variable {α : Type*} [LinearOrder α] {r s ℓ : ℕ}

def first (key : Fin (r*s) → α) (i : Fin r) : Equiv.Perm (Fin s) :=
  Tuple.sort (fun j ↦ key (finProdFinEquiv (i,j)))

def fromSource (key : Fin (r*s) → α) : Grid r s ≃ Fin (r*s) :=
  let e : Equiv.Perm (Grid r s) :=
    { toFun := fun z ↦ (z.1,first key z.1 z.2)
      invFun := fun z ↦ (z.1,(first key z.1).symm z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  e.trans finProdFinEquiv

def destination (key : Fin (r*s) → α) : Equiv.Perm (Grid r s) :=
  ((fromSource key).trans (Tuple.sort key).symm).trans finProdFinEquiv.symm

theorem destination_order {key : Fin (r*s) → α} (hk : Function.Injective key) (i : Fin r) :
    Monotone (fun j ↦ (destination key (i,j)).1) := by
  intro j k hjk
  have hm : key (fromSource key (i,j)) ≤ key (fromSource key (i,k)) :=
    Tuple.monotone_sort (fun l ↦ key (finProdFinEquiv (i,l))) hjk
  have hs := (Tuple.monotone_sort key).strictMono_of_injective
    (hk.comp (Tuple.sort key).injective)
  have he : (Tuple.sort key).symm (fromSource key (i,j)) ≤
      (Tuple.sort key).symm (fromSource key (i,k)) := by
    apply hs.le_iff_le.mp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hm
  exact Nat.div_le_div_right (c := s) (Fin.le_iff_val_le_val.mp he)

def mask (ℓ : ℕ) (j : Fin s) : Word ℓ := ⟨j.val % 2^ℓ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def middle (ℓ s : ℕ) : Equiv.Perm (Grid (2^ℓ) s) :=
  let f : Grid (2^ℓ) s → Grid (2^ℓ) s := fun z ↦ (xor z.1 (mask ℓ z.2),z.2)
  have hf : Function.Involutive f := fun z ↦ by simp [f]
  hf.toPerm

theorem middle_residue (i : Word ℓ) (j k : Fin s)
    (h : (middle ℓ s (i,j)).1 = (middle ℓ s (i,k)).1) :
    j.val % 2^ℓ = k.val % 2^ℓ := by
  change xor i (mask ℓ j) = xor i (mask ℓ k) at h
  rw [xor_comm i, xor_comm i] at h
  have he := congrArg (fun z ↦ xor z i) h
  simp only [cancel] at he
  exact congrArg Fin.val he

/-- Packet indices are the intermediate block, the outgoing mask, and
the position in the run. This shift preserves both of the last fields. -/
def send (ℓ t : ℕ) : Equiv.Perm (Word ℓ × Word ℓ × Fin t) :=
  let f : Word ℓ × Word ℓ × Fin t → Word ℓ × Word ℓ × Fin t :=
    fun z ↦ (xor z.1 z.2.1,z.2)
  have hf : Function.Involutive f := fun z ↦ by simp [f]
  hf.toPerm

theorem enough {key : Fin (2^ℓ*s) → α} (hk : Function.Injective key)
    (hsize : 2^ℓ * 2^ℓ ≤ s) (i d : Word ℓ) :
    ∑ a, (runPart (destination key) (Prod.fst ∘ middle ℓ s) (xor i d) i a).card
      ≤ 2*s / 2^ℓ :=
  capacity _ _ (destination_order hk) middle_residue hsize _ _

end SuperlinearMcsp.ThreeStage
