/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.CutFields
import SuperlinearMcsp.PacketFamily

/-!
# Distributing old cut variables over the new positions

A chart numbers the old positions assigned to each new one. It
partitions both the private variables and the external payloads.
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets
open scoped Classical

variable {V E W A I L M X R : Type} {p g d D k n b m t : ℕ}

abbrev Slot (k d : ℕ) := Fin k × Fin d
abbrev End (p : ℕ) (E : Type) := (Word p × E) × Fin 2

variable (S : Shape V E p d) (w : Width p E)
variable (e : Group p V ≃ A × Fin k)

def chart : End p E ≃ (Σ _ : A, Slot k d) :=
  S.endPort.trans <| (Equiv.prodCongr e (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans (Equiv.sigmaEquivProd _ _).symm

theorem chart_at (x : End p E) : (chart S e x).1 = (e (S.homeOf x.1 x.2)).1 := rfl

theorem old_port (a : A) (s : Slot k d) :
    (chart S e).symm ⟨a,s⟩ = S.endPort.symm (e.symm (a,s.1),s.2) := rfl

def count (a : A) (s : Slot k d) := w ((chart S e).symm ⟨a,s⟩).1

def allocation : Cut w ≃ ∀ a, LocalProduct.Bus (count S w e a) :=
  (Equiv.piCongrLeft' (fun y : End p E ↦ PairProtocol.Bits (w y.1)) (chart S e)).trans
    (Equiv.piCurry (fun a s ↦ PairProtocol.Bits (count S w e a s)))

def localView (x : Cut w) (a : A) (s : Slot k d) := S.readCut w x (e.symm (a,s.1)) s.2

theorem local_at (x : Cut w) (a : A) (s : Slot k d) :
    List.ofFn (allocation S w e x a s) = localView S w e x a s := rfl

theorem at_end (x : Cut w) (y : End p E) :
    localView S w e x (chart S e y).1 (chart S e y).2 = List.ofFn (x y) := by
  obtain ⟨⟨a,s⟩,rfl⟩ := (chart S e).symm.surjective y
  rw [Equiv.apply_symm_apply]
  rfl

def pack (ext : Group p V → Bits) (a : A) :=
  (List.ofFn (fun j ↦ ext (e.symm (a,j)))).flatten

theorem packed_length (ext : Group p V → Bits) (a : A) :
    (pack e ext a).length = ∑ j, (ext (e.symm (a,j))).length := by
  rw [pack,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

theorem packed_le {ext : Group p V → Bits} {c : ℕ} (h : ∀ i, (ext i).length ≤ c) (a : A) :
    (pack e ext a).length ≤ k * c := by
  rw [packed_length]
  exact (Finset.sum_le_sum (g := fun _ : Fin k ↦ c) (fun _ _ ↦ h _)).trans_eq (by simp)

theorem packed_sum [Fintype V] [Fintype A] (ext : Group p V → Bits) :
    (∑ a, (pack e ext a).length) = ∑ i, (ext i).length := by
  rw [← Equiv.sum_comp e.symm (fun i ↦ (ext i).length)]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Fintype.sum_congr _ _ (packed_length e ext)

end SuperlinearMcsp.LocalChart
