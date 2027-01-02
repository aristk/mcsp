/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.AccessKeys
import SuperlinearMcsp.MemoryCost
import SuperlinearMcsp.SortPins
import SuperlinearMcsp.StageChecks

/-!
# Live-port descriptions for fixed-width access records
-/

noncomputable section

namespace SuperlinearMcsp.AccessPins

open ParityCost AccessKeys Memory Router ThreeStage
open Research.B2 Research.LookupBank Research.WireBuild Wires Compare
open scoped Classical

variable {b n : ℕ} {A : Set (Table n)}

/-- Four `b`-bit words in the lexicographic shape of an access key. -/
def key (b : ℕ) : Ports (AccessKeys.Key b) :=
  (integer (2 ^ b) b).pair
    ((integer (2 ^ b) b).pair ((integer (2 ^ b) b).pair (integer (2 ^ b) b)))

/-- The unique four-zero key used to force every padded payload. -/
def nilKey (b : ℕ) : AccessKeys.Key b := AccessKeys.pack b ⟨0, 0, 0, 0⟩

/-- An access key with a blank flag and the fixed zero payload. -/
def padded (b : ℕ) := (key b).marked (nilKey b)

abbrev localRows (ℓ s b : ℕ) := (key b).family (Word ℓ × Fin s)
abbrev rowFamily (s b : ℕ) := (padded b).family (Fin (s + s))
abbrev wordRows (ℓ s b : ℕ) := (rowFamily s b).family (Word ℓ)
abbrev allRows (ℓ t b : ℕ) :=
  (((padded b).family (Fin t)).family (Word ℓ)).family (Word ℓ)
abbrev allMaps (ℓ s H : ℕ) := (SortPins.maps (s + s) H).family (Word ℓ)

def logs (ℓ s t H b : ℕ) : Ports (Log ℓ s t (AccessKeys.Key b)) where
  live A x := (allRows ℓ t b).live A (Log.rows ∘ x) ∧
    (allMaps ℓ s H).live A (Log.mid ∘ x) ∧
    (allMaps ℓ s H).live A (Log.last ∘ x)
  more hx hs := ⟨(allRows ℓ t b).more hx.1 hs,
    (allMaps ℓ s H).more hx.2.1 hs, (allMaps ℓ s H).more hx.2.2 hs⟩

/-- Every field carried by the three-stage access witness is represented as a
live input port. -/
def witness (ℓ s t H b : ℕ) : Ports (ThreeStage.Witness ℓ s t (AccessKeys.Key b)) where
  live A x := (localRows ℓ s b).live A (ThreeStage.Witness.localRows ∘ x) ∧
    (Ports.family (SortPins.maps (s + s) H) (Word ℓ)).live A
      (ThreeStage.Witness.firstMaps ∘ x) ∧
    (logs ℓ s t H b).live A (ThreeStage.Witness.log ∘ x)
  more hx hs := ⟨(localRows ℓ s b).more hx.1 hs,
    (Ports.family (SortPins.maps (s + s) H) (Word ℓ)).more hx.2.1 hs,
    (logs ℓ s t H b).more hx.2.2 hs⟩

/-- The compact key cost from its four integer fields. -/
theorem compact_key (b : ℕ) : Compact (key b) (4 * b + 3) := by
  have h := Compact.integer (N := 2 ^ b) (h := b) rfl
  exact (h.pair (h.pair (h.pair h))).mono (by omega)

theorem compact_padded (b : ℕ) : Compact (padded b) (3 * (4 * b + 3) + 1) :=
  (compact_key b).marked (nilKey b)

def mapCost (s H : ℕ) := (s + s) * (H + 1) + (s + s) * (H + 1) + 1

def rowsCost (ℓ t b : ℕ) :=
  2 ^ ℓ * (2 ^ ℓ * (t * (3 * (4 * b + 3) + 2) + 1) + 1)

def mapFamilyCost (ℓ s H : ℕ) := 2 ^ ℓ * (mapCost s H + 1)

def logsCost (ℓ s t H b : ℕ) :=
  rowsCost ℓ t b + (mapFamilyCost ℓ s H + mapFamilyCost ℓ s H + 1) + 1

def witnessCost (ℓ s t H b : ℕ) :=
  (2 ^ ℓ * s) * ((4 * b + 3) + 1) +
    (mapFamilyCost ℓ s H + logsCost ℓ s t H b + 1) + 1

def packLog (ℓ s t b : ℕ) :
    (Runs ℓ t (AccessKeys.Key b) × SortGate.WireMaps ℓ s × SortGate.WireMaps ℓ s) ≃
      Log ℓ s t (AccessKeys.Key b) where
  toFun x := ⟨x.1, x.2.1, x.2.2⟩
  invFun x := (x.rows, x.mid, x.last)
  left_inv _ := rfl
  right_inv _ := rfl

def packWitness (ℓ s t b : ℕ) :
    (Data ℓ s (AccessKeys.Key b) × SortGate.WireMaps ℓ s ×
      Log ℓ s t (AccessKeys.Key b)) ≃ ThreeStage.Witness ℓ s t (AccessKeys.Key b) where
  toFun x := ⟨x.1, x.2.1, x.2.2⟩
  invFun x := (x.localRows, x.firstMaps, x.log)
  left_inv _ := rfl
  right_inv _ := rfl

theorem compact_witness (ℓ s t H b : ℕ) (hm : s + s = 2 ^ H) :
    Compact (witness ℓ s t H b) (witnessCost ℓ s t H b) := by
  have hk := compact_key b
  have hp := compact_padded b
  have hmap := SortPins.compact_maps hm
  have hmaps := hmap.array (2 ^ ℓ)
  have hrows : Compact (allRows ℓ t b) (rowsCost ℓ t b) := by
    have h₀ := (hp.array t).array (2 ^ ℓ)
    have h₁ := h₀.array (2 ^ ℓ)
    simpa [rowsCost] using h₁
  have hlogs : Compact (logs ℓ s t H b) (logsCost ℓ s t H b) := by
    have hh := hrows.pair (hmaps.pair hmaps)
    exact hh.rewire (packLog ℓ s t b) (fun hx ↦ hx)
  have hlocal : Compact (localRows ℓ s b) ((2 ^ ℓ * s) * ((4 * b + 3) + 1)) := by
    have hh := hk.table (finProdFinEquiv (m := 2 ^ ℓ) (n := s))
    simpa [localRows] using hh
  have hfirst : Compact (Ports.family (SortPins.maps (s + s) H) (Word ℓ))
      (mapFamilyCost ℓ s H) := by
    simpa [allMaps, mapFamilyCost, mapCost] using hmaps
  have h := hlocal.pair (hfirst.pair hlogs)
  exact h.rewire (packWitness ℓ s t b) (fun hx ↦ hx)

def keyBits (b : ℕ) :=
  both (bits b) (both (bits b) (both (bits b) (bits b)))

theorem key_ready {b : ℕ} {n : ℕ} {A : Set (Table n)}
    (x : Bits n → AccessKeys.Key b) (hx : (key b).live A x) :
    Ready A (keyBits b ∘ x) := by
  intro i
  cases i with
  | inl i => exact (live_bits.mp hx.1) i
  | inr i =>
    cases i with
    | inl i => exact (live_bits.mp hx.2.1) i
    | inr i =>
      cases i with
      | inl i => exact (live_bits.mp hx.2.2.1) i
      | inr i => exact (live_bits.mp hx.2.2.2) i

theorem key_le (b : ℕ) :
    Checks ((key b).pair (key b)) (fun x ↦ x.1 ≤ x.2) (16 * b) := by
  intro n A x hx
  have hcmp : Available (keyBits b) (4 * b + (4 * b + (4 * b + 4 * b))) :=
    Available.lex (available_bits b)
      (Available.lex (available_bits b) (Available.lex (available_bits b) (available_bits b)))
  have h := hcmp.le (key_ready (fun z ↦ (x z).1) hx.1)
    (key_ready (fun z ↦ (x z).2) hx.2)
  have hcost : 4 * b + (4 * b + (4 * b + 4 * b)) = 16 * b := by omega
  have h' : Build A (fun z ↦ decide ((x z).1 ≤ (x z).2)) (16 * b) := by
    rw [← hcost]
    simpa only [Nat.zero_add] using h
  convert h' using 1
  funext z
  exact Bool.eq_iff_iff.mpr (by simp)

theorem key_lt (b : ℕ) :
    Checks ((key b).pair (key b)) (fun x ↦ x.1 < x.2) (16 * b) := by
  intro n A x hx
  have hcmp : Available (keyBits b) (4 * b + (4 * b + (4 * b + 4 * b))) :=
    Available.lex (available_bits b)
      (Available.lex (available_bits b) (Available.lex (available_bits b) (available_bits b)))
  have h := hcmp (fun z ↦ (x z).1) (fun z ↦ (x z).2) _
    (key_ready (fun z ↦ (x z).1) hx.1) (key_ready (fun z ↦ (x z).2) hx.2)
    (constant false)
  have hcost : 4 * b + (4 * b + (4 * b + 4 * b)) = 16 * b := by omega
  have h' : Build A (fun z ↦ decide ((x z).1 < (x z).2)) (16 * b) := by
    rw [← hcost]
    simpa [Nat.zero_add, Compare.decideWith] using h
  convert h' using 1
  funext z
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem integer_live_bit {b n : ℕ} {A : Set (Table n)}
    (x : Bits n → Fin (2 ^ b)) (hx : (integer (2 ^ b) b).live A x) (i : Fin b) :
    (fun z ↦ (x z).val.testBit i.val) ∈ A := by
  have h := (live_bits.mp hx) i
  change (fun z ↦ bit (val ((x z).val.testBit i.val))) ∈ A at h
  simpa only [Research.WireBuild.right] using h

theorem read_bits {b n : ℕ} {A : Set (Table n)}
    (x : Bits n → AccessKeys.Key b) (hx : (key b).live A x) :
    Memory.AccessBits (A := A) b (fun z ↦ AccessKeys.read (x z)) := by
  intro i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [AccessKeys.read] using integer_live_bit (x := fun z ↦ (x z).1) hx.1 ⟨i, hi⟩
  · simpa [AccessKeys.read] using integer_live_bit (x := fun z ↦ (x z).2.1) hx.2.1 ⟨i, hi⟩
  · simpa [AccessKeys.read] using integer_live_bit (x := fun z ↦ (x z).2.2.1) hx.2.2.1 ⟨i, hi⟩
  · simpa [AccessKeys.read] using integer_live_bit (x := fun z ↦ (x z).2.2.2) hx.2.2.2 ⟨i, hi⟩

theorem read_bound (b : ℕ) (r : AccessKeys.Key b) :
    Memory.AccessBound b (AccessKeys.read r) := by
  simpa [Memory.AccessBound, LogBuffer.Fits] using AccessKeys.fits r

end SuperlinearMcsp.AccessPins
