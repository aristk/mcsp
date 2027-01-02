/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.AccessPins
import SuperlinearMcsp.AccessStages
import SuperlinearMcsp.BlankCost
import SuperlinearMcsp.Checks
import SuperlinearMcsp.NextChecks

/-!
# Stage-order and memory-replay checks for access-key witnesses
-/

noncomputable section

namespace SuperlinearMcsp.AccessScans

open ParityCost AccessPins AccessKeys ThreeStage Router Padding Memory Initialization
open Research.B2 Research.LookupBank Research.WireBuild Wires Compare
open scoped Classical

variable {b n : ℕ} {A : Set (Table n)}

abbrev Inputs (ℓ s t H b : ℕ) :=
  ((AccessPins.key b).family (Fin (Length ℓ s))).pair (AccessPins.witness ℓ s t H b)
abbrev InputWitness (ℓ s t b : ℕ) :=
  ThreeStage.Input ℓ s (AccessKeys.Key b) × ThreeStage.Witness ℓ s t (AccessKeys.Key b)

def Orders (s H b c : ℕ) :=
  Checks ((AccessPins.rowFamily s b).pair
    (SortPins.maps (s + s) H)) (fun x ↦ Blanks x.1 x.2.p) c

abbrev WordRows (ℓ s b : ℕ) := Word ℓ → Fin (s + s) → WithTop (AccessKeys.Key b)
abbrev WireMaps (ℓ s : ℕ) := Word ℓ → Maps (s + s)

theorem ordered {ℓ s b H c : ℕ} {U : Type} {P : Ports U}
    (hb : Orders s H b c) (f : U → WordRows ℓ s b) (g : U → WireMaps ℓ s)
    (hready : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      (AccessPins.wordRows ℓ s b).live A (f ∘ x) ∧
      (AccessPins.allMaps ℓ s H).live A (g ∘ x)) :
    Checks P (fun z ↦ ∀ i, Blanks (f z i) (g z i).p) (2 ^ ℓ * (c + 1)) := by
  have he (i : Word ℓ) : Checks P (fun z ↦ Blanks (f z i) (g z i).p) c := by
    have hp : Prepares P ((AccessPins.rowFamily s b).pair (SortPins.maps (s + s) H))
        (fun z ↦ (f z i, g z i)) 0 := by
      apply Prepares.fixed
      intro n A x hc hx
      exact ⟨(hready hc hx).1 i, (hready hc hx).2 i⟩
    exact Checks.free hb hp
  have hall := Checks.all he
  rw [Fintype.card_fin] at hall
  exact hall

def localOrderCost (ℓ s b : ℕ) := 2 ^ ℓ * (s * (16 * b + 1) + 1)
def runOrderCost (ℓ t b : ℕ) :=
  2 ^ ℓ * (2 ^ ℓ * (t * (16 * b + 3) + 1) + 1)
def finalOrderCost (ℓ s b : ℕ) := (2 ^ ℓ * s) * (16 * b + 1)

theorem local_order (ℓ s t H b : ℕ) :
    Checks (Inputs ℓ s t H b)
      (fun z ↦ ∀ i, increasing (fun j ↦ z.2.localRows (i, j)))
      (localOrderCost ℓ s b) := by
  have he (i : Word ℓ) : Checks (Inputs ℓ s t H b)
      (fun z ↦ increasing (fun j ↦ z.2.localRows (i, j)))
      (s * (16 * b + 1)) := by
    have hp : Prepares (Inputs ℓ s t H b) ((AccessPins.key b).family (Fin s))
        (fun z j ↦ z.2.localRows (i, j)) 0 :=
      Prepares.free (fun hx j ↦ hx.2.1 (i, j))
    exact (Checks.neighbors (AccessPins.key_lt b) s).free hp
  have hh := Checks.all he
  rw [Fintype.card_fin] at hh
  simpa [localOrderCost] using hh

theorem run_order (ℓ s t H b : ℕ) :
    Checks (Inputs ℓ s t H b)
      (fun z ↦ ∀ i d, nondecreasing (z.2.log.rows i d))
      (runOrderCost ℓ t b) := by
  have hle : Checks ((AccessPins.padded b).pair (AccessPins.padded b))
      (fun z ↦ z.1 ≤ z.2) (16 * b + 2) :=
    (AccessPins.key_le b).marked_le (AccessPins.nilKey b)
  have he (i d : Word ℓ) : Checks (Inputs ℓ s t H b)
      (fun z ↦ nondecreasing (z.2.log.rows i d)) (t * (16 * b + 3)) := by
    have hp : Prepares (Inputs ℓ s t H b) ((AccessPins.padded b).family (Fin t))
        (fun z j ↦ z.2.log.rows i d j) 0 :=
      Prepares.free (fun hx j ↦ hx.2.2.2.1 i d j)
    exact (Checks.neighbors hle t).free hp
  have hinner (i : Word ℓ) : Checks (Inputs ℓ s t H b)
      (fun z ↦ ∀ d, nondecreasing (z.2.log.rows i d))
      (2 ^ ℓ * (t * (16 * b + 3) + 1)) := by
    have hh := Checks.all (fun d : Word ℓ ↦ he i d)
    rw [Fintype.card_fin] at hh
    simpa using hh
  have hh := Checks.all hinner
  rw [Fintype.card_fin] at hh
  simpa [runOrderCost] using hh

theorem final_order (ℓ s t H b : ℕ) :
    Checks (Inputs ℓ s t H b) (fun z ↦ increasing z.1) (finalOrderCost ℓ s b) := by
  have hp : Prepares (Inputs ℓ s t H b) ((AccessPins.key b).family (Fin (Length ℓ s)))
      Prod.fst 0 := Prepares.free (fun hx i ↦ hx.1 i)
  have hh := (Checks.neighbors (AccessPins.key_lt b) (Length ℓ s)).free hp
  simpa [finalOrderCost, Length, ThreeStage.increasing, Function.comp_def] using hh

def blankRowsCost (ℓ c : ℕ) := 2 ^ ℓ * (c + 1)

def stageCost (ℓ s t b c : ℕ) :=
  blankRowsCost ℓ c +
    (localOrderCost ℓ s b +
      (blankRowsCost ℓ c +
        (runOrderCost ℓ t b +
          (blankRowsCost ℓ c + finalOrderCost ℓ s b + 1) + 1) + 1) + 1) + 1

theorem stage_scans (ℓ s t H b : ℕ) (e : Slots ℓ s t) (c : ℕ)
    (hb : Orders s H b c) :
    Checks (Inputs ℓ s t H b) (fun z ↦ ThreeStage.stageScans e z.1 z.2)
      (stageCost ℓ s t b c) := by
  have h₁ := ordered (P := Inputs ℓ s t H b) hb
    (fun z : InputWitness ℓ s t b ↦ ThreeStage.block z.2.localRows)
    (fun z : InputWitness ℓ s t b ↦ z.2.firstMaps) (by
      intro n A x hc hx
      exact ⟨fun i ↦ AccessSlices.local_at hc hx.2.1 i, hx.2.2.1⟩)
  have h₂ := ordered (P := Inputs ℓ s t H b) hb
    (fun z : InputWitness ℓ s t b ↦ flat e z.2.log.rows)
    (fun z : InputWitness ℓ s t b ↦ z.2.log.mid) (by
      intro n A x hc hx
      exact ⟨fun i ↦ AccessSlices.midData_at e hx.2.2.2.1 i,
        hx.2.2.2.2.1⟩)
  have h₃ := ordered (P := Inputs ℓ s t H b) hb
    (fun z : InputWitness ℓ s t b ↦ ThreeStage.block (z.1 ∘ finProdFinEquiv))
    (fun z : InputWitness ℓ s t b ↦ z.2.log.last) (by
      intro n A x hc hx
      exact ⟨fun i ↦ AccessSlices.input_at hc hx.1 i, hx.2.2.2.2.2⟩)
  have hl := local_order ℓ s t H b
  have hr := run_order ℓ s t H b
  have hf := final_order ℓ s t H b
  have hall := h₁.and (hl.and (h₂.and (hr.and (h₃.and hf))))
  simpa [stageCost, blankRowsCost, ThreeStage.stageScans] using hall

theorem memory_adjacent (ℓ s b : ℕ) (hs : 0 < s) :
    Checks ((AccessPins.key b).family (Fin (Length ℓ s)))
      (fun v ↦ Memory.adjacent Initialization.zeros Initialization.zeros (AccessKeys.rows v))
      (Length ℓ s * (28 * b + 8)) := by
  intro n A x hx
  let M := Length ℓ s - 1
  have hN : 0 < Length ℓ s := by dsimp [Length]; exact Nat.mul_pos (Nat.two_pow_pos ℓ) hs
  have hM : M + 1 = Length ℓ s := by dsimp [M]; omega
  let z : Bits n → Fin (M + 1) → Access :=
    fun a i ↦ AccessKeys.read (x a (Fin.cast hM i))
  have hbound : Memory.VectorAccessBounds b M z := by
    intro a i
    exact AccessPins.read_bound b (x a (Fin.cast hM i))
  have hbits : Memory.VectorAccessBits (A := A) b M z := by
    intro i
    exact AccessPins.read_bits (fun a ↦ x a (Fin.cast hM i)) (hx (Fin.cast hM i))
  have hbuild := Memory.adjacent_build z hbound hbits
  have hlist (a : Bits n) : AccessKeys.rows (x a) = List.ofFn (z a) := by
    change List.ofFn (fun i : Fin (Length ℓ s) ↦ AccessKeys.read (x a i)) =
      List.ofFn (fun i : Fin (M + 1) ↦ AccessKeys.read (x a (Fin.cast hM i)))
    exact List.ofFn_congr hM.symm (fun i : Fin (Length ℓ s) ↦ AccessKeys.read (x a i))
  have heq :
      (fun a ↦ decide (Memory.adjacent Initialization.zeros Initialization.zeros
        (AccessKeys.rows (x a)))) =
      (fun a ↦ decide (Memory.adjacent Initialization.zeros Initialization.zeros
        (List.ofFn (z a)))) := by
    funext a
    rw [hlist a]
  rw [heq]
  have hzeros : Memory.zeroMem = Initialization.zeros := rfl
  rw [← hzeros]
  simpa only [hM] using hbuild

def totalCost (ℓ s t b c : ℕ) :=
  stageCost ℓ s t b c + Length ℓ s * (28 * b + 8) + 1

theorem checks (ℓ s t H b c : ℕ) (e : Slots ℓ s t) (hs : 0 < s)
    (hb : Orders s H b c) :
    Checks (Inputs ℓ s t H b)
      (fun z ↦ ThreeStage.stageScans e z.1 z.2 ∧
        Memory.adjacent Initialization.zeros Initialization.zeros (AccessKeys.rows z.1))
      (totalCost ℓ s t b c) := by
  have hscan := stage_scans ℓ s t H b e c hb
  have hprep : Prepares (Inputs ℓ s t H b)
      ((AccessPins.key b).family (Fin (Length ℓ s))) Prod.fst 0 :=
    Prepares.free (fun hx i ↦ hx.1 i)
  have hmem := (memory_adjacent ℓ s b hs).free hprep
  simpa [totalCost] using hscan.and hmem

theorem nilKey_live (b : ℕ) {n : ℕ} {A : Set (Table n)} (hc : Constants A) :
    (AccessPins.key b).live A (fun _ ↦ AccessPins.nilKey b) := by
  have hz : (integer (2 ^ b) b).live A (fun _ ↦ (0 : Word b)) := fixed_word hc 0
  change (integer (2 ^ b) b).live A (fun z ↦ (AccessPins.nilKey b).1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (AccessPins.nilKey b).2.1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (AccessPins.nilKey b).2.2.1) ∧
    (integer (2 ^ b) b).live A (fun z ↦ (AccessPins.nilKey b).2.2.2)
  have hr : AccessKeys.read (AccessPins.nilKey b) = (⟨0, 0, 0, 0⟩ : Access) := by
    simpa [AccessPins.nilKey] using
      (AccessKeys.read_pack (b := b) (e := (⟨0, 0, 0, 0⟩ : Access)) (by simp [LogBuffer.Fits]))
  have h₁ : (AccessPins.nilKey b).1 = 0 := Fin.ext (by simpa [AccessKeys.read] using congrArg Access.addr hr)
  have h₂ : (AccessPins.nilKey b).2.1 = 0 := Fin.ext (by simpa [AccessKeys.read] using congrArg Access.time hr)
  have h₃ : (AccessPins.nilKey b).2.2.1 = 0 := Fin.ext (by simpa [AccessKeys.read] using congrArg Access.before hr)
  have h₄ : (AccessPins.nilKey b).2.2.2 = 0 := Fin.ext (by simpa [AccessKeys.read] using congrArg Access.after hr)
  have h₁' : (fun z : Bits n ↦ (AccessPins.nilKey b).1) = fun _ ↦ 0 := funext fun _ ↦ h₁
  have h₂' : (fun z : Bits n ↦ (AccessPins.nilKey b).2.1) = fun _ ↦ 0 := funext fun _ ↦ h₂
  have h₃' : (fun z : Bits n ↦ (AccessPins.nilKey b).2.2.1) = fun _ ↦ 0 := funext fun _ ↦ h₃
  have h₄' : (fun z : Bits n ↦ (AccessPins.nilKey b).2.2.2) = fun _ ↦ 0 := funext fun _ ↦ h₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₁']; exact hz
  · rw [h₂']; exact hz
  · rw [h₃']; exact hz
  · rw [h₄']; exact hz

theorem pad_keys {s b : ℕ} {n : ℕ} {A : Set (Table n)}
    (hc : Constants A) (x : Bits n → Fin s → AccessKeys.Key b)
    (hx : (AccessPins.key b).family (Fin s) |>.live A x) (j : Fin (s + s)) :
    (AccessPins.padded b).live A (fun z ↦ Padding.pad (x z) j) := by
  unfold Padding.pad
  simp only [Function.comp_apply]
  cases finSumFinEquiv.symm j with
  | inl i => exact ⟨hc false, hx i⟩
  | inr i => exact ⟨hc true, nilKey_live b hc⟩

theorem block_keys {ℓ s b : ℕ} {n : ℕ} {A : Set (Table n)}
    (hc : Constants A) (x : Bits n → Data ℓ s (AccessKeys.Key b))
    (hx : (AccessPins.localRows ℓ s b).live A x) :
    (AccessPins.wordRows ℓ s b).live A (ThreeStage.block ∘ x) := by
  intro i j
  change (AccessPins.padded b).live A (fun z ↦ Padding.pad (fun k ↦ x z (i, k)) j)
  exact pad_keys hc (fun z k ↦ x z (i, k)) (fun k ↦ hx (i, k)) j

theorem flat_keys {ℓ s t b : ℕ} {n : ℕ} {A : Set (Table n)}
    (e : Slots ℓ s t) (x : Bits n → Runs ℓ t (AccessKeys.Key b))
    (hx : (AccessPins.allRows ℓ t b).live A x) :
    (AccessPins.wordRows ℓ s b).live A (flat e ∘ x) := by
  intro i j
  exact hx i (e.symm j).1 (e.symm j).2

end SuperlinearMcsp.AccessScans
