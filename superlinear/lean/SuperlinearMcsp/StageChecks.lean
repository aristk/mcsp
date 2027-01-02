/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.SortLog

/-! # The same transfers and scans apply to routing triples and RAM records. -/

namespace SuperlinearMcsp.ThreeStage

open Router Padding

variable {α I : Type*} {ℓ s t b : ℕ}

def stageReady (x y : I → Row b α) (m : I → Maps b) : Prop :=
  ∀ i, Stable.Transfer (m i).a (m i).p (x i) (y i)

variable [LinearOrder α]

def stageScans (e : Slots ℓ s t) (v : Input ℓ s α) (w : Witness ℓ s t α) : Prop :=
  (∀ i, Blanks (block w.localRows i) (w.firstMaps i).p) ∧
  (∀ i, increasing (fun j ↦ w.localRows (i,j))) ∧
  (∀ i, Blanks (flat e w.log.rows i) (w.log.mid i).p) ∧
  (∀ i d, nondecreasing (w.log.rows i d)) ∧
  (∀ i, Blanks (block (v ∘ finProdFinEquiv) i) (w.log.last i).p) ∧
  increasing v

theorem checks_iff (e : Slots ℓ s t) (u v : Input ℓ s α) (w : Witness ℓ s t α) :
    Checks e u v w ↔
      stageReady (block (u ∘ finProdFinEquiv)) (block w.localRows) w.firstMaps ∧
      stageReady (block (w.localRows ∘ (middle ℓ s).symm)) (flat e w.log.rows) w.log.mid ∧
      stageReady (flat e (jump w.log.rows)) (block (v ∘ finProdFinEquiv)) w.log.last ∧
      stageScans e v w := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨fun i ↦ (h₁ i).1.1,fun i ↦ (h₂.source i).1,fun i ↦ (h₂.target i).1,
      fun i ↦ (h₁ i).1.2,fun i ↦ (h₁ i).2,fun i ↦ (h₂.source i).2,
      fun i d ↦ nondecreasing_iff.mpr (h₂.order i d),fun i ↦ (h₂.target i).2,h₃⟩
  · rintro ⟨a,b,d,f,g,h,i,j,k⟩
    exact ⟨fun r ↦ ⟨⟨a r,f r⟩,g r⟩,
      ⟨fun r ↦ ⟨b r,h r⟩,fun r ↦ ⟨d r,j r⟩,fun r l ↦ nondecreasing_iff.mp (i r l)⟩,k⟩

end SuperlinearMcsp.ThreeStage
