/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RegularNetwork

/-!
# Absorbing exactly the loops internal to a position

A field becomes private if both ends lie in the same position. Testing
only the shift would incorrectly remove edges between distinct vertices.
The vacated slot is retained, carries zero bits and can be assigned a
nonzero shift before the next coloring.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router ShiftLeg WordRead
open scoped Classical

variable {V E R : Type} {p d : ℕ}

variable (S : Shape V E p d) (w : Width p E)

def owner (e : E) := (S.port (e,0)).1

def closed (e : E) := S.shift e = 0 ∧ S.owner e = (S.port (e,1)).1

def localEdges (v : V) := {e : E // S.closed e ∧ S.owner e = v}

def localFields (i : Word p) (v : V) :=
  (e : S.localEdges v) → Fin (w (i,e.val)) → Bool

instance [Fintype E] (i : Word p) (v : V) : Fintype (S.localFields w i v) := by
  unfold localFields localEdges
  infer_instance

def remain : Width p E := fun a ↦ if S.closed a.2 then 0 else w a

theorem remain_le (a : Word p × E) : S.remain w a ≤ w a := by
  unfold remain
  split <;> omega

theorem same {a : Word p × E} (h : ¬S.closed a.2) : w a = S.remain w a := by
  simp [remain,h]

theorem owner_eq (e : E) (k : Fin 2) (h : S.closed e) :
    S.owner e = (S.port (e,k)).1 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · rfl
  · exact h.2

theorem side_closed (e : E) (k : Fin 2) (i : Word p) (h : S.closed e) :
    S.side i e k = i := by
  simp [side,h.1]

def residual (r : Word p) : Shape V E p d where
  port := S.port
  shift := fun e ↦ if S.closed e then r else S.shift e

theorem residual_open {r : Word p} (hr : r ≠ 0) (e : E) : ¬(S.residual r).closed e := by
  rintro ⟨he,hv⟩
  change (if S.closed e then r else S.shift e) = 0 at he
  split at he
  · exact hr he
  · exact ‹¬ S.closed e› ⟨he,hv⟩

def publicFields (u : Fields w) : Fields (S.remain w) :=
  fun a k ↦ u a (k.castLE (S.remain_le w a))

def privateFields (u : Fields w) (i : Word p) (v : V) : S.localFields w i v :=
  fun e ↦ u (i,e.val)

def recover (z : Fields (S.remain w)) (y : ∀ i v, S.localFields w i v) : Fields w :=
  fun a ↦ if h : S.closed a.2 then
    y a.1 (S.owner a.2) ⟨a.2,h,rfl⟩
  else fun k ↦ z a (k.cast (S.same w h))

theorem recover_fields (u : Fields w) :
    S.recover w (S.publicFields w u) (S.privateFields w u) = u := by
  funext a
  unfold recover
  split <;> rfl

theorem public_recover (z : Fields (S.remain w)) (y : ∀ i v, S.localFields w i v) :
    S.publicFields w (S.recover w z y) = z := by
  funext a k
  by_cases h : S.closed a.2
  · have := k.isLt
    simp [remain,h] at this
  · simp only [publicFields,recover,dite_eq_right h]
    rfl

theorem private_recover (z : Fields (S.remain w)) (y : ∀ i v, S.localFields w i v) :
    S.privateFields w (S.recover w z y) = y := by
  funext i v e
  obtain ⟨e,he,rfl⟩ := e
  simp [privateFields,recover,he]

def splitFields : Fields w ≃ Fields (S.remain w) × (∀ i v, S.localFields w i v) where
  toFun u := (S.publicFields w u,S.privateFields w u)
  invFun u := S.recover w u.1 u.2
  left_inv := S.recover_fields w
  right_inv := fun _ ↦ Prod.ext (S.public_recover w _ _) (S.private_recover w _ _)

end SuperlinearMcsp.RegularNetwork.Shape
