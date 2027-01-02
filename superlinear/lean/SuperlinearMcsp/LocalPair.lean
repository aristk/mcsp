/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleWords

/-!
# Installing a pair protocol on the numbered slots

Only the incident subfamilies can be read by a party. In particular
the center at stay never sees the direct exchange. No inequality of
the three positions is needed.
-/

noncomputable section

namespace SuperlinearMcsp.LocalProduct

open PairProtocol RegularNetwork.Shape.Paint
open scoped Classical

variable {V A R : Type} {H : View V A} {a b d v : ℕ} {h : Bool} {O X Y : V}
variable {x z : A → Bits a} {s t : A → Bits b}
variable (hd : 4 ≤ d) (he : 2 ∣ d)

variable [Fintype V] [CommSemiring R] {term : Value R a b}

include hd in
theorem stayContract (hs : Stay v h term)
    (hx : Known H X x) (hy : Known H Y s) (hz : Known H O z) (ht : Known H O t) :
    Routes H (channelLeg false O X Y) (channelWidth he false h a b v)
      (fun p ↦ term (x p) (s p) (z p) (t p)) := by
  obtain ⟨f,g,j,hj⟩ := hs
  let e := stayWords hd he h a b v
  let D := Bus (channelWidth he false h a b v)
  let K := together H (visible (channelLeg false O X Y) (channelWidth he false h a b v))
  have hi {u : V} {p q : A × D} (hp : K u p q) (hu : u = X ∨ u = O) :
      (e p.2).1 = (e q.2).1 := by
    refine congrArg (firstWord hd h a b v) (show (fun i ↦ p.2 (.inl i)) =
      (fun i ↦ q.2 (.inl i)) from ?_)
    funext i
    rcases hu with rfl|rfl
    · exact hp.2 (.inl i) 0 rfl
    · exact hp.2 (.inl i) 1 rfl
  have hk {u : V} {p q : A × D} (hp : K u p q) (hu : u = Y ∨ u = O) :
      (e p.2).2.1 = (e q.2).2.1 := by
    refine congrArg (secondWord hd h a b v) (show (fun i ↦ p.2 (.inr (.inl i))) =
      (fun i ↦ q.2 (.inr (.inl i))) from ?_)
    funext i
    rcases hu with rfl|rfl
    · exact hp.2 (.inr (.inl i)) 0 rfl
    · exact hp.2 (.inr (.inl i)) 1 rfl
  have hl {u : V} {p q : A × D} (hp : K u p q) (hu : u = X ∨ u = Y) :
      (e p.2).2.2 = (e q.2).2.2 := by
    refine congrArg (thirdWord hd h a b v) (show (fun i ↦ p.2 (.inr (.inr i))) =
      (fun i ↦ q.2 (.inr (.inr i))) from ?_)
    funext i
    rcases hu with rfl|rfl
    · exact hp.2 (.inr (.inr i)) 0 rfl
    · exact hp.2 (.inr (.inr i)) 1 rfl
  have hf : Product K (fun p ↦ f (x p.1) (e p.2).1 (e p.2).2.2) := by
    apply Product.single X
    intro p q hp
    rw [hx _ _ hp.1,hi hp (.inl rfl),hl hp (.inl rfl)]
  have hg : Product K (fun p ↦ g (s p.1) (e p.2).2.1 (e p.2).2.2) := by
    apply Product.single Y
    intro p q hp
    rw [hy _ _ hp.1,hk hp (.inl rfl),hl hp (.inr rfl)]
  have ho : Product K (fun p ↦ j (z p.1) (t p.1) (e p.2).1 (e p.2).2.1) := by
    apply Product.single O
    intro p q hp
    rw [hz _ _ hp.1,ht _ _ hp.1,hi hp (.inr rfl),hk hp (.inr rfl)]
  refine ⟨_,(hf.mul hg).mul ho,?_⟩
  intro u
  have ht' := Equiv.sum_comp e (fun y ↦ f (x u) y.1 y.2.2 * g (s u) y.2.1 y.2.2 *
    j (z u) (t u) y.1 y.2.1)
  rw [Fintype.sum_prod_type] at ht'
  simp only [Fintype.sum_prod_type,hj] at ht'
  exact ht'

include hd in
theorem moveContract (hm : Move v h term) (O : V)
    (hx : Known H X x) (hy : Known H Y s) (hz : Known H Y z) (ht : Known H X t) :
    Routes H (channelLeg true O X Y) (channelWidth he true h a b v)
      (fun p ↦ term (x p) (s p) (z p) (t p)) := by
  obtain ⟨f,g,hg⟩ := hm
  let e := moveWord hd he h a b v
  let K := together H (visible (channelLeg true O X Y) (channelWidth he true h a b v))
  have h₀ : Product K (fun p ↦ f (x p.1) (t p.1) (e p.2)) := by
    apply Product.single X
    intro p q hp
    have hu : p.2 = q.2 := funext (fun i ↦ hp.2 i 0 rfl)
    rw [hx _ _ hp.1,ht _ _ hp.1,hu]
  have h₁ : Product K (fun p ↦ g (s p.1) (z p.1) (e p.2)) := by
    apply Product.single Y
    intro p q hp
    have hu : p.2 = q.2 := funext (fun i ↦ hp.2 i 1 rfl)
    rw [hy _ _ hp.1,hz _ _ hp.1,hu]
  refine ⟨_,h₀.mul h₁,?_⟩
  intro u
  exact (Equiv.sum_comp e (fun y ↦ f (x u) (t u) y * g (s u) (z u) y)).trans (hg _ _ _ _)

end SuperlinearMcsp.LocalProduct
