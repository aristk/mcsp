/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Channels
import SuperlinearMcsp.UniformLeg

/-!
# Padding the ordered pairs in each uniform leg

Positions on a leg are indexed by an ordered pair and a lane. The assignment
to lanes is fixed before the input bits. Both ends of every unused lane see
zero. Taking independent copies of the uniform leg therefore tests precisely
the desired channel equalities.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset PaddedRouting ShiftLeg
open scoped Classical

variable {I A : Type*}

def pad (e : I ↪ A) (x : I → Bool) : A → Bool := Function.extend e x (fun _ ↦ false)

theorem pad_at (e : I ↪ A) (x : I → Bool) (i : I) : pad e x (e i) = x i :=
  e.injective.extend_apply _ _ _

theorem pad_unused (e : I ↪ A) (x : I → Bool) (a : A) (h : ¬∃ i, e i = a) :
    pad e x a = false := Function.extend_apply' _ _ _ h

theorem pad_injective (e : I ↪ A) : Function.Injective (pad e) := by
  intro x y he
  funext i
  exact (pad_at e x i).symm.trans ((congrFun he _).trans (pad_at e y i))

/-- The extra coordinate separates occurrences at a fixed port. -/
theorem lane_embedding [Fintype I] (f : I → A) (size : A → ℕ)
    (h : ∀ a, frequency f a ≤ size a) :
    ∃ r : I ↪ (Σ a, Fin (size a)), ∀ i, (r i).1 = f i := by
  let e (a : A) := Classical.choice (port_embedding (h a))
  let r : (Σ a, {i // f i = a}) ↪ (Σ a, Fin (size a)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl A) e
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans r, fun _ ↦ rfl⟩

section

variable [Fintype I] [Fintype A] [Nonempty A]

def lanes (f : I → A) := univ.sup' univ_nonempty (frequency f)

theorem enough (f : I → A) (a : A) : frequency f a ≤ lanes f :=
  le_sup' (frequency f) (mem_univ a)

theorem lanes_fit (f : I → A) :
    ∃ e : I ↪ Fin (lanes f) × A, ∀ i, (e i).2 = f i := by
  obtain ⟨r, hr⟩ := lane_embedding f (fun _ ↦ lanes f) (enough f)
  let e (i : I) := ((r i).2, (r i).1)
  have he : Function.Injective e := by
    intro i j hij
    apply r.injective
    exact Sigma.ext (congrArg Prod.snd hij) (heq_of_eq (congrArg Prod.fst hij))
  exact ⟨⟨e, he⟩, hr⟩

end

variable {V E L R U : Type*} {g h : Graph V E} {b : V × V}

def endpoints (r : Via g h b) : Bool → V × V
  | false => (r.left.last, r.mid)
  | true => (r.mid, r.right.last)

def uniformSlot (side : Bool) (e : U) : Slot E U :=
  if side then .inr (.inr e) else .inr (.inl e)

variable [Fintype V] [Nonempty V]

omit [Nonempty V] in
theorem uniform_use (r : Via g h b) (side : Bool) (e : U) (j : V × V) :
    uses r (uniformSlot side e) j =
      Fintype.card V * (if endpoints r side = j then 1 else 0) := by
  obtain ⟨i, k⟩ := j
  cases side
  · by_cases hi : r.left.last = i <;> by_cases hk : r.mid = k <;>
      simp [uniformSlot, uses, mark, endpoints, hi, hk]
  · by_cases hi : r.mid = i <;> by_cases hk : r.right.last = k <;>
      simp [uniformSlot, uses, mark, endpoints, hi, hk]

theorem uniform_fits [Fintype L] [Fintype R]
    (P : Routes g L) (Q : Routes h R) (q : V × V → Option (Label L R V) → ℕ)
    (n : ℕ) (side : Bool) (e : U) :
    Fintype.card V * lanes (fun c ↦ endpoints (itinerary P Q q n c) side) ≤
      bits (incidence U P Q) (uniformSlot side e) q * n := by
  let t (c : Channel q n) := endpoints (itinerary P Q q n c) side
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (frequency t)
  rw [lanes, hj, frequency, mul_sum]
  refine le_trans (sum_le_sum ?_) (consumption P Q q n (uniformSlot side e) j)
  intro c _
  rw [uniform_use]
  by_cases hj : endpoints (itinerary P Q q n c) side = j <;> simp [t, hj]

variable {a j : ℕ} {S T : Type*} [CommSemiring S] [Fintype T]

def boundary {n : ℕ} (e : I ↪ Fin n × (Site a j × Site a j)) (x : I → Bool)
    (l : Fin n) : Traffic a j := fun i k ↦ pad e x (l, i, k)

theorem boundary_injective {n : ℕ} (e : I ↪ Fin n × (Site a j × Site a j)) :
    Function.Injective (boundary e) := by
  intro x y he
  apply pad_injective e
  funext p
  exact congrFun (congrFun (congrFun he p.1) p.2.1) p.2.2

set_option synthInstance.maxSize 512 in
theorem padded_leg {n : ℕ} (h : 2 ^ j ≤ a + j)
    {F : Router.Instance (a + j) → T → S} (hf : Exact F)
    (e : I ↪ Fin n × (Site a j × Site a j)) (x y : I → Bool) :
    (∑ z : Fin n → Site a j → Aux a j T,
      ∏ l, leg h F (boundary e x l) (boundary e y l) (z l)) =
      if x = y then 1 else 0 := by
  rw [uniform h hf]
  exact if_congr (boundary_injective e).eq_iff rfl rfl

end SuperlinearMcsp.Flow
