/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortRoute

/-!
# Field transfers on padded rows

Each stage calls a batch three times, with the same maps for all
fields. A blank is encoded by the last symbol in all three fields.
A real field keeps its original value. Every assignment of the private variables therefore
uses the prescribed left alphabet.
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open Router Padding Subcalls Finset
open scoped Classical

variable {α V I K R : Type} {n b : ℕ}

def encode : WithTop (Triple n) → Fin 3 → Fin (n+1) :=
  WithTop.recTopCoe (fun _ ↦ Fin.last n) fun z j ↦
    if j = 0 then (ofLex z).1.castSucc
    else if j = 1 then (ofLex (ofLex z).2).1.castSucc else (ofLex (ofLex z).2).2.castSucc

theorem encode_injective : Function.Injective (encode (n := n)) := by
  intro u v he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  have h₂ := congrFun he 2
  induction u using WithTop.recTopCoe <;> induction v using WithTop.recTopCoe
  · rfl
  · exact ((Fin.castSucc_lt_last _).ne h₀.symm).elim
  · exact ((Fin.castSucc_lt_last _).ne h₀).elim
  · exact congrArg (fun z : Triple n ↦ (z : WithTop (Triple n)))
      (Prod.ext (Fin.ext (congrArg (@Fin.val (n+1)) h₀))
        (Prod.ext (Fin.ext (congrArg (@Fin.val (n+1)) h₁)) (Fin.ext (congrArg (@Fin.val (n+1)) h₂))))

def field (f : Fin (n+1) ↪ V) (x y : I → Row b (Triple n)) (m : I → Maps b)
    (j : Fin 3) (i : I) : Call (Fin b) V :=
  ⟨(m i).a,(m i).p,fun k ↦ f (encode (x i k) j),fun k ↦ f (encode (y i k) j)⟩

def ready (x y : I → Row b (Triple n)) (m : I → Maps b) : Prop :=
  ∀ i, Stable.Transfer (m i).a (m i).p (x i) (y i)

theorem fields_iff (f : Fin (n+1) ↪ V) (x y : I → Row b (Triple n)) (m : I → Maps b) :
    (∀ j, BundleOK (field f x y m j)) ↔ ready x y m := by
  constructor
  · intro h i k
    exact ⟨(h 0 i k).1, encode_injective (funext fun j ↦ f.injective (h j i k).2)⟩
  · exact fun h j i ↦ (h i).map (fun a ↦ f (encode a j))

variable [CommSemiring R]

def evaluate (f : Fin (n+1) ↪ V) (T : (I → Call (Fin b) V) → R)
    (x y : I → Row b (Triple n)) (m : I → Maps b) : R :=
  ∏ j, T (field f x y m j)

variable {T : (I → Call (Fin b) V) → R} {L : Finset V}

theorem evaluate_eq
    {f : Fin (n+1) ↪ V} (hf : ∀ a, f a ∈ L) (hT : Exact L T)
    (x y : I → Row b (Triple n)) (m : I → Maps b) :
    evaluate f T x y m = if ready x y m then 1 else 0 := by
  unfold evaluate
  have he (j : Fin 3) : T (field f x y m j) =
      if BundleOK (field f x y m j) then 1 else 0 :=
    hT _ (fun _ _ ↦ hf _)
  simp_rw [he]
  by_cases h : ready x y m
  · have h' := (fields_iff f x y m).mpr h
    simp [h,h']
  · have h' := mt (fields_iff f x y m).mp h
    obtain ⟨j,hj⟩ := not_forall.mp h'
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

def reindex (a : I ≃ K) (e : Fin b ≃ Fin n) (F : (K → Call (Fin n) V) → R) :
    (I → Call (Fin b) V) → R :=
  fun c ↦ F (fun i ↦ relabel e (c (a.symm i)))

theorem reindex_exact (a : I ≃ K) (e : Fin b ≃ Fin n) {F : (K → Call (Fin n) V) → R}
    (h : Exact L F) : Exact L (reindex a e F) := by
  intro c hc
  unfold reindex
  rw [h _ (fun i j ↦ hc (a.symm i) (e.symm j))]
  apply if_congr _ rfl rfl
  simp only [BundleOK,good_relabel]
  exact ⟨fun h i ↦ by simpa using h (a i),fun h i ↦ h (a.symm i)⟩

end SuperlinearMcsp.ThreeStage
