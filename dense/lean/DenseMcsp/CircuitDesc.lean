/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CountDesc
import DenseMcsp.CircuitSLP

set_option linter.unusedSectionVars false

/-!
# Completeness of the depth-first descriptions

Every circuit is evaluated by some description of `descSet`: a depth-first traversal from the
output describes a gate when it is reached for the first time and refers to it by its position
in the list of finished gates afterwards.
-/

namespace DenseMcsp

open Finset Research.B2

/-- Lookup in the environment of a description; two extra leaves are the constants. -/
def getEnv (env : List Bool) (i : ℕ) : Bool :=
  if i < env.length then env.getD i false else decide (i = env.length + 1)

/-- Evaluation of a description: the value, and the environment extended by the new gates. -/
def evalD : List Bool → Desc → Bool × List Bool
  | env, .leaf i => (getEnv env i, env)
  | env, .node g d1 d2 =>
    let r1 := evalD env d1
    let r2 := evalD r1.2 d2
    (g r1.1 r2.1, r2.2 ++ [g r1.1 r2.1])

theorem leaf_mem_descSet (m i : ℕ) (h : i < m + 2) : Desc.leaf i ∈ descSet m 0 := by
  rw [descSet]; simp [h]

theorem node_mem_descSet (m i k' : ℕ) (g : Bool → Bool → Bool) (d1 d2 : Desc)
    (h1 : d1 ∈ descSet m i) (h2 : d2 ∈ descSet (m + i) k') :
    Desc.node g d1 d2 ∈ descSet m (i + k' + 1) := by
  rw [descSet]
  simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_product]
  have e : i + k' - i = k' := by omega
  refine ⟨⟨i, by omega⟩, (g, (d1, d2)), ⟨h1, ?_⟩, rfl⟩
  simpa [e] using h2

section Visit

variable (L : List (Gate × RWire × RWire)) {n : ℕ} (ρ : Fin n → Bool)

/-- The environment after the gates of `S` have been finished. -/
def envOf (S : List ℕ) : List Bool :=
  List.ofFn ρ ++ S.map (gval L (extInput ρ))

theorem envOf_length (S : List ℕ) : (envOf L ρ S).length = n + S.length := by
  simp [envOf]

theorem envOf_append (S T : List ℕ) :
    envOf L ρ (S ++ T) = envOf L ρ S ++ T.map (gval L (extInput ρ)) := by
  simp [envOf]

theorem getEnv_input (S : List ℕ) (i : ℕ) (hi : i < n) :
    getEnv (envOf L ρ S) i = extInput ρ i := by
  have hl : i < (envOf L ρ S).length := by rw [envOf_length]; omega
  simp only [getEnv, hl, ↓reduceIte]
  rw [extInput_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  unfold envOf
  rw [List.getElem?_append_left (by simpa using hi)]

theorem getEnv_gate (S : List ℕ) (t : ℕ) (ht : t ∈ S) :
    getEnv (envOf L ρ S) (n + S.idxOf t) = gval L (extInput ρ) t := by
  have hi : S.idxOf t < S.length := List.idxOf_lt_length_iff.mpr ht
  have hl : n + S.idxOf t < (envOf L ρ S).length := by rw [envOf_length]; omega
  simp only [getEnv, hl, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD]
  unfold envOf
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_eq_getElem hi]

theorem getEnv_false (S : List ℕ) : getEnv (envOf L ρ S) (n + S.length) = false := by
  have hl : ¬ n + S.length < (envOf L ρ S).length := by rw [envOf_length]; omega
  simp only [getEnv, envOf_length]; simp

theorem getEnv_true (S : List ℕ) : getEnv (envOf L ρ S) (n + S.length + 1) = true := by
  have hl : ¬ n + S.length + 1 < (envOf L ρ S).length := by rw [envOf_length]; omega
  simp only [getEnv, envOf_length]; simp

end Visit

section Visit2

variable (L : List (Gate × RWire × RWire)) (n : ℕ)

/-- The traversal claim for gate `j`: from any state `S` of finished gates there is a
description of `j` that finishes exactly the gates `new`. -/
def Vis (j : ℕ) : Prop :=
  ∀ S : List ℕ, S.Nodup → ∃ (d : Desc) (new : List ℕ),
    d ∈ descSet (n + S.length) new.length ∧ new.Nodup ∧ (∀ t ∈ new, t ≤ j ∧ t ∉ S) ∧
    ∀ ρ : Fin n → Bool,
      evalD (envOf L ρ S) d = (gval L (extInput ρ) j, envOf L ρ (S ++ new))

theorem vis_op (j : ℕ) (hj : ∀ i < j, Vis L n i) (w : RWire) :
    ∀ S : List ℕ, S.Nodup → ∃ (d : Desc) (new : List ℕ),
    d ∈ descSet (n + S.length) new.length ∧ new.Nodup ∧ (∀ t ∈ new, t < j ∧ t ∉ S) ∧
    ∀ ρ : Fin n → Bool, evalD (envOf L ρ S) d = (rvAt (gval L (extInput ρ)) (extInput ρ) j w,
      envOf L ρ (S ++ new)) := by
  intro S hS
  cases w with
  | inr c =>
    refine ⟨.leaf (n + S.length + if c then 1 else 0), [], ?_, by simp, by simp, ?_⟩
    · exact leaf_mem_descSet _ _ (by split_ifs <;> simp)
    · intro ρ; cases c <;> simp [evalD, rvAt, getEnv_false, getEnv_true]
  | inl r =>
    by_cases hr : r < j
    · obtain ⟨d, new, hd, hn, hb, he⟩ := hj (j - 1 - r) (by omega) S hS
      refine ⟨d, new, hd, hn, fun t ht => ⟨by have := (hb t ht).1; omega, (hb t ht).2⟩, ?_⟩
      intro ρ; simp [rvAt, hr, he ρ]
    · by_cases hn : r - j < n
      · refine ⟨.leaf (r - j), [], leaf_mem_descSet _ _ (by omega), by simp, by simp, ?_⟩
        intro ρ; simp [evalD, rvAt, hr, getEnv_input L ρ S _ hn]
      · refine ⟨.leaf (n + S.length), [], leaf_mem_descSet _ _ (by omega), by simp, by simp, ?_⟩
        intro ρ; simp [evalD, rvAt, hr, getEnv_false, extInput, hn]

theorem vis_all (j : ℕ) : Vis L n j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro S hS
    by_cases hjS : j ∈ S
    · refine ⟨.leaf (n + S.idxOf j), [], ?_, by simp, by simp, ?_⟩
      · have : S.idxOf j < S.length := List.idxOf_lt_length_iff.mpr hjS
        exact leaf_mem_descSet _ _ (by omega)
      · intro ρ; simp [evalD, getEnv_gate L ρ S j hjS]
    · rcases hL : L[j]? with _ | ⟨g, a, b⟩
      · refine ⟨.leaf (n + S.length), [], leaf_mem_descSet _ _ (by omega), by simp, by simp, ?_⟩
        intro ρ
        rw [gval_eq, hL]
        simp [evalD, getEnv_false]
      · obtain ⟨d1, new1, hd1, hn1, hb1, he1⟩ := vis_op L n j ih a S hS
        have hS1 : (S ++ new1).Nodup := by
          rw [List.nodup_append]
          exact ⟨hS, hn1, fun a ha b hb h => (hb1 b hb).2 (h ▸ ha)⟩
        obtain ⟨d2, new2, hd2, hn2, hb2, he2⟩ := vis_op L n j ih b (S ++ new1) hS1
        have hjn1 : j ∉ new1 := fun h => by have := (hb1 j h).1; omega
        have hjn2 : j ∉ new2 := fun h => by have := (hb2 j h).1; omega
        refine ⟨.node g d1 d2, new1 ++ new2 ++ [j], ?_, ?_, ?_, ?_⟩
        · have hd2' : d2 ∈ descSet (n + S.length + new1.length) new2.length := by
            simpa [List.length_append, Nat.add_assoc] using hd2
          have := node_mem_descSet (n + S.length) new1.length new2.length g d1 d2 hd1 hd2'
          have e : (new1 ++ new2 ++ [j]).length = new1.length + new2.length + 1 := by
            simp only [List.length_append, List.length_singleton]
          rw [e]; exact this
        · rw [List.nodup_append]
          refine ⟨?_, by simp, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hn1, hn2, fun a ha b hb h => (hb2 b hb).2 (List.mem_append_right _ (h ▸ ha))⟩
          · intro t ht t' ht' h
            simp only [List.mem_singleton] at ht'
            subst ht'; subst h
            rcases List.mem_append.mp ht with h | h
            · exact hjn1 h
            · exact hjn2 h
        · intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with (ht | ht) | ht
          · exact ⟨by have := (hb1 t ht).1; omega, (hb1 t ht).2⟩
          · exact ⟨by have := (hb2 t ht).1; omega,
              fun h => (hb2 t ht).2 (List.mem_append_left _ h)⟩
          · subst ht; exact ⟨le_rfl, hjS⟩
        · intro ρ
          have hv : gval L (extInput ρ) j =
              g (rvAt (gval L (extInput ρ)) (extInput ρ) j a)
                (rvAt (gval L (extInput ρ)) (extInput ρ) j b) := by
            rw [gval_eq, hL]
          simp only [evalD, he1 ρ, he2 ρ, hv]
          simp [envOf, List.map_append, List.append_assoc]
          exact hv.symm

end Visit2

/-- Every circuit is computed by a description with at most `cost` gates, chosen independently
of the input. -/
theorem circuit_desc {n : ℕ} (c : Circuit n) :
    ∃ (d : Desc) (k : ℕ), k ≤ c.cost ∧ d ∈ descSet n k ∧
      ∀ ρ : Fin n → Bool, c.eval ρ = (evalD (List.ofFn ρ) d).1 := by
  obtain ⟨d, new, hd, hn, hb, he⟩ :=
    vis_op (circGates c) n c.cost (fun i _ => vis_all (circGates c) n i) (circOutRel c) []
      List.nodup_nil
  refine ⟨d, new.length, ?_, by simpa using hd, fun ρ => ?_⟩
  · have hsub : new.toFinset ⊆ Finset.range c.cost := fun t ht => by
      simpa using (hb t (List.mem_toFinset.mp ht)).1
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hn, Finset.card_range] at this
  · rw [circuit_eval_gval]
    have := he ρ
    simp only [envOf, List.map_nil, List.append_nil] at this
    rw [this]

/-- The finite set of descriptions covering all circuits of cost at most `s`. -/
theorem circuit_cover (n s : ℕ) :
    ∃ D : Finset Desc, D.card ≤ ∑ k ∈ Finset.range (s + 1), descCount n k ∧
      ∀ c : Circuit n, c.cost ≤ s → ∃ d ∈ D, ∀ ρ : Fin n → Bool,
        c.eval ρ = (evalD (List.ofFn ρ) d).1 := by
  refine ⟨(Finset.range (s + 1)).biUnion (descSet n), ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => card_descSet k n)
  · intro c hc
    obtain ⟨d, k, hk, hd, he⟩ := circuit_desc c
    exact ⟨d, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hd⟩, he⟩

end DenseMcsp
