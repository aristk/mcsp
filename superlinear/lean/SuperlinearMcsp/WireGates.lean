/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Wires

/-!
# Reusing an arbitrary binary circuit on live wires

All inputs to a copy are available before the copy starts. A live
bundle is charged once regardless of how many times it is read.
-/

noncomputable section

namespace SuperlinearMcsp.Wires

open Research.B2 Research.LookupBank Research.WireBuild
open scoped Classical

variable {I : Type} {n a b : ℕ} {A : Set (Table n)}

def Constants (A : Set (Table n)) := ∀ b : Bool, (fun _ ↦ b) ∈ A

theorem Constants.more {B : Set (Table n)} (h : Constants A) (hs : A ⊆ B) :
    Constants B := fun i ↦ hs (h i)

theorem Constants.fixed (h : Constants A) (v : I → ZMod 2) :
    Ready A (fun _ ↦ v) := fun i ↦ h (bit (v i))

theorem with_constants {f : Table n} (h : ∀ B, A ⊆ B → Constants B → Build B f a) :
    Build A f a := by
  intro B j hB hb
  let C := insert (fun _ ↦ true) (insert (fun _ ↦ false) B)
  have hc : B ⊆ C := fun _ h' ↦ Or.inr (Or.inr h')
  have ht : Constants C := by
    rintro (_|_)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  have hh := h C (hB.trans hc) ht C j (Set.Subset.refl _) ((hb.constant false).constant true)
  exact hh.keep (Set.insert_subset_insert hc) (le_refl _)

theorem copy_circuit {m : ℕ} (c : Circuit m) (t : Bits n → Bits m)
    (ht : ∀ i, (fun x ↦ t x i) ∈ A) :
    Build A (fun x ↦ c.eval (t x)) c.cost := by
  induction c generalizing A with
  | output w =>
    cases w with
    | const b => exact constant b
    | input i => exact ready (ht i)
  | @gate m op u v tail ih =>
    apply with_constants
    intro B hAB hc C j hBC hC
    have haveWire (w : Wire m) : (fun x ↦ w.eval (t x)) ∈ C := by
      cases w with
      | const b => exact hBC (hc b)
      | input i => exact hBC (hAB (ht i))
    let out (x : Bits n) := op (u.eval (t x)) (v.eval (t x))
    let D := insert out C
    have hD : Store D (j + 1) := hC.gate op (haveWire u) (haveWire v)
    let t' : Bits n → Bits (m+1) := fun x ↦ Fin.cases (out x) (t x)
    have ht' (i : Fin (m+1)) : (fun x ↦ t' x i) ∈ D := by
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · exact Or.inl rfl
      · exact Or.inr (hBC (hAB (ht k)))
    have hh := ih t' ht' D _ (Set.Subset.refl _) hD
    exact hh.keep (Set.insert_subset_insert (Set.subset_insert out C))
      (by simp only [Circuit.cost]; omega)

theorem Build_mono {f : Table n} (h : Build A f a) (hle : a ≤ b) : Build A f b :=
  fun B j hs hb ↦ (h B j hs hb).keep (Set.Subset.refl _) (Nat.add_le_add_left hle j)

theorem Cost.use {f : Bundle n I} {g : Table n} (h : Cost A f a)
    (next : ∀ B, A ⊆ B → Ready B f → Build B g b) : Build A g (a+b) := by
  intro B j hB hb
  let C := Set.range (encoded f) ∪ B
  have hc : B ⊆ C := Set.subset_union_right
  have hn := next C (hB.trans hc) (fun i ↦ Or.inl ⟨i,rfl⟩)
  exact (hn C _ (Set.Subset.refl _) (h _ _ hB hb)).keep
    (Set.insert_subset_insert hc) (Nat.add_assoc ..).le

theorem all_gates [Fintype I] (u : I → Table n) (hu : ∀ i, Build A (u i) a) :
    Build A (fun x ↦ decide (∀ i, u i x = true)) (Fintype.card I * (a+1)) := by
  let v (s : Finset I) (x : Bits n) := decide (∀ i ∈ s, u i x = true)
  have eq : (fun x ↦ decide (∀ i, u i x = true)) = v Finset.univ := by
    funext x
    simp [v]
  rw [eq]
  apply combine u hu v (· && ·) true
  · funext x
    simp [v]
  · intro i s _
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [v]

theorem finish {f : Table n} (h : Build (Set.range (fun i : Fin n ↦ fun x : Bits n ↦ x i)) f a) :
    MCSP f a :=
  (h _ _ (Set.Subset.refl _) (start n)).finish (Set.mem_insert _ _) |>
    fun ⟨c,he,hc⟩ ↦ ⟨c,he,by simpa using hc⟩

end SuperlinearMcsp.Wires
