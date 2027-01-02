/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Bank
import DenseMcsp.StoreOps
import Research.Circuits.WireBuild

/-!
# Combining the two existing circuit libraries

A bundle of wires can use any finite indexing, including a product for
the word and bit indices. Costs measure additional binary gates. The
ambient store remains available to every subsequent construction.
-/

noncomputable section

namespace SuperlinearMcsp.Wires

open Research.B2 Research.LookupBank Research.WireBuild
open scoped Classical

variable {I J : Type} {n a b : ℕ} {A B : Set (Table n)}

abbrev Bundle (n : ℕ) (I : Type) := Bits n → I → ZMod 2

def encoded (f : Bundle n I) (i : I) (x : Bits n) := bit (f x i)

def Ready (A : Set (Table n)) (f : Bundle n I) := ∀ i, encoded f i ∈ A

def Cost (A : Set (Table n)) (f : Bundle n I) (c : ℕ) :=
  ∀ B j, A ⊆ B → Store B j → Store (Set.range (encoded f) ∪ B) (j + c)

variable {f : Bundle n I} {g : Bundle n J}

theorem Ready.more (h : Ready A f) (hs : A ⊆ B) : Ready B f := fun i ↦ hs (h i)

theorem Ready.rewire (h : Ready A f) (s : J → I) : Ready A (fun x i ↦ f x (s i)) :=
  fun i ↦ h (s i)

theorem Ready.free (h : Ready A f) : Cost A f 0 := by
  intro B j hs hb
  refine hb.keep (Set.union_subset ?_ (Set.Subset.refl _)) (le_refl _)
  rintro _ ⟨i,rfl⟩
  exact hs (h i)

theorem Cost.more (h : Cost A f a) (hs : A ⊆ B) : Cost B f a :=
  fun C j hC ↦ h C j (hs.trans hC)

theorem Cost.mono (h : Cost A f a) (hle : a ≤ b) : Cost A f b :=
  fun B j hs hb ↦ (h B j hs hb).keep (Set.Subset.refl _) (Nat.add_le_add_left hle j)

theorem Cost.rewire (h : Cost A f a) (s : J → I) : Cost A (fun x i ↦ f x (s i)) a := by
  intro B j hs hb
  refine (h B j hs hb).keep (Set.union_subset_union_left _ ?_) (le_refl _)
  rintro _ ⟨i,rfl⟩
  exact ⟨s i,rfl⟩

theorem Cost.follow (h : Cost A f a) (next : ∀ B, A ⊆ B → Ready B f → Cost B g b) :
    Cost A g (a + b) := by
  intro B j hs hb
  let C := Set.range (encoded f) ∪ B
  have hc : B ⊆ C := Set.subset_union_right
  have hn := next C (hs.trans hc) (fun i ↦ Or.inl ⟨i,rfl⟩)
  exact (hn C _ (Set.Subset.refl _) (h _ _ hs hb)).keep
    (Set.union_subset_union_right _ hc) (Nat.add_assoc ..).le

theorem Cost.of_build [Fintype I] (h : ∀ i, Build A (encoded f i) a) :
    Cost A f (Fintype.card I * a) := by
  intro B j hs hb
  exact hb.bulk _ _ (fun i C k hC ↦ h i C k (hs.trans hC))

theorem Cost.parallel [Fintype I] {u : Bundle n (I × J)}
    (h : ∀ i, Cost A (fun x j ↦ u x (i,j)) a) :
    Cost A u (Fintype.card I * a) := by
  intro B j hs hb
  have hh := DenseMcsp.Store.bulk_sets hb
    (fun i ↦ Set.range (encoded (fun x k ↦ u x (i,k)))) a
    (fun i C k hC ↦ h i C k (hs.trans hC))
  refine hh.keep (Set.union_subset_union_left _ ?_) (le_refl _)
  rintro _ ⟨⟨i,k⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,k,rfl⟩

theorem Ready.compute (h : Ready A f) {G : (I → ZMod 2) → J → ZMod 2}
    (hc : DenseMcsp.SC G a) : Cost A (fun x ↦ G (f x)) a := by
  intro B k hs hb
  obtain ⟨w, hw, hstore⟩ := hc n (encoded f) B k hb (fun i ↦ hs (h i))
  have he : encoded (fun x ↦ G (f x)) = w := by
    funext j x
    have hh : (fun i ↦ DenseMcsp.val (encoded f i x)) = f x :=
      funext fun _ ↦ Research.WireBuild.left _
    change bit (G (f x) j) = w j x
    rw [← hh, ← hw x j]
    exact Research.WireBuild.right _
  rwa [he]

end SuperlinearMcsp.Wires
