/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Compare
import SuperlinearMcsp.OddCost
import SuperlinearMcsp.Switch

/-!
# One comparison flag shared by a record's output bits
-/

noncomputable section

namespace SuperlinearMcsp.Compare

open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {α I : Type} {n a c : ℕ} {A : Set (Table n)}

theorem signal {f : Table n} (h : Build A f a) : Cost A (fun x (_ : Unit) ↦ val (f x)) a := by
  intro B j hB hb
  refine (h B j hB hb).keep (Set.union_subset ?_ (Set.subset_insert _ _)) le_rfl
  rintro _ ⟨i,rfl⟩
  exact Or.inl (funext fun x ↦ Research.WireBuild.right _)

variable [Fintype I]

theorem switch {f : Table n} {u v : Bundle n I} (h : Build A f c)
    (hu : Ready A u) (hv : Ready A v) :
    Cost A (fun x ↦ if f x then u x else v x) (c + Fintype.card I * 3) := by
  apply (signal h).follow
  intro B hB hm
  apply Cost.of_build
  intro i
  have hf : f ∈ B := by
    have he : encoded (fun x (_ : Unit) ↦ val (f x)) () = f :=
      funext fun _ ↦ Research.WireBuild.right _
    exact he ▸ hm ()
  have he : encoded (fun x ↦ if f x then u x else v x) i =
      fun x ↦ (f x && encoded u i x) || (!f x && encoded v i x) := by
    funext x
    rw [Wires.select]
    simp only [encoded]
    split <;> rfl
  rw [he]
  exact gate (gate (ready hf) (ready (hB (hu i))) (· && ·))
    (gate (ready hf) (ready (hB (hv i))) (fun b d ↦ !b && d)) (· || ·)

variable [LinearOrder α]

theorem Available.comparator {E : α → I → ZMod 2} (he : Available E c) :
    OddEven.Comparator E (c + Fintype.card I * 3) := by
  constructor
  · intro n A x y hx hy
    have eq (b : Bits n) : E (min (x b) (y b)) =
        if decide (x b ≤ y b) then E (x b) else E (y b) := by
      simp only [decide_eq_true_eq,min_def,apply_ite E]
    simp_rw [eq]
    exact switch (he.le hx hy) hx hy
  · intro n A x y hx hy
    have eq (b : Bits n) : E (max (x b) (y b)) =
        if decide (x b ≤ y b) then E (y b) else E (x b) := by
      simp only [decide_eq_true_eq,max_def,apply_ite E]
    simp_rw [eq]
    exact switch (he.le hx hy) hy hx

end SuperlinearMcsp.Compare
