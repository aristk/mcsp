/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassOptimal
import SuperlinearMcsp.DepthCount
import SuperlinearMcsp.Threshold

/-!
# Depth optimality on the required YES family
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow

variable {n : ℕ} {c m : ℝ}

/-- Repeating the list with the identity permutation puts one distinct
positive table in the subcube for every assignment to its free data. -/
theorem Shape.family (u : Shape n c m) :
    ∃ f : Bits (2^u.h*u.w+u.F) → Table n, Function.Injective f ∧
      ∀ x, small (f x) (limit n c) (lower n c) ∧ pattern n c m (f x) := by
  obtain ⟨a,d,e,idx,_,_,hh,hs⟩ := u.plan.synthesize (Nat.add_sub_of_le u.high) u.room
  let T := 2^a*(2^d*u.w)
  let pairs := fun y : Bits T ↦ Fin.append y y
  let input := fun x : Bits u.F × Bits T ↦ (x.1,pairs x.2 ∘ reindex e u.w)
  let f := fun x : Bits u.F × Bits T ↦ table idx (2^u.h*u.w) (input x).1 (input x).2
  have hi : Function.Injective f := by
    intro x y he
    have hz : input x = input y := Filler.injective idx u.room he
    have hx := congrArg Prod.fst hz
    refine Prod.ext hx ?_
    have ht : pairs x.2 = pairs y.2 := by
      funext i
      obtain ⟨j,rfl⟩ := (reindex e u.w).surjective i
      exact congrFun (congrArg Prod.snd hz) j
    funext j
    simpa only [pairs,Fin.append_left] using congrFun ht (Fin.castAdd T j)
  have he (x : Bits u.F × Bits T) : small (f x) (limit n c) (lower n c) ∧ pattern n c m (f x) := by
    have hp : Permuted (2^a) (2^d*u.w) (pairs x.2) := by
      refine ⟨Equiv.refl _,fun i j ↦ ?_⟩
      exact (Fin.append_left x.2 x.2 (finProdFinEquiv (i,j))).trans
        (Fin.append_right x.2 x.2 (finProdFinEquiv (i,j))).symm
    obtain ⟨hsize,hp'⟩ := (hs x.1 (pairs x.2)).2 hp
    refine ⟨hsize,?_⟩
    rw [pattern,← u.rows,← u.width,← u.tail]
    exact hp'
  have ht : 2^u.h*u.w = T := by dsimp [T]; rw [hh,pow_add,mul_assoc]
  let q : Bits (2^u.h*u.w+u.F) ≃ Bits u.F × Bits T :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Filler.size,Filler.size,Filler.size,
      ← pow_add,ht,add_comm T])
  exact ⟨f ∘ q,hi.comp q.injective,fun x ↦ he (q x)⟩

end SuperlinearMcsp.RowClass

namespace SuperlinearMcsp.Main

open Research.B2 Filler Shallow
open RowClass (limit)

/-- A family with 2^M distinct tables simultaneously meeting the size,
depth and list promises. The map indexes the entire family before
any outer circuit is chosen. -/
theorem depth_family :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      let M := wordCount n m * wordWidth n m + fillerLength n c m
      3*c*2^n < 4*(M:ℝ) ∧ ∃ f : Bits M → Table n, Function.Injective f ∧
        ∀ x, small (f x) (limit n c) (lower n c) ∧ pattern n c m (f x) := by
  obtain ⟨B,N,h⟩ := RowClass.shapes
  refine ⟨B+1,by positivity,N+64,?_⟩
  intro n hn c hc hc' m hm M
  have hp : 0 < m := lt_min hc (sub_pos.mpr hc')
  obtain ⟨u⟩ := h n (by omega) c m hp (min_le_left _ _) (min_le_right _ _)
    (Claims.real_margin (by omega) hm)
  have he : M = 2^u.h*u.w+u.F := by rw [u.rows,u.width,u.tail]
  rw [he]
  exact ⟨u.data_lower (by omega) hp (min_le_left _ _),u.family⟩

/-- Even with unlimited size, a depth bound covering all YES tables
of Corollary 4 can save at most eleven levels. -/
theorem depth_optimal :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ D : ℕ, (∀ X : Table n, small X (limit n c) (lower n c) → pattern n c m X →
        ∃ C : Circuit n, C.eval = X ∧ depth C ≤ D) →
          ⌊Real.log (c * (2:ℝ)^n / (Real.log (n:ℝ) / Real.log 2)) / Real.log 2⌋₊ ≤ D := by
  obtain ⟨B,hB,N,h⟩ := depth_family
  refine ⟨B,hB,N+1024,?_⟩
  intro n hn c hc hc' m hm D hd
  obtain ⟨hM,f,hi,hf⟩ := h n (by omega) c hc hc' hm
  have bound := depth_count f hi (fun x ↦ hd (f x) (hf x).1 (hf x).2)
  rw [Filler.size] at bound
  exact Nat.le_of_add_le_add_right (RowClass.optimal (by omega) hc hM bound)

end SuperlinearMcsp.Main
