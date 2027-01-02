/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.LeafRecord

/-!
# The gate bound for an exact leaf

All four banks are supplied as live wires. No guesses, other batch
nodes or calls to sparse circuits are needed here.
-/

noncomputable section

namespace SuperlinearMcsp.Leaf

open OddEven RecordPins Compare BatchRows
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {n h w : ℕ} {A : Set (Table n)}

theorem compare_all {I : Type} [Fintype I] {u v : Bundle n I}
    (hu : Ready A u) (hv : Ready A v) :
    Build A (fun x ↦ decide (u x = v x)) (Fintype.card I * 2) := by
  let f (i : I) (x : Bits n) := encoded u i x == encoded v i x
  have hc : ∀ i, Build A (f i) 1 :=
    fun i ↦ gate (ready (hu i)) (ready (hv i)) (· == ·)
  have he : (fun x ↦ decide (u x = v x)) = fun x ↦ decide (∀ i, f i x = true) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,f,beq_iff_eq,encoded]
    exact ⟨fun h i ↦ by rw [h],fun h ↦ funext fun i ↦
      Function.LeftInverse.injective Research.WireBuild.left (h i)⟩
  rw [he]
  exact all_gates f hc

theorem verify {x y : Bits n → Line h (Item h w)}
    (hx : Live A (encode h w) x) (hy : Live A (encode h w) y) :
    Build A (fun b ↦ decide (x b = y b)) (2^h*(2*h+w)*2) := by
  have he (b) : wires (encode h w) x b = wires (encode h w) y b ↔ x b = y b := by
    constructor
    · exact fun hxy ↦ funext fun i ↦ injective h w (funext fun j ↦ congrFun hxy (i,j))
    · intro he
      funext i
      simp only [wires,he]
  have hc := compare_all hx hy
  simp only [he,Fintype.card_prod,Field,Fintype.card_sum,Fintype.card_fin] at hc
  rwa [show 2*h+w = h + (h+w) by omega]

structure Supplied (A : Set (Table n)) (c : Bits n → Call h w) : Prop where
  a : ∀ i, Ready A (fun b ↦ bits h ((c b).a i))
  p : ∀ i, Ready A (fun b ↦ bits h ((c b).p i))
  x : ∀ i, Ready A (fun b ↦ (c b).x i)
  y : ∀ i, Ready A (fun b ↦ (c b).y i)

theorem Supplied.more {B : Set (Table n)} {c : Bits n → Call h w}
    (hs : Supplied A c) (hb : A ⊆ B) : Supplied B c :=
  ⟨fun i ↦ (hs.a i).more hb,fun i ↦ (hs.p i).more hb,
    fun i ↦ (hs.x i).more hb,fun i ↦ (hs.y i).more hb⟩

theorem live_record {a i : Bits n → Key h} {x : Bits n → BinaryAddress w}
    (ha : Ready A (bits h ∘ a)) (hi : Ready A (bits h ∘ i)) (hx : Ready A x) :
    Ready A (fun b ↦ encode h w (record (a b) (i b) (x b))) := by
  rintro (j|j|j)
  · exact ha j
  · exact hi j
  · have he : encoded (fun b ↦ encode h w (record (a b) (i b) (x b))) (.inr (.inr j)) =
        encoded x j := funext fun b ↦ congrArg bit (payload (a b) (i b) (x b) j)
    rw [he]
    exact hx j

theorem leaf_budget (hh : 1 ≤ h) (hw : h ≤ w) :
    sortBudget h (7*(2*h+w)) + 2^h*(2*h+w)*2 ≤ 27 * 2^h * w * h^2 := by
  have hs : 1 ≤ h^2 := Nat.one_le_pow 2 h hh
  have hu : 7*h^2+2 ≤ 9*h^2 := by omega
  calc
    _ = (7*h^2+2) * (2^h * (2*h+w)) := by
      unfold sortBudget
      rw [Nat.add_mul]
      ac_rfl
    _ ≤ 9*h^2 * (2^h * (3*w)) :=
      Nat.mul_le_mul hu (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [show (27 : ℕ) = 9*3 by decide]; ac_rfl

theorem build (hh : 1 ≤ h) (hw : h ≤ w)
    (c : Bits n → Call h w) (hc : Supplied A c) :
    Build A (fun b ↦ decide (BatchRows.sorted (c b))) (27 * 2^h * w * h^2) := by
  apply with_constants
  intro B hB hb
  have hs := hc.more hB
  have hu : Live B (encode h w) (source ∘ c) := by
    rintro ⟨i,j⟩
    exact live_record (a := fun b ↦ (c b).a i) (i := fun _ ↦ i)
      (hs.a i) (hb.fixed _) (hs.x i) j
  have hv : Live B (encode h w) (target ∘ c) := by
    rintro ⟨i,j⟩
    exact live_record (a := fun _ ↦ i) (i := fun b ↦ (c b).p i)
      (hb.fixed _) (hs.p i) (hs.y i) j
  apply Build_mono _ (leaf_budget hh hw)
  apply ((comparator h w).sort_cost _ _ hu).use
  intro D hD hz
  have he (b) : sort h ((source ∘ c) b) = (target ∘ c) b ↔ BatchRows.sorted (c b) := leaf_iff _
  simpa only [he] using verify hz (hv.more hD)

end SuperlinearMcsp.Leaf
