/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RunCapacity

/-!
# First and last stage of the sorter

Checks compare adjacent records. The order is strict on real records,
where the initial position is part of the key. It is weak on intervals
that allow a suffix of blanks.
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open ShiftLeg Router Padding

variable {α : Type*} [LinearOrder α] {ℓ s n : ℕ}

def increasing (x : Fin n → α) := ∀ i j : Fin n, i.val+1 = j.val → x i < x j
def nondecreasing (x : Fin n → α) := ∀ i j : Fin n, i.val+1 = j.val → x i ≤ x j

theorem increasing_iff {x : Fin n → α} : increasing x ↔ StrictMono x := by
  constructor
  · intro h
    cases n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n => exact Fin.strictMono_iff_lt_succ.mpr (fun i ↦ h i.castSucc i.succ rfl)
  · exact fun h i j he ↦ h (show i < j by omega)

theorem nondecreasing_iff {x : Fin n → α} : nondecreasing x ↔ Monotone x := by
  constructor
  · intro h
    cases n with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n => exact Fin.monotone_iff_le_succ.mpr (fun i ↦ h i.castSucc i.succ rfl)
  · exact fun h i j he ↦ h (show i ≤ j by omega)

theorem same_order {u v : Fin n → α} (hu : StrictMono u) (hv : StrictMono v)
    (h : ∀ a, (∃ i, u i = a) ↔ ∃ j, v j = a) : u = v := by
  let up := fun a : α ↦ (a : WithTop α)
  have he : Same (up ∘ u) (up ∘ v) := by
    intro a ha
    obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp ha
    simpa [up] using h b
  have hh : Monotone up := fun _ _ h ↦ WithTop.coe_le_coe.mpr h
  have hf := he.sorted (fun _ _ e _ ↦ hu.injective (WithTop.coe_inj.mp e))
    (fun _ _ e _ ↦ hv.injective (WithTop.coe_inj.mp e))
    (hh.comp hu.monotone) (hh.comp hv.monotone)
  exact funext fun i ↦ WithTop.coe_inj.mp (congrFun hf i)

def localCheck (u v : Fin s → α) (m : Maps (s+s)) :=
  Links (pad u) (pad v) m ∧ increasing v

theorem local_forced {u v : Fin s → α} {m : Maps (s+s)} (hu : Function.Injective u)
    (h : localCheck u v m) : v = u ∘ Tuple.sort u := by
  have hs := (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)
  refine same_order (increasing_iff.mp h.2) hs ?_
  intro a
  have he := (pad_mem v a).symm.trans
    ((h.1.same _ WithTop.coe_ne_top).symm.trans (pad_mem u a))
  refine he.trans ⟨?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(Tuple.sort u).symm i,by simp⟩
  · rintro ⟨i,rfl⟩
    exact ⟨Tuple.sort u i,rfl⟩

theorem local_maps {u : Fin s → α} (hu : Function.Injective u) :
    ∃! m, localCheck u (u ∘ Tuple.sort u) m := by
  have hv := hu.comp (Tuple.sort u).injective
  have he : Same (pad u) (pad (u ∘ Tuple.sort u)) := by
    intro a ha
    obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp ha
    rw [pad_mem,pad_mem]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(Tuple.sort u).symm i,by simp⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Tuple.sort u i,rfl⟩
  obtain ⟨m,hm,hu'⟩ := Padding.unique he (pad_once hu) (pad_once hv)
  exact ⟨m,⟨hm,increasing_iff.mpr ((Tuple.monotone_sort _).strictMono_of_injective hv)⟩,
    fun _ h ↦ hu' _ h.1⟩

def row (key : Input ℓ s α) (i : Word ℓ) : Fin s → α :=
  fun j ↦ key (finProdFinEquiv (i,j))

omit [LinearOrder α] in
theorem row_inj {key : Input ℓ s α} (hk : Function.Injective key) (i : Word ℓ) :
    Function.Injective (row key i) :=
  fun _ _ he ↦ congrArg Prod.snd (finProdFinEquiv.injective (hk he))

def firstRows (key : Input ℓ s α) : Data ℓ s α := key ∘ fromSource key

def FirstTest (key : Input ℓ s α) (z : Data ℓ s α) (m : Word ℓ → Maps (s+s)) : Prop :=
  ∀ i, localCheck (row key i) (fun j ↦ z (i,j)) (m i)

theorem first_forced {key : Input ℓ s α} {z : Data ℓ s α} {m : Word ℓ → Maps (s+s)}
    (hk : Function.Injective key) (h : FirstTest key z m) : z = firstRows key := by
  funext p
  exact congrFun (local_forced (row_inj hk p.1) (h p.1)) p.2

theorem first_exists {key : Input ℓ s α} (hk : Function.Injective key) :
    ∃! m, FirstTest key (firstRows key) m := by
  choose m hm hu using fun i ↦ local_maps (row_inj hk i)
  exact ⟨m,hm,fun _ h ↦ funext fun i ↦ hu i _ (h i)⟩

end SuperlinearMcsp.ThreeStage
