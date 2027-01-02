/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RunRecord

/-!
# Constructing a legal sorting record from the row capacity bound
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open ShiftLeg Router Padding Finset

variable {α : Type*} [LinearOrder α] {ℓ s t : ℕ}

abbrev Input (ℓ s : ℕ) (α : Type*) := Fin (2^ℓ*s) → α

def incoming (key : Input ℓ s α) : Data ℓ s α :=
  key ∘ fromSource key ∘ (middle ℓ s).symm

def outgoing (key : Input ℓ s α) : Data ℓ s α :=
  key ∘ Tuple.sort key ∘ finProdFinEquiv

variable {key : Input ℓ s α}

theorem incoming_inj (hk : Function.Injective key) : Function.Injective (incoming key) :=
  hk.comp ((fromSource key).injective.comp (middle ℓ s).symm.injective)

theorem outgoing_inj (hk : Function.Injective key) : Function.Injective (outgoing key) :=
  hk.comp ((Tuple.sort key).injective.comp finProdFinEquiv.injective)

theorem on_source (key : Input ℓ s α) (a : Grid (2^ℓ) s) :
    incoming key (middle ℓ s a) = key (fromSource key a) := by
  simp [incoming]

theorem on_recipient (key : Input ℓ s α) (a : Grid (2^ℓ) s) :
    outgoing key (destination key a) = key (fromSource key a) := by
  simp only [outgoing,destination,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem in_range (key : Input ℓ s α) (v : α) :
    (∃ i, incoming key i = v) ↔ ∃ i, outgoing key i = v := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := (middle ℓ s).surjective i
    exact ⟨destination key a,(on_recipient key a).trans (on_source key a).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := (destination key).surjective i
    exact ⟨middle ℓ s a,(on_source key a).trans (on_recipient key a).symm⟩

def selected (key : Input ℓ s α) (i d : Word ℓ) :=
  univ.filter (fun a : Grid (2^ℓ) s ↦
    (destination key a).1 = xor i d ∧ (middle ℓ s a).1 = i)

def values (key : Input ℓ s α) (i d : Word ℓ) : Finset α :=
  (selected key i d).image (key ∘ fromSource key)

theorem values_le (hk : Function.Injective key) (hsize : 2^ℓ*2^ℓ ≤ s) (i d : Word ℓ) :
    (values key i d).card ≤ 2*s / 2^ℓ := by
  refine card_image_le.trans (le_trans ?_ (enough hk hsize i d))
  unfold selected
  rw [card_filter,Fintype.sum_prod_type]
  simp only [runPart,rowPart,filter_filter,card_filter,Function.comp_apply,le_refl]

theorem mem_values (hk : Function.Injective key) (i d : Word ℓ) (v : α) :
    v ∈ values key i d ↔
      InBlock (incoming key) i v ∧ InBlock (outgoing key) (xor i d) v := by
  constructor
  · intro hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨hd,hi⟩ := (mem_filter.mp ha).2
    constructor
    · exact ⟨(middle ℓ s a).2,by rw [← hi,Prod.mk.eta]; exact on_source _ _⟩
    · exact ⟨(destination key a).2,by rw [← hd,Prod.mk.eta]; exact on_recipient _ _⟩
  · rintro ⟨⟨j,rfl⟩,ht⟩
    obtain ⟨a,ha⟩ := (middle ℓ s).surjective (i,j)
    have hv : key (fromSource key a) = incoming key (i,j) :=
      (on_source key a).symm.trans (congrArg (incoming key) ha)
    have hd : (destination key a).1 = xor i d :=
      InBlock.unique (outgoing_inj hk)
        ⟨(destination key a).2,(on_recipient key a).trans hv⟩ ht
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hd,congrArg Prod.fst ha⟩,hv⟩

theorem legal (e : Slots ℓ s t) (hk : Function.Injective key)
    (hsize : 2^ℓ * 2^ℓ ≤ s) (ht : 2*s / 2^ℓ ≤ t) :
    ∃! c, Valid e (incoming key) (outgoing key) c := by
  let z : Runs ℓ t α := fun i d ↦ fill t (values key i d)
  have hp : Partition (incoming key) (outgoing key) z :=
    fun i d v ↦ (fill_mem ((values_le hk hsize i d).trans ht) v).trans (mem_values hk i d v)
  exact log_exists e (incoming_inj hk) (outgoing_inj hk) (in_range key)
    hp (fun _ _ ↦ fill_once ..) (fun _ _ ↦ fill_order ..)

end SuperlinearMcsp.ThreeStage
