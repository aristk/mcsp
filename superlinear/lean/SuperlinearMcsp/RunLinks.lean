/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RunRows
import SuperlinearMcsp.Destinations

/-!
# Cutting up a padded block into fixed-width runs

The shift on run d uses XOR with d in both directions. Each real
record can be found on either side of a link, regardless of which
direction the address maps were guessed in.
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open ShiftLeg Router Padding
variable {α : Type*} {ℓ s t : ℕ}

abbrev Runs (ℓ t : ℕ) (α : Type*) := Word ℓ → Word ℓ → Row t α
abbrev Slots (ℓ s t : ℕ) := Word ℓ × Fin t ≃ Fin (s+s)
abbrev Data (ℓ s : ℕ) (α : Type*) := Grid (2^ℓ) s → α

def jump (z : Runs ℓ t α) : Runs ℓ t α :=
  fun i d ↦ z (xor i d) d

@[simp] theorem jump_jump (z : Runs ℓ t α) : jump (jump z) = z := by
  funext i d
  simp [jump]

def block (x : Data ℓ s α) (i : Word ℓ) : Row (s+s) α :=
  pad (fun j ↦ x (i,j))

def flat (e : Slots ℓ s t) (z : Runs ℓ t α) (i : Word ℓ) : Row (s+s) α :=
  fun j ↦ z i (e.symm j).1 (e.symm j).2

def InBlock (x : Data ℓ s α) (i : Word ℓ) (v : α) := ∃ j, x (i,j) = v
def InRun (z : Runs ℓ t α) (i d : Word ℓ) (v : α) := ∃ j, z i d j = ↑v

variable {x y : Data ℓ s α} {z : Runs ℓ t α} {e : Slots ℓ s t}

theorem InBlock.unique (hx : Function.Injective x) {i j : Word ℓ} {v : α}
    (hi : InBlock x i v) (hj : InBlock x j v) : i = j := by
  obtain ⟨_,ha⟩ := hi
  obtain ⟨_,hb⟩ := hj
  exact congrArg Prod.fst (hx (ha.trans hb.symm))

theorem InBlock.once (hx : Function.Injective x) (i : Word ℓ) :
    Once (block x i) :=
  pad_once (fun _ _ he ↦ congrArg Prod.snd (hx he))

theorem flat_mem (e : Slots ℓ s t) (z : Runs ℓ t α) (i : Word ℓ) (v : α) :
    (∃ j, flat e z i j = ↑v) ↔ ∃ d, InRun z i d v := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(e.symm j).1,(e.symm j).2,hj⟩
  · rintro ⟨d,j,hj⟩
    exact ⟨e (d,j), by simpa [flat] using hj⟩

theorem same_iff (e : Slots ℓ s t) (z : Runs ℓ t α) (x : Data ℓ s α) (i : Word ℓ) :
    Same (block x i) (flat e z i) ↔
      ∀ v, InBlock x i v ↔ ∃ d, InRun z i d v := by
  have he (v : α) : (∃ j, block x i j = ↑v) ↔ InBlock x i v := pad_mem _ _
  constructor
  · intro h v
    exact (he v).symm.trans ((h _ WithTop.coe_ne_top).trans (flat_mem ..))
  · intro h v hv
    obtain ⟨a,rfl⟩ := WithTop.ne_top_iff_exists.mp hv
    exact (he a).trans ((h a).trans (flat_mem ..).symm)

theorem flat_once (e : Slots ℓ s t) (z : Runs ℓ t α) (i : Word ℓ)
    (ho : ∀ d, Once (z i d)) (hsep : ∀ d d' v, InRun z i d v → InRun z i d' v → d = d') :
    Once (flat e z i) := by
  intro j k
  obtain ⟨⟨d,a⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨d',b⟩,rfl⟩ := e.surjective k
  simp only [flat,Equiv.symm_apply_apply]
  intro he hn
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
  obtain rfl := hsep d d' v ⟨a,hv.symm⟩ ⟨b,he.symm.trans hv.symm⟩
  rw [ho d he hn]

theorem run_once {i : Word ℓ} (h : Once (flat e z i)) (d : Word ℓ) :
    Once (z i d) := by
  intro a b he hn
  have hab : e (d,a) = e (d,b) := h (by simpa [flat] using he) (by simpa [flat] using hn)
  exact congrArg Prod.snd (e.injective hab)

/-- Real keys determine their runs by the two block memberships. -/
def Partition (x y : Data ℓ s α) (z : Runs ℓ t α) : Prop :=
  ∀ i d v, InRun z i d v ↔ InBlock x i v ∧ InBlock y (xor i d) v

theorem Partition.jump {z : Runs ℓ t α} (h : Partition x y z) : Partition y x (jump z) := by
  intro i d v
  change InRun z (xor i d) d v ↔ _
  rw [h, cancel, and_comm]

theorem Partition.once (h : Partition x y z) (hy : Function.Injective y)
    (ho : ∀ i d, Once (z i d)) (e : Slots ℓ s t) (i : Word ℓ) :
    Once (flat e z i) := by
  apply flat_once _ _ _ (ho i)
  intro d d' v hd hd'
  have he := InBlock.unique hy ((h _ _ _).mp hd).2 ((h _ _ _).mp hd').2
  rw [xor_comm i, xor_comm i] at he
  simpa only [cancel] using congrArg (fun k ↦ xor k i) he

theorem Partition.same (h : Partition x y z) (cover : ∀ a, ∃ b, y b = x a)
    (e : Slots ℓ s t) (i : Word ℓ) : Same (block x i) (flat e z i) := by
  rw [same_iff]
  intro v
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨⟨k,b⟩,hb⟩ := cover (i,j)
    refine ⟨xor k i,(h _ _ _).mpr ⟨⟨j,rfl⟩,?_⟩⟩
    rw [xor_comm i,cancel]
    exact ⟨b,hb⟩
  · rintro ⟨d,hd⟩
    exact ((h _ _ _).mp hd).1

end SuperlinearMcsp.ThreeStage
