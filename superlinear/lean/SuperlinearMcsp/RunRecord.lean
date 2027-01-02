/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RunLinks

/-!
# A certificate for the intermediate and recipient blocks

The local checker sees only the padded block on each side, the two
address maps, and the adjacency checks within each intermediate run.
No destination is annotated on a record.
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open ShiftLeg Router Padding

variable {α : Type*} [LinearOrder α] {ℓ s t : ℕ}

structure Log (ℓ s t : ℕ) (α : Type*) where
  rows : Runs ℓ t α
  mid : Word ℓ → Maps (s+s)
  last : Word ℓ → Maps (s+s)

structure Valid (e : Slots ℓ s t) (x y : Data ℓ s α) (c : Log ℓ s t α) : Prop where
  source : ∀ i, Links (block x i) (flat e c.rows i) (c.mid i)
  target : ∀ i, Links (flat e (jump c.rows) i) (block y i) (c.last i)
  order : ∀ i d, Monotone (c.rows i d)

variable {e : Slots ℓ s t} {x y : Data ℓ s α} {c : Log ℓ s t α}

theorem source_mem (h : Valid e x y c) (i : Word ℓ) (v : α) :
    InBlock x i v ↔ ∃ d, InRun c.rows i d v :=
  (same_iff ..).mp (h.source i).same v

theorem target_mem (h : Valid e x y c) (i : Word ℓ) (v : α) :
    InBlock y i v ↔ ∃ d, InRun c.rows (xor i d) d v :=
  (same_iff ..).mp (fun _ ht ↦ ((h.target i).same _ ht).symm) v

theorem covers (h : Valid e x y c) (v : α) :
    (∃ i, x i = v) ↔ ∃ i, y i = v := by
  constructor
  · rintro ⟨⟨i,j⟩,hj⟩
    obtain ⟨d,hd⟩ := (source_mem h i v).mp ⟨j,hj⟩
    obtain ⟨k,hk⟩ := (target_mem h (xor i d) v).mpr ⟨d,by simpa only [cancel] using hd⟩
    exact ⟨(_,k),hk⟩
  · rintro ⟨⟨i,j⟩,hj⟩
    obtain ⟨d,hd⟩ := (target_mem h i v).mp ⟨j,hj⟩
    obtain ⟨k,hk⟩ := (source_mem h (xor i d) v).mpr ⟨d,hd⟩
    exact ⟨(_,k),hk⟩

theorem Valid.partition (h : Valid e x y c) (hy : Function.Injective y) :
    Partition x y c.rows := by
  intro i d v
  constructor
  · intro hm
    exact ⟨(source_mem h i v).mpr ⟨d,hm⟩,
      (target_mem h (xor i d) v).mpr ⟨d,by simpa only [cancel] using hm⟩⟩
  · rintro ⟨hs,ht⟩
    obtain ⟨a,ha⟩ := (source_mem h i v).mp hs
    have hu := InBlock.unique hy ht
      ((target_mem h (xor i a) v).mpr ⟨a,by simpa only [cancel] using ha⟩)
    rw [xor_comm i, xor_comm i] at hu
    have he : d = a := by simpa only [cancel] using congrArg (fun k ↦ xor k i) hu
    rwa [he]

theorem Valid.rows_once (h : Valid e x y c) (hx : Function.Injective x) (i d : Word ℓ) :
    Once (c.rows i d) :=
  run_once ((h.source i).once (InBlock.once hx i)) d

theorem Valid.rows_eq (h : Valid e x y c) {c' : Log ℓ s t α} (h' : Valid e x y c')
    (hx : Function.Injective x) (hy : Function.Injective y) : c.rows = c'.rows := by
  funext i d
  have he : Same (c.rows i d) (c'.rows i d) := by
    intro v hv
    obtain ⟨a,rfl⟩ := WithTop.ne_top_iff_exists.mp hv
    exact (h.partition hy i d a).trans (h'.partition hy i d a).symm
  exact he.sorted (h.rows_once hx i d) (h'.rows_once hx i d) (h.order i d) (h'.order i d)

theorem Valid.unique (h : Valid e x y c) {c' : Log ℓ s t α} (h' : Valid e x y c')
    (hx : Function.Injective x) (hy : Function.Injective y) : c = c' := by
  obtain ⟨z,m,l⟩ := c
  obtain ⟨z',m',l'⟩ := c'
  have he : z = z' := h.rows_eq h' hx hy
  subst z'
  have hm : m = m' := by
    funext i
    have ho := InBlock.once hx i
    exact (Padding.unique (h.source i).same ho ((h.source i).once ho)).unique
      (h.source i) (h'.source i)
  have hl : l = l' := by
    funext i
    have ho := (h.partition hy).jump.once hx (fun a b ↦ h.rows_once hx (xor a b) b) e i
    exact (Padding.unique (h.target i).same ho (InBlock.once hy i)).unique
      (h.target i) (h'.target i)
  rw [hm,hl]

theorem log_exists (e : Slots ℓ s t) (hx : Function.Injective x) (hy : Function.Injective y)
    (cover : ∀ v, (∃ i, x i = v) ↔ ∃ i, y i = v)
    {z : Runs ℓ t α} (hp : Partition x y z) (hu : ∀ i d, Once (z i d))
    (hm : ∀ i d, Monotone (z i d)) :
    ∃! c, Valid e x y c := by
  have src (i : Word ℓ) : ∃ m, Links (block x i) (flat e z i) m :=
    (Padding.unique (hp.same (fun a ↦ (cover _).mp ⟨a,rfl⟩) e i)
      (InBlock.once hx i) (hp.once hy hu e i)).exists
  have tgt (i : Word ℓ) : ∃ m, Links (flat e (jump z) i) (block y i) m := by
    have hs := hp.jump.same (fun a ↦ (cover _).mpr ⟨a,rfl⟩) e i
    exact (Padding.unique (fun _ ht ↦ (hs _ ht).symm)
      (hp.jump.once hx (fun j d ↦ hu (xor j d) d) e i) (InBlock.once hy i)).exists
  choose m hm' using src
  choose l hl using tgt
  have hv : Valid e x y ⟨z,m,l⟩ := ⟨hm',hl,hm⟩
  exact ⟨_,hv,fun _ h ↦ h.unique hv hx hy⟩

end SuperlinearMcsp.ThreeStage
