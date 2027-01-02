/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Missing
import Mathlib.Data.Fintype.Sum

/-!
# An explicit list of all relation calls

The index type counts repetitions. Each of the four triples calls the
relation on its three arguments, on a sum, then on both splice orders
for every mask. Together with the two calls on the seed this takes 730
independent uses, regardless of the dimensions and of the field.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Disagreements
open scoped Classical

abbrev Tag := Unit ⊕ Fin 48 ⊕ (Fin 5 × Fin 8)
abbrev Probe := Fin 4 ⊕ (Tag × Bool)
abbrev Visit := Bool ⊕ (Fin 4 × Probe)

theorem visit_count : Fintype.card Visit = 730 := by
  simp [Visit, Probe, Tag]

variable {X K W : Type*}

def maskAt (e : X ≃ K × W) (addr : K ↪ Binary W) (τ : Fin 48 → Equiv.Perm W)
    (code : Code (Binary W) W) (u : Base X K) (z : Pair X) : Tag → Pair X
  | .inl _ => z
  | .inr (.inl i) => (z.1 ∘ inner e (τ i), z.2 ∘ inner e (τ i))
  | .inr (.inr (l,r)) =>
    (piece e code (left e addr u z l) r, piece e code (right e addr u z l) r)

variable {e : X ≃ K × W} {addr : K ↪ Binary W} {τ : Fin 48 → Equiv.Perm W}
  {code : Code (Binary W) W} {u : Base X K} {z : Pair X}

theorem mask_at {x y : Cube X} :
    Masks e addr τ code u z x y ↔ ∃ i, maskAt e addr τ code u z i = (x,y) := by
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨l,r,rfl,rfl⟩)
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr (.inl i),rfl⟩
    · exact ⟨.inr (.inr (l,r)),rfl⟩
  · rintro ⟨i,h⟩
    have hx := (congrArg Prod.fst h).symm
    have hy := (congrArg Prod.snd h).symm
    rcases i with _ | i | ⟨l,r⟩
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr (Or.inl ⟨i,hx,hy⟩)
    · exact Or.inr (Or.inr ⟨l,r,hx,hy⟩)

variable [Fintype X] [DecidableEq X]

def probe (e : X ≃ K × W) (addr : K ↪ Binary W) (τ : Fin 48 → Equiv.Perm W)
    (code : Code (Binary W) W) (u : Base X K) (z U V : Pair X) : Probe → Pair X
  | .inl i => ![z,U,V,U+V] i
  | .inr (i,b) =>
    let m := maskAt e addr τ code u z i
    if b then splice (support m.1) (support m.2) U V else
      splice (support m.1) (support m.2) V U

variable {S : Finset (Pair X)} {U V : Pair X}

theorem probe_iff :
    (∀ i, probe e addr τ code u z U V i ∈ S) ↔
      Passes S (Masks e addr τ code u) z U V := by
  constructor
  · intro h
    refine ⟨h (.inl 0), h (.inl 1), h (.inl 2), h (.inl 3), ?_⟩
    intro x y hm
    obtain ⟨i,hi⟩ := mask_at.mp hm
    have hh := And.intro (h (.inr (i,true))) (h (.inr (i,false)))
    simpa [probe, hi] using hh
  · rintro ⟨hz,hU,hV,hp,hm⟩ (i | ⟨i,b⟩)
    · fin_cases i
      · exact hz
      · exact hU
      · exact hV
      · exact hp
    · have h := hm _ _ (mask_at.mpr ⟨i,rfl⟩)
      cases b
      · exact h.2
      · exact h.1

def visits (e : X ≃ K × W) (addr : K ↪ Binary W) (τ : Fin 48 → Equiv.Perm W)
    (code : Code (Binary W) W) (u : Base X K) (t : Lists X) : Visit → Pair X
  | .inl b => if b then u.seed else u.seed + u.data
  | .inr (k,i) =>
    let p := probe e addr τ code u
    ![p t.z₁ t.z₂ t.z₃, p t.z₂ t.z₁ t.z₃, p t.z₃ t.z₄ t.z₁, p t.z₄ t.z₃ t.z₁] k i

theorem visits_iff {t : Lists X} :
    (∀ i, visits e addr τ code u t i ∈ S) ↔ Accepts S e addr τ code u t := by
  constructor
  · intro h
    exact ⟨h (.inl true), h (.inl false),
      probe_iff.mp (fun i ↦ h (.inr (0,i))), probe_iff.mp (fun i ↦ h (.inr (1,i))),
      probe_iff.mp (fun i ↦ h (.inr (2,i))), probe_iff.mp (fun i ↦ h (.inr (3,i)))⟩
  · rintro h (b | ⟨k,i⟩)
    · cases b
      · exact h.data
      · exact h.seed
    · fin_cases k
      · exact probe_iff.mpr h.first i
      · exact probe_iff.mpr h.second i
      · exact probe_iff.mpr h.third i
      · exact probe_iff.mpr h.fourth i

end SuperlinearMcsp.Records
