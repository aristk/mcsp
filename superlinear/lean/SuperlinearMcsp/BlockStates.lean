/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlockInputs

/-!
# State propagation with fixed XOR wires

A sender supplies every copy even when the corresponding mask does not
lead to the next block. Thus the wire values have one completion even for
unused copies and for the final block.
-/

noncomputable section

namespace SuperlinearMcsp.ScheduledRam

open Execution ChoiceTape Router BoundaryMasks
open ShiftLeg (xor)
open scoped Classical

variable {α σ : Type} {ℓ W A k base t : ℕ}

def Across (u v : Word ℓ → α) :=
  ∀ i j : Word ℓ, i.val + 1 = j.val → u i = v j

abbrev Copies (ℓ : ℕ) (α : Type) := Word ℓ → Fin ℓ → α

def Send (u : Word ℓ → α) (c : Copies ℓ α) := ∀ i d, c i d = u i

def Receive (v : Word ℓ → α) (c : Copies ℓ α) :=
  ∀ j d, (ShiftLeg.xor j (boundary d)).val + 1 = j.val →
    c (ShiftLeg.xor j (boundary d)) d = v j

theorem across_iff {u v : Word ℓ → α} {c : Copies ℓ α} (hs : Send u c) :
    Receive v c ↔ Across u v := by
  constructor
  · intro h i j hij
    obtain ⟨d,_,he⟩ := boundary_xor_pair hij
    simpa only [he,hs i d] using h j d (by rwa [he])
  · intro h j d e
    rw [hs]
    exact h _ _ e

theorem copies_unique (u v : Word ℓ → α) :
    (∃! c, Send u c ∧ Receive v c) ↔ Across u v := by
  constructor
  · rintro ⟨c,⟨hs,hr⟩,_⟩
    exact (across_iff hs).mp hr
  · intro h
    let c : Copies ℓ α := fun i _ ↦ u i
    have hs : Send u c := fun _ _ ↦ rfl
    exact ⟨c,⟨hs,(across_iff hs).mpr h⟩,fun _ hz ↦ funext fun i ↦ funext fun d ↦ hz.1 i d⟩

def ends (base : ℕ) (p : Code σ) (t : ℕ) (u : Word ℓ → Tape W A k)
    (r : Fin (2^ℓ+1) → State σ) : Word ℓ → State σ :=
  fun i ↦ (chunk base p t u r i).final

variable {p : Code σ} {s : State σ} {u : Word ℓ → Tape W A k}
  {r : Fin (2^ℓ+1) → State σ}

def Wiring (base : ℕ) (p : Code σ) (t : ℕ) (s : State σ) (u : Word ℓ → Tape W A k)
    (r : Fin (2^ℓ+1) → State σ) (c : Copies ℓ (State σ)) :=
  r 0 = s ∧ Send (ends base p t u r) c ∧
  Receive (fun i ↦ r i.castSucc) c ∧
  ∀ i : Word ℓ, i.val+1 = 2^ℓ → r (Fin.last _) = ends base p t u r i

theorem wired {c : Copies ℓ (State σ)} (hs : Send (ends base p t u r) c) :
    Wiring base p t s u r c ↔ Aligned base p t s u r := by
  rw [Wiring, across_iff hs, and_iff_right hs, Aligned]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,hf⟩ i
    by_cases hn : i.val+1 = 2^ℓ
    · rw [show i.succ = Fin.last _ from Fin.ext hn]
      exact hf i hn
    · let j : Word ℓ := ⟨i.val+1,by omega⟩
      rw [show i.succ = j.castSucc from rfl]
      exact (h i j rfl).symm
  · intro h
    constructor
    · intro i j hij
      change ends base p t u r i = r j.castSucc
      rw [show j.castSucc = i.succ from Fin.ext hij.symm]
      exact (h i).symm
    · intro i hi
      rw [show Fin.last (2^ℓ) = i.succ from Fin.ext hi.symm]
      exact h i

theorem wiring_sum [Fintype σ] (base : ℕ) (p : Code σ) (t : ℕ) (s : State σ)
    (u : Word ℓ → Tape W A k) (r : Fin (2^ℓ+1) → State σ) :
    (∑ c, if Wiring base p t s u r c then 1 else 0) =
      if Aligned base p t s u r then 1 else 0 := by
  let c : Copies ℓ (State σ) := fun i _ ↦ ends base p t u r i
  have hs : Send (ends base p t u r) c := fun _ _ ↦ rfl
  rw [Finset.sum_eq_single c]
  · exact if_congr (wired hs) rfl rfl
  · intro e _ he
    exact ite_eq_right fun h ↦ he (funext fun i ↦ funext fun d ↦ h.2.1 i d)
  · simp

end SuperlinearMcsp.ScheduledRam
