/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockVerifier

/-!
# There is one trajectory for each tape and starting branch

Only the first block may choose a starting branch. The other selector
bits are forced to zero. This also handles the case of two identical
starting states. A block guesses its entry state, never its exit state.
-/

noncomputable section

namespace SuperlinearMcsp.BlockControl

open ScheduledRam ChoiceTape Execution Router BoundaryMasks
open scoped Classical

variable {σ : Type} {ℓ W A k base t : ℕ}

def last (ℓ : ℕ) : Word ℓ := ⟨2^ℓ-1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩

theorem last_iff (i : Word ℓ) : i.val+1 = 2^ℓ ↔ i = last ℓ := by
  have := Nat.two_pow_pos ℓ
  rw [Fin.ext_iff]
  unfold last
  simp only
  omega

def branch (s : State σ) (b : Bool) : State σ := if b then .halt true else s

def sparse (b : Word ℓ → Bool) := ∀ i, i ≠ 0 → b i = false

def initial (s : State σ) (i : Word ℓ) (b : Bool) (x : State σ) :=
  (i = 0 → x = branch s b) ∧ (i ≠ 0 → b = false)

def predecessor (i : Word ℓ) (d : Fin ℓ) :=
  (ShiftLeg.xor i (boundary d)).val + 1 = i.val

def valid (s : State σ) (i : Word ℓ) (b : Bool) (x y : State σ)
    (z : Fin ℓ → State σ) :=
  initial s i b x ∧ (∀ d, predecessor i d → z d = x) ∧
  (i.val+1 = 2^ℓ → accepting y = true)

def linked (s : State σ) (x y : Word ℓ → State σ) :=
  x 0 = s ∧ Across y x

theorem distributed (s : State σ) (b : Word ℓ → Bool) (x y : Word ℓ → State σ) :
    (∀ i, valid s i (b i) (x i) (y i) (fun d ↦ y (ShiftLeg.xor i (boundary d)))) ↔
      sparse b ∧ linked (branch s (b 0)) x y ∧ accepting (y (last ℓ)) = true := by
  have he : Receive x (fun i _ ↦ y i) ↔ Across y x :=
    across_iff (fun _ _ ↦ rfl : Send y (fun i _ ↦ y i))
  constructor
  · intro h
    exact ⟨fun i ↦ (h i).1.2, ⟨(h 0).1.1 rfl,he.mp (fun i ↦ (h i).2.1)⟩,
      (h _).2.2 ((last_iff _).mpr rfl)⟩
  · rintro ⟨hb,⟨hs,ha⟩,ht⟩ i
    refine ⟨⟨fun h ↦ ?_,hb i⟩,he.mpr ha i,fun h ↦ ?_⟩
    · subst i; exact hs
    · rwa [(last_iff _).mp h]

theorem sum_choices {R : Type} [AddCommMonoid R] (f : Bool → R) :
    (∑ b : Word ℓ → Bool, if sparse b then f (b 0) else 0) = f true + f false := by
  let code (r : Bool) (i : Word ℓ) := if i = 0 then r else false
  have he (r : Bool) : sparse (code r) := fun i h ↦ ite_eq_right h
  have hu (b : Word ℓ → Bool) (h : sparse b) : b = code (b 0) := by
    funext i
    by_cases hi : i = 0
    · subst i; simp [code]
    · simp [code,hi,h i hi]
  have hi : Function.Injective code := by
    intro x y h
    simpa [code] using congrFun h 0
  rw [← Fintype.sum_bool f]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun r _ ↦ code r) (fun r _ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,he r⟩) (fun _ _ _ _ h ↦ hi h) ?_ ?_
  · intro b hb
    exact ⟨b 0, Finset.mem_univ _, (hu b (Finset.mem_filter.mp hb).2).symm⟩
  · intro r _
    simp [code]

variable (p : Code σ) (z : Word ℓ → Tape W A k)

def leave (base : ℕ) (p : Code σ) (t : ℕ) (z : Word ℓ → Tape W A k)
    (x : Word ℓ → State σ) (i : Word ℓ) :=
  (walk base p k (t+i.val*k) (x i) (z i)).final

def finish (x : Word ℓ → State σ) (y : State σ) : Starts (2^ℓ) σ :=
  Fin.snoc (α := fun _ ↦ State σ) x y

theorem finish_at (x : Word ℓ → State σ) (y : State σ) (i : Word ℓ) :
    finish x y i.castSucc = x i := Fin.snoc_castSucc _ _ _

theorem finish_last (x : Word ℓ → State σ) (y : State σ) :
    finish x y (Fin.last _) = y := Fin.snoc_last _ _

variable (s : State σ)

theorem aligned_iff (x : Word ℓ → State σ) (y : State σ) :
    Aligned base p t s z (finish x y) ↔
    linked s x (leave base p t z x) ∧ y = leave base p t z x (last ℓ) := by
  let c : Copies ℓ (State σ) := fun i _ ↦ leave base p t z x i
  have hs : Send (ends base p t z (finish x y)) c := by
    intro i d
    simp only [c,ends,chunk,finish_at,leave]
  have he : ends base p t z (finish x y) = leave base p t z x :=
    funext fun i ↦ by simp only [ends,chunk,finish_at,leave]
  have h₀ : finish x y 0 = x 0 := finish_at x y 0
  rw [← wired hs,Wiring,across_iff hs,and_iff_right hs,h₀,he]
  simp only [finish_at,finish_last,last_iff,forall_eq,linked,and_assoc]

theorem unique (base t : ℕ) :
    ∃! x, linked s x (leave base p t z x) := by
  obtain ⟨r,hr,hu⟩ := unique_states base p t s z
  let x : Word ℓ → State σ := fun i ↦ r i.castSucc
  have he : finish x (r (Fin.last _)) = r := Fin.snoc_init_self (α := fun _ ↦ State σ) r
  refine ⟨x,((aligned_iff p z s x _).mp (he.symm ▸ hr : Aligned base p t s z
    (finish x (r (Fin.last _))))).1,?_⟩
  intro u h
  have ha := hu _ ((aligned_iff p z s u _).mpr ⟨h,rfl⟩)
  funext i
  exact (finish_at u _ i).symm.trans (congrFun ha i.castSucc)

end SuperlinearMcsp.BlockControl
