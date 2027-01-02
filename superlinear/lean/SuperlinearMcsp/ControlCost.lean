/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.IndexPins
import SuperlinearMcsp.SlotBits

/-! # The control test on a block with its index supplied on wires. -/

noncomputable section

namespace SuperlinearMcsp

open ParityCost SlotBits
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

namespace ParityCost

variable {U : Type} {P : Ports U} {p q : U → Prop} {a b : ℕ}

theorem Checks.imp (hp : Checks P p a) (hq : Checks P q b) :
    Checks P (fun x ↦ p x → q x) (a+b+1) := by
  intro n A x hx
  convert gate (hp x hx) (hq x hx) (fun u v ↦ !u || v) using 1
  funext u
  by_cases h : p (x u) <;> simp [h]

theorem Checks.neg (hp : Checks P p a) : Checks P (fun x ↦ ¬ p x) (a+1) := by
  intro n A x hx
  convert gate (hp x hx) (constant (A := A) false) (fun u _ ↦ !u) using 1
  funext u
  by_cases h : p (x u) <;> simp [h]

theorem Checks.selector : Checks boolean (fun v ↦ v = true) 0 := by
  intro n A x hx
  convert ready hx using 1
  funext u
  simp

end ParityCost

namespace BlockControl

open ScheduledRam ChoiceTape Execution Router TickCost BoundaryMasks

variable {σ : Type} {P : Ports (State σ)} {ℓ k a : ℕ}

abbrev Control (σ : Type) (ℓ : ℕ) :=
  Word ℓ × Bool × State σ × State σ × (Fin ℓ → State σ)

abbrev wiresIn (P : Ports (State σ)) (ℓ : ℕ) :=
  (digits ℓ).pair (boolean.pair (P.pair (P.pair (P.family (Fin ℓ)))))

def check (s : State σ) (u : Control σ ℓ) :=
  valid s u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

def cost (ℓ k : ℕ) := 6*ℓ + 6*k + ℓ*(2*ℓ+2*k+2) + 13

theorem accepts (x : State σ) : x = .halt true ↔ accepting x = true := by
  cases x <;> simp [accepting]

theorem test (hp : Codec P k a) (s : State σ) :
    Checks (wiresIn P ℓ) (check s) (cost ℓ k) := by
  let T := wiresIn P ℓ
  have hi : Prepares T (digits ℓ) Prod.fst 0 := Prepares.free (fun hx ↦ hx.1)
  have hc : Prepares T boolean (fun z ↦ z.2.1) 0 := Prepares.free (fun hx ↦ hx.2.1)
  have hx : Prepares T P (fun z ↦ z.2.2.1) 0 := Prepares.free (fun hz ↦ hz.2.2.1)
  have hy : Prepares T P (fun z ↦ z.2.2.2.1) 0 := Prepares.free (fun hz ↦ hz.2.2.2.1)
  have hxy (d : Fin ℓ) : Prepares T (P.pair P) (fun z ↦ (z.2.2.2.2 d,z.2.2.1)) 0 :=
    Prepares.free (fun hz ↦ ⟨hz.2.2.2.2 d,hz.2.2.1⟩)
  have hz := (is_value (Codec.word ℓ) 0).free hi
  have hu := Checks.selector.free hc
  have hv : Checks T (fun z ↦ z.2.1 = false) 1 :=
    hu.neg.congr (by intro z; simp)
  have hb : Checks T (fun z ↦ z.2.2.1 = branch s z.2.1) (4*k+4) := by
    have hg := (hu.imp ((is_value hp (.halt true)).free hx)).and
      (hv.imp ((is_value hp s).free hx))
    apply (hg.mono (by omega : _ ≤ 4*k+4)).congr
    intro z
    cases he : z.2.1 <;> simp [branch,he]
  have hs := (hz.imp hb).and (hz.neg.imp hv)
  have ha (d : Fin ℓ) : Checks T (fun z ↦ predecessor z.1 d → z.2.2.2.2 d = z.2.2.1)
      (2*ℓ+2*k+1) := ((low d).free hi).imp ((equality hp).free (hxy d))
  have hd := Checks.all ha
  rw [Fintype.card_fin,show 2*ℓ+2*k+1+1 = 2*ℓ+2*k+2 from rfl] at hd
  have ht := ((is_value (Codec.word ℓ) (last ℓ)).free hi).imp
    ((is_value hp (.halt true)).free hy)
  have hf : Checks T (fun z ↦ z.1.val+1 = 2^ℓ → accepting z.2.2.2.1 = true)
      (2*ℓ+2*k+1) :=
    ht.congr (by intro z; simp only [Function.comp_apply,last_iff,accepts])
  exact (hs.and (hd.and hf)).mono (by unfold cost; omega)

end BlockControl

end SuperlinearMcsp
