/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWritePrepared

/-!
# Composing the initialization, length pass and group pass on the VM
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} (S : Spec D N M g k base frames W a f w c ro Inv)

def lengthPhase (g base a : ℕ) (c : CodeRows D N M) : Fragment a :=
  serial (List.ofFn fun b : Fin M ↦ lengthColumn g base c b) ;;ᵥ
    assignCode a (.const 8) (.const 0)

def groupPhase (g k base frames W a : ℕ) (c : CodeRows D N M) : Fragment a :=
  serial (List.ofFn fun b : Fin N ↦ groupColumn D N g k base frames W c b) ;;ᵥ
    assignCode a (.const 8) (.const (N * 2^g))

theorem phases (D N M g k base frames W a : ℕ) (c : CodeRows D N M) :
    run D N M g k base frames W a c =
      Setup.code M g base W a ;;ᵥ lengthPhase g base a c ;;ᵥ groupPhase g k base frames W a c := by
  simp only [run, Setup.code, lengthPhase, groupPhase, seq_assoc]

def lengthLimit (M g U : ℕ) :=
  M * (15 + 5 * 2^g + 2^g * (U+29)) + 5

def groupLimit (D N g U E : ℕ) :=
  N * (15 + 5 * 2^g + 2^g * ((D+1)*U + 11*D + 97)) + (U+72)*E + 5

theorem prepared_of_passes {L R : ℕ}
    (hstack : localSize a + 3 ≤ half a) (hd : f.d = D) (hs : Inv s)
    (hlen : Effect (lengthPhase g base a c) ro (Setup.state M g base W s) L u 1)
    (hgroup : Effect (groupPhase g k base frames W a c) ro u R (Expr.set t 8 (N*2^g)) 1)
    (hl : L ≤ lengthLimit M g U) (hr : R ≤ groupLimit D N g U (externalBitTotal N g f w))
    (ht : Placed S t) :
    (run D N M g k base frames W a c).Runs ro s (timeBound D N M g U (externalBitTotal N g f w))
      (fun v ↦ Rank.Plan v f k base frames w ∧ StreamStage.Before v base w f) := by
  obtain ⟨hlow,hhigh⟩ := Setup.bounds S
  have hc := Setup.prepend hlow hhigh hstack (hlen.prepend hgroup)
  have he : 35 + (L+R) ≤ timeBound D N M g U (externalBitTotal N g f w) := by
    unfold lengthLimit at hl
    unfold groupLimit at hr
    simp only [timeBound]
    omega
  rw [phases]
  intro pc nxt n z hi hz
  have hh := (hc.mono he) hi (AgreeBelow.refl _ s)
    (fun v hv ↦ hz v (Finish.correct S ht hv hd hs))
  rwa [one_mul] at hh

theorem setup_inv (hs : Inv s) (S : Spec D N M g k base frames W a f w c ro Inv) :
    Inv (Setup.state M g base W s) :=
  S.inv_stable hs (fun j hj _ ↦ (Setup.same (Setup.bounds S).1 j hj).symm)

end SuperlinearMcsp.WordBlock.VM.Write
