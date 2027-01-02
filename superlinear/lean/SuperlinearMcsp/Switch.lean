/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WireGates
import SuperlinearMcsp.Visits

/-!
# Linear gate bounds for addition, splices and word encodings

Each selected bit costs three binary gates after the selector is
available. Word encodings are charged once for each word, regardless of
which output block is requested.
-/

noncomputable section

namespace SuperlinearMcsp.Wires

open Research.B2 Research.LookupBank Research.WireBuild Splice
open scoped Classical

variable {I X K W : Type} {n a : ℕ} {A : Set (Table n)}

theorem Ready.plus [Fintype I] {f g : Bundle n I} (hf : Ready A f) (hg : Ready A g) :
    Cost A (fun x ↦ f x + g x) (Fintype.card I) := by
  rw [← Nat.mul_one (Fintype.card I)]
  apply Cost.of_build
  intro i
  have he : encoded (fun x ↦ f x + g x) i = fun x ↦
      bit (val (encoded f i x) + val (encoded g i x)) := by
    funext x
    simp [encoded, Research.WireBuild.left]
  rw [he]
  exact gate (ready (hf i)) (ready (hg i)) (fun b c ↦ bit (val b + val c))

theorem select (m x y : Bool) : ((m && x) || (!m && y)) = (if m then x else y) := by
  cases m <;> simp

variable [Fintype X] [DecidableEq X] {m f g : Bundle n X}

theorem Ready.mix (hm : Ready A m) (hf : Ready A f) (hg : Ready A g) :
    Cost A (fun x ↦ Splice.mix (support (m x)) (f x) (g x)) (Fintype.card X * 3) := by
  apply Cost.of_build
  intro i
  have he : encoded (fun x ↦ Splice.mix (support (m x)) (f x) (g x)) i =
      fun x ↦ (encoded m i x && encoded f i x) || (!encoded m i x && encoded g i x) := by
    funext x
    rw [select]
    simp only [encoded, Splice.mix, support, Finset.mem_filter, Finset.mem_univ, true_and,
      bit, decide_eq_true_eq]
    split <;> rfl
  rw [he]
  exact gate (gate (ready (hm i)) (ready (hf i)) (· && ·))
    (gate (ready (hm i)) (ready (hg i)) (fun b c ↦ !b && c)) (· || ·)

theorem Cost.mix (hm : Cost A m a) (hf : Ready A f) (hg : Ready A g) :
    Cost A (fun x ↦ Splice.mix (support (m x)) (f x) (g x)) (a + Fintype.card X * 3) :=
  hm.follow fun _ hs h ↦ h.mix (hf.more hs) (hg.more hs)

open Disagreements

def Encoder (code : Code (Binary W) W) (c : ℕ) :=
  DenseMcsp.SC (fun x (p : Fin 8 × W) ↦ code x p.1 p.2) c

variable [Fintype K] {code : Code (Binary W) W}

omit [Fintype X] [DecidableEq X] in
theorem Encoder.make (h : Encoder code a) (e : X ≃ K × W)
    (u : Research.LookupBank.Bits n → K → Binary W) (hu : ∀ i, Ready A (fun x ↦ u x i)) (r : Fin 8) :
    Cost A (fun x ↦ piece e code (u x) r) (Fintype.card K * a) := by
  let v : Bundle n (K × (Fin 8 × W)) := fun x j ↦ code (u x j.1) j.2.1 j.2.2
  have hv : Cost A v (Fintype.card K * a) :=
    Cost.parallel (fun i ↦ (hu i).compute h)
  exact hv.rewire (fun i ↦ ((e i).1, r, (e i).2))

end SuperlinearMcsp.Wires
