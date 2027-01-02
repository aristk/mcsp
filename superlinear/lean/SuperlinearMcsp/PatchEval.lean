/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PatchRecords

/-!
# Interpreting a group record

Both the patch and the split into external fields are fixed before
the external bit string is supplied.
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets
open scoped Classical

variable {V E W A I L M X R : Type} {p g d D k n b m t : ℕ}

variable (S : Shape V E p d) (w : Width p E)
variable (e : Group p V ≃ Group g W × Fin k)
variable (T : Shape W I g D) (u : Width g I)
variable (r : M → Patch k d D (ZMod m)) (patch : Group g W → M)

def applyPatch (F : Factor p d V (X → ZMod m)) : Factor g D W (X → ZMod m) :=
  collect (fun x ↦ transform S w e (r ∘ patch) (specialize F x))

variable (f : Rule L d m) (l : Group p V → L) (size : Group p V → Word b)
variable (hw : ∀ i, w i < 2^b)
variable (F : Factor p d V (X → ZMod m))

theorem interpret (ext : Group p V → Bits) (x : X)
    (hs : ∀ i, (ext i).length = (size i).val) (hl : Local f l ext (specialize F x)) :
    Local (run k b f r) (tag S w e hw l size patch) (pack e ext)
      (specialize (applyPatch S w e r patch F) x) := by
  intro i v z
  let a := (i,v)
  let t := tag S w e hw l size patch a
  change (∑ y : LocalProduct.Bus (count S w e a),
    (∏ j, f (l (e.symm (a,j))) (extract t.1 (pack e ext a) j)
      (fun r ↦ List.ofFn (y (j,r)))) * r (patch a) (fun s ↦ List.ofFn (y s)) z) =
    transform S w e (r ∘ patch) (specialize F x) i v z
  refine Fintype.sum_congr _ _ fun y ↦ congrArg (· * _) ?_
  apply Fintype.prod_congr
  intro j
  rw [show extract t.1 (pack e ext a) j = ext (e.symm (a,j)) from
    extract_pack S w e hw l size patch ext hs a j]
  exact hl _ _ _

variable [Fintype W] [Fintype V] [Fintype E] [Fintype I]

theorem evaluate (x : X) :
    T.eval u (applyPatch S w e r patch F) x =
      ∑ y, S.score w (specialize F x) y * contract S w e T u (r ∘ patch) y := by
  rw [Shape.eval_apply]
  exact transform_eval _ _ _ _ _ _ _

end SuperlinearMcsp.LocalChart
