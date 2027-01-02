/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleRules

/-!
# Interpreting a bundled truth table at every assignment
-/

noncomputable section

namespace SuperlinearMcsp.BundleRules

open FactorNet XorNetwork Router WordRead
open scoped Classical

variable {X M E : Type} {ℓ p w d : ℕ}

variable (s : ℓ = p+w) (f : M → Word ℓ)
variable (x : Word ℓ × X → Bool) (i : Word p)
variable [Fintype X] [Fintype M] (B : Net (Interface X M) (ZMod 2))

def payload (a : Word p × B.V) := bank (parts s x a.1 B a.2)

theorem port_bit (h : 3 ≤ d) (v : B.V) (y : Fin d → Bits) (j : Word w)
    (k : Fin (B.cell v).size) :
    call h (label s f B v) (payload s x B (i,v)) y j (k.castLE (B.cell v).degree) =
      BundleGraph.bit s f x i j (y (k.castLE ((B.cell v).degree.trans h)))
        (BundleEnds.index B ⟨v,k⟩) := by
  let a := (k.castLE (B.cell v).degree)
  have hl : (label s f B v).2 a = low s f (BundleEnds.index B ⟨v,k⟩) := by
    simp [label,a,k.isLt]
  have hu : unpack (payload s x B (i,v)) (label s f B v) a =
      block s x i (BundleEnds.index B ⟨v,k⟩) := by
    rw [payload,unpack_bank _ _ (parts_length s f x i B v)]
    simp [parts,a,k.isLt]
  change call h _ _ y j a = _
  rw [call,hl,hu]
  cases he : BundleEnds.index B ⟨v,k⟩ with
  | inl t =>
    exact GraphPackets.get_ofFn (fun l ↦ x (BundleIndex.join s (i,l),t)) j false
  | inr e =>
    obtain ⟨e,b⟩ := e
    by_cases hb : b = 0
    · simp [BundleGraph.bit,low,hb,Bundles.digit,a]
    · simp [BundleGraph.bit,low,hb,Bundles.digit,a]

theorem agrees (h : 3 ≤ d) :
    GraphPackets.Local (rule h) (fun a ↦ label s f B a.2)
      (payload s x B) (BundleGraph.factor s f B h x) := by
  intro i v y
  apply Fintype.prod_congr
  intro j
  exact congrArg (B.cell v).factor (funext (port_bit s f x i B h v y j))

end SuperlinearMcsp.BundleRules
