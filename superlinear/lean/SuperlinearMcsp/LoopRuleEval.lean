/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LoopRules
import SuperlinearMcsp.PacketFamily

/-!
# Absorbing loops preserves the local description and external data
-/

noncomputable section

namespace SuperlinearMcsp.LoopRules

open RegularNetwork Router WordRead GraphPackets
open scoped Classical

variable {V E L : Type} {p d b n m : ℕ}

variable (S : Shape V E p d) [Fintype E] (w : Width p E)
variable (hw : ∀ i, w i < 2^b) (i : Word p) (v : V)

theorem at_index (y : priv (record S w hw i v)) (e : S.localEdges v) :
    List.ofFn (y (index S v e)) = List.ofFn ((reorder S w hw i v) y e) := by
  obtain ⟨k,rfl⟩ := (index S v).symm.surjective e
  rw [Equiv.apply_symm_apply]
  unfold reorder
  erw [Equiv.piCongrLeft'_symm_apply_apply]
  rfl

theorem at_port (y : priv (record S w hw i v)) (u : Fin d → Bits) :
    view (record S w hw i v) y u = S.unpack w i v u ((reorder S w hw i v) y) := by
  funext k
  by_cases hk : S.closed (S.socket v k)
  · simp only [view,record,dite_eq_left hk,Shape.unpack]
    exact at_index S w hw i v y _
  · simp only [view,record,dite_eq_right hk,Shape.unpack]

variable {X : Type}
variable (f : Rule L d m) (l : Row p V → L) (ext : Row p V → Bits)
variable (F : Factor p d V (X → ZMod m)) (x : X)

theorem agrees (h : Local f l ext (specialize F x)) :
    Local (rule b f) (fun a ↦ (l a,record S w hw a.1 a.2)) ext
      (specialize (S.absorb w F) x) := by
  intro t s u
  change (∑ z : priv (record S w hw t s), f (l (t,s)) (ext (t,s))
    (view (record S w hw t s) z u)) = S.absorb w F t s u x
  rw [Shape.absorb,Finset.sum_apply]
  apply Fintype.sum_equiv (reorder S w hw t s)
  intro z
  rw [at_port]
  exact h _ _ _

variable (A : Family (X → ZMod m) V E p d) (r : Rules A L n)

def absorb (s : Word p) (hw : ∀ i e, A.width i e < 2^b) :
    Rules (A.absorb s) (L × Record d b) (n + length d b) where
  code := r.code.pair (Classical.choice (encoded _ _))
  table := rule b r.table
  label i a := (r.label i a,record (A.shape i) (A.width i) (hw i) a.1 a.2)
  external := r.external
  agrees i x := agrees (A.shape i) (A.width i) (hw i) r.table (r.label i)
    (r.external i x) (A.factors i) x (r.agrees i x)

end SuperlinearMcsp.LoopRules
