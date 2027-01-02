/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AbsorbLoops
import SuperlinearMcsp.PacketTable

/-!
# Short records for replacing closed edges by private variables

The local numbering uses one variable per edge and one reference per
incident port. Two distinct ports may refer to a single variable.
-/

noncomputable section

namespace SuperlinearMcsp.LoopRules

open RegularNetwork Router WordRead GraphPackets
open scoped Classical

variable {V E L : Type} {p d b n m : ℕ}

abbrev Record (d b : ℕ) :=
  Σ k : Fin (d+1), (Fin k.val → Fin (2^b)) × (Fin d → Option (Fin k.val))

def length (d b : ℕ) := d + (b*d + d*d)

theorem encoded (d b : ℕ) : Nonempty (ListCode (Record d b) (length d b)) := by
  apply ListCode.exists_code
  rw [Fintype.card_sigma]
  have h : d+1 ≤ 2^d := Nat.lt_two_pow_self
  calc
    _ ≤ ∑ _ : Fin (d+1), (2^b)^d * (2^d)^d := by
      apply Finset.sum_le_sum
      intro k _
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_option,
        Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
        (Nat.pow_le_pow_left (by omega) d)
    _ = (d+1) * ((2^b)^d * (2^d)^d) := by simp
    _ ≤ _ := by
      rw [length,pow_add,pow_add,pow_mul,pow_mul]
      exact Nat.mul_le_mul_right _ h

def priv (a : Record d b) := (i : Fin a.1.val) → Fin (a.2.1 i).val → Bool

instance (a : Record d b) : Fintype (priv a) := by unfold priv; infer_instance

def view (a : Record d b) (y : priv a) (u : Fin d → Bits) (j : Fin d) : Bits :=
  match a.2.2 j with
  | none => u j
  | some k => List.ofFn (y k)

def rule (b : ℕ) (f : Rule L d m) : Rule (L × Record d b) d m :=
  fun l x u ↦ ∑ z : priv l.2, f l.1 x (view l.2 z u)

variable (S : Shape V E p d) [Fintype E] (w : Width p E)

instance (v : V) : Fintype (S.localEdges v) := by unfold Shape.localEdges; infer_instance

def index (v : V) := Fintype.equivFin (S.localEdges v)

theorem count (v : V) : Fintype.card (S.localEdges v) ≤ d := by
  let f (e : S.localEdges v) := (S.port (e.val,0)).2
  have hf : Function.Injective f := by
    intro x y he
    have hh : S.port (x.val,0) = S.port (y.val,0) :=
      Prod.ext (x.property.2.trans y.property.2.symm) he
    exact Subtype.ext (congrArg Prod.fst (S.port.injective hh))
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin _)

def record (hw : ∀ i, w i < 2^b) (i : Word p) (v : V) : Record d b :=
  ⟨⟨Fintype.card (S.localEdges v),Nat.lt_succ_iff.mpr (count S v)⟩,
    fun k ↦ ⟨w (i,((index S v).symm k).val),hw _⟩,
    fun j ↦ if h : S.closed (S.socket v j) then
      some (index S v ⟨S.socket v j,h,S.socket_owner h⟩)
    else none⟩

def reorder (hw : ∀ i, w i < 2^b) (i : Word p) (v : V) :
    priv (record S w hw i v) ≃ S.localFields w i v :=
  (Equiv.piCongrLeft' (fun e : S.localEdges v ↦ Fin (w (i,e.val)) → Bool) (index S v)).symm

end SuperlinearMcsp.LoopRules
