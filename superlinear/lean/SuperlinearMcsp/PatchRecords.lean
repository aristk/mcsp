/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LocalPatch
import SuperlinearMcsp.RecordCode

/-!
# Short labels for evaluating all old factors inside a new one

The label stores each predecessor label exactly once, followed by
external lengths, private widths and one local action. Edge and vertex
identifiers are absent. Only indices within the group reach the table.
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets
open scoped Classical

variable {V E W A I L M X R : Type} {p g d D k n b m t : ℕ}

abbrev Tag (L M : Type) (k d b : ℕ) :=
  (Fin k → L × Word b) × (Slot k d → Word b) × M

def bits (k d b n t : ℕ) := k*(n+b) + (k*d*b + t)

def code (k d b : ℕ) (f : ListCode L n) (c : ListCode M t) :
    ListCode (Tag L M k d b) (bits k d b n t) :=
  ((f.pair (ListCode.word b)).vector k).pair
    (((ListCode.word b).array (Slot k d) (by simp [Slot])).pair c)

def extract (l : Fin k → L × Word b) (x : Bits) (i : Fin k) :=
  (Packet.unpack (List.ofFn (fun j ↦ (l j).2.val)) x).getD i.val []

def run (k b : ℕ) (f : Rule L d m) (r : M → Patch k d D (ZMod m)) :
    Rule (Tag L M k d b) D m := fun a x z ↦
  ∑ y : LocalProduct.Bus (fun s ↦ (a.2.1 s).val),
    (∏ i, f (a.1 i).1 (extract a.1 x i) (fun j ↦ List.ofFn (y (i,j)))) *
      r a.2.2 (fun s ↦ List.ofFn (y s)) z

variable (S : Shape V E p d) (w : Width p E)
variable (e : Group p V ≃ A × Fin k)
variable (hw : ∀ i, w i < 2^b)
variable (labels : Group p V → L) (size : Group p V → Word b)
variable (patch : A → M)

def tag (a : A) : Tag L M k d b :=
  (fun i ↦ (labels (e.symm (a,i)),size (e.symm (a,i))),
    fun s ↦ ⟨count S w e a s, hw _⟩,patch a)

variable (ext : Group p V → Bits) (hs : ∀ i, (ext i).length = (size i).val)

include hs in
theorem extract_pack (a : A) (i : Fin k) :
    extract (tag S w e hw labels size patch a).1 (pack e ext a) i = ext (e.symm (a,i)) := by
  let l := List.ofFn (fun j ↦ ext (e.symm (a,j)))
  have he := Packet.unpack_flatten l []
  rw [List.append_nil] at he
  have hw' : l.map List.length =
      List.ofFn (fun j ↦ ((tag S w e hw labels size patch a).1 j).2.val) := by
    unfold l
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j ↦ hs _)
  rw [hw'] at he
  rw [extract,show pack e ext a = l.flatten from rfl,he]
  exact get_ofFn _ i []

end SuperlinearMcsp.LocalChart
