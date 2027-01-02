/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ListCode
import SuperlinearMcsp.PacketEval

/-!
# One lookup kernel from a fixed-width alphabet of local rules

All groups and all terms use the same local evaluator. The cache holds
the rule name for each position in order. External data are supplied by
the first stream. There is no need to expose private summation variables
to the evaluator once the local value has been tabulated.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

variable {L : Type} {n m : ℕ}

abbrev Rule (L : Type) (d m : ℕ) := L → Bits → (Fin d → Bits) → ZMod m

def kernel (a : ListCode L n) (j : ℕ) (rule : Rule L d m) : Weighted.Kernel m where
  privateWidth _ _ := 0
  weight cache i fs _ :=
    match (a.vector (2^j)).read cache,fs with
    | some tags, x :: xs =>
      if hi : i < 2^j then rule (tags ⟨i,hi⟩) x (fun k ↦ xs.getD k.val []) else 0
    | _,_ => 0

def cache (h : p = g+j) (a : ListCode L n) (labels : Row p V → L) (x : Row g V) :=
  (a.vector (2^j)).put (fun i ↦ labels (fuse h V (x,i)))

theorem cache_length (h : p = g+j) (a : ListCode L n) (labels : Row p V → L) (x : Row g V) :
    (cache h a labels x).length = 2^j * n := (a.vector _).width _

theorem terminal (a : ListCode L n) (rule : Rule L d m) (tag : Word j → L)
    (i : Word j) (x : Bits) (ys : Fin d → Bits) :
    Weighted.term (kernel a j rule) ((a.vector (2^j)).put tag) i.val (x :: List.ofFn ys) =
      rule (tag i) x ys := by
  simp only [Weighted.term,kernel,Weighted.sumPrivate,ListCode.read_put,dite_eq_left i.isLt]
  exact congrArg (rule (tag i) x) (funext fun k ↦ get_ofFn ys k [])

variable (S : Shape V E p d) {f : Format} (h : p = g+f.j)
variable (a : ListCode L n) (rule : Rule L d m)
variable (labels : Row p V → L) (ext : Row p V → Bits)
variable (w : Width p E) (F : Factor p d V (ZMod m))

def Local : Prop :=
  ∀ (i : Word p) (x : V) (y : Fin d → Bits),
    rule (labels (i,x)) (ext (i,x)) y = F i x y

theorem decode (hh : Local rule labels ext F) :
    Computes S h (cache h a labels) ext w F (kernel a f.j rule) := by
  intro z x i
  dsimp only [cache]
  rw [terminal]
  exact hh _ _ _

end SuperlinearMcsp.GraphPackets
