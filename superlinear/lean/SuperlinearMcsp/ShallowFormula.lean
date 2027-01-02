/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnLayout

/-!
# Depth of a Boolean formula over a given family of input wires
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open scoped Classical

variable {α : Type}

/-- Formula depth over free inputs, with arbitrary binary gates. -/
inductive Ready (P : (α → Bool) → Prop) : (α → Bool) → ℕ → Prop
  | input {f} (h : P f) : Ready P f 0
  | const (b : Bool) : Ready P (fun _ ↦ b) 0
  | gate (op : Bool → Bool → Bool) {f g d} (hf : Ready P f d) (hg : Ready P g d) :
      Ready P (fun x ↦ op (f x) (g x)) (d+1)
  | mono {f d e} (h : Ready P f d) (le : d ≤ e) : Ready P f e

namespace Ready

variable {P : (α → Bool) → Prop} {d : ℕ} {f g : α → Bool}

theorem congr (h : Ready P f d) (he : ∀ x, f x = g x) : Ready P g d :=
  funext he ▸ h

theorem boolAnd (hf : Ready P f d) (hg : Ready P g d) :
    Ready P (fun x ↦ f x && g x) (d+1) :=
  gate (· && ·) hf hg

theorem boolOr (hf : Ready P f d) (hg : Ready P g d) :
    Ready P (fun x ↦ f x || g x) (d+1) :=
  gate (· || ·) hf hg

end Ready

end SuperlinearMcsp.Shallow
