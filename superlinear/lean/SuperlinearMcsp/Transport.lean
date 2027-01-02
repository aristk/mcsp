/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Connections

/-!
# The value of the four successive equality tests

The variables summed between the stages occur on the row endpoints,
the chosen middle vertices and the column endpoints respectively.
The two tests of each uniform leg contribute separately to the sum.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open ShiftLeg Equality
open scoped Classical

variable {a j n : ℕ} {I E U T R : Type*} [CommSemiring R]
  {g h : Graph (Site a j) E} {d : Site a j × Site a j → ℕ} {s : Slot E U → ℕ}

set_option synthInstance.maxSize 2048

abbrev SwitchAux (a j n : ℕ) (T : Type*) := Fin n → Site a j → Aux a j T

def bridge (hp : 2 ^ j ≤ a + j) (F : Router.Instance (a + j) → T → R)
    (e : I ↪ Fin n × (Site a j × Site a j)) (x y : I → Bool) (z : SwitchAux a j n T) :=
  ∏ l, leg hp F (boundary e x l) (boundary e y l) (z l)

variable {F : Router.Instance (a + j) → T → R}

theorem bridge_exact [Fintype T] (hp : 2 ^ j ≤ a + j) (hf : Exact F)
    (e : I ↪ Fin n × (Site a j × Site a j)) :
    Realizes (bridge hp F e) := fun x y ↦ padded_leg hp hf e x y

variable [Fintype I]

def transfer (hp : 2 ^ j ≤ a + j) (F : Router.Instance (a + j) → T → R)
    (c : Connections g h d s I) :=
  Equality.join
    (install c.left (ordinary R (fun i ↦ (c.trip i).left)))
    (Equality.join (bridge hp F (c.legs false))
      (Equality.join (bridge hp F (c.legs true))
        (Equality.reverse (install c.right (ordinary R (fun i ↦ (c.trip i).right))))))

variable [Fintype T] [Fintype E]

theorem transfer_exact (hp : 2 ^ j ≤ a + j) (hf : Exact F) (c : Connections g h d s I) :
    Realizes (transfer hp F c) := by
  have hl := (ordinary_exact (R := R) (fun i ↦ (c.trip i).left)).install c.left
  have hr := (ordinary_exact (R := R) (fun i ↦ (c.trip i).right)).install c.right
  exact hl.join ((bridge_exact hp hf (c.legs false)).join
    ((bridge_exact hp hf (c.legs true)).join hr.reverse))

def simultaneous (hp : 2 ^ j ≤ a + j) (F : Router.Instance (a + j) → T → R)
    (c : Connections g h d s I) (x y : Bus d → Bool) :=
  transfer hp F c (pad c.input x) (pad c.input y)

/-- The output is one exactly on coordinatewise equality of the two sets
of demand bits. The conclusion includes every internal sum and all padding. -/
theorem simultaneous_exact (hp : 2 ^ j ≤ a + j) (hf : Exact F) (c : Connections g h d s I) :
    Realizes (simultaneous hp F c) :=
  (transfer_exact hp hf c).restrict (pad_injective c.input)

/-- Keep the assignment index type fixed when specializing the graph
and the channel type at a particular demand matrix. -/
def Correct (hp : 2 ^ j ≤ a + j) (F : Router.Instance (a + j) → T → R)
    (c : Connections g h d s I) := Realizes (simultaneous hp F c)

end SuperlinearMcsp.Flow
