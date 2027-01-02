/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ExactLookup
import SuperlinearMcsp.ExactRecords

/-!
# The two banks of the record table

Forward requests read a row at p(j). Backward requests read a row at
a(i) in the second bank. Addresses are encoded injectively. A failed
record counts once, independently of the number of failed fields.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Disagreements
open scoped Classical

variable {X K W : Type} {m : ℕ}

abbrev Row (W : Type) := Fin 5 → Binary W

def rows (e : X ≃ K × W) (addr : K ↪ Binary W) (u : Base X K) (z : Lists X) :
    Bool × K → Row W
  | (true,i) => ![addr (u.a i),split e u.data.1 i,split e u.seed.1 i,
      split e z.z₁.1 i,split e z.z₂.1 i]
  | (false,i) => ![split e z.z₃.2 i,split e z.z₄.2 i,0,0,0]

def requests (u : Base X K) : Bool × K → Bool × K
  | (true,j) => (true,u.p j)
  | (false,i) => (false,u.a i)

def claims (e : X ≃ K × W) (addr : K ↪ Binary W) (u : Base X K) (z : Lists X) :
    Bool × K → Row W
  | (true,j) => ![addr j,split e u.data.2 j,split e u.seed.2 j,
      split e z.z₁.2 j,split e z.z₂.2 j]
  | (false,i) => ![split e z.z₃.1 i,split e z.z₄.1 i,0,0,0]

variable (e : X ≃ K × W) (addr : K ↪ Binary W) (u : Base X K) (z : Lists X)

theorem rows_correct (i : Bool × K) :
    rows e addr u z (requests u i) = claims e addr u z i ↔ holdsAt e u z i := by
  rcases i with ⟨b,i⟩
  cases b
  · constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h₁,h₂⟩
      funext j
      fin_cases j
      · exact h₁
      · exact h₂
      · rfl
      · rfl
      · rfl
  · constructor
    · intro h
      exact ⟨⟨addr.injective (congrFun h 0),congrFun h 1,congrFun h 2⟩,
        congrFun h 3,congrFun h 4⟩
    · rintro ⟨⟨ha,hx,hs⟩,h₁,h₂⟩
      funext j
      fin_cases j
      · exact congrArg addr ha
      · exact hx
      · exact hs
      · exact h₁
      · exact h₂

variable [Fintype K]

theorem rows_failed (idx : Bool × K ≃ Fin m) :
    LookupRows.failed (rows e addr u z ∘ idx.symm) (idx ∘ requests u ∘ idx.symm)
      (claims e addr u z ∘ idx.symm) =
        (failures e u z).map idx.toEmbedding := by
  ext i
  simp only [LookupRows.failed, mem_filter, mem_univ, true_and, Function.comp_apply,
    Equiv.symm_apply_apply, mem_map_equiv, failures, ne_eq, rows_correct]

end SuperlinearMcsp.Records
