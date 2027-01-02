/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.LookupCalls
import SuperlinearMcsp.MarkedSum
import SuperlinearMcsp.BatchNode

/-!
# The local plan for a batch node

The alphabet controls the left data in a call and five additional
lists. The sorted fields and all supplied right data remain arbitrary
until a forward transfer has succeeded.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows

open Finset Subcalls Records Splice Disagreements LookupRows
open scoped Classical

variable {X K W : Type} {m q : ℕ}

abbrev Instance (K W : Type) := Call K (Binary W)

def string (e : X ≃ K × W) (x : K → Binary W) : Cube X :=
  fun i ↦ x (e i).1 (e i).2

def input (e : X ≃ K × W) (c : Instance K W) : Input X K :=
  ⟨c.a,c.p,(string e c.x,string e c.y)⟩

@[simp] theorem word (e : X ≃ K × W) (x : K → Binary W) (i : K) :
    split e (string e x) i = x i := by
  funext j
  simp [split,string]

theorem target_iff (e : X ≃ K × W) (c : Instance K W) :
    target e (input e c) ↔ Good c := by
  simp only [target, input, Wordwise, aligned, word, Good, Stable.Transfer, forall_and]

structure Setup (X K W : Type) (m q : ℕ) where
  e : X ≃ K × W
  addr : K ↪ Binary W
  idx : Bool × K ≃ Fin m
  tag : Slot m ↪ Binary W
  collect : Collector m q
  τ : Fin 48 → Equiv.Perm W
  code : Code (Binary W) W
  seed : Cube X
  fixed : Prescribed X

abbrev Choice (X K W : Type) (m q : ℕ) :=
  Missing X × Finset (Bool × K) × Guess m q (Row W)

namespace Setup

variable (s : Setup X K W m q) (c : Instance K W) (w : Choice X K W m q)

def base := fill (input s.e c) s.seed w.1
def lists := aux s.fixed w.1
def table := rows s.e s.addr (s.base c w) (s.lists w) ∘ s.idx.symm
def indices := s.idx ∘ requests (s.base c w) ∘ s.idx.symm
def saved := claims s.e s.addr (s.base c w) (s.lists w) ∘ s.idx.symm
def marks := w.2.1.map s.idx.toEmbedding
def places := slots (s.indices c w) (s.collect (s.marks w)) (s.collect w.2.2.1)
def go := ahead s.tag (s.places c w) (s.table c w) w.2.2.2

def fixedString (s : Setup X K W m q) : Fin 5 → Cube X :=
  ![s.seed,s.fixed.1,s.fixed.2.1,s.fixed.2.2.1,s.fixed.2.2.2]

structure Includes (s : Setup X K W m q) (L L' : Finset (Binary W)) : Prop where
  keep : L ⊆ L'
  zero : 0 ∈ L'
  addr : ∀ i, s.addr i ∈ L'
  tag : ∀ v, s.tag v ∈ L'
  strings : ∀ l i, split s.e (s.fixedString l) i ∈ L'

variable {s c} {L L' : Finset (Binary W)}

theorem Includes.table (h : s.Includes L L') (had : Admissible L c) :
    Alphabet L' (s.table c w) := by
  intro i j
  obtain ⟨⟨b,i⟩,rfl⟩ := s.idx.surjective i
  simp only [Setup.table, Function.comp_apply, Equiv.symm_apply_apply]
  cases b
  · fin_cases j
    · exact h.strings 3 i
    · exact h.strings 4 i
    · exact h.zero
    · exact h.zero
    · exact h.zero
  · fin_cases j
    · exact h.addr _
    · change split s.e (string s.e c.x) i ∈ L'
      rw [word]
      exact h.keep (had i)
    · exact h.strings 0 i
    · exact h.strings 1 i
    · exact h.strings 2 i

variable [Fintype K]

def checks (s : Setup X K W m q) (c : Instance K W) (w : Choice X K W m q) :=
  let b := Fintype.card K / 2^20
  (s.marks w).card ≤ b ∧ w.2.2.1.card ≤ b ∧ Local w.2.2.2 ∧
  compares (s.collect (s.marks w)) (s.saved c w) w.2.2.2.2.2

theorem correct (s : Setup X K W m q) (c : Instance K W) (w : Choice X K W m q) :
    verifies (Fintype.card K / 2^20) s.collect (s.table c w) (s.indices c w)
      (s.saved c w) (s.marks w) w.2.2 ↔
      s.checks c w ∧ BundleOK (s.go c w) ∧ BundleOK (back w.2.2.2) := by
  simp only [verifies, checks, go, places, check_calls s.tag]
  tauto

end Setup

end SuperlinearMcsp.BatchRows
