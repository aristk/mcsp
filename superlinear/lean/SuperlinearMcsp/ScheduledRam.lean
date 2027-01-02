/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RamScale
import SuperlinearMcsp.FactorNet

/-!
# A fixed number of RAM slots on every branch (§8.2)

Each tick uses a proposed random word and a proposed old memory value.
Every tick emits exactly one record. A non-memory operation uses a
reserved address and writes zero. The timestamp identifies this dummy
uniquely. Blank random words on ordinary and halted ticks must be zero.
All data on a tick are computed from the current state and the two words.
-/

namespace SuperlinearMcsp.ScheduledRam

open ChoiceTape Execution Memory BoundedRam Initialization LogBuffer
open scoped Classical

variable {σ : Type} {W A base n t b : ℕ}

def select (p : Code σ) (s : State σ) (d : ℕ) : Step σ :=
  match s with
  | .halt u => .internal (.halt (u && (d == 0)))
  | .live r =>
    match p r with
    | .guess next => .internal (next d)
    | .ordinary act => if d = 0 then act else .internal (.halt false)

def addr (base : ℕ) : Step σ → ℕ
  | .internal _ => base
  | .load i _ | .store i _ _ => i

def after (v : ℕ) : Step σ → ℕ
  | .internal _ => 0
  | .load _ _ => v
  | .store _ u _ => u

def next (v : ℕ) : Step σ → State σ
  | .internal s | .store _ _ s => s
  | .load _ go => go v

def record (base t v : ℕ) (op : Step σ) : Access := ⟨addr base op,t,v,after v op⟩

abbrev Draw (W A : ℕ) := Fin W × Fin A
abbrev Tape (W A n : ℕ) := Fin n → Draw W A

def accepting : State σ → Bool
  | .halt u => u
  | .live _ => false

structure Log (σ : Type) where
  final : State σ
  rows : List Access

def walk (base : ℕ) (p : Code σ) : (n : ℕ) → ℕ → State σ → Tape W A n → Log σ
  | 0, _, s, _ => ⟨s,[]⟩
  | n+1, t, s, u =>
    let op := select p s (u 0).1
    let v := (u 0).2.val
    let tail := walk base p n (t+1) (next v op) (Fin.tail u)
    ⟨tail.final,record base t v op :: tail.rows⟩

theorem walk_length (p : Code σ) (s : State σ) (u : Tape W A n) :
    (walk base p n t s u).rows.length = n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih => simp only [walk, List.length_cons, ih]

theorem walk_timed (p : Code σ) (s : State σ) (u : Tape W A n) :
    Timed t n (walk base p n t s u).rows := by
  induction n generalizing s t with
  | zero => exact timed_nil _ _
  | succ n ih =>
    rw [walk]
    exact Timed.cons (ih ..) rfl

def InBounds (p : Code σ) (base b : ℕ) :=
  ∀ r d, FitsOp base b (select p (.live r) d)

theorem fits (p : Code σ) (hp : InBounds p base b) (s : State σ) (d : ℕ) :
    FitsOp base b (select p s d) := by
  cases s with
  | halt => trivial
  | live => exact hp _ _

theorem bounded (a b : ℕ) (p : Code σ) : InBounds (clip a b p) (2^a) b := by
  intro r d
  simp only [select,clip]
  cases p r with
  | guess => trivial
  | ordinary op =>
    dsimp only
    split
    · cases op with
      | internal => trivial
      | load => exact Nat.mod_lt _ (Nat.two_pow_pos a)
      | store => exact ⟨Nat.mod_lt _ (Nat.two_pow_pos a), Nat.mod_lt _ (Nat.two_pow_pos b)⟩
    · trivial

theorem record_fit {op : Step σ} (hop : FitsOp base b op) (hb : base < 2^b)
    (ht : t < 2^b) {v : ℕ} (hv : v < 2^b) :
    Fits b (record base t v op) := by
  cases op <;> simp only [FitsOp, record, Fits, addr, after] at * <;> omega

theorem walk_fit (p : Code σ) (hp : InBounds p base b) (hb : base < 2^b)
    (ht : t+n ≤ 2^b) (s : State σ) (u : Tape W (2^b) n) :
    ∀ e ∈ (walk base p n t s u).rows, Fits b e := by
  induction n generalizing s t with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact record_fit (fits p hp _ _) hb (by omega) (u 0).2.isLt
    · exact ih (by omega) _ _ e he

end SuperlinearMcsp.ScheduledRam
