/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Memory

/-!
# Uniqueness of a checked computation on a fixed path

Fixing the choices of the nondeterministic program leaves a deterministic
transition. A transition performs at most one memory operation. The local
verifier guesses the old contents, including on writes. It has no access to the
actual memory. Sorting and the adjacent checks of `Memory` eliminate precisely
the inconsistent guesses. A halt on the last allowed step still counts.
-/

namespace SuperlinearMcsp.Execution

open Memory

inductive State (σ : Type) where
  | halt (accept : Bool)
  | live (regs : σ)

inductive Step (σ : Type) where
  | internal (next : State σ)
  | load (addr : Nat) (next : Nat → State σ)
  | store (addr value : Nat) (next : State σ)

abbrev Program (σ : Type) := σ → Step σ

structure Result where
  accesses : List Access
  accept : Bool
  deriving DecidableEq, Repr

def emit (e : Access) (r : Result) : Result := ⟨e :: r.accesses, r.accept⟩

variable {σ : Type}

def execute (p : Program σ) : Nat → Nat → State σ → Mem → Result
  | _, _, .halt b, _ => ⟨[], b⟩
  | 0, _, .live _, _ => ⟨[], false⟩
  | n + 1, t, .live r, m =>
    match p r with
    | .internal s => execute p n (t + 1) s m
    | .load i next =>
      emit ⟨i, t, m i, m i⟩ (execute p n (t + 1) (next (m i)) m)
    | .store i v s =>
      let e : Access := ⟨i, t, m i, v⟩
      emit e (execute p n (t + 1) s (write m e))

def checkOp (go : State σ → List Access → Bool → Prop) (t : Nat)
    (action : Step σ) (xs : List Access) (y : Bool) : Prop :=
  match action, xs with
  | .internal s, _ => go s xs y
  | .load i next, e :: es =>
    e = ⟨i, t, e.before, e.before⟩ ∧ go (next e.before) es y
  | .store i v s, e :: es =>
    e = ⟨i, t, e.before, v⟩ ∧ go s es y
  | _, [] => False

def localCheck (p : Program σ) : Nat → Nat → State σ → List Access → Bool → Prop
  | _, _, .halt b, xs, y => xs = [] ∧ y = b
  | 0, _, .live _, xs, y => xs = [] ∧ y = false
  | n + 1, t, .live r, xs, y =>
    checkOp (localCheck p n (t + 1)) t (p r) xs y

theorem read_id (m : Mem) (i t : Nat) : write m ⟨i, t, m i, m i⟩ = m := by
  funext j
  simp only [write]
  split <;> simp_all

theorem replay_iff (p : Program σ) (n t : Nat) (s : State σ) (m : Mem)
    (xs : List Access) (y : Bool) :
    localCheck p n t s xs y ∧ consistent m xs ↔
      (Result.mk xs y = execute p n t s m) := by
  induction n generalizing t s m xs with
  | zero =>
    cases s <;> cases xs <;> simp [localCheck, consistent, execute]
  | succ n ih =>
    cases s with
    | halt b => cases xs <;> simp [localCheck, consistent, execute]
    | live r =>
      rw [execute, localCheck]
      cases he : p r with
      | internal s => exact ih (t + 1) s m xs
      | load i next =>
        cases xs with
        | nil => simp [emit, checkOp]
        | cons e es =>
          obtain ⟨a, u, b, v⟩ := e
          simp only [checkOp, Access.mk.injEq, consistent, emit, Result.mk.injEq,
            List.cons.injEq, true_and]
          constructor
          · rintro ⟨⟨⟨ha, hu, hv⟩, h⟩, hb, hc⟩
            subst a u
            subst_vars
            rw [read_id] at hc
            have heq := (ih _ _ _ _).mp ⟨h, hc⟩
            simp [← heq]
          · rintro ⟨⟨⟨ha, hu, hb, hv⟩, hg⟩, hy⟩
            subst a u b
            subst v
            rw [read_id]
            have h := (ih (t + 1) (next (m i)) m es).mpr (Result.mk.injEq .. |>.mpr ⟨hg, hy⟩)
            simp [h.1, h.2]
      | store i v s =>
        cases xs with
        | nil => simp [emit, checkOp]
        | cons e es =>
          obtain ⟨a, u, b, v'⟩ := e
          simp only [checkOp, Access.mk.injEq, consistent, emit, Result.mk.injEq,
            List.cons.injEq, true_and]
          constructor
          · rintro ⟨⟨⟨ha, hu, hv⟩, h⟩, hb, hc⟩
            subst a u
            subst_vars
            have heq := (ih _ _ _ _).mp ⟨h, hc⟩
            simp [← heq]
          · rintro ⟨⟨⟨ha, hu, hb, hv⟩, hg⟩, hy⟩
            subst a u b
            subst v'
            have h := (ih (t + 1) s (write m ⟨i, t, m i, v⟩) es).mpr
              (Result.mk.injEq .. |>.mpr ⟨hg, hy⟩)
            simp [h.1, h.2]

structure Timed (t n : Nat) (xs : List Access) : Prop where
  lower : ∀ e ∈ xs, t ≤ e.time
  chrono : Chronological xs
  slots : xs.length ≤ n

theorem timed_nil (t n : Nat) : Timed t n [] :=
  ⟨by simp, by simp [Chronological], Nat.zero_le _⟩

theorem Timed.skip {t n : Nat} {xs : List Access} (h : Timed (t + 1) n xs) :
    Timed t (n + 1) xs :=
  ⟨fun e he ↦ Nat.le_trans (Nat.le_succ _) (h.lower e he), h.chrono,
    Nat.le_succ_of_le h.slots⟩

theorem Timed.cons {t n : Nat} {xs : List Access} {e : Access}
    (h : Timed (t + 1) n xs) (ht : e.time = t) : Timed t (n + 1) (e :: xs) := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨?_, h.chrono⟩, Nat.succ_le_succ h.slots⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Nat.le_of_eq ht.symm
    · exact h.skip.lower f hf
  · intro f hf _
    rw [ht]
    exact h.lower f hf

theorem local_timed {p : Program σ} {n t : Nat} {s : State σ} {xs : List Access}
    {y : Bool} (h : localCheck p n t s xs y) : Timed t n xs := by
  induction n generalizing t s xs with
  | zero =>
    cases s <;> simp only [localCheck] at h <;> rw [h.1] <;> exact timed_nil _ _
  | succ n ih =>
    cases s with
    | halt b =>
      rw [localCheck] at h
      rw [h.1]
      exact timed_nil _ _
    | live r =>
      rw [localCheck] at h
      cases he : p r with
      | internal s =>
        rw [he] at h
        exact (ih (s := s) h).skip
      | load i next =>
        rw [he] at h
        cases xs with
        | nil => exact False.elim h
        | cons e es =>
          rw [checkOp] at h
          exact (ih h.2).cons (congrArg Access.time h.1)
      | store i v s =>
        rw [he] at h
        cases xs with
        | nil => exact False.elim h
        | cons e es =>
          rw [checkOp] at h
          exact (ih h.2).cons (congrArg Access.time h.1)

def Verified (p : Program σ) (n t : Nat) (s : State σ) (m : Mem)
    (log sorted : List Access) (answer : Bool) :=
  localCheck p n t s log answer ∧ Certificate m log sorted

/-- After an exact permutation check, the two guessed histories and the answer
are forced. The statement includes the rejection case and timeout. -/
theorem verified_iff (p : Program σ) (n t : Nat) (s : State σ) (m : Mem)
    (log sorted : List Access) (answer : Bool) :
    Verified p n t s m log sorted answer ↔
      Result.mk log answer = execute p n t s m ∧ sorted = sortedLog log := by
  constructor
  · rintro ⟨h, hp, hs, ha⟩
    have ht := (local_timed h).chrono
    exact ⟨(replay_iff ..).mp ⟨h, (certificate_iff ht hs hp m).mp ha⟩,
      sorted_unique hs (sortedLog_sorted ht) (hp.symm.trans (sortedLog_perm _).symm)⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨h, hc⟩ := (replay_iff ..).mpr hx
    have ht := (local_timed h).chrono
    have hs := sortedLog_sorted ht
    have hp := (sortedLog_perm log).symm
    exact ⟨h, hp, hs, (certificate_iff ht hs hp m).mpr hc⟩

end SuperlinearMcsp.Execution
