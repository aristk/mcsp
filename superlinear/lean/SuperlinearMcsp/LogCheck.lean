/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.LogBuffer

/-!
# An executable Boolean check on memory certificates

The predicate takes a fixed word tape, a proposed chronological log and a
proposed sorted log. Summing its indicator on all fixed-width certificates
reproduces the number of accepting computations, including the extra path.
-/

namespace SuperlinearMcsp.LogCheck

open Execution Memory Initialization WordRead Packet LogBuffer
open ChoiceTape (Code fixed pack count accept runPaths)

variable {σ : Type}

def decideOp (go : State σ → List Access → Bool → Prop)
    (ih : ∀ s xs a, Decidable (go s xs a)) (t : Nat)
    (op : Step σ) (xs : List Access) (a : Bool) : Decidable (checkOp go t op xs a) := by
  letI := ih
  cases op <;> cases xs <;> unfold checkOp <;> exact inferInstanceAs (Decidable _)

def decideLocal (p : Program σ) : (n t : Nat) → (s : State σ) → (xs : List Access) →
    (a : Bool) → Decidable (localCheck p n t s xs a)
  | _, _, .halt _, _, _ => by rw [localCheck]; infer_instance
  | 0, _, .live _, _, _ => by rw [localCheck]; infer_instance
  | n + 1, t, .live r, xs, a => by
    rw [localCheck]
    exact decideOp _ (decideLocal p n (t + 1)) t (p r) xs a

def decideAdjacent (start m : Mem) : (xs : List Access) → Decidable (adjacent start m xs)
  | [] => by rw [adjacent]; infer_instance
  | e :: xs => by
    rw [adjacent]
    letI := decideAdjacent start (write start e) xs
    infer_instance

instance (e r : Access) : Decidable (precedes e r) := by unfold precedes; infer_instance

instance (b : Nat) (e : Access) : Decidable (Fits b e) := by unfold Fits; infer_instance

instance (f : Format) (xs : List Access) : Decidable (InRange f xs) := by
  let p := (∀ e ∈ xs, e.addr < f.base) ∧ (∀ e ∈ xs, Fits f.b e)
  exact decidable_of_iff p ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

instance (f : Format) (p : Program σ) (s : State σ) (input u : Bits) :
    Decidable (Accepts f p s input u) := by
  unfold Accepts
  cases decode f u with
  | mk xs ys =>
    letI := decideLocal p f.n 1 s xs true
    letI := decideAdjacent zeros zeros ys
    dsimp only [Certificate, Sorted]
    infer_instance

def check (f : Format) (p : Program σ) (s : State σ) (input u : Bits) :=
  decide (Accepts f p s input u)

def tally (w : Nat) (pred : Bits → Bool) :=
  ((List.range (2 ^ w)).map fun i ↦ (pred (digits w i)).toNat).sum

theorem single (as : List Nat) (i c : Nat) (hn : as.Nodup) :
    (as.map fun j ↦ if j = i then c else 0).sum = if i ∈ as then c else 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons, ih hn.2]
    by_cases h : a = i
    · subst a
      simp [hn.1]
    · simp [h, Ne.symm h]

theorem tally_one {w : Nat} {xs : Bits} {pred : Bits → Bool} {b : Bool}
    (hw : xs.length = w) (h : ∀ u, pred u = true ↔ u = xs ∧ b = true) :
    tally w pred = b.toNat := by
  have he : encode xs ∈ List.range (2 ^ w) := List.mem_range.mpr (hw ▸ encode_lt xs)
  unfold tally
  have ht := single (List.range (2 ^ w)) (encode xs) b.toNat List.nodup_range
  rw [ite_eq_left he] at ht
  rw [← ht]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hv : digits w i = xs ↔ i = encode xs := by
    constructor
    · intro heq
      rw [← heq, encode_digits (List.mem_range.mp hi)]
    · intro heq
      rw [heq, ← hw, digits_encode]
  have hp : pred (digits w i) = (decide (i = encode xs) && b) := by
    rw [Bool.eq_iff_iff, h, Bool.and_eq_true, decide_eq_true_eq, hv]
  rw [hp]
  split <;> simp [*]

variable {f : Format} {input : Bits}

theorem verified_sum (p : Program σ) (s : State σ) (hf : Valid f input)
    (hr : InRange f (execute p f.n 1 s (startMem input)).accesses) :
    tally f.width (check f p s input) = (execute p f.n 1 s (startMem input)).accept.toNat := by
  have he := (replay_iff p f.n 1 s (startMem input) _ _).mpr
    (show Result.mk (execute p f.n 1 s (startMem input)).accesses
      (execute p f.n 1 s (startMem input)).accept = _ from rfl)
  have ht := (local_timed he.1).slots
  apply tally_one (encoded_length ht (ordered_length hf ht))
  intro u
  rw [check, decide_eq_true_eq]
  exact exact_log p s hf hr u

def total (p : Code σ) (s : State σ) (W : Nat) (f : Format) (input : Bits) :=
  count W f.n fun tape ↦ tally f.width (check f (fixed p) (pack s tape) input)

theorem sum_paths (p : Code σ) (s : State σ) {W : Nat} (hW : 0 < W) (hf : Valid f input)
    (hr : ∀ tape, InRange f (execute (fixed p) f.n 1 (pack s tape) (startMem input)).accesses) :
    total p s W f input = runPaths p W f.n s (startMem input) := by
  rw [total, ← ChoiceTape.paths p hW f.n 1]
  apply congrArg (count W f.n)
  funext tape
  exact verified_sum _ _ hf (hr tape)

theorem sum_with_extra (p : Code σ) (s : State σ) {W : Nat} (hW : 0 < W) (hf : Valid f input)
    (hr : ∀ tape, InRange f (execute (fixed p) f.n 1 (pack s tape) (startMem input)).accesses) :
    total p (.halt true) W f input + total p s W f input =
      1 + runPaths p W f.n s (startMem input) := by
  have hz : ∀ tape, InRange f (execute (fixed p) f.n 1 (pack (.halt true) tape)
      (startMem input)).accesses := by
    intro tape
    simp only [pack, execute]
    exact ⟨by simp [Bounded], by simp⟩
  rw [sum_paths p _ hW hf hr, sum_paths p _ hW hf hz, runPaths]
  rfl

end SuperlinearMcsp.LogCheck
