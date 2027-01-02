/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Guesses
import SuperlinearMcsp.Verifier

/-!
# Counting paths across all groups and all layouts

This is the weighted counterpart of the Boolean evaluator. Every threshold in
the trace is produced by a query to the same memory bank. Invalid encodings and
nonzero padding always contribute zero paths. The number of additional guesses
for the multiplicities equals the number of terminal intervals.
-/

namespace SuperlinearMcsp.WeightedForest

open Accounting Forest FieldPath SharedTape Weighted WordRead
open Control (Format)
open Evaluator (Fits)

variable {p H k : ℕ} {f : Format} {w : Wiring}

theorem paths_append (b : ℕ) (xs ys : List ℕ) :
    paths b (xs ++ ys) = paths b xs * paths b ys := by
  induction xs with
  | nil => simp [paths]
  | cons x xs ih => rw [List.cons_append, paths_cons, paths_cons, ih, mul_assoc]

def outgoing (K : Kernel p) (w : Wiring) (f : Format) (H k : ℕ) (g : Group) :=
  replies K f H k g.short (w.inputs g)

def leafProduct (K : Kernel p) (w : Wiring) (f : Format) (g : Group) :=
  ((List.range' 0 f.positions).map (value K g.short (w.inputs g))).prod

def traceAll (K : Kernel p) (w : Wiring) (f : Format) (H k : ℕ) :=
  w.groups.flatMap (outgoing K w f H k)

theorem words (K : Kernel p) (hf : Fits f H) (hw : Ready w f H)
    (hk : H / 4 ≤ wordWidth k) :
    (traceAll K w f H k).length = splits w f H + w.groups.length := by
  rw [traceAll, List.length_flatMap, splits]
  have aux (gs : List Group) (hs : gs ⊆ w.groups) :
      (gs.map (fun g ↦ (outgoing K w f H k g).length)).sum =
        (gs.map (rootCount w f H)).sum + gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have hg := hs (List.mem_cons_self (a := g) (l := gs))
      have hc : (outgoing K w f H k g).length = rootCount w f H g + 1 :=
        reply_count K hf (hw.fields g hg) hk (hw.single g hg)
      rw [List.map_cons, List.sum_cons, hc, ih (fun _ hx ↦ hs (List.mem_cons_of_mem _ hx)),
        List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact aux _ (List.Subset.refl _)

theorem all_paths [NeZero p] (K : Kernel p) (hf : Fits f H) (hw : Ready w f H)
    (hk : H / 4 ≤ wordWidth k) (hp : p ≤ 2 ^ wordWidth k) :
    (paths (wordWidth k) (traceAll K w f H k) : ZMod p) =
      (w.groups.map (leafProduct K w f)).prod := by
  have aux (gs : List Group) (hs : gs ⊆ w.groups) :
      (paths (wordWidth k) (gs.flatMap (outgoing K w f H k)) : ZMod p) =
        (gs.map (leafProduct K w f)).prod := by
    induction gs with
    | nil => simp [paths]
    | cons g gs ih =>
      have hg : g ∈ w.groups := hs (by simp)
      rw [List.flatMap_cons, paths_append, Nat.cast_mul,
        ih (fun _ hx ↦ hs (List.mem_cons_of_mem _ hx)), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Weighted.evaluation K hf (hw.fields g hg) hk hp (hw.single g hg))
  exact aux _ (List.Subset.refl _)

def count : ℕ → (Bits → ℕ) → ℕ
  | 0, F => F []
  | n + 1, F =>
    count n (fun x ↦ F (false :: x)) + count n (fun x ↦ F (true :: x))

theorem count_cast {n : ℕ} {F : Bits → ℕ} {G : Bits → ZMod p}
    (h : ∀ x, x.length = n → (F x : ZMod p) = G x) :
    (count n F : ZMod p) = sumPrivate n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [count, sumPrivate, Nat.cast_add]
    congr 1
    · exact ih fun x hx ↦ h (false :: x) (by simp [hx])
    · exact ih fun x hx ↦ h (true :: x) (by simp [hx])

theorem count_append (r s : ℕ) (F : Bits → ℕ) :
    count (r + s) F = count r fun x ↦ count s (fun y ↦ F (x ++ y)) := by
  induction r generalizing F with
  | zero => simp [count]
  | succ r ih =>
    rw [Nat.succ_add, count, count, ih (fun x ↦ F (false :: x)), ih (fun x ↦ F (true :: x))]
    rfl

theorem count_eq {n : ℕ} {F G : Bits → ℕ} (h : ∀ x, x.length = n → F x = G x) :
    count n F = count n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [count, count]
    congr 1
    · exact ih fun x hx ↦ h (false :: x) (by simp [hx])
    · exact ih fun x hx ↦ h (true :: x) (by simp [hx])

theorem count_zero (n : ℕ) : count n (fun _ ↦ 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count, ih]

theorem padded (m : ℕ) (c : ℕ) :
    count m (fun u ↦ if u = List.replicate m false then c else 0) = c := by
  induction m with
  | zero => simp [count]
  | succ m ih => simp [count, List.replicate_succ, ih, count_zero]

def guess (k : ℕ) : List ℕ → (Bits → ℕ) → ℕ
  | [], F => F []
  | n :: ns, F =>
    count (n + Guesses.padding k n) fun u ↦
      if u.drop n = List.replicate (Guesses.padding k n) false then
        guess k ns (fun z ↦ F (u.take n ++ z))
      else 0

theorem guess_eq (k : ℕ) (ns : List ℕ) (F : Bits → ℕ) :
    guess k ns F = count ns.sum F := by
  induction ns generalizing F with
  | nil => rfl
  | cons n ns ih =>
    rw [guess, count_append, List.sum_cons, count_append]
    apply count_eq
    intro x hx
    simp only [List.take_left' hx, List.drop_left' hx, padded, ih]

def run (K : Kernel p) (f : Format) (H k : ℕ) (w : Wiring) :=
  guess k (lengths (sizes w.shared)) fun z ↦
    paths (wordWidth k) (traceAll K (assign w z) f H k)

def direct (K : Kernel p) (f : Format) (w : Wiring) :=
  sumPrivate (w.sharedBits f) fun z ↦ (w.groups.map (leafProduct K (assign w z) f)).prod

theorem run_cast [NeZero p] (K : Kernel p) (hf : Fits f H) (hw : Ready w f H)
    (hk : H / 4 ≤ wordWidth k) (hp : p ≤ 2 ^ wordWidth k) :
    (run K f H k w : ZMod p) = direct K f w := by
  have he : (lengths (sizes w.shared)).sum = w.sharedBits f := by
    rw [total_length, Wiring.sharedBits, sharedStreams_eq_flatten _ _ hw.shape]
  rw [run, guess_eq, he, direct]
  apply count_cast
  intro z hz
  exact all_paths K hf (ready hw hz) hk hp

def program (K : Kernel p) (f : Format) (H k width : ℕ) (decode : Bits → Option Wiring) :=
  count width (fun a ↦ ((decode a).map (run K f H k)).getD 0)

def network (K : Kernel p) (f : Format) (width : ℕ) (decode : Bits → Option Wiring) :=
  sumPrivate width (fun a ↦ ((decode a).map (direct K f)).getD 0)

theorem program_cast [NeZero p] (K : Kernel p) (hf : Fits f H)
    (hk : H / 4 ≤ wordWidth k) (hp : p ≤ 2 ^ wordWidth k)
    (width : ℕ) (decode : Bits → Option Wiring)
    (ok : ∀ a, a.length = width → ∀ w, decode a = some w → Ready w f H) :
    (program K f H k width decode : ZMod p) = network K f width decode := by
  apply count_cast
  intro a ha
  cases hd : decode a with
  | none => exact Nat.cast_zero
  | some w => exact run_cast K hf (ok a ha w hd) hk hp

end SuperlinearMcsp.WeightedForest
