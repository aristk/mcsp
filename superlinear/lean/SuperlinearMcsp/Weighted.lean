/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FieldPath
import SuperlinearMcsp.Traversal

/-!
# The same packed address carries weighted terminal queries

The lookup table stores a residue at each product address. A trace is a
mathematical list of the replies encountered in depth-first order. The program
only needs the current reply, since it can make the corresponding threshold
guess immediately.
-/

namespace SuperlinearMcsp.Weighted

open Bisection Control Evaluator FieldPath Packet Streams WordRead

variable {p : ℕ}

structure Kernel (p : ℕ) where
  privateWidth : Bits → ℕ → ℕ
  weight : Bits → ℕ → List Bits → Bits → ZMod p

def sumPrivate : ℕ → (Bits → ZMod p) → ZMod p
  | 0, f => f []
  | n + 1, f =>
    sumPrivate n (fun x ↦ f (false :: x)) + sumPrivate n (fun x ↦ f (true :: x))

def term (K : Kernel p) (short : Bits) (i : ℕ) (fields : List Bits) :=
  sumPrivate (K.privateWidth short i) (K.weight short i fields)

def value (K : Kernel p) (short : Bits) (xs : List Input) (i : ℕ) :=
  term K short i (xs.map (view i))

def intervalProduct (K : Kernel p) (short : Bits) (xs : List Input) (I : Interval) :=
  ((indices I).map (value K short xs)).prod

def productOp (K : Kernel p) : Operation := fun s I fields ↦
  ((indices I).map (fun i ↦ term K s i (fields i))).prod.val

theorem product_local (K : Kernel p) : Local (productOp K) := by
  intro s I a b hab
  unfold productOp
  apply congrArg ZMod.val
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  rw [hab i hi]

def memory (K : Kernel p) (f : Format) (H : ℕ) :=
  compile H (reply (productOp K) f H)

theorem entry_bound [NeZero p] (K : Kernel p) (f : Format) (H b : ℕ)
    (hs : replyBits f ≤ b) (hp : p ≤ 2 ^ b) (key : Bits) :
    reply (productOp K) f H key < 2 ^ b :=
  reply_bound _ _ _ _ hs fun _ _ _ ↦ Nat.lt_of_lt_of_le (ZMod.val_lt _) hp

def threshold (f : Format) (H k : ℕ) (mem : List ℕ) (cached : ℕ)
    (sources : List Bits) (I : Interval) (ss : List Span) :=
  query f H mem cached I true (assemble k ss sources)

def trace (f : Format) (H k : ℕ) (mem : List ℕ) (cached : ℕ)
    (sources : List Bits) (a : ℕ) : ℕ → List ℕ
  | 0 =>
    let I : Interval := ⟨a, 0⟩
    [threshold f H k mem cached sources I (askSpans f H mem cached I)]
  | r + 1 =>
    let I : Interval := ⟨a, r + 1⟩
    let ss := askSpans f H mem cached I
    if H < 4 * (ss.map Span.len).sum then
      trace f H k mem cached sources a r ++
        trace f H k mem cached sources (a + intervalSize r) r
    else [threshold f H k mem cached sources I ss]

variable {f : Format} {H k : ℕ} {short : Bits} {xs : List Input}

theorem trace_eq (K : Kernel p) (hf : Fits f H) (hg : (group short xs).Valid f)
    (hw : H / 4 ≤ wordWidth k)
    (hone : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H / 4)
    (a r : ℕ) (hi : Within f ⟨a, r⟩) :
    trace f H k (memory K f H) (encode (cache f (group short xs)))
      (xs.map (stream f)) a r =
    ((subdivide (positionWidth (xs.map shape)) H a r).map
      (intervalProduct K short xs)).map ZMod.val := by
  have terminal_ok (I : Interval) (hI : Within f I)
      (hp : intervalMass (positionWidth (xs.map shape)) I.start I.logSize ≤ H / 4) :
      threshold f H k (memory K f H) (encode (cache f (group short xs)))
        (xs.map (stream f)) I ((group short xs).ports.map (locate I)) =
        (intervalProduct K short xs I).val :=
    terminal_reply _ (product_local K) hf hI hg hw hp
  have hs (I : Interval) (hI : Within f I) :
      askSpans f H (memory K f H) (encode (cache f (group short xs))) I =
        (group short xs).ports.map (locate I) :=
    askSpans_reply (productOp K) hf hI hg
  induction r generalizing a with
  | zero =>
    rw [trace, subdivide]
    dsimp only
    rw [hs _ hi, terminal_ok _ hi]
    · rfl
    · simpa [intervalMass, intervalSize] using hone a (contained hi).2
  | succ r ih =>
    rw [trace, subdivide]
    dsimp only
    rw [hs _ hi, sum_locations hi.aligned]
    have hm : intervalMass (positionWidth (group short xs).ports)
        (Interval.mk a (r + 1)).start (Interval.mk a (r + 1)).logSize =
        intervalMass (positionWidth (xs.map shape)) a (r + 1) := rfl
    rw [hm]
    split
    · obtain ⟨hl, hr⟩ := children hi
      rw [ih _ hl, ih _ hr, List.map_append, List.map_append]
    · rw [terminal_ok _ hi]
      · rfl
      · dsimp only
        omega

def replies (K : Kernel p) (f : Format) (H k : ℕ) (short : Bits) (xs : List Input) :=
  trace f H k (memory K f H) (encode (cache f (group short xs)))
    (xs.map (stream f)) 0 f.j

theorem reply_count (K : Kernel p) (hf : Fits f H) (hg : (group short xs).Valid f)
    (hw : H / 4 ≤ wordWidth k)
    (hone : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H / 4) :
    (replies K f H k short xs).length =
      splitCount (positionWidth (xs.map shape)) H 0 f.j + 1 := by
  rw [replies, trace_eq K hf hg hw hone 0 f.j (root_within f),
    List.length_map, List.length_map, leaf_count_eq_split_count]

/-- Every surviving choice of a word is an ordinary accepting path. Their number
modulo p is exactly the product of the position factors after private summation. -/
theorem evaluation [NeZero p] (K : Kernel p) (hf : Fits f H) (hg : (group short xs).Valid f)
    (hw : H / 4 ≤ wordWidth k) (hp : p ≤ 2 ^ wordWidth k)
    (hone : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H / 4) :
    (paths (wordWidth k) (replies K f H k short xs) : ZMod p) =
      ((List.range' 0 f.positions).map (value K short xs)).prod := by
  rw [replies, trace_eq K hf hg hw hone 0 f.j (root_within f), paths_cast hp]
  have hc : (subdivide (positionWidth (xs.map shape)) H 0 f.j).flatMap indices =
      List.range' 0 f.positions := coverage_ordered ..
  rw [← hc, List.flatMap_def, List.map_flatten, List.prod_flatten,
    List.map_map, List.map_map]
  rfl

end SuperlinearMcsp.Weighted
