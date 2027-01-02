/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Lookup

/-!
# Traversal with a fixed packed cache

The recursive calls have the same pointers and the same cache word. Each visited
node uses one offset query. Each terminal node also reads its stream fragments
and uses a product query. The counters record those operations independently
of the value of the product.
-/

namespace SuperlinearMcsp.Evaluator

open Control Bisection WordRead Packet Streams

structure Run where
  value : Bool
  spanQueries : Nat
  productQueries : Nat
  streamReads : Nat
  deriving Repr, DecidableEq

def readCount (k : Nat) (ss : List Span) :=
  (ss.map fun s ↦ (fragmentReadAddresses k s.offset s.len).length).sum

theorem readCount_le (k : Nat) (ss : List Span) : readCount k ss ≤ 2 * ss.length := by
  induction ss with
  | nil => simp [readCount]
  | cons s ss ih =>
    have := fragmentReadAddresses_length_le_two k s.offset s.len
    unfold readCount at *
    rw [List.map_cons, List.sum_cons, List.length_cons]
    omega

def terminal (f : Format) (H k : Nat) (mem : List Nat) (cached : Nat) (sources : List Bits)
    (I : Interval) (ss : List Span) : Run :=
  ⟨askProduct f H k mem cached sources I ss, 1, 1, readCount k ss⟩

def branch (a b : Run) : Run :=
  ⟨a.value && b.value, 1 + a.spanQueries + b.spanQueries,
    a.productQueries + b.productQueries, a.streamReads + b.streamReads⟩

/-- All branch decisions use the lengths of the returned spans. There is no
scan of the group data or the group positions inside this procedure. -/
def walk (f : Format) (H k : Nat) (mem : List Nat) (cached : Nat) (sources : List Bits)
    (start : Nat) : Nat → Run
  | 0 =>
    let I : Interval := ⟨start, 0⟩
    terminal f H k mem cached sources I (askSpans f H mem cached I)
  | r + 1 =>
    let I : Interval := ⟨start, r + 1⟩
    let ss := askSpans f H mem cached I
    if H < 4 * (ss.map Span.len).sum then
      branch (walk f H k mem cached sources start r)
        (walk f H k mem cached sources (start + intervalSize r) r)
    else terminal f H k mem cached sources I ss

/-- A directly usable count, including internal nodes, even for empty streams. -/
structure Run.Spec (out : Run) (value : Bool) (splits d : Nat) : Prop where
  correct : out.value = value
  spans : out.spanQueries = 2 * splits + 1
  products : out.productQueries = splits + 1
  reads : out.streamReads ≤ 2 * d * (splits + 1)

theorem branch_spec {x y : Run} {u v : Bool} {a b d : Nat}
    (hx : x.Spec u a d) (hy : y.Spec v b d) :
    (branch x y).Spec (u && v) (1 + a + b) d := by
  refine ⟨by simp [branch, hx.correct, hy.correct], ?_, ?_, ?_⟩
  · simp only [branch, hx.spans, hy.spans]
    omega
  · simp only [branch, hx.products, hy.products]
    omega
  · have he : 1 + a + b + 1 = (a + 1) + (b + 1) := by omega
    rw [he, Nat.mul_add]
    exact Nat.add_le_add hx.reads hy.reads

variable {f : Format} {H k : Nat} {I : Interval} {short : Bits} {xs : List Input}

theorem terminal_spec (rule : Rule) (hf : Fits f H) (hi : Within f I)
    (hg : (group short xs).Valid f) (hw : H / 4 ≤ wordWidth k)
    (hp : intervalMass (positionWidth (xs.map shape)) I.start I.logSize ≤ H / 4) :
    (terminal f H k (table rule f H) (encode (cache f (group short xs)))
      (xs.map (stream f)) I ((xs.map shape).map (locate I))).Spec
      ((indices I).all (localValue rule short xs)) 0 f.d := by
  refine ⟨askProduct_correct rule hf hi hg hw hp, rfl, rfl, ?_⟩
  have hc : (xs.map shape).length = f.d := hg.count
  have h := readCount_le k ((xs.map shape).map (locate I))
  rw [List.length_map, hc] at h
  rw [Nat.zero_add, Nat.mul_one]
  exact h

theorem children {a r : Nat} (hi : Within f ⟨a, r + 1⟩) :
    Within f ⟨a, r⟩ ∧ Within f ⟨a + intervalSize r, r⟩ := by
  have hd : intervalSize r ∣ a :=
    Nat.dvd_trans (show 2 ^ r ∣ 2 ^ (r + 1) from ⟨2, Nat.pow_succ ..⟩)
      (Nat.dvd_of_mod_eq_zero hi.aligned)
  have he : a + intervalSize (r + 1) ≤ f.positions := hi.stop
  rw [pow_succ_eq_double] at he
  refine ⟨⟨Nat.mod_eq_zero_of_dvd hd, ?_⟩, ⟨Nat.mod_eq_zero_of_dvd
    (Nat.dvd_add hd (Nat.dvd_refl _)), ?_⟩⟩
  · change a + intervalSize r ≤ f.positions
    omega
  · change a + intervalSize r + intervalSize r ≤ f.positions
    omega

theorem indices_append (a r : Nat) :
    indices ⟨a, r + 1⟩ =
      indices ⟨a, r⟩ ++ indices ⟨a + intervalSize r, r⟩ := by
  change List.range' a (intervalSize (r + 1)) = _
  rw [pow_succ_eq_double, ← Bisection.range'_append]
  rfl

theorem walk_correct (rule : Rule) (hf : Fits f H) (hg : (group short xs).Valid f)
    (hw : H / 4 ≤ wordWidth k)
    (hone : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H / 4)
    (a r : Nat) (hi : Within f ⟨a, r⟩) :
    (walk f H k (table rule f H) (encode (cache f (group short xs)))
      (xs.map (stream f)) a r).Spec
      ((indices ⟨a, r⟩).all (localValue rule short xs))
      (splitCount (positionWidth (xs.map shape)) H a r) f.d := by
  induction r generalizing a with
  | zero =>
    rw [walk, splitCount]
    dsimp only
    rw [askSpans_correct rule hf hi hg]
    apply terminal_spec rule hf hi hg hw
    have h := hone a (contained hi).2
    simpa [intervalMass, intervalSize] using h
  | succ r ih =>
    rw [walk, splitCount]
    dsimp only
    rw [askSpans_correct rule hf hi hg, sum_locations hi.aligned]
    change Run.Spec (if H < 4 * intervalMass (positionWidth (xs.map shape)) a (r + 1)
      then _ else _) _ _ _
    split
    · obtain ⟨hl, hr⟩ := children hi
      rw [indices_append, List.all_append]
      exact branch_spec (ih _ hl) (ih _ hr)
    · apply terminal_spec rule hf hi hg hw
      dsimp only
      omega

def evaluate (rule : Rule) (f : Format) (H k : Nat) (short : Bits) (xs : List Input) :=
  walk f H k (table rule f H) (encode (cache f (group short xs))) (xs.map (stream f)) 0 f.j

theorem root_within (f : Format) : Within f ⟨0, f.j⟩ :=
  ⟨Nat.zero_mod _, by simp [Format.positions]⟩

theorem evaluate_correct (rule : Rule) (hf : Fits f H) (hg : (group short xs).Valid f)
    (hw : H / 4 ≤ wordWidth k)
    (hone : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H / 4) :
    (evaluate rule f H k short xs).Spec
      ((List.range' 0 f.positions).all (localValue rule short xs))
      (splitCount (positionWidth (xs.map shape)) H 0 f.j) f.d :=
  walk_correct rule hf hg hw hone 0 f.j (root_within f)

end SuperlinearMcsp.Evaluator
