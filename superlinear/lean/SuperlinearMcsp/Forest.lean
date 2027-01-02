/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Accounting
import SuperlinearMcsp.Traversal

/-!
# Evaluation and total access counts over all groups

Incidence, bit widths and program costs refer to one and the same wiring.
The number of packed cache assemblies is the number of roots. In particular
it is independent of the number of subdivisions.
-/

namespace SuperlinearMcsp.Forest

open Accounting Bisection Evaluator Streams WordRead
open Control (Format)

variable {f : Format} {w : Wiring} {H k : Nat}

def widthAt (w : Wiring) (g : Group) := positionWidth ((w.inputs g).map shape)

structure Ready (w : Wiring) (f : Format) (H : Nat) : Prop where
  shape : w.Valid f
  fields : ∀ g ∈ w.groups, (group g.short (w.inputs g)).Valid f
  single : ∀ g ∈ w.groups, ∀ i, i < f.positions → widthAt w g i ≤ H / 4

def rootCount (w : Wiring) (f : Format) (H : Nat) (g : Group) :=
  splitCount (widthAt w g) H 0 f.j

def splits (w : Wiring) (f : Format) (H : Nat) :=
  (w.groups.map (rootCount w f H)).sum

def direct (rule : Rule) (w : Wiring) (f : Format) (g : Group) :=
  (List.range' 0 f.positions).all (localValue rule g.short (w.inputs g))

def runGroup (w : Wiring) (f : Format) (H k : Nat) (mem : List Nat) (g : Group) :=
  let xs := w.inputs g
  let cached := encode (Control.cache f (group g.short xs))
  walk f H k mem cached (xs.map (stream f)) 0 f.j

def combine (x y : Run) : Run :=
  ⟨x.value && y.value, x.spanQueries + y.spanQueries, x.productQueries + y.productQueries,
    x.streamReads + y.streamReads⟩

def sequence (visit : Group → Run) : List Group → Run
  | [] => ⟨true, 0, 0, 0⟩
  | g :: gs => combine (visit g) (sequence visit gs)

def evaluateAll (rule : Rule) (w : Wiring) (f : Format) (H k : Nat) : Run :=
  sequence (runGroup w f H k (table rule f H)) w.groups

theorem sum_splits (w : Wiring) (f : Format) (H : Nat) :
    H * splits w f H ≤ 4 * f.j * w.totalMass f := by
  suffices ∀ gs : List Group,
      H * (gs.map (rootCount w f H)).sum ≤ 4 * f.j * (gs.map (w.groupMass f)).sum from
    this w.groups
  intro gs
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.mul_add,
      Nat.mul_add (4 * f.j)]
    exact Nat.add_le_add (budget_split_bound (widthAt w g) H 0 f.j) ih

theorem incidence_bound (hw : w.Valid f) (H : Nat) :
    H * splits w f H ≤ 4 * f.j * (2 * w.sharedBits f + w.externalBits f) := by
  rw [← totalMass_eq_two_shared_add_external w f hw]
  exact sum_splits w f H

structure Report (r : Run) (value : Bool) (d G S : Nat) : Prop where
  correct : r.value = value
  spans : r.spanQueries = 2 * S + G
  products : r.productQueries = S + G
  reads : r.streamReads ≤ 2 * d * (S + G)

theorem sequence_report (visit : Group → Run) (ref : Group → Bool) (cost : Group → Nat)
    (d : Nat) (gs : List Group) (ok : ∀ g ∈ gs, (visit g).Spec (ref g) (cost g) d) :
    Report (sequence visit gs) (gs.all ref) d gs.length (gs.map cost).sum := by
  induction gs with
  | nil => exact ⟨rfl, rfl, rfl, Nat.zero_le _⟩
  | cons g gs ih =>
    have hg := ok g List.mem_cons_self
    have hr := ih fun h hh ↦ ok h (List.mem_cons_of_mem _ hh)
    simp only [sequence, List.all_cons, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by simp [combine, hg.correct, hr.correct], ?_, ?_, ?_⟩
    · simp only [combine, hg.spans, hr.spans]
      omega
    · simp only [combine, hg.products, hr.products]
      omega
    · rw [show cost g + (gs.map cost).sum + (gs.length + 1) =
          cost g + 1 + ((gs.map cost).sum + gs.length) by omega, Nat.mul_add]
      exact Nat.add_le_add hg.reads hr.reads

/-- This covers loops, padding slots and variable-width fields, with the single
precomputed table passed to every group. -/
theorem evaluation (rule : Rule) (hf : Fits f H) (hw : Ready w f H) (hk : H / 4 ≤ wordWidth k) :
    Report (evaluateAll rule w f H k) (w.groups.all (direct rule w f)) f.d w.groups.length
      (splits w f H) := by
  apply sequence_report _ _ (rootCount w f H)
  intro g h
  exact evaluate_correct rule hf (hw.fields g h) hk (hw.single g h)

def probes (r : Run) := r.spanQueries + r.productQueries + r.streamReads

theorem Report.probe_bound {r : Run} {value : Bool} {d G S : Nat} (h : Report r value d G S) :
    probes r ≤ (3 + 2 * d) * (G + S) := by
  rw [probes, h.spans, h.products, Nat.add_mul, Nat.add_comm G S]
  have := h.reads
  omega

theorem access_bound (rule : Rule) (hf : Fits f H) (hw : Ready w f H)
    (hk : H / 4 ≤ wordWidth k) :
    H * probes (evaluateAll rule w f H k) ≤
      (3 + 2 * f.d) * (H * w.groups.length + 4 * f.j *
        (2 * w.sharedBits f + w.externalBits f)) := by
  refine Nat.le_trans (Nat.mul_le_mul_left H (evaluation rule hf hw hk).probe_bound) ?_
  rw [Nat.mul_left_comm, Nat.mul_add H]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (incidence_bound hw.shape H) _)

end SuperlinearMcsp.Forest
