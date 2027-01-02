/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RankedLeaves

/-!
# Query counts and product for a forest evaluated by leaf rank
-/

noncomputable section

namespace SuperlinearMcsp.RankedLeaves

open Bisection Control Evaluator Packet Streams WordRead Weighted
open Accounting (Wiring)
open Forest (Ready splits rootCount)

variable {f : Format} {H k p : ℕ} {w : Wiring} {short : Bits} {xs : List Input}

def result (K : Kernel p) (f : Format) (H k : ℕ) (short : Bits) (xs : List Input) (i : ℕ) :=
  answer K f H
    (packed H (2 * key f (cached f (group short xs)) i + 1) (payload f H k short xs i))

def reads (f : Format) (H : ℕ) (short : Bits) (xs : List Input) (i : ℕ) :=
  maxReads (entry f H (key f (cached f (group short xs)) i)).1 (xs.map (stream f))

def ranks (f : Format) (H : ℕ) (short : Bits) (xs : List Input) :=
  List.range (leaves f H (group short xs)).length

def runGroup (K : Kernel p) (f : Format) (H k : ℕ) (w : Wiring) (g : Accounting.Group) :=
  ((ranks f H g.short (w.inputs g)).map
    (fun i ↦ (result K f H k g.short (w.inputs g) i : ZMod p))).prod

def queries (w : Wiring) (f : Format) (H : ℕ) :=
  (w.groups.map fun g ↦ (ranks f H g.short (w.inputs g)).length).sum

def wordReads (w : Wiring) (f : Format) (H : ℕ) :=
  (w.groups.map fun g ↦
    ((ranks f H g.short (w.inputs g)).map (reads f H g.short (w.inputs g))).sum).sum

theorem leaf_reads (hg : (group short xs).Valid f)
    {i : ℕ} (hi : i ∈ ranks f H short xs) :
    reads f H short xs i ≤ 2*f.d := by
  have hi' := List.mem_range.mp hi
  simp only [reads,offsets hg hi']
  apply (maxReads_le _ _).trans
  rw [List.length_map,hg.count]

theorem queries_eq (w : Wiring) (f : Format) (H : ℕ) :
    queries w f H = w.groups.length + splits w f H := by
  suffices ∀ gs : List Accounting.Group,
      (gs.map fun g ↦ (ranks f H g.short (w.inputs g)).length).sum =
        gs.length + (gs.map (rootCount w f H)).sum from this _
  intro gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.map_cons,List.sum_cons]
    rw [ranks,List.length_range,count]
    change rootCount w f H g + 1 + _ = _
    omega

theorem words_le (hw : Ready w f H) : wordReads w f H ≤ 2*f.d * queries w f H := by
  have sum_le {α : Type} (gs : List α) (c d : α → ℕ) (C : ℕ)
      (h : ∀ g ∈ gs, c g ≤ C * d g) :
      (gs.map c).sum ≤ C * (gs.map d).sum := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (h g List.mem_cons_self)
        (ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
  apply sum_le
  intro g hg
  have h := sum_le (ranks f H g.short (w.inputs g)) (reads f H g.short (w.inputs g))
      (fun _ ↦ 1) (2*f.d)
      (fun _ hi ↦ by rw [Nat.mul_one]; exact leaf_reads (hw.fields g hg) hi)
  simpa using h

theorem access_bound (hw : Ready w f H) :
    H * (queries w f H + queries w f H + wordReads w f H) ≤
      (2 + 2*f.d) * (H * w.groups.length + 4*f.j * (2*w.sharedBits f + w.externalBits f)) := by
  have hb : queries w f H + queries w f H + wordReads w f H ≤
      (2 + 2*f.d) * queries w f H := by
    have := words_le hw
    rw [Nat.add_mul]
    omega
  apply (Nat.mul_le_mul_left H hb).trans
  rw [Nat.mul_left_comm,queries_eq,Nat.mul_add H]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Forest.incidence_bound hw.shape H) _)

theorem one_group [NeZero p] (K : Kernel p) (hf : Fits f H) (hw : Ready w f H)
    (hk : H/4 ≤ wordWidth k) (g : Accounting.Group) (hg : g ∈ w.groups) :
    runGroup K f H k w g = WeightedForest.leafProduct K w f g := by
  let L := leaves f H (group g.short (w.inputs g))
  have hmap : (ranks f H g.short (w.inputs g)).map
      (fun i ↦ (result K f H k g.short (w.inputs g) i : ZMod p)) =
      L.map (intervalProduct K g.short (w.inputs g)) := by
    apply List.ext_getElem
    · simp [ranks,L]
    intro i hi hj
    have hil : i < L.length := by simpa using hj
    rw [List.getElem_map,List.getElem_map]
    simp only [ranks,List.getElem_range,result]
    rw [correct K hf (hw.fields g hg) (hw.single g hg) hk hil,
      ZMod.natCast_zmod_val,atRank_eq hil]
  rw [runGroup,hmap]
  exact product ..

theorem forest [NeZero p] (K : Kernel p) (hf : Fits f H) (hw : Ready w f H)
    (hk : H/4 ≤ wordWidth k) :
    (w.groups.map (runGroup K f H k w)).prod =
      (w.groups.map (WeightedForest.leafProduct K w f)).prod := by
  exact congrArg List.prod (List.map_congr_left (one_group K hf hw hk))

end SuperlinearMcsp.RankedLeaves
