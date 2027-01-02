/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.LocalBoundary
import SuperlinearMcsp.AccessPins
import SuperlinearMcsp.MemoryCost
import SuperlinearMcsp.IndexPins
import SuperlinearMcsp.ControlCost
import SuperlinearMcsp.Checks
import SuperlinearMcsp.NextChecks
import SuperlinearMcsp.Initialization

/-!
# Local order and memory replay across XOR-addressed blocks

Every block contains actual access rows. The circuit checks all internal
neighbors and, for each active low-bit predecessor wire, checks both key order
and memory replay across the incoming block boundary.
-/

noncomputable section

namespace SuperlinearMcsp.LocalMemory

open AccessKeys AccessPins BlockControl Memory ParityCost Router ThreeStage TickCost
open Research.B2 Research.LookupBank Research.WireBuild Wires Compare
open scoped Classical

variable {b n : ℕ} {A : Set (Table n)}

/-- Inputs to one block check: its binary block index, the actual rows in the
current block, and one predecessor's last row for each boundary mask. -/
abbrev Inputs (ℓ s b : ℕ) :=
  (TickCost.digits ℓ).pair
    (((AccessPins.key b).family (Fin (s + 1))).pair
      ((AccessPins.key b).family (Fin ℓ)))

/-- Both order and memory replay are checked on an active incoming boundary. -/
def currentFirstBoundary {ℓ s b : ℕ} (current : Fin (s + 1) → AccessKeys.Key b)
    (previous : Fin ℓ → AccessKeys.Key b) (d : Fin ℓ) : Prop :=
  previous d < current 0 ∧
    Memory.NeighborAfter (AccessKeys.read (previous d)) (AccessKeys.read (current 0))

/-- The local part of strict ordering and the memory replay predicate. -/
def localReplay {ℓ s b : ℕ} (i : Word ℓ) (current : Fin (s + 1) → AccessKeys.Key b)
    (previous : Fin ℓ → AccessKeys.Key b) : Prop :=
  ((∀ a c : Fin (s + 1), a.val + 1 = c.val → current a < current c) ∧
    (∀ a c : Fin (s + 1), a.val + 1 = c.val →
      Memory.NeighborAfter (AccessKeys.read (current a)) (AccessKeys.read (current c)))) ∧
    ((i = 0 → (AccessKeys.read (current 0)).before = 0) ∧
      ∀ d : Fin ℓ, BlockControl.predecessor i d →
        currentFirstBoundary current previous d)

/-- Gate cost for checking one adjacent memory-replay pair of keys. -/
theorem neighborAfter_check (b : ℕ) :
    Checks ((AccessPins.key b).pair (AccessPins.key b))
      (fun p ↦ Memory.NeighborAfter (AccessKeys.read p.1) (AccessKeys.read p.2))
      (28 * b + 7) := by
  intro n A x hx
  have hbound : ∀ z, Memory.AccessBound b (AccessKeys.read (x z).1) ∧
      Memory.AccessBound b (AccessKeys.read (x z).2) := by
    intro z
    exact ⟨AccessPins.read_bound b (x z).1, AccessPins.read_bound b (x z).2⟩
  have hprev : Memory.AccessBits (A := A) b (fun z ↦ AccessKeys.read (x z).1) :=
    AccessPins.read_bits (fun z ↦ (x z).1) hx.1
  have hcurr : Memory.AccessBits (A := A) b (fun z ↦ AccessKeys.read (x z).2) :=
    AccessPins.read_bits (fun z ↦ (x z).2) hx.2
  exact Memory.neighborAfter_build (fun z ↦ AccessKeys.read (x z).1)
    (fun z ↦ AccessKeys.read (x z).2) hbound hprev hcurr

/-- Check that the first current access has a zero `before` field. -/
theorem before_le_zero_check (b : ℕ) :
    Checks (AccessPins.key b)
      (fun x ↦ (AccessKeys.read x).before ≤ 0) (4 * b) := by
  intro n A x hx
  have hbits := AccessPins.read_bits x hx
  apply Wires.with_constants
  intro B hAB hc
  have hbitsB : ∀ i < b,
      (fun z ↦ (AccessKeys.read (x z)).before.testBit i) ∈ B :=
    fun i hi ↦ hAB (hbits i hi).2.2.1
  have hzeroB : ∀ i < b, (fun _ : Bits n ↦ ((0 : ℕ).testBit i)) ∈ B := by
    intro i hi
    have he : (fun _ : Bits n ↦ ((0 : ℕ).testBit i)) = fun _ ↦ false := by
      funext z
      simp
    rw [he]
    exact hc false
  have hcmp := Compare.word_build
    (fun z ↦ (AccessKeys.read (x z)).before) (fun _ ↦ 0) (fun _ ↦ true)
    (fun z ↦ ⟨(AccessPins.read_bound b (x z)).2.2.1, by simp⟩)
    hbitsB hzeroB (constant (A := B) true)
  have heq (q : ℕ) :
      @decide (q ≤ 0) (Classical.propDecidable (q ≤ 0)) = decideWith q 0 true := by
    apply Bool.eq_iff_iff.mpr
    by_cases h : q = 0
    · simp [h, Compare.decideWith]
    · have hnot : ¬ q ≤ 0 := by omega
      simp [h, hnot, Compare.decideWith]
  have hcmp' : Build B
      (fun z ↦ @decide ((AccessKeys.read (x z)).before ≤ 0)
        (Classical.propDecidable ((AccessKeys.read (x z)).before ≤ 0))) (4 * b) := by
    convert Build_mono hcmp (show 0 + 4 * b ≤ 4 * b by omega) using 1
    funext z
    exact heq ((AccessKeys.read (x z)).before)
  exact hcmp'

/-- Equality to zero follows from the one-sided comparison with zero. -/
theorem before_zero_check (b : ℕ) :
    Checks (AccessPins.key b)
      (fun x ↦ (AccessKeys.read x).before = 0) (4 * b) :=
  (before_le_zero_check b).congr (fun x ↦ by omega)

/-- A fixed-size current block has all its internal order edges checked. -/
theorem internal_order_check (ℓ s b : ℕ) :
    Checks (Inputs ℓ s b)
      (fun z ↦ ∀ a c : Fin (s + 1), a.val + 1 = c.val → z.2.1 a < z.2.1 c)
      ((s + 1) * (16 * b + 1)) := by
  have hp : Prepares (Inputs ℓ s b) ((AccessPins.key b).family (Fin (s + 1)))
      (fun z j ↦ z.2.1 j) 0 :=
    Prepares.free (fun hx ↦ hx.2.1)
  exact (Checks.neighbors (AccessPins.key_lt b) (s + 1)).free hp

/-- A fixed-size current block has every internal memory-replay edge checked. -/
theorem internal_memory_check (ℓ s b : ℕ) :
    Checks (Inputs ℓ s b)
      (fun z ↦ ∀ a c : Fin (s + 1), a.val + 1 = c.val →
        Memory.NeighborAfter (AccessKeys.read (z.2.1 a))
          (AccessKeys.read (z.2.1 c)))
      ((s + 1) * (28 * b + 8)) := by
  have hp : Prepares (Inputs ℓ s b) ((AccessPins.key b).family (Fin (s + 1)))
      (fun z j ↦ z.2.1 j) 0 :=
    Prepares.free (fun hx ↦ hx.2.1)
  exact (Checks.neighbors (P := AccessPins.key b)
    (p := fun x y ↦ Memory.NeighborAfter (AccessKeys.read x) (AccessKeys.read y))
    (neighborAfter_check b) (s + 1)).free hp

/-- The first record's `before` field is checked only in block zero. -/
theorem initial_before_check (ℓ s b : ℕ) :
    Checks (Inputs ℓ s b)
      (fun z ↦ z.1 = 0 → (AccessKeys.read (z.2.1 0)).before = 0)
      (2 * ℓ + 4 * b + 1) := by
  have hpIndex : Prepares (Inputs ℓ s b) (TickCost.digits ℓ) Prod.fst 0 :=
    Prepares.free (fun hx ↦ hx.1)
  have hpFirst : Prepares (Inputs ℓ s b) (AccessPins.key b) (fun z ↦ z.2.1 0) 0 :=
    Prepares.free (fun hx ↦ hx.2.1 0)
  have hzeroIndex : Checks (TickCost.digits ℓ) (fun i ↦ i = 0) (2 * ℓ) :=
    BlockControl.is_value (Codec.word ℓ) (0 : Word ℓ)
  have hindex := hzeroIndex.free hpIndex
  have hfield := (before_zero_check b).free hpFirst
  exact hindex.imp hfield

/-- At an active incoming predecessor wire, both the strict key order and the
memory's `before`/`after` relation are checked. -/
theorem boundary_check (ℓ s b : ℕ) (d : Fin ℓ) :
    Checks (Inputs ℓ s b)
      (fun z ↦ BlockControl.predecessor z.1 d →
        currentFirstBoundary z.2.1 z.2.2 d)
      (2 * ℓ + 44 * b + 9) := by
  have hpIndex : Prepares (Inputs ℓ s b) (TickCost.digits ℓ) Prod.fst 0 :=
    Prepares.free (fun hx ↦ hx.1)
  have hpPair : Prepares (Inputs ℓ s b) ((AccessPins.key b).pair (AccessPins.key b))
      (fun z ↦ (z.2.2 d, z.2.1 0)) 0 :=
    Prepares.free (fun hx ↦ ⟨hx.2.2 d, hx.2.1 0⟩)
  have hactive := (BlockControl.low d).free hpIndex
  have hstrict := (AccessPins.key_lt b).free hpPair
  have hmemory := (neighborAfter_check b).free hpPair
  have hrelation := hstrict.and hmemory
  have himp := hactive.imp hrelation
  have hcost := himp.mono (show
      2 * ℓ + (16 * b + (28 * b + 7) + 1) + 1 ≤ 2 * ℓ + 44 * b + 9 by omega)
  simpa only [currentFirstBoundary, Function.comp_apply] using hcost

/-- Complete local memory-replay check. -/
def replayCost (ℓ s b : ℕ) :=
  (s + 1) * (44 * b + 9) + ℓ * (2 * ℓ + 44 * b + 10) + 2 * ℓ + 4 * b + 4

theorem localReplay_check (ℓ s b : ℕ) :
    Checks (Inputs ℓ s b) (fun z ↦ localReplay z.1 z.2.1 z.2.2)
      (replayCost ℓ s b) := by
  have horder := internal_order_check ℓ s b
  have hmemory := internal_memory_check ℓ s b
  have hinternal := horder.and hmemory
  have hinitial := initial_before_check ℓ s b
  have hboundary : Checks (Inputs ℓ s b)
      (fun z ↦ ∀ d : Fin ℓ, BlockControl.predecessor z.1 d →
        currentFirstBoundary z.2.1 z.2.2 d)
      (ℓ * (2 * ℓ + 44 * b + 10)) := by
    have hall := Checks.all (boundary_check ℓ s b)
    simpa only [Fintype.card_fin] using hall
  have htail := hinitial.and hboundary
  have hall := hinternal.and htail
  have hfinal := hall.congr (fun z ↦ Iff.rfl)
  have hcost :
      ((s + 1) * (16 * b + 1) + (s + 1) * (28 * b + 8) + 1) +
        ((2 * ℓ + 4 * b + 1) + ℓ * (2 * ℓ + 44 * b + 10) + 1) + 1 =
        replayCost ℓ s b := by
    unfold replayCost
    ring
  exact hfinal.mono (le_of_eq hcost)

/-- The current block of a flattened vector. -/
def blockRows {ℓ s b : ℕ} (v : Fin (2 ^ ℓ * (s + 1)) → AccessKeys.Key b)
    (i : Word ℓ) : Fin (s + 1) → AccessKeys.Key b :=
  fun a ↦ v (ThreeStage.blockSlot i a)

/-- The last key at the block selected by boundary mask `d`. -/
def previousRows {ℓ s b : ℕ} (v : Fin (2 ^ ℓ * (s + 1)) → AccessKeys.Key b)
    (i : Word ℓ) (d : Fin ℓ) : AccessKeys.Key b :=
  blockRows v (ShiftLeg.xor i (BoundaryMasks.boundary d))
    (ThreeStage.lastSlot (Nat.zero_lt_succ s))

/-- The local replay predicate for every block of a flattened access vector. -/
def localReplayAll {ℓ s b : ℕ}
    (v : Fin (2 ^ ℓ * (s + 1)) → AccessKeys.Key b) : Prop :=
  ∀ i : Word ℓ, localReplay i (blockRows v i) (previousRows v i)

/-- The local checks characterize strict key order and memory replay on the
entire flattened vector. -/
theorem localReplayAll_iff (ℓ s b : ℕ)
    (v : Fin (2 ^ ℓ * (s + 1)) → AccessKeys.Key b) :
    localReplayAll v ↔
      StrictMono v ∧
        Memory.adjacent Initialization.zeros Initialization.zeros (AccessKeys.rows v) := by
  let N := 2 ^ ℓ * (s + 1)
  let M := N - 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hcast : M + 1 = N := by dsimp [M]; omega
  let acc : Fin (M + 1) → Memory.Access :=
    fun i ↦ AccessKeys.read (v (Fin.cast hcast i))
  have hrows : AccessKeys.rows v = List.ofFn acc := by
    change List.ofFn (fun i : Fin N ↦ AccessKeys.read (v i)) =
      List.ofFn (fun i : Fin (M + 1) ↦ AccessKeys.read (v (Fin.cast hcast i)))
    exact List.ofFn_congr hcast.symm (fun i : Fin N ↦ AccessKeys.read (v i))
  have hedge :
      (∀ i : Fin M, Memory.NeighborAfter (acc i.castSucc) (acc i.succ)) ↔
        (∀ x y : Fin N, x.val + 1 = y.val →
          Memory.NeighborAfter (AccessKeys.read (v x)) (AccessKeys.read (v y))) := by
    constructor
    · intro h x y hxy
      let i : Fin M := ⟨x.val, by dsimp [M, N]; omega⟩
      have hleft : Fin.cast hcast i.castSucc = x := by
        apply Fin.ext
        simp [i]
      have hright : Fin.cast hcast i.succ = y := by
        apply Fin.ext
        simp [i]
        omega
      simpa [acc, hleft, hright] using h i
    · intro h i
      let x : Fin N := Fin.cast hcast i.castSucc
      let y : Fin N := Fin.cast hcast i.succ
      have hxy : x.val + 1 = y.val := by simp [x, y]
      simpa [acc, x, y] using h x y hxy
  have hfirstIndex : Fin.cast hcast (0 : Fin (M + 1)) =
      ThreeStage.blockSlot (0 : Word ℓ) (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) := by
    apply Fin.ext
    simp [ThreeStage.blockSlot_val]
  let horder := ThreeStage.adjacent_iff_block_boundary_incoming
    (Nat.zero_lt_succ s) (fun x y : AccessKeys.Key b ↦ x < y) v
  let hmemory := ThreeStage.adjacent_iff_block_boundary_incoming
    (Nat.zero_lt_succ s)
    (fun x y : AccessKeys.Key b ↦
      Memory.NeighborAfter (AccessKeys.read x) (AccessKeys.read y)) v
  constructor
  · intro hlocal
    have hblockLt : ∀ i a c, a.val + 1 = c.val →
        v (ThreeStage.blockSlot i a) < v (ThreeStage.blockSlot i c) := by
      intro i a c hac
      simpa [blockRows] using (hlocal i).1.1 a c hac
    have hboundLt : ∀ i d, BlockControl.predecessor i d →
        v (ThreeStage.blockSlot (ShiftLeg.xor i (BoundaryMasks.boundary d))
          (ThreeStage.lastSlot (Nat.zero_lt_succ s))) <
        v (ThreeStage.blockSlot i (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1))) := by
      intro i d hp
      simpa [previousRows, blockRows, currentFirstBoundary] using
        ((hlocal i).2.2 d hp).1
    have hstrictAdj : ThreeStage.increasing v := horder.mpr ⟨hblockLt, hboundLt⟩
    have hstrict : StrictMono v := ThreeStage.increasing_iff.mp hstrictAdj
    have hblockMem : ∀ i a c, a.val + 1 = c.val →
        Memory.NeighborAfter
          (AccessKeys.read (v (ThreeStage.blockSlot i a)))
          (AccessKeys.read (v (ThreeStage.blockSlot i c))) := by
      intro i a c hac
      simpa [blockRows] using (hlocal i).1.2 a c hac
    have hboundMem : ∀ i d, BlockControl.predecessor i d →
        Memory.NeighborAfter
          (AccessKeys.read (v (ThreeStage.blockSlot
            (ShiftLeg.xor i (BoundaryMasks.boundary d))
            (ThreeStage.lastSlot (Nat.zero_lt_succ s)))))
          (AccessKeys.read (v (ThreeStage.blockSlot i
            (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1))))) := by
      intro i d hp
      simpa [previousRows, blockRows, currentFirstBoundary] using
        ((hlocal i).2.2 d hp).2
    have hflatMem := hmemory.mpr ⟨hblockMem, hboundMem⟩
    have hfirst : (acc 0).before = 0 := by
      have hz := (hlocal (0 : Word ℓ)).2.1 rfl
      simpa [acc, hfirstIndex, blockRows] using hz
    have haccEdges := hedge.mpr hflatMem
    have hadj : Memory.adjacent Memory.zeroMem Memory.zeroMem (List.ofFn acc) :=
      (Memory.adjacent_iff_local acc).mpr ⟨hfirst, haccEdges⟩
    have hzero : Memory.zeroMem = Initialization.zeros := rfl
    rw [← hrows, hzero] at hadj
    exact ⟨hstrict, hadj⟩
  · rintro ⟨hstrict, hadj⟩
    have hstrictAdj : ThreeStage.increasing v := ThreeStage.increasing_iff.mpr hstrict
    rcases horder.mp hstrictAdj with ⟨hblockLt, hboundLt⟩
    have hzero : Memory.zeroMem = Initialization.zeros := rfl
    have hadj' : Memory.adjacent Memory.zeroMem Memory.zeroMem (List.ofFn acc) := by
      rw [← hzero, hrows] at hadj
      exact hadj
    rcases (Memory.adjacent_iff_local acc).mp hadj' with ⟨hfirst, haccEdges⟩
    have hflatMem := hedge.mp haccEdges
    rcases hmemory.mp hflatMem with ⟨hblockMem, hboundMem⟩
    intro i
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a c hac
      simpa [blockRows] using hblockLt i a c hac
    · intro a c hac
      simpa [blockRows] using hblockMem i a c hac
    · intro hi
      subst i
      have hidx : acc 0 = AccessKeys.read
          (v (ThreeStage.blockSlot (0 : Word ℓ)
            (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)))) := by
        simp [acc, hfirstIndex]
      simpa [blockRows, hidx] using hfirst
    · intro d hp
      refine ⟨?_, ?_⟩
      · simpa [previousRows, blockRows, ThreeStage.firstSlot] using hboundLt i d hp
      · simpa [previousRows, blockRows, ThreeStage.firstSlot] using hboundMem i d hp

end SuperlinearMcsp.LocalMemory
