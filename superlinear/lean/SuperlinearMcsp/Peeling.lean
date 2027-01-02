/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Compaction
import SuperlinearMcsp.Wires
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log

/-!
# Deterministic first-edge reservation for marked records

Each active left vertex chooses its least edge that is unique among the
currently active edges. A right location is assigned only to that chosen
edge. Repeating this rule on the undeleted vertices gives a deterministic
collector; this module first records the round-local facts and the logarithmic
peeling cutoff.
-/

noncomputable section

namespace SuperlinearMcsp.Peeling

open Finset
open scoped BigOperators
open SuperlinearMcsp.Compaction
open SuperlinearMcsp.LookupRows

variable {left right : ℕ}

def eligibleEdges (E : EightEdgeGraph left right) (S : Finset (Fin left))
    (i : Fin left) : Finset (Fin 8) :=
  (Finset.univ : Finset (Fin 8)).filter fun e =>
    i ∈ S ∧ (edgeFiber E S (E i e)).card = 1

theorem eligibleEdges_nonempty_iff (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (i : Fin left) :
    (eligibleEdges E S i).Nonempty ↔ i ∈ singletonLefts E S := by
  constructor
  · rintro ⟨e, he⟩
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2.1, ?_⟩
    exact ⟨e, (Finset.mem_filter.mp he).2.2⟩
  · intro hi
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp hi).1, he⟩⟩⟩

def chosenOutput (E : EightEdgeGraph left right) (S : Finset (Fin left))
    (i : Fin left) : Option (Fin right) :=
  if hi : i ∈ singletonLefts E S then
    some (E i ((eligibleEdges E S i).min' ((eligibleEdges_nonempty_iff E S i).2 hi)))
  else none

theorem chosenOutput_data (E : EightEdgeGraph left right) (S : Finset (Fin left))
    {i : Fin left} {r : Fin right} (h : chosenOutput E S i = some r) :
    i ∈ S ∧ ∃ e : Fin 8, E i e = r ∧ (edgeFiber E S r).card = 1 := by
  by_cases hi : i ∈ singletonLefts E S
  · simp only [chosenOutput, hi, dite_true, Option.some.injEq] at h
    have he := Finset.min'_mem (eligibleEdges E S i)
      ((eligibleEdges_nonempty_iff E S i).2 hi)
    have hcard := (Finset.mem_filter.mp he).2.2
    rw [h] at hcard
    refine ⟨(singletonLefts_subset E S) hi, ?_⟩
    exact ⟨(eligibleEdges E S i).min' ((eligibleEdges_nonempty_iff E S i).2 hi), h,
      hcard⟩
  · simp [chosenOutput, hi] at h

private theorem fiber_pair_eq {E : EightEdgeGraph left right}
    {S : Finset (Fin left)} {r : Fin right} {a b : Fin left × Fin 8}
    (hc : (edgeFiber E S r).card = 1) (ha : a ∈ edgeFiber E S r)
    (hb : b ∈ edgeFiber E S r) : a = b := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  rw [hz] at ha hb
  simp only [Finset.mem_singleton] at ha hb
  exact ha.trans hb.symm

theorem chosenOutput_inj (E : EightEdgeGraph left right) (S : Finset (Fin left))
    {i j : Fin left} {r : Fin right}
    (hi : chosenOutput E S i = some r) (hj : chosenOutput E S j = some r) : i = j := by
  obtain ⟨hiS, ⟨ei, hei, hci⟩⟩ := chosenOutput_data E S hi
  obtain ⟨hjS, ⟨ej, hej, _⟩⟩ := chosenOutput_data E S hj
  have hpi : (i, ei) ∈ edgeFiber E S r := by
    simp [edgeFiber, activeEdges, hiS, hei]
  have hpj : (j, ej) ∈ edgeFiber E S r := by
    simp [edgeFiber, activeEdges, hjS, hej]
  have hp := fiber_pair_eq hci hpi hpj
  exact congrArg Prod.fst hp

def roundCandidates (E : EightEdgeGraph left right) (S : Finset (Fin left))
    (r : Fin right) : Finset (Fin left) :=
  S.filter fun i => chosenOutput E S i = some r

def roundPlace (E : EightEdgeGraph left right) (S : Finset (Fin left))
    (r : Fin right) : Option (Fin left) :=
  if h : (roundCandidates E S r).Nonempty then
    some ((roundCandidates E S r).min' h)
  else none

theorem roundPlace_data (E : EightEdgeGraph left right) (S : Finset (Fin left))
    {r : Fin right} {i : Fin left} (h : roundPlace E S r = some i) :
    i ∈ S ∧ chosenOutput E S i = some r := by
  unfold roundPlace at h
  split at h
  · rename_i hn
    have hmin : (roundCandidates E S r).min' hn = i := Option.some.inj h
    have hm := Finset.min'_mem (roundCandidates E S r) hn
    have hmem : i ∈ roundCandidates E S r := by simpa [hmin] using hm
    exact Finset.mem_filter.mp hmem
  · contradiction

theorem roundPlace_eq_some_of_chosen (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) {i : Fin left} {r : Fin right}
    (hi : i ∈ S) (hchosen : chosenOutput E S i = some r) :
    roundPlace E S r = some i := by
  have hmem : i ∈ roundCandidates E S r := Finset.mem_filter.mpr ⟨hi, hchosen⟩
  have hnonempty : (roundCandidates E S r).Nonempty := ⟨i, hmem⟩
  have hminmem := Finset.min'_mem (roundCandidates E S r) hnonempty
  have hminchosen := (Finset.mem_filter.mp hminmem).2
  have heq : (roundCandidates E S r).min' hnonempty = i := by
    apply chosenOutput_inj E S hminchosen hchosen
  simp [roundPlace, hnonempty, heq]

theorem roundPlace_inj (E : EightEdgeGraph left right) (S : Finset (Fin left))
    {r s : Fin right} {i : Fin left}
    (hr : roundPlace E S r = some i) (hs : roundPlace E S s = some i) : r = s := by
  obtain ⟨_, hri⟩ := roundPlace_data E S hr
  obtain ⟨_, hsi⟩ := roundPlace_data E S hs
  exact Option.some.inj (hri.symm.trans hsi)

theorem roundPlace_covers (E : EightEdgeGraph left right) (S : Finset (Fin left))
    {i : Fin left} (hi : i ∈ singletonLefts E S) :
    ∃ r, roundPlace E S r = some i := by
  let r := (E i ((eligibleEdges E S i).min'
    ((eligibleEdges_nonempty_iff E S i).2 hi)))
  have hc : chosenOutput E S i = some r := by
    simp [chosenOutput, hi, r]
  exact ⟨r, roundPlace_eq_some_of_chosen E S (singletonLefts_subset E S hi) hc⟩

theorem roundPlace_edge (E : EightEdgeGraph left right) (S : Finset (Fin left))
    {r : Fin right} {i : Fin left} (h : roundPlace E S r = some i) :
    i ∈ S ∧ ∃ e : Fin 8, E i e = r ∧ (edgeFiber E S r).card = 1 := by
  obtain ⟨hiS, hi⟩ := roundPlace_data E S h
  exact ⟨hiS, chosenOutput_data E S hi |>.2⟩

theorem roundPlace_excludes_next (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) {r : Fin right} {i : Fin left}
    (hi : i ∈ peelNext E S) : roundPlace E (peelNext E S) r = some i →
      roundPlace E S r = none := by
  intro hnext
  by_contra hnone
  cases hprev : roundPlace E S r with
  | none => exact hnone hprev
  | some j =>
      obtain ⟨hjS, ⟨ej, hej, hc⟩⟩ := roundPlace_edge E S hprev
      obtain ⟨hiS, ⟨ei, hei, _⟩⟩ := roundPlace_edge E (peelNext E S) hnext
      have hnextSub : peelNext E S ⊆ S := peelNext_subset E S
      have hpi : (i, ei) ∈ edgeFiber E S r := by
        simp [edgeFiber, activeEdges, hnextSub hiS, hei]
      have hpj : (j, ej) ∈ edgeFiber E S r := by
        simp [edgeFiber, activeEdges, hjS, hej]
      have heq := fiber_pair_eq hc hpj hpi
      have hji : j = i := congrArg Prod.fst heq
      have hchosen := (roundPlace_data E S hprev).2
      have hjSingle : j ∈ singletonLefts E S := by
        by_contra hn
        simp [chosenOutput, hn] at hchosen
      have hiSingle : i ∈ singletonLefts E S := hji ▸ hjSingle
      exact (Finset.mem_sdiff.mp hi).2 hiSingle

def placeRounds (E : EightEdgeGraph left right) (S : Finset (Fin left)) :
    ℕ → Fin right → Option (Fin left)
  | 0, _ => none
  | n + 1, r =>
      match roundPlace E S r with
      | some i => some i
      | none => placeRounds E (peelNext E S) n r

theorem placeRounds_edge (E : EightEdgeGraph left right) (S : Finset (Fin left))
    (n : ℕ) {r : Fin right} {i : Fin left}
    (h : placeRounds E S n r = some i) :
    i ∈ S ∧ ∃ e : Fin 8, E i e = r := by
  induction n generalizing S with
  | zero => simp [placeRounds] at h
  | succ n ih =>
      cases hfirst : roundPlace E S r with
      | some j =>
          simp only [placeRounds, hfirst, Option.some.injEq] at h
          subst i
          obtain ⟨hj, ⟨ej, hej, _⟩⟩ := roundPlace_edge E S hfirst
          exact ⟨hj, ej, hej⟩
      | none =>
          have htail : placeRounds E (peelNext E S) n r = some i := by
            simpa [placeRounds, hfirst] using h
          obtain ⟨hi, he⟩ := ih (peelNext E S) htail
          exact ⟨(peelNext_subset E S) hi, he⟩

theorem placeRounds_sound (E : EightEdgeGraph left right) (S : Finset (Fin left))
    (n : ℕ) {r : Fin right} {i : Fin left}
    (h : placeRounds E S n r = some i) : i ∈ S :=
  (placeRounds_edge E S n h).1

theorem roundPlace_excludes_tail (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (n : ℕ) {r : Fin right}
    (htail : ∃ i, placeRounds E (peelNext E S) n r = some i) :
    roundPlace E S r = none := by
  cases hfirst : roundPlace E S r with
  | none => rfl
  | some j =>
      have hchosen := (roundPlace_data E S hfirst).2
      have hjSingle : j ∈ singletonLefts E S := by
        by_contra hn
        simp [chosenOutput, hn] at hchosen
      obtain ⟨i, htail⟩ := htail
      obtain ⟨hiNext, ⟨ei, hei⟩⟩ := placeRounds_edge E (peelNext E S) n htail
      obtain ⟨ej, hej, hc⟩ := (roundPlace_edge E S hfirst).2
      have hpi : (i, ei) ∈ edgeFiber E S r := by
        simp [edgeFiber, activeEdges, peelNext_subset E S hiNext, hei]
      have hpj : (j, ej) ∈ edgeFiber E S r := by
        simp [edgeFiber, activeEdges, (roundPlace_edge E S hfirst).1, hej]
      have hpair := fiber_pair_eq hc hpj hpi
      have hji : j = i := congrArg Prod.fst hpair
      have hiSingle : i ∈ singletonLefts E S := hji ▸ hjSingle
      exact False.elim ((Finset.mem_sdiff.mp hiNext).2 hiSingle)

theorem first_tail_disjoint (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (n : ℕ) {r s : Fin right} {i : Fin left}
    (hfirst : roundPlace E S r = some i)
    (htail : placeRounds E (peelNext E S) n s = some i) : False := by
  have hiSingle : i ∈ singletonLefts E S := by
    have hc := (roundPlace_data E S hfirst).2
    by_contra hn
    simp [chosenOutput, hn] at hc
  have hiNext : i ∈ peelNext E S := placeRounds_sound E (peelNext E S) n htail
  exact (Finset.mem_sdiff.mp hiNext).2 hiSingle

theorem placeRounds_once (E : EightEdgeGraph left right) (S : Finset (Fin left))
    (n : ℕ) {r s : Fin right} {i : Fin left}
    (hr : placeRounds E S n r = some i) (hs : placeRounds E S n s = some i) : r = s := by
  induction n generalizing S with
  | zero => simp [placeRounds] at hr
  | succ n ih =>
      cases hfirstR : roundPlace E S r with
      | some ir =>
          simp only [placeRounds, hfirstR, Option.some.injEq] at hr
          subst ir
          cases hfirstS : roundPlace E S s with
          | some is =>
              simp only [placeRounds, hfirstS, Option.some.injEq] at hs
              subst is
              exact roundPlace_inj E S hfirstR hfirstS
          | none =>
              have htail : placeRounds E (peelNext E S) n s = some i := by
                simpa [placeRounds, hfirstS] using hs
              exact False.elim (first_tail_disjoint E S n hfirstR htail)
      | none =>
          have htailR : placeRounds E (peelNext E S) n r = some i := by
            simpa [placeRounds, hfirstR] using hr
          cases hfirstS : roundPlace E S s with
          | some is =>
              simp only [placeRounds, hfirstS, Option.some.injEq] at hs
              subst is
              exact False.elim (first_tail_disjoint E S n hfirstS htailR)
          | none =>
              have htailS : placeRounds E (peelNext E S) n s = some i := by
                simpa [placeRounds, hfirstS] using hs
              exact ih (peelNext E S) htailR htailS

theorem placeRounds_covers_of_empty (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (n : ℕ)
    (hempty : peelState E S n = ∅) {i : Fin left} (hi : i ∈ S) :
    ∃ r, placeRounds E S n r = some i := by
  induction n generalizing S with
  | zero =>
      simp only [peelState] at hempty
      simp [hempty] at hi
  | succ n ih =>
      by_cases hsingle : i ∈ singletonLefts E S
      · obtain ⟨r, hr⟩ := roundPlace_covers E S hsingle
        exact ⟨r, by simp [placeRounds, hr]⟩
      · have hinext : i ∈ peelNext E S := Finset.mem_sdiff.mpr ⟨hi, hsingle⟩
        have htailEmpty : peelState E (peelNext E S) n = ∅ := by
          simpa [peelState] using hempty
        obtain ⟨r, hr⟩ := ih (peelNext E S) htailEmpty hinext
        have hfirst : roundPlace E S r = none := by
          apply roundPlace_excludes_tail E S n
          exact ⟨i, hr⟩
        exact ⟨r, by simp [placeRounds, hfirst, hr]⟩

def deterministicCollector (E : EightEdgeGraph left right) (n : ℕ) :
    Collector left right := fun S r => placeRounds E S n r

theorem deterministicCollector_collects (E : EightEdgeGraph left right)
    {b : ℕ}
    (n : ℕ)
    (hempty : ∀ S : Finset (Fin left), S.card ≤ b → peelState E S n = ∅) :
    Collects b (deterministicCollector E n) := by
  constructor
  · intro S hS i
    constructor
    · rintro ⟨r, hr⟩
      exact placeRounds_sound E S n hr
    · intro hi
      obtain ⟨r, hr⟩ := placeRounds_covers_of_empty E S n (hempty S hS) hi
      exact ⟨r, hr⟩
  · intro S hS r s i hr hs
    exact placeRounds_once E S n hr hs

theorem peelState_empty_of_log_cutoff {left right b : ℕ}
    (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card)
    (S : Finset (Fin left)) (hS : S.card ≤ b) :
    peelState E S (3 * (Nat.log2 (b + 1) + 1)) = ∅ := by
  let t := Nat.log2 (b + 1) + 1
  let r := 3 * t
  have htpos : 0 < t := by dsimp [t]; omega
  have hpowb : b < 2 ^ t := by
    dsimp [t]
    have hlt : b + 1 < 2 ^ (Nat.log2 (b + 1) + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b + 1)
    omega
  have hratio : 3 ^ r * b < 4 ^ r := by
    have hpow : 54 ^ t < 64 ^ t := Nat.pow_lt_pow_left (by norm_num) (Nat.ne_of_gt htpos)
    have h54 : 3 ^ r * 2 ^ t = 54 ^ t := by
      dsimp [r]
      rw [Nat.pow_mul, ← Nat.mul_pow]
    have h64 : 4 ^ r = 64 ^ t := by
      dsimp [r]
      rw [Nat.pow_mul]
    calc
      3 ^ r * b < 3 ^ r * 2 ^ t := Nat.mul_lt_mul_of_pos_left hpowb (by positivity)
      _ = 54 ^ t := h54
      _ < 64 ^ t := hpow
      _ = 4 ^ r := h64.symm
  by_contra hne
  have hpos : 0 < (peelState E S r).card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
  have hgeometric := peelState_geometric E hexp S hS r
  have hcardpos : 1 ≤ (peelState E S r).card := hpos
  have hpowle : 4 ^ r ≤ 3 ^ r * S.card := by
    calc
      4 ^ r = 4 ^ r * 1 := by simp
      _ ≤ 4 ^ r * (peelState E S r).card := Nat.mul_le_mul_left _ hcardpos
      _ ≤ 3 ^ r * S.card := hgeometric
  have hbnd : 3 ^ r * S.card ≤ 3 ^ r * b := Nat.mul_le_mul_left _ hS
  exact (not_le_of_gt hratio) (hpowle.trans hbnd)

theorem deterministicCollector_log_collects (E : EightEdgeGraph left right)
    {b : ℕ}
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card) :
    Collects b (deterministicCollector E (3 * (Nat.log2 (b + 1) + 1))) := by
  apply deterministicCollector_collects E
  intro S hS
  exact peelState_empty_of_log_cutoff E hexp S hS

/-! ### Final data placement -/

def oneHotPlace (a w : ℕ) (x : Fin a ⊕ (Fin a × Fin w) → ZMod 2) :
    Fin w → ZMod 2 := fun b => ∑ i : Fin a, x (.inl i) * x (.inr (i, b))

set_option linter.style.haveILetI false in
theorem oneHotPlace_sc {a w : ℕ} (ha : 0 < a) :
    DenseMcsp.SC (oneHotPlace a w) (a * w + (a - 1) * w) := by
  let X := Fin a × Fin w
  let σ : X ⊕ X → Fin a ⊕ (Fin a × Fin w) :=
    Sum.elim (fun z => Sum.inl z.1) Sum.inr
  have hand : DenseMcsp.SC
      (fun x : (Fin a ⊕ (Fin a × Fin w)) → ZMod 2 =>
        fun z : X => x (.inl z.1) * x (.inr z)) (a * w) := by
    have h := (DenseMcsp.SC.and_layer (I := X)).reindex_in σ
    simpa [X, σ, Fintype.card_prod] using h
  haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hsum : DenseMcsp.SC
      (fun z : X → ZMod 2 => fun b : Fin w => ∑ i : Fin a, z (i, b))
      ((a - 1) * w) := by
    have h := DenseMcsp.SC.sumType
      (S := Fin a) (O := Fin w)
      (F := fun i : Fin a => fun z : X → ZMod 2 => fun b : Fin w => z (i, b))
      (c := 0) (fun i => DenseMcsp.SC.wire (fun b => (i, b)))
    simpa [Fintype.card_fin] using h
  have hc : DenseMcsp.SC
      (fun x : (Fin a ⊕ (Fin a × Fin w)) → ZMod 2 =>
        fun b : Fin w => ∑ i : Fin a, x (.inl i) * x (.inr (i, b)))
      (a * w + (a - 1) * w) := hand.comp hsum
  apply DenseMcsp.SC.congr hc
  funext x b
  simp [oneHotPlace]

def oneHotBundle {n a w : ℕ} (sel : SuperlinearMcsp.Wires.Bundle n (Fin a))
    (data : SuperlinearMcsp.Wires.Bundle n (Fin a × Fin w)) :
    SuperlinearMcsp.Wires.Bundle n (Fin a ⊕ (Fin a × Fin w)) :=
  fun x => Sum.elim (sel x) (data x)

def placedBundle {n a w : ℕ} (sel : SuperlinearMcsp.Wires.Bundle n (Fin a))
    (data : SuperlinearMcsp.Wires.Bundle n (Fin a × Fin w)) :
    SuperlinearMcsp.Wires.Bundle n (Fin w) :=
  fun x => oneHotPlace a w (oneHotBundle sel data x)

theorem placedBundle_cost {n a w : ℕ} {A : Set (Research.B2.Table n)}
    (ha : 0 < a) (sel : SuperlinearMcsp.Wires.Bundle n (Fin a))
    (data : SuperlinearMcsp.Wires.Bundle n (Fin a × Fin w))
    (hs : SuperlinearMcsp.Wires.Ready A sel)
    (hd : SuperlinearMcsp.Wires.Ready A data) :
    SuperlinearMcsp.Wires.Cost A (placedBundle sel data) (a * w + (a - 1) * w) := by
  let f := oneHotBundle sel data
  have hf : SuperlinearMcsp.Wires.Ready A f := by
    intro i
    cases i with
    | inl i => exact hs i
    | inr i => exact hd i
  change SuperlinearMcsp.Wires.Cost A
    (fun x => oneHotPlace a w (f x)) (a * w + (a - 1) * w)
  exact hf.compute (oneHotPlace_sc ha)

end SuperlinearMcsp.Peeling
