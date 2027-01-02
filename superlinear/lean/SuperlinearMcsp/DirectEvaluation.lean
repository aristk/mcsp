/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.DirectMatching
import SuperlinearMcsp.TaggedProbe
import Mathlib.Data.Fintype.Sum

/-!
# The 600 calls and the single matching

The definitions use the compacted slots of the two record types, including
the return address on both types. The weight may take arbitrary values on
the non-permutation part of its support. The argument works over a commutative
ring and gives a semantic reduction, with a deterministic collector as input.
The call enumeration is adapted from SuperlinearMcsp/Visits.lean.
-/

noncomputable section

namespace SuperlinearMcsp.DirectEvaluation

open Finset Neighbors Splice Disagreements LookupRows
open Records (fixed split aligned Passes Lists Prescribed Wordwise pointwise target Input)
open TaggedProbe (Encoder masks checks left right chunk forward reverse Accepted)
open scoped Classical

variable {X K W R : Type*} {n m q : ℕ}

abbrev MaskId := Unit ⊕ Fin 48 ⊕ Fin 9
abbrev Call := Fin 4 ⊕ (MaskId × Bool)

theorem call_count : Fintype.card (Fin 5 × Call) = 600 := by
  simp [Call, MaskId]

def maskAt (e : X ≃ K × W) (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W)
    (a p : K → K) (z : Pair X) : MaskId → Pair X
  | .inl _ => z
  | .inr (.inl i) => (z.1 ∘ inner e (τ i), z.2 ∘ inner e (τ i))
  | .inr (.inr r) => (chunk e code (left e a z) r, chunk e code (right e p z) r)

variable {e : X ≃ K × W} {τ : Fin 48 → Equiv.Perm W} {code : Encoder K W}
  {a p : K → K} {z U V : Pair X} {d : Input X K} {Z : Lists X}

theorem mask_wordwise (ha : ∀ j, a (p j) = j) (hz : Wordwise e p z)
    (i : MaskId) : Wordwise e p (maskAt e τ code a p z i) := by
  rcases i with _ | i | r
  · exact hz
  · exact hz.inner (τ i)
  · intro j
    have h : left e a z (p j) = right e p z j :=
      Prod.ext rfl (Prod.ext (ha j) (hz j))
    funext l
    simp [maskAt, split, chunk, h]

variable [Fintype X] [DecidableEq X]

def probe (e : X ≃ K × W) (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W)
    (a p : K → K) (z U V : Pair X) : Call → Pair X
  | .inl i => ![z, U, V, U + V] i
  | .inr (i, b) =>
    let w := maskAt e τ code a p z i
    if b then splice (support w.1) (support w.2) U V else
      splice (support w.1) (support w.2) V U

theorem probe_preserves (ha : ∀ j, a (p j) = j) (hz : Wordwise e p z)
    (hu : Wordwise e p U) (hv : Wordwise e p V) (i : Call) :
    Wordwise e p (probe e τ code a p z U V i) := by
  rcases i with i | ⟨i, b⟩
  · fin_cases i
    · exact hz
    · exact hu
    · exact hv
    · exact hu.add hv
  · have hm := mask_wordwise (τ := τ) (code := code) ha hz i
    cases b
    · exact hv.splice hu hm
    · exact hu.splice hv hm

variable {S : Finset (Pair X)}

theorem probe_passes (h : ∀ i, probe e τ code a p z U V i ∈ S) :
    Passes S (masks e τ code a p) z U V := by
  refine ⟨h (.inl 0), h (.inl 1), h (.inl 2), h (.inl 3), ?_⟩
  intro x y hm
  obtain ⟨i, hi⟩ : ∃ i, maskAt e τ code a p z i = (x, y) := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨r, rfl, rfl⟩
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr (.inl i), rfl⟩
    · exact ⟨.inr (.inr r), rfl⟩
  simpa [probe, hi] using And.intro (h (.inr (i, true))) (h (.inr (i, false)))

def visits (e : X ≃ K × W) (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W)
    (d : Input X K) (Z : Lists X) (i : Fin 5 × Call) : Pair X :=
  let f := probe e τ code d.a d.p
  let g := probe e τ code d.p d.a
  ![f Z.z₁ Z.z₂ Z.z₃ i.2, f (Z.z₁ + d.data) Z.z₂ Z.z₃ i.2, f Z.z₂ Z.z₁ Z.z₃ i.2,
    (g Z.z₃.swap Z.z₄.swap Z.z₁.swap i.2).swap, (g Z.z₄.swap Z.z₃.swap Z.z₁.swap i.2).swap] i.1

variable [CommRing R] {F : Pair X → R}

def weight (F : Pair X → R) (e : X ≃ K × W) (τ : Fin 48 → Equiv.Perm W)
    (code : Encoder K W) (d : Input X K) (Z : Lists X) :=
  ∏ i, F (visits e τ code d Z i)

private theorem factor {I : Type*} [Fintype I] (v : I → R) (h : (∏ i, v i) ≠ 0)
    (j : I) : v j ≠ 0 := fun he ↦ h (prod_eq_zero (mem_univ j) he)

theorem nonzero (hf : ∀ v, F v ≠ 0 → v ∈ S) (h : weight F e τ code d Z ≠ 0) :
    Accepted S e τ code d.a d.p d.data Z := by
  have hh (i : Fin 5 × Call) : visits e τ code d Z i ∈ S :=
    hf _ (factor (fun j ↦ F (visits e τ code d Z j)) h i)
  exact ⟨probe_passes (fun i ↦ hh (0, i)), probe_passes (fun i ↦ hh (1, i)),
    probe_passes (fun i ↦ hh (2, i)), probe_passes (fun i ↦ transpose_mem (hh (3, i))),
    probe_passes (fun i ↦ transpose_mem (hh (4, i)))⟩

def perfect (e : X ≃ K × W) (d : Input X K) (Z : Lists X) :=
  (∀ j, forward e d.a d.p d.data Z j) ∧ (∀ i, reverse e d.a d.p Z i)

theorem perfect_weight
    (hn : ∀ p : K → K, Function.Bijective p → ∀ v, Wordwise e p v → F v = 1)
    (h : perfect e d Z) : weight F e τ code d Z = 1 := by
  have ha : Function.LeftInverse d.a d.p := fun j ↦ (h.1 j).1
  have hp : Function.RightInverse d.a d.p := fun i ↦ (h.2 i).1
  have hd : Wordwise e d.p d.data := fun j ↦ (h.1 j).2.1
  have h₁ : Wordwise e d.p Z.z₁ := fun j ↦ (h.1 j).2.2.1
  have h₂ : Wordwise e d.p Z.z₂ := fun j ↦ (h.1 j).2.2.2
  have h₃ : Wordwise e d.a Z.z₃.swap := fun j ↦ (h.2 j).2.1
  have h₄ : Wordwise e d.a Z.z₄.swap := fun j ↦ (h.2 j).2.2
  have h₃' : Wordwise e d.p Z.z₃ := h₃.reversed ha
  have h₁' : Wordwise e d.a Z.z₁.swap := Wordwise.reversed h₁ hp
  apply prod_eq_one
  rintro ⟨i, r⟩ _
  apply hn d.p ⟨ha.injective, hp.surjective⟩
  fin_cases i
  · exact probe_preserves ha h₁ h₂ h₃' r
  · exact probe_preserves ha (h₁.add hd) h₂ h₃' r
  · exact probe_preserves ha h₂ h₁ h₃' r
  · exact Wordwise.reversed (probe_preserves hp h₃ h₄ h₁' r) ha
  · exact Wordwise.reversed (probe_preserves hp h₄ h₃ h₁' r) ha

section Layout

-- The two banks of k records can be indexed by any fixed bijection.
variable (b : Bool × K ≃ Fin m)

def req (b : Bool × K ≃ Fin m) (a p : K → K) (l : Fin m) : Fin m :=
  b (if (b.symm l).1 then (true, p (b.symm l).2) else (false, a (b.symm l).2))

abbrev Payload (W : Type*) := Binary W × Binary W × Binary W

def rows (b : Bool × K ≃ Fin m) (e : X ≃ K × W) (d : Input X K) (Z : Lists X)
    (l : Fin m) : Payload W :=
  let i := (b.symm l).2
  if (b.symm l).1 then (split e d.data.1 i, split e Z.z₁.1 i, split e Z.z₂.1 i)
  else (0, split e Z.z₃.2 i, split e Z.z₄.2 i)

def wanted (b : Bool × K ≃ Fin m) (e : X ≃ K × W) (d : Input X K) (Z : Lists X)
    (l : Fin m) : Payload W :=
  let i := (b.symm l).2
  if (b.symm l).1 then (split e d.data.2 i, split e Z.z₁.2 i, split e Z.z₂.2 i)
  else (0, split e Z.z₃.1 i, split e Z.z₄.1 i)

def failed (b : Bool × K ≃ Fin m) (e : X ≃ K × W) (d : Input X K) (Z : Lists X) :=
  DirectMatching.errors (req b d.p d.a) (req b d.a d.p) (rows b e d Z) (wanted b e d Z)

omit [Fintype X] [DecidableEq X] in
theorem forward_iff (i : K) :
    b (true, i) ∈ failed b e d Z ↔ ¬ forward e d.a d.p d.data Z i := by
  simp [failed, DirectMatching.errors, DirectMatching.good, req, rows, wanted,
    forward, aligned]

omit [Fintype X] [DecidableEq X] in
theorem reverse_iff (i : K) :
    b (false, i) ∈ failed b e d Z ↔ ¬ reverse e d.a d.p Z i := by
  simp [failed, DirectMatching.errors, DirectMatching.good, req, rows, wanted,
    reverse, aligned]

omit [Fintype X] [DecidableEq X] in
theorem failed_empty : failed b e d Z = ∅ ↔ perfect e d Z := by
  rw [← not_nonempty_iff_eq_empty]
  constructor
  · intro hn
    exact ⟨fun i ↦ Classical.byContradiction fun h ↦ hn ⟨_, (forward_iff b i).mpr h⟩,
      fun i ↦ Classical.byContradiction fun h ↦ hn ⟨_, (reverse_iff b i).mpr h⟩⟩
  · rintro ⟨hl, hr⟩ ⟨j, hj⟩
    obtain ⟨⟨u,i⟩, rfl⟩ := b.surjective j
    cases u
    · exact (reverse_iff b i).mp hj (hr i)
    · exact (forward_iff b i).mp hj (hl i)

variable [Fintype K]

omit [Fintype X] [DecidableEq X] in
theorem failed_count :
    (failed b e d Z).card = TaggedProbe.errors e d.a d.p d.data Z := by
  have count : (failed b e d Z).card = ∑ j : Fin m, if j ∈ failed b e d Z then 1 else 0 := by
    rw [← card_filter]
    simp
  rw [count]
  rw [← Equiv.sum_comp b, Fintype.sum_prod_type, Fintype.sum_bool, TaggedProbe.errors,
    card_filter, card_filter]
  simp only [forward_iff, reverse_iff]

def fill (x y : Prescribed X) : Lists X :=
  ⟨(x.1, y.1), (x.2.1, y.2.1), (y.2.2.1, x.2.2.1), (y.2.2.2, x.2.2.2)⟩

def expected (e : X ≃ K × W) (d : Input X K) (x : Prescribed X) : Prescribed X :=
  (x.1 ∘ outer e d.p, x.2.1 ∘ outer e d.p, x.2.2.1 ∘ outer e d.a, x.2.2.2 ∘ outer e d.a)

omit [Fintype X] [DecidableEq X] in
theorem exactly (x y : Prescribed X) :
    failed b e d (fill x y) = ∅ ↔ target e d ∧ y = expected e d x := by
  rw [failed_empty]
  constructor
  · rintro ⟨left, right⟩
    have h₁ : Wordwise e d.p (x.1, y.1) := fun j ↦ (left j).2.2.1
    have h₂ : Wordwise e d.p (x.2.1, y.2.1) := fun j ↦ (left j).2.2.2
    have h₃ : Wordwise e d.a (x.2.2.1, y.2.2.1) := fun i ↦ (right i).2.1
    have h₄ : Wordwise e d.a (x.2.2.2, y.2.2.2) := fun i ↦ (right i).2.2
    exact ⟨⟨fun j ↦ (left j).1, fun j ↦ (left j).2.1⟩,
      (Prod.ext (pointwise.mp h₁) (Prod.ext (pointwise.mp h₂)
        (Prod.ext (pointwise.mp h₃) (pointwise.mp h₄)))).symm⟩
  · rintro ⟨⟨ha, hd⟩, rfl⟩
    have hi : Function.LeftInverse d.a d.p := ha
    have hj := hi.rightInverse_of_surjective (Finite.surjective_of_injective hi.injective)
    have h (u : Cube X) (p : K → K) : Wordwise e p (u, u ∘ outer e p) := pointwise.mpr rfl
    exact ⟨fun j ↦ ⟨ha j, hd j, h _ _ j, h _ _ j⟩,
      fun i ↦ ⟨hj i, h _ _ i, h _ _ i⟩⟩

end Layout

section Evaluation

variable [Fintype K]

/-- Sum over the four supplied lists. Each matching guess is summed only after
the four payload transfers with a common permutation have been evaluated. -/
def evaluate (p : Collector m q) (b : Bool × K ≃ Fin m) (F : Pair X → R)
    (e : X ≃ K × W) (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W)
    (x : Prescribed X) (d : Input X K) : R :=
  ∑ y : Prescribed X, weight F e τ code d (fill x y) *
    ∑ J ∈ SignedRepair.boundedMarkers (I := Fin m) (Fintype.card K / 2^20),
      DirectMatching.inner R (Fintype.card K / 2^20) p (req b d.p d.a) (req b d.a d.p)
        (rows b e d (fill x y)) (wanted b e d (fill x y)) J

theorem at_input {p : Collector m q} (b : Bool × K ≃ Fin m)
    (hp : Collects (Fintype.card K / 2^20) p)
    (x : Prescribed X) (d : Input X K)
    (hf : ∀ v, F v ≠ 0 → v ∈ S)
    (hn : ∀ r : K → K, Function.Bijective r → ∀ v, Wordwise e r v → F v = 1)
    (hs : ∀ y, Accepted S e τ code d.a d.p d.data (fill x y) →
      2 ^ 20 * TaggedProbe.errors e d.a d.p d.data (fill x y) ≤ Fintype.card K) :
    evaluate p b F e τ code x d = if target e d then 1 else 0 := by
  let E := fun y ↦ failed b e d (fill x y)
  let A := fun y ↦ weight F e τ code d (fill x y)
  have he (y : Prescribed X) : E y = ∅ ↔ target e d ∧ y = expected e d x :=
    exactly b x y
  unfold evaluate
  simp_rw [DirectMatching.reduction R hp]
  apply SignedRepair.exactWeightedRepair (Fintype.card K / 2^20) E A (target e d)
  · exact ⟨fun h ↦ ⟨_, (he _).mpr ⟨h, rfl⟩⟩, fun ⟨_, h⟩ ↦ ((he _).mp h).1⟩
  · intro y hy
    exact perfect_weight hn ((failed_empty b).mp hy)
  · intro y hy
    by_contra hw
    have hh := hs y (nonzero hf hw)
    unfold E at hy
    rw [failed_count] at hy
    omega
  · intro y z hy hz
    exact ((he y).mp hy).2.trans ((he z).mp hz).2.symm

variable [DecidableEq K] [Fintype W] [DecidableEq W] [Nonempty K] [Nonempty W]

set_option exponentiation.threshold 300

/-- On every left list from A the signed one-matching reduction computes
the exact routing indicator. The fixed lists precede the ring and weights. -/
theorem one_matching {p : Collector m q} (b : Bool × K ≃ Fin m)
    (hp : Collects (Fintype.card K / 2^20) p)
    (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : TaggedProbe.separates code) (ht : 2 ^ 264 ≤ n) {S : Finset (Pair (Fin n))}
    (lo : 2 ^ n ≤ S.card) (hi : S.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) {A : Finset (Bits n)}
    (ha : A.card ≤ 2 ^ allowance n) (hk : Fintype.card (K → K) ≤ 2 ^ allowance n) :
    ∃ x : Prescribed (Fin n), ∀ (T : Type*) [CommRing T] (G : Pair (Fin n) → T),
      (∀ v, G v ≠ 0 → v ∈ S) →
      (∀ r : K → K, Function.Bijective r → ∀ v, Wordwise e r v → G v = 1) →
      ∀ d : Input (Fin n) K, d.data.1 ∈ A →
        evaluate p b G e τ code x d = if target e d then 1 else 0 := by
  obtain ⟨x, hx⟩ := TaggedProbe.sound he hr hc ht lo hi e ha hk
  refine ⟨x, ?_⟩
  intro T inst G hf hn d hd
  exact at_input b hp x d hf hn (fun y ↦ hx d.a d.p d.data (fill x y) rfl hd)

end Evaluation

end SuperlinearMcsp.DirectEvaluation
