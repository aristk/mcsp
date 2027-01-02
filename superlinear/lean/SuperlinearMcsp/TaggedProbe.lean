/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RoundMasks
import SuperlinearMcsp.Missing

/-!
# Four fixed lists and one translated probe

This proof reuses the manuscript library's triple projection, mask extension,
coordinate rounding, word recovery and four-coordinate avoidance. The new
probe encodes the address pair and a single word together, in nine pieces.
The right data are arbitrary. See the paper for the linear gate bound for
encoding these pieces and the completeness of the calls on permutations.
-/

noncomputable section

namespace SuperlinearMcsp.TaggedProbe

open Finset Neighbors Splice Disagreements
open Records (split aligned Passes specified Lists fixed Wordwise)
open scoped Classical

variable {X K W : Type*} {n : ℕ}

abbrev Label (K W : Type*) := K × K × Binary W
abbrev Encoder (K W : Type*) := Label K W → Fin 9 → Binary W

def chunk (e : X ≃ K × W) (code : Encoder K W) (x : K → Label K W) (r : Fin 9) :
    Binary X := fun i ↦ code (x (e i).1) r (e i).2

def left (e : X ≃ K × W) (a : K → K) (z : Pair X) (i : K) : Label K W :=
  (i, a i, split e z.1 i)

def right (e : X ≃ K × W) (p : K → K) (z : Pair X) (j : K) : Label K W :=
  (p j, j, split e z.2 j)

def checks (e : X ≃ K × W) (a p : K → K) (z : Pair X) (j : K) :=
  a (p j) = j ∧ aligned e p z j

variable [Fintype W]

def separates (code : Encoder K W) :=
  ∀ x y, x ≠ y → Fintype.card W ≤ 2 ^ 12 * ∑ r, dist (code x r) (code y r)

variable [Fintype K]

def bad (e : X ≃ K × W) (a p : K → K) (z : Pair X) :=
  univ.filter (fun j ↦ ¬checks e a p z j)

def masks (e : X ≃ K × W) (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W)
    (a p : K → K) (z : Pair X) (x y : Cube X) : Prop :=
  (x = z.1 ∧ y = z.2) ∨
  (∃ i, x = z.1 ∘ inner e (τ i) ∧ y = z.2 ∘ inner e (τ i)) ∨
  (∃ r, x = chunk e code (left e a z) r ∧ y = chunk e code (right e p z) r)

variable [Fintype X] {e : X ≃ K × W} {τ : Fin 48 → Equiv.Perm W}
  {code : Encoder K W} {a p : K → K} {z : Pair X}

theorem weight (e : X ≃ K × W) (code : Encoder K W) (f : K → K)
    (x y : K → Label K W) (r : Fin 9) :
    dist (chunk e code x r ∘ outer e f) (chunk e code y r) =
      ∑ j, dist (code (x (f j)) r) (code (y j) r) := by
  rw [← right_comp _ _ e.symm, dist_prod]
  simp only [chunk, outer, pull, words, Function.comp_apply, Equiv.apply_symm_apply]

theorem counted (hc : separates code) (e : X ≃ K × W) (a p f : K → K) (z : Pair X) :
    (bad e a p z).card * Fintype.card W ≤
      2 ^ 12 * ∑ r, dist (chunk e code (left e a z) r ∘ outer e f)
        (chunk e code (right e p z) r) := by
  rw [bad, card_filter, sum_mul]
  simp only [weight]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : ¬checks e a p z j
  · rw [ite_eq_left h, one_mul]
    apply hc
    intro he
    obtain ⟨h₁, h₂, h₃⟩ : f j = p j ∧ a (f j) = j ∧ split e z.1 (f j) = split e z.2 j :=
      by simpa [left, right] using he
    apply h
    unfold checks aligned
    rw [← h₁]
    exact ⟨h₂, h₃⟩
  · rw [ite_eq_right h, zero_mul]
    exact Nat.zero_le _

variable [Nonempty K] [Nonempty W]

theorem few (hc : separates code) (f : K → K)
    (bound : ∀ b c, masks e τ code a p z b c →
      (dist (b ∘ outer e f) c : ℝ) ≤ 2 ^ 42 * (delta * Fintype.card X)) :
    2 ^ 23 * (bad e a p z).card < Fintype.card K := by
  have hh : ((bad e a p z).card : ℝ) * Fintype.card W ≤
      2 ^ 12 * ∑ r, (dist (chunk e code (left e a z) r ∘ outer e f)
        (chunk e code (right e p z) r) : ℝ) := by exact_mod_cast counted hc e a p f z
  have hm := sum_le_sum (s := univ) (fun r _ ↦ bound _ _ (Or.inr (Or.inr ⟨r, rfl, rfl⟩)))
  rw [Fintype.card_congr e, Fintype.card_prod] at hm
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hm
  have hw : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have goal : (2 : ℝ) ^ 23 * (bad e a p z).card < Fintype.card K := by
    apply lt_of_mul_lt_mul_right _ hw.le
    norm_num [Splice.delta] at hm
    linarith only [hm, hh, mul_pos hk hw]
  exact_mod_cast goal

section Exceptional

variable [DecidableEq X]

def exceptional (S : Finset (Pair X)) (e : X ≃ K × W)
    (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W) (a p : K → K) :=
  Projection.possible (specified S) fun x b ↦
    Fintype.card K ≤ 2 ^ 23 * (bad e a p x.val).card ∧
    Passes S (masks e τ code a p) x.val b.1.val b.2.val

omit [Nonempty K] [Nonempty W] [Fintype W] in
theorem outside {S : Finset (Pair X)} {U V : Pair X}
    (h : Passes S (masks e τ code a p) z U V)
    (ok : (z.1, U.1, V.2) ∉ exceptional S e τ code a p) :
    2 ^ 23 * (bad e a p z).card < Fintype.card K :=
  Nat.lt_of_not_ge fun hb ↦ ok (Projection.mem_possible.mpr
    ⟨⟨z, h.1⟩, (⟨U, h.2.1⟩, ⟨V, h.2.2.1⟩), rfl, hb, h⟩)

end Exceptional

variable [DecidableEq W] [DecidableEq K]

set_option exponentiation.threshold 300

/-- For fixed address maps the exceptional triples have density below D⁻¹⁰. -/
theorem rare (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : separates code) (ht : 2 ^ 264 ≤ n) {S : Finset (Pair (Fin n))}
    (lo : 2 ^ n ≤ S.card) (hi : S.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) (a p : K → K) :
    (2 ^ allowance n) ^ 10 * (exceptional S e τ code a p).card < (2 ^ n) ^ 3 := by
  by_contra! h
  let M := masks e τ code a p
  let P (x : S) (b : S × S) :=
    Fintype.card K ≤ 2 ^ 23 * (bad e a p x.val).card ∧ Passes S M x.val b.1.val b.2.val
  obtain ⟨s, hs, hP, hinj⟩ := Projection.representatives (specified S) P
  have hedge : (2 ^ n) ^ 3 ≤ (2 ^ allowance n) ^ 10 * ∑ x, (s x).card := by
    rw [hs]
    exact h
  have htrip : Triples S s M := by
    refine ⟨?_, fun x b hb ↦ (hP x b hb).2.2.2.2.1,
      fun x b hb ↦ (hP x b hb).2.2.2.2.2⟩
    intro x b hb c d hd hx hu hv
    exact hinj x b hb c d hd (Prod.ext hx (Prod.ext hu hv))
  obtain ⟨F, x, g, hf, hn, hu, hg, hnear⟩ := htrip.extend ht lo hi hedge
  let N := generated M F
  have raw (z : Bits n) : N (x z) (g z) := by
    obtain ⟨v, hv, heq⟩ := hg z
    exact ⟨v, hv, by rw [heq]; exact Or.inl ⟨rfl, rfl⟩⟩
  have perm (j : Fin 48) (z : Bits n) :
      N (x z ∘ inner e (τ j)) (g z ∘ inner e (τ j)) := by
    obtain ⟨v, hv, heq⟩ := hg z
    exact ⟨v, hv, by rw [heq]; exact Or.inr (Or.inl ⟨j, rfl, rfl⟩)⟩
  obtain ⟨f, hgood⟩ := Records.rounds n N x g hu raw hnear
  have hd : 0 ≤ delta * (n : ℝ) := mul_nonneg delta_pos.le (Nat.cast_nonneg _)
  have hn' : (∑ z, (Disagreements.dist z (x z) : ℝ)) ≤
      (Fintype.card (Bits n) : ℝ) * (delta * n) := by
    simp only [Records.distance, ← mul_assoc]
    exact hnear
  obtain ⟨g', hp⟩ := common_word he hr e f hd x g hn' (fun z ↦ hgood _ _ (raw z))
    (fun j z ↦ hgood _ _ (perm j z))
  obtain ⟨v, hv⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le hf)
  obtain ⟨b, hb⟩ := hn v hv
  apply (not_lt.mpr (hP v b hb).1)
  apply few (τ := τ) hc g'
  intro b c hbc
  rw [Fintype.card_fin]
  exact hp _ _ (hgood b c ⟨v, hv, hbc⟩)

section Combining

variable {S : Finset (Pair (Fin n))}

def inverseShift (x : Bits n) (v : Triple (Bits n)) : Triple (Bits n) :=
  (v.1 - x, v.2)

def exclude (S : Finset (Pair (Fin n))) (e : Fin n ≃ K × W)
    (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W)
    (u : (K → K) × (K → K) × Bits n) : Fin 4 → Finset (Triple (Bits n)) :=
  let f := exceptional S e τ code u.1 u.2.1
  let g := exceptional (transpose S) e τ code u.2.1 u.1
  ![f.image (inverseShift u.2.2), f, g, g]

theorem exclude_small (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : separates code) (ht : 2 ^ 264 ≤ n)
    (lo : 2 ^ n ≤ S.card) (hi : S.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) (u : (K → K) × (K → K) × Bits n) (i : Fin 4) :
    (2 ^ allowance n) ^ 10 * (exclude S e τ code u i).card <
      Fintype.card (Bits n) ^ 3 := by
  have h₁ := rare he hr hc ht lo hi e u.1 u.2.1
  have h₂ := rare he hr hc ht (S := transpose S)
    (by rwa [transpose_size]) (by rwa [transpose_size]) e u.2.1 u.1
  rw [show Fintype.card (Bits n) = 2 ^ n by simp [Bits, Cube]]
  fin_cases i
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) h₁
  · exact h₁
  · exact h₂
  · exact h₂

omit [Nonempty K] in
theorem label_count {D : ℕ} (hd : 2 ≤ D) {A : Finset (Bits n)}
    (ha : A.card ≤ D) (hk : Fintype.card (K → K) ≤ D) :
    ((univ : Finset (K → K)) ×ˢ univ ×ˢ insert (0 : Bits n) A :
      Finset ((K → K) × (K → K) × Bits n)).card ≤ D ^ 8 := by
  have hA : (insert (0 : Bits n) A).card ≤ D ^ 2 := by
    refine (card_insert_le _ _).trans ?_
    nlinarith
  rw [card_product, card_product, card_univ]
  exact (Nat.mul_le_mul hk (Nat.mul_le_mul hk hA)).trans
    ((show D * (D * D ^ 2) = D ^ 4 by ring).le.trans
      (Nat.pow_le_pow_right (by omega) (by decide)))

end Combining

section Errors

variable {d : Pair X} {z : Lists X}

def forward (e : X ≃ K × W) (a p : K → K) (d : Pair X) (z : Lists X) (j : K) :=
  a (p j) = j ∧ aligned e p d j ∧ aligned e p z.z₁ j ∧ aligned e p z.z₂ j

def reverse (e : X ≃ K × W) (a p : K → K) (z : Lists X) (i : K) :=
  p (a i) = i ∧ aligned e a z.z₃.swap i ∧ aligned e a z.z₄.swap i

def errors (e : X ≃ K × W) (a p : K → K) (d : Pair X) (z : Lists X) :=
  (univ.filter fun j ↦ ¬forward e a p d z j).card +
  (univ.filter fun i ↦ ¬reverse e a p z i).card

omit [Fintype W] [Fintype K] [Fintype X] [DecidableEq W] [DecidableEq K]
    [Nonempty K] [Nonempty W] in
theorem aligned_of_shift {u : Pair X} {j : K}
    (hu : aligned e p u j) (h : aligned e p (u + d) j) : aligned e p d j := by
  funext i
  have he : split e u.1 (p j) i + split e d.1 (p j) i =
      split e u.2 j i + split e d.2 j i := congrFun h i
  rw [show split e u.1 (p j) = split e u.2 j from hu] at he
  exact add_left_cancel he

omit [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq K]
    [Nonempty K] [Nonempty W] in
theorem error_count (e : X ≃ K × W) (a p : K → K) (d : Pair X) (z : Lists X) :
    errors e a p d z ≤ (bad e a p (z.z₁ + d)).card +
      ((bad e a p z.z₁).card + (bad e a p z.z₂).card) +
      ((bad e p a z.z₃.swap).card + (bad e p a z.z₄.swap).card) := by
  apply Nat.add_le_add
  · refine (card_le_card ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    intro j hj
    by_cases h : checks e a p (z.z₁ + d) j
    · refine mem_union_right _ ?_
      by_cases h₁ : checks e a p z.z₁ j
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        exact fun h₂ ↦ (mem_filter.mp hj).2
          ⟨h.1, aligned_of_shift h₁.2 h.2, h₁.2, h₂.2⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h₁⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  · refine (card_le_card ?_).trans (card_union_le _ _)
    intro i hi
    by_cases h : checks e p a z.z₃.swap i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        fun h' ↦ (mem_filter.mp hi).2 ⟨h.1, h.2, h'.2⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)

end Errors

structure Accepted [DecidableEq X] (S : Finset (Pair X)) (e : X ≃ K × W)
    (τ : Fin 48 → Equiv.Perm W) (code : Encoder K W)
    (a p : K → K) (d : Pair X) (z : Lists X) : Prop where
  first : Passes S (masks e τ code a p) z.z₁ z.z₂ z.z₃
  shifted : Passes S (masks e τ code a p) (z.z₁ + d) z.z₂ z.z₃
  second : Passes S (masks e τ code a p) z.z₂ z.z₁ z.z₃
  third : Passes (transpose S) (masks e τ code p a) z.z₃.swap z.z₄.swap z.z₁.swap
  fourth : Passes (transpose S) (masks e τ code p a) z.z₄.swap z.z₃.swap z.z₁.swap

/-- All four fixed strings work simultaneously for every address pair, every left
input in the given alphabet of lists and every right input without restriction. -/
theorem sound (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : separates code) (ht : 2 ^ 264 ≤ n) {S : Finset (Pair (Fin n))}
    (lo : 2 ^ n ≤ S.card) (hi : S.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) {A : Finset (Bits n)}
    (ha : A.card ≤ 2 ^ allowance n) (hk : Fintype.card (K → K) ≤ 2 ^ allowance n) :
    ∃ q : FourChoices.Quad (Bits n),
      ∀ (a p : K → K) (d : Pair (Fin n)) (z : Lists (Fin n)),
        fixed z = q → d.1 ∈ A → Accepted S e τ code a p d z →
          2 ^ 20 * errors e a p d z ≤ Fintype.card K := by
  let T : Finset ((K → K) × (K → K) × Bits n) := univ ×ˢ univ ×ˢ insert 0 A
  have hd : 2 ≤ 2 ^ allowance n := Nat.le_self_pow (by unfold allowance; omega) _
  obtain ⟨q, hq⟩ := FourChoices.avoid hd T (label_count hd ha hk)
    (exclude S e τ code) (fun u _ ↦ exclude_small he hr hc ht lo hi e u)
  refine ⟨q, ?_⟩
  rintro a p d z rfl hD h
  have h₀ := hq (a, p, 0) (by simp [T])
  have base (x : Bits n) (h' : (a, p, x) ∈ T) :
      (z.z₁.1 + x, z.z₂.1, z.z₃.2) ∉ exceptional S e τ code a p := by
    intro ht'
    exact hq (a, p, x) h' 0 (mem_image.mpr ⟨_, ht', by
      change inverseShift x (z.z₁.1 + x, z.z₂.1, z.z₃.2) = (z.z₁.1, z.z₂.1, z.z₃.2)
      simp [inverseShift]⟩)
  have h₁ := outside h.first (by simpa using base 0 (by simp [T]))
  have h₀' := outside h.shifted (base d.1 (by simp [T, hD]))
  have h₂ := outside h.second (h₀ 1)
  have h₃ := outside h.third (h₀ 2)
  have h₄ := outside h.fourth (h₀ 3)
  have := error_count e a p d z
  omega

end SuperlinearMcsp.TaggedProbe
