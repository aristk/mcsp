/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.PieceDistance
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

/-!
# Finite existence of separated word codes

A maximal packing in the space of eight `w`-bit words contains enough codewords
for all `w`-bit messages. The next module will replace this existential packing
by the recursive sparse encoder from Appendix A.2.
-/

open scoped BigOperators symmDiff
open Finset

namespace SuperlinearMcsp.CodeExistence

abbrev Output (w : Nat) := Finset (Fin 8 × Fin w)

def outputDistance {w : Nat} (a b : Output w) : Nat := (a ∆ b).card

lemma outputDistance_symm {w : Nat} (a b : Output w) :
    outputDistance a b = outputDistance b a := by
  simp [outputDistance, symmDiff_comm]

lemma outputDistance_self {w : Nat} (a : Output w) : outputDistance a a = 0 := by
  simp [outputDistance]

lemma smallFinsets_card_bound {α : Type*} [Fintype α] (k : Nat) :
    Fintype.card {s : Finset α // s.card ≤ k} ≤
      ∑ i ∈ Finset.range (k + 1), Nat.choose (Fintype.card α) i := by
  classical
  let encode : {s : Finset α // s.card ≤ k} →
      Σ i : Fin (k + 1), {s : Finset α // s.card = i.val} :=
    fun s => ⟨⟨s.val.card, by omega⟩, ⟨s.val, rfl⟩⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z => z.2.1) hab
  calc
    Fintype.card {s : Finset α // s.card ≤ k} ≤
        Fintype.card (Σ i : Fin (k + 1), {s : Finset α // s.card = i.val}) :=
      Fintype.card_le_of_injective encode hinj
    _ = ∑ i : Fin (k + 1), Nat.choose (Fintype.card α) i.val := by
      simp [Fintype.card_finset_len]
    _ = ∑ i ∈ Finset.range (k + 1), Nat.choose (Fintype.card α) i := by
      simpa using
        (Fin.sum_univ_eq_sum_range (fun i => Nat.choose (Fintype.card α) i) (k + 1))

lemma binomial_tail_weighted (n k : Nat) (hk : k ≤ n) :
    2 ^ n * (∑ i ∈ Finset.range (k + 1), Nat.choose n i) ≤ 2 ^ k * 3 ^ n := by
  classical
  have hfull :
      (∑ i ∈ Finset.range (n + 1), Nat.choose n i * 2 ^ (n - i)) = 3 ^ n := by
    simpa [one_pow, mul_comm, mul_left_comm, mul_assoc] using
      (add_pow (1 : Nat) 2 n).symm
  have hsubset : Finset.range (k + 1) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  calc
    2 ^ n * (∑ i ∈ Finset.range (k + 1), Nat.choose n i) =
        ∑ i ∈ Finset.range (k + 1), Nat.choose n i * 2 ^ n := by
          rw [Finset.mul_sum]
          simp_rw [Nat.mul_comm]
    _ ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose n i *
          (2 ^ k * 2 ^ (n - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := by simpa using hi
      have hexp : n ≤ k + (n - i) := by omega
      have hp : 2 ^ n ≤ 2 ^ (k + (n - i)) := Nat.pow_le_pow_right (by omega) hexp
      rw [pow_add] at hp
      exact Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hp)
    _ ≤ 2 ^ k * ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 2 ^ (n - i) := by
      calc
        ∑ i ∈ Finset.range (k + 1), Nat.choose n i * (2 ^ k * 2 ^ (n - i)) =
            ∑ i ∈ Finset.range (k + 1), 2 ^ k * (Nat.choose n i * 2 ^ (n - i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ ≤ ∑ i ∈ Finset.range (n + 1), 2 ^ k * (Nat.choose n i * 2 ^ (n - i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro i hi hnot; exact Nat.zero_le _)
        _ = 2 ^ k * ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 2 ^ (n - i) := by
            rw [Finset.mul_sum]
    _ = 2 ^ k * 3 ^ n := by rw [hfull]

lemma smallFinsets_pow_bound (w : Nat) :
    Fintype.card {s : Finset (Fin 8 × Fin w) // s.card ≤ w / 4096} ≤ 2 ^ (6 * w) := by
  classical
  let k := w / 4096
  have hcard : Fintype.card (Fin 8 × Fin w) = 8 * w := by simp
  have hk : k ≤ Fintype.card (Fin 8 × Fin w) := by rw [hcard]; dsimp [k]; omega
  have hcount := smallFinsets_card_bound (α := Fin 8 × Fin w) k
  rw [hcard] at hcount
  have htail := binomial_tail_weighted (8 * w) k (by rw [← hcard]; exact hk)
  have h3 : 3 ^ (8 * w) ≤ 2 ^ (13 * w) := by
    calc
      3 ^ (8 * w) = (3 ^ 8) ^ w := by rw [← pow_mul]
      _ ≤ (2 ^ 13) ^ w :=
        Nat.pow_le_pow_left (show 3 ^ 8 ≤ 2 ^ 13 by norm_num) w
      _ = 2 ^ (13 * w) := by rw [← pow_mul]
  have hk' : k + 13 * w ≤ 14 * w := by dsimp [k]; omega
  have hpow :
      2 ^ (8 * w) * (∑ i ∈ Finset.range (k + 1), Nat.choose (8 * w) i) ≤
        2 ^ (14 * w) := by
    calc
      2 ^ (8 * w) * (∑ i ∈ Finset.range (k + 1), Nat.choose (8 * w) i) ≤
          2 ^ k * 3 ^ (8 * w) := htail
      _ ≤ 2 ^ k * 2 ^ (13 * w) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (k + 13 * w) := by rw [← pow_add]
      _ ≤ 2 ^ (14 * w) := Nat.pow_le_pow_right (by omega) hk'
  have hmul : 2 ^ (8 * w) * Fintype.card {s : Finset (Fin 8 × Fin w) // s.card ≤ k} ≤
      2 ^ (8 * w) * 2 ^ (6 * w) := by
    calc
      _ ≤ 2 ^ (8 * w) * (∑ i ∈ Finset.range (k + 1), Nat.choose (8 * w) i) :=
        Nat.mul_le_mul_left _ hcount
      _ ≤ 2 ^ (8 * w) * 2 ^ (6 * w) := by
        rw [← pow_add]
        have hexp : 8 * w + 6 * w = 14 * w := by omega
        rw [hexp]
        exact hpow
  have hpos : 0 < 2 ^ (8 * w) := Nat.pow_pos (by omega)
  have hfinal : Fintype.card {s : Finset (Fin 8 × Fin w) // s.card ≤ k} ≤ 2 ^ (6 * w) :=
    Nat.le_of_mul_le_mul_left hmul hpos
  simpa [k] using hfinal

lemma outputBall_card_le {w : Nat} (a : Output w) :
    Fintype.card {b : Output w // outputDistance a b ≤ w / 4096} ≤ 2 ^ (6 * w) := by
  classical
  let twist : {b : Output w // outputDistance a b ≤ w / 4096} →
      {s : Finset (Fin 8 × Fin w) // s.card ≤ w / 4096} :=
    fun b => ⟨a ∆ b.val, b.property⟩
  have hcancel : ∀ b : Output w, a ∆ (a ∆ b) = b := by
    intro b
    ext p
    simp only [Finset.mem_symmDiff]
    tauto
  have htwist : Function.Injective twist := by
    intro b c h
    apply Subtype.ext
    have h' : a ∆ b.val = a ∆ c.val := congrArg Subtype.val h
    calc
      b.val = a ∆ (a ∆ b.val) := (hcancel b.val).symm
      _ = a ∆ (a ∆ c.val) := congrArg (fun z => a ∆ z) h'
      _ = c.val := hcancel c.val
  exact Fintype.card_le_of_injective twist htwist |>.trans (smallFinsets_pow_bound w)

def packedWord {w : Nat} (a : Output w) (r : Fin 8) : Disagreements.Binary (Fin w) :=
  fun j => if (r, j) ∈ a then 1 else 0

lemma packedWord_distance {w : Nat} (a b : Output w) :
    (∑ r : Fin 8, Disagreements.dist (packedWord a r) (packedWord b r)) =
      outputDistance a b := by
  classical
  calc
    (∑ r : Fin 8, Disagreements.dist (packedWord a r) (packedWord b r)) =
        ∑ r : Fin 8, ∑ j : Fin w,
          Disagreements.bit (packedWord a r j) (packedWord b r j) := rfl
    _ = ∑ r : Fin 8, ∑ j : Fin w, if (r, j) ∈ a ∆ b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro j hj
      by_cases ha : (r, j) ∈ a <;> by_cases hb : (r, j) ∈ b <;>
        simp [packedWord, Disagreements.bit, ha, hb, Finset.mem_symmDiff]
    _ = ∑ p : Fin 8 × Fin w, if p ∈ a ∆ b then 1 else 0 := by
      symm
      exact Fintype.sum_prod_type (fun p : Fin 8 × Fin w => if p ∈ a ∆ b then 1 else 0)
    _ = (a ∆ b).card := by
      calc
        _ = ∑ p ∈ a ∆ b, 1 := Finset.sum_ite_mem_eq _ _
        _ = (a ∆ b).card := (Finset.card_eq_sum_ones _).symm
    _ = outputDistance a b := rfl

def IsPacking {w : Nat} (radius : Nat) (S : Finset (Output w)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → radius < outputDistance a b

theorem exists_large_packing (w : Nat) :
    ∃ S : Finset (Output w), IsPacking (w / 4096) S ∧ 2 ^ (2 * w) ≤ S.card := by
  classical
  let family : Finset (Finset (Output w)) :=
    Finset.univ.filter (fun S => IsPacking (w / 4096) S)
  have hfamily : family.Nonempty := by
    refine ⟨∅, ?_⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · intro a ha
      simp at ha
  obtain ⟨S, hSmem, hmax⟩ :=
    Finset.exists_max_image family Finset.card hfamily
  have hsep : IsPacking (w / 4096) S := (Finset.mem_filter.mp hSmem).2
  have hcover : ∀ b : Output w, ∃ a ∈ S, outputDistance a b ≤ w / 4096 := by
    intro b
    by_contra hnone
    have hnone' : ∀ a ∈ S, ¬ outputDistance a b ≤ w / 4096 := by
      intro a ha hle
      exact hnone ⟨a, ha, hle⟩
    have hb : b ∉ S := by
      intro hb
      have hself := hnone' b hb
      simp [outputDistance] at hself
    have hfar : ∀ a ∈ S, w / 4096 < outputDistance a b := by
      intro a ha
      exact Nat.lt_of_not_ge (hnone' a ha)
    let T := insert b S
    have hT : IsPacking (w / 4096) T := by
      intro a ha c hc hac
      rcases Finset.mem_insert.mp ha with rfl | haS
      · rcases Finset.mem_insert.mp hc with rfl | hcS
        · exact (hac rfl).elim
        · simpa [outputDistance_symm] using hfar c hcS
      · rcases Finset.mem_insert.mp hc with rfl | hcS
        · exact hfar a haS
        · exact hsep a haS c hcS hac
    have hTmem : T ∈ family := by simp [family, hT]
    have hmaxT := hmax T hTmem
    have hcardT : T.card = S.card + 1 := by simp [T, hb]
    omega
  let ball (a : Output w) : Finset (Output w) :=
    Finset.univ.filter (fun b => outputDistance a b ≤ w / 4096)
  let cover : Finset (Output w) := S.biUnion ball
  have hcover_sub : (Finset.univ : Finset (Output w)) ⊆ cover := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := hcover b
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have hbiUnion : ∀ T : Finset (Output w),
      (T.biUnion ball).card ≤ ∑ a ∈ T, (ball a).card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.biUnion_insert]
      calc
        (ball a ∪ T.biUnion ball).card ≤ (ball a).card + (T.biUnion ball).card :=
          Finset.card_union_le _ _
        _ ≤ (ball a).card + ∑ c ∈ T, (ball c).card := Nat.add_le_add_left ih _
        _ = ∑ c ∈ insert a T, (ball c).card := by simp [ha]
  have hNle : 2 ^ (8 * w) ≤ S.card * 2 ^ (6 * w) := by
    have hout : Fintype.card (Output w) = 2 ^ (8 * w) := by
      simp [Output, Fintype.card_finset]
    have hball : ∀ a ∈ S, (ball a).card ≤ 2 ^ (6 * w) := by
      intro a ha
      let ballEquiv : {b : Output w // outputDistance a b ≤ w / 4096} ≃ ball a :=
        { toFun := fun b => ⟨b.val,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩⟩
          invFun := fun b => ⟨b.val, (Finset.mem_filter.mp b.property).2⟩
          left_inv := fun b => rfl
          right_inv := fun b => rfl }
      have hcoe : (ball a).card =
          Fintype.card {b : Output w // outputDistance a b ≤ w / 4096} := by
        rw [← Fintype.card_coe (ball a), Fintype.card_congr ballEquiv]
      rw [hcoe]
      exact outputBall_card_le a
    calc
      2 ^ (8 * w) = (Finset.univ : Finset (Output w)).card := by simp [hout]
      _ ≤ cover.card := Finset.card_le_card hcover_sub
      _ ≤ ∑ a ∈ S, (ball a).card := hbiUnion S
      _ ≤ ∑ _a ∈ S, 2 ^ (6 * w) := by
        apply Finset.sum_le_sum
        intro a ha
        exact hball a ha
      _ = S.card * 2 ^ (6 * w) := by simp [Finset.sum_const]
  have hstrong : 2 ^ (2 * w) ≤ S.card := by
    have hmul : 2 ^ (2 * w) * 2 ^ (6 * w) ≤ S.card * 2 ^ (6 * w) := by
      calc
        2 ^ (2 * w) * 2 ^ (6 * w) = 2 ^ (8 * w) := by
          rw [← pow_add]
          congr 1; omega
        _ ≤ S.card * 2 ^ (6 * w) := hNle
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
  exact ⟨S, hsep, hstrong⟩

theorem exists_separating_code (w : Nat) :
    ∃ code : Disagreements.Code (Disagreements.Binary (Fin w)) (Fin w),
      Disagreements.Separates code := by
  classical
  obtain ⟨S, hS, hSbig⟩ := exists_large_packing w
  have hdom : 2 ^ w ≤ S.card := by
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hSbig
  have hsrc : Fintype.card (Disagreements.Binary (Fin w)) = 2 ^ w := by
    simp [Disagreements.Binary]
  have hcardEmb : Fintype.card (Disagreements.Binary (Fin w)) ≤
      Fintype.card {a : Output w // a ∈ S} := by
    rw [hsrc, Fintype.card_coe]
    exact hdom
  let eSrc := Fintype.equivFin (Disagreements.Binary (Fin w))
  let eDst := Fintype.equivFin {a : Output w // a ∈ S}
  let emb : Disagreements.Binary (Fin w) ↪ {a : Output w // a ∈ S} :=
    eSrc.toEmbedding.trans ((Fin.castLEEmb hcardEmb).trans eDst.symm.toEmbedding)
  let code : Disagreements.Code (Disagreements.Binary (Fin w)) (Fin w) :=
    fun x r => packedWord (emb x).val r
  refine ⟨code, ?_⟩
  intro x y hxy
  have hne : (emb x).val ≠ (emb y).val := by
    intro heq
    apply hxy
    apply emb.injective
    exact Subtype.ext heq
  have hfar := hS (emb x).val (emb x).property (emb y).val (emb y).property hne
  have hdist : w ≤ 4096 * outputDistance (emb x).val (emb y).val := by omega
  calc
    Fintype.card (Fin w) = w := by simp
    _ ≤ 4096 * outputDistance (emb x).val (emb y).val := hdist
    _ = 2 ^ 12 * ∑ r : Fin 8,
          Disagreements.dist (code x r) (code y r) := by
      rw [packedWord_distance]
      norm_num

end SuperlinearMcsp.CodeExistence
