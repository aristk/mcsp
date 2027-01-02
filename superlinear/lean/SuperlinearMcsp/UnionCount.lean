/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Observations
import Mathlib.Data.Fin.VecNotation

/-!
# Comparing unions by counting descriptions

This finite proof of the union estimate avoids conditional entropy. Keep
at least half the samples with short labels for all three splices and the
sum. A description consists of W, the left coordinates in the union, the
right coordinates outside its union, and the four labels. Its length
differs from the entropy bound by at most thirteen bits.
-/

noncomputable section

namespace SuperlinearMcsp.Splice

open Finset
open scoped Classical

variable {X A : Type*} [Fintype X]

theorem discard (bad : Fin 3 → Finset X) (last : Finset X)
    (hb : ∀ i, 8 * (bad i).card ≤ Fintype.card X)
    (hl : 8 * last.card ≤ Fintype.card X) :
    ∃ G : Finset X, Fintype.card X ≤ 2 * G.card ∧
      (∀ x ∈ G, ∀ i, x ∉ bad i) ∧ (∀ x ∈ G, x ∉ last) := by
  let t := univ.biUnion bad
  have ht : 8 * t.card ≤ 3 * Fintype.card X := by
    refine (Nat.mul_le_mul_left 8 card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hb i)
  refine ⟨(t ∪ last)ᶜ, ?_, ?_, ?_⟩
  · have := card_union_le t last
    rw [card_compl]
    omega
  · intro x hx i hh
    exact mem_compl.mp hx (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hh⟩))
  · exact fun _ hx hh ↦ mem_compl.mp hx (mem_union_right _ hh)

variable [DecidableEq A]

def combined (B : Fin 3 → Finset A) := univ.biUnion B

theorem included (B : Fin 3 → Finset A) (i : Fin 3) : B i ⊆ combined B :=
  fun _ hj ↦ mem_biUnion.mpr ⟨i, mem_univ _, hj⟩

theorem assemble {B : Fin 3 → Finset A} {u v : Cube A}
    (h : ∀ i, read (B i) u = read (B i) v) : read (combined B) u = read (combined B) v := by
  apply read_eq.mpr
  intro j hj
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hj
  exact read_eq.mp (h i) j hi

variable [Fintype A] {S : Finset (Pair A)} {U W : X → Pair A}
  {B C : Fin 3 → Finset A} {L D : ℕ}

theorem describe (h : Sample S U W) (t : ∀ i, Tests S U W (B i) (C i))
    (hx : space A * space A ≤ L * Fintype.card X) (hs : S.card ≤ space A * D)
    (hL : 0 < L) (hD : 0 < D) :
    Fintype.card X ≤ 2 * (S.card * (2 ^ (combined B).card * (2 ^ (combined C)ᶜ.card *
      (8 * (L * D ^ 2)) ^ 4))) := by
  choose bad codes hb dec using fun i ↦ describe_splice h (t i) hx hs hL hD
  obtain ⟨last, code, hl, recover⟩ := describe_sum h hx hs hL hD
  obtain ⟨G, hg, good, good'⟩ := discard bad last hb hl
  let f (x : G) := ((⟨W x.val, h.right x.val⟩ : S), read (combined B) (U x.val).1,
    read (combined C)ᶜ (U x.val).2, (fun i ↦ codes i x.val), code x.val)
  have hi : Function.Injective f := by
    intro x y he
    change (_, _, _, _, _) = (_, _, _, _, _) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := he
    have hw : W x.val = W y.val := congrArg Subtype.val h₁
    apply Subtype.ext
    apply recover _ _ (good' x.val x.property) (good' y.val y.property) hw _ h₅
    refine read_rest (assemble ?_) h₃
    intro i
    exact dec i _ _ (good _ x.property i) (good _ y.property i) hw
      (read_mono (included B i) h₂) (congrFun h₄ i)
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] at hc
  exact hg.trans (Nat.mul_le_mul_left 2 hc)

private theorem compare {m x s p q r : ℕ}
    (hm : 0 < m) (hx : m * m ≤ L * x) (hs : s ≤ m * D)
    (hc : x ≤ 2 * (s * (p * (r * (8 * (L * D ^ 2)) ^ 4))))
    (hr : q * r = m) : q ≤ 2 ^ 13 * L ^ 5 * D ^ 9 * p := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hm hm)
  calc
    _ ≤ L * (2 * (m * D * (p * (r * (8 * (L * D ^ 2)) ^ 4)))) * q := by
      exact Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_left _ (hc.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)))))
    _ = m * (q * r) * (2 ^ 13 * L ^ 5 * D ^ 9 * p) := by ring
    _ = _ := by rw [hr]

theorem union_count (h : Sample S U W) (t : ∀ i, Tests S U W (B i) (C i))
    (hx : space A * space A ≤ L * Fintype.card X) (hs : S.card ≤ space A * D)
    (hL : 0 < L) (hD : 0 < D) :
    2 ^ (combined C).card ≤ 2 ^ 13 * L ^ 5 * D ^ 9 * 2 ^ (combined B).card :=
  compare (space_pos A) hx hs (describe h t hx hs hL hD) (partition _)

theorem one_direction (h : Sample S U W) (t : ∀ i, Tests S U W (B i) (C i))
    {d e : ℕ} (hx : space A * space A ≤ 2 ^ d * Fintype.card X)
    (hs : S.card ≤ space A * 2 ^ e) (hde : 13 + 9 * e ≤ d) :
    (combined C).card ≤ (combined B).card + 6 * d := by
  have hc := union_count h t hx hs (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add] at hc
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  omega

theorem union_six (h : Sample S U W) (t : ∀ i, Tests S U W (B i) (C i))
    {d e : ℕ} (hx : space A * space A ≤ 2 ^ d * Fintype.card X)
    (hs : S.card ≤ space A * 2 ^ e) (hde : 13 + 9 * e ≤ d) :
    (combined C).card ≤ (combined B).card + 6 * d ∧
    (combined B).card ≤ (combined C).card + 6 * d :=
  ⟨one_direction h t hx hs hde, one_direction h.flip (fun i ↦ (t i).flip) hx
    (by rw [transpose_size]; exact hs) hde⟩

theorem union_bound (h : Sample S U W) (t : ∀ i, Tests S U W (B i) (C i))
    {d e : ℕ} (hx : space A * space A ≤ 2 ^ d * Fintype.card X)
    (hs : S.card ≤ space A * 2 ^ e) (hde : 13 + 9 * e ≤ d) :
    (combined C).card ≤ (combined B).card + 9 * d ∧
    (combined B).card ≤ (combined C).card + 9 * d := by
  obtain ⟨hl,hr⟩ := union_six h t hx hs hde
  constructor <;> omega

omit [Fintype A] in
theorem combined_three (b c e : Finset A) :
    combined ![b,c,e] = b ∪ c ∪ e := by
  ext i
  simp [combined, Fin.exists_fin_succ]

end SuperlinearMcsp.Splice
