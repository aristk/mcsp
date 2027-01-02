/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.DirectEvaluation
import SuperlinearMcsp.BatchSupport
import SuperlinearMcsp.CodeShortCompiler

/-!
# The hypotheses of the one-matching reduction at the manuscript's scales

Use the library encoder at length w + 2h, add output zeroes, and rewire
its output into nine pieces. Use the existing deterministic compactor
and the library's pair of expansion and rigidity bounds.
-/

noncomputable section

namespace SuperlinearMcsp.ConcreteProbe

open Finset Neighbors Splice Disagreements LookupRows
open scoped Classical

variable {h w : ℕ}

abbrev K (h : ℕ) := Fin (2^h)
abbrev W (w : ℕ) := Fin w
abbrev X (h w : ℕ) := Fin (2^h*w)

def join (x : TaggedProbe.Label (K h) (W w)) : Binary (Fin (w + (h+h))) :=
  Fin.append x.2.2 (Fin.append (Records.address _ _ le_rfl x.1)
    (Records.address _ _ le_rfl x.2.1))

theorem join_inj : Function.Injective (join (h := h) (w := w)) := by
  intro x y he
  have hw : x.2.2 = y.2.2 := by
    funext j
    simpa [join] using congrFun he (Fin.castAdd (h+h) j)
  have hi : x.1 = y.1 := by
    apply (Records.address (2^h) h le_rfl).injective
    funext j
    simpa [join] using congrFun he (Fin.natAdd w (Fin.castAdd h j))
  have hj : x.2.1 = y.2.1 := by
    apply (Records.address (2^h) h le_rfl).injective
    funext j
    simpa only [join, Fin.append_right] using congrFun he (Fin.natAdd w (Fin.natAdd h j))
  exact Prod.ext hi (Prod.ext hj hw)

abbrev Original (h w : ℕ) := Code (Binary (Fin (w+(h+h)))) (Fin (w+(h+h)))
abbrev Wiring (h w : ℕ) := (Fin 8 × Fin (w + (h+h))) ↪ (Fin 9 × Fin w)

def pack (f : Wiring h w) (c : Original h w) : TaggedProbe.Encoder (K h) (W w) :=
  fun x r j ↦ Function.extend f (fun i ↦ c (join x) i.1 i.2) (fun _ ↦ 0) (r, j)

theorem nine (f : Wiring h w) {c : Original h w} (hc : Separates c) :
    TaggedProbe.separates (pack f c) := by
  intro x y hxy
  have hdist := hc _ _ (join_inj.ne hxy)
  rw [Fintype.card_fin] at hdist
  have hsmall : Fintype.card (W w) ≤ w + (h+h) := by simp [W]
  refine (hsmall.trans hdist).trans (Nat.mul_le_mul_left _ ?_)
  let a := fun j : Fin 9 × Fin w ↦ bit (pack f c x j.1 j.2) (pack f c y j.1 j.2)
  calc
    _ = ∑ j : Fin 8 × Fin (w + (h+h)), a (f j) := by
      rw [Fintype.sum_prod_type]
      simp only [a, pack, f.injective.extend_apply, Disagreements.dist]
    _ = ∑ j ∈ univ.image f, a j := (sum_image f.injective.injOn).symm
    _ ≤ ∑ j, a j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ = _ := Fintype.sum_prod_type a

set_option exponentiation.threshold 300

theorem physical (hw : 2^267*h ≤ w) :
    ∃ (f : Wiring h w) (c : Original h w),
      Wires.Encoder c (65568 * (w+(h+h))) ∧ TaggedProbe.separates (pack f c) := by
  obtain ⟨c, hc, henc⟩ := CodeShortCompiler.encoders (w+(h+h)) (Nat.zero_le _)
  have he : Fintype.card (Fin 8 × Fin (w+(h+h))) ≤ Fintype.card (Fin 9 × Fin w) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le he
  exact ⟨f, c, henc, nine f hc⟩

abbrev slots (h : ℕ) := 2^h / 64
abbrev tables (h : ℕ) := 2^h + 2^h

theorem compact (hh : 256 ≤ h) :
    ∃ p : Collector (tables h) (slots h), Collects (Fintype.card (K h) / 2^20) p := by
  unfold tables K
  rw [← two_mul, Fintype.card_fin]
  obtain ⟨E, hexp⟩ := Compaction.records_graph_exists
    (2^h) _ (2^h / 2^20) (BatchRows.lanes hh) (Nat.mul_div_le ..) (Nat.two_pow_pos h)
  exact ⟨_, Peeling.deterministicCollector_log_collects E hexp⟩

/-- This supplies the data for one layer and the normalized sum for every
allowed left input. The right input and the choice of coefficient ring are free.
The bound on the gate count of the full recursive circuit is separate. -/
theorem one_layer (hh : 256 ≤ h) (hw : 2^267*h ≤ w) {S : Finset (Pair (X h w))}
    (lo : Records.Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w))
    {L : Finset (Binary (W w))} (hL : L.card ≤ 2^(5*h)) :
    ∃ (τ : Fin 48 → Equiv.Perm (W w)) (f : Wiring h w) (c : Original h w)
      (p : Collector (tables h) (slots h)) (x : Records.Prescribed (X h w)),
      Wires.Encoder c (65568 * (w+(h+h))) ∧ Collects (2^h / 2^20) p ∧
      ∀ (T : Type) [CommRing T] (G : Pair (X h w) → T), (∀ v, G v ≠ 0 → v ∈ S) →
        (∀ r : K h → K h, Function.Bijective r → ∀ v,
          Records.Wordwise (BinaryRelation.layout (2^h) w) r v → G v = 1) →
        ∀ d : Records.Input (X h w) (K h),
          (∀ i, Records.split (BinaryRelation.layout (2^h) w) d.data.1 i ∈ L) →
          DirectEvaluation.evaluate p (BatchRows.banks _) G
            (BinaryRelation.layout (2^h) w) τ (pack f c) x d =
          if Records.target (BinaryRelation.layout (2^h) w) d then 1 else 0 := by
  have : NeZero w := ⟨by omega⟩
  obtain ⟨τ, he, hr⟩ := Rigid.exists_spreading_rigid w (by omega)
  obtain ⟨f, c, henc, hc⟩ := physical hw
  obtain ⟨p, hp⟩ := compact hh
  obtain ⟨ht, _, ha, hk⟩ := Records.alphabet_bounds (by omega : 1 ≤ h) rfl hw hL
  obtain ⟨x, hx⟩ := DirectEvaluation.one_matching (BatchRows.banks _) hp he hr hc ht
    (BinaryRelation.size_lower lo) hi (BinaryRelation.layout _ _) ha hk
  refine ⟨τ, f, c, p, x, henc, by simpa [K] using hp, ?_⟩
  intro T inst G hG hnorm d hd
  exact hx T G hG hnorm d (Records.mem_allowed.mpr hd)

end SuperlinearMcsp.ConcreteProbe
