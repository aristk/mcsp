/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FewCircuit

/-!
# Few erroneous records for the ordinary circuit model

One set of prescribed lists works for the concrete Boolean circuit and
for the exact weighted identity over every field. The latter can use
weights that depend on the field. The hypotheses on the encoder and
permutations are deliberately separate from the relation instance.
-/

noncomputable section

namespace SuperlinearMcsp.RecordPins

open Research.B2 Splice Records Wires Disagreements
open scoped Classical

variable {h w : ℕ}

abbrev maps (h w : ℕ) := BinaryRelation.layout (2^h) w

def SmallErrors (seed : Cube (Pos h w)) (q : Prescribed (Pos h w))
    (L : Finset (Binary (Fin w))) (G : Circuit (count h w)) :=
  ∀ d : Data h w, (∀ i, split (maps h w) d.1.data.1 i ∈ L) →
    let E := failures (maps h w) (fill d.1 seed d.2) (aux q d.2)
    (E = ∅ → G.eval (packing h w d) = true) ∧
    (G.eval (packing h w d) = true → 2^20 * E.card ≤ 2^h)

set_option exponentiation.threshold 300

theorem few {τ : Fin 48 → Equiv.Perm (Fin w)} {code : Code (Binary (Fin w)) (Fin w)}
    {C : ℕ} (he : Flow.Spreads τ) (hr : Rigid τ) (hs : Separates code)
    (hc : Encoder code (C*w)) (hh : 1 ≤ h) (hw : 2^267*h ≤ w)
    {R : Circuit (2^h*w + 2^h*w)} (hR : Claims.Admits (2^h) w R)
    {L : Finset (Binary (Fin w))} (hL : L.card ≤ 2^(5*h)) :
    ∃ (seed : Cube (Pos h w)) (q : Prescribed (Pos h w)) (G : Circuit (count h w)),
      G.cost ≤ 730 * (2*C+7) * (R.cost + 2^h*w) ∧
      SmallErrors seed q L G ∧
      ∀ (T : Type*) [CommRing T] (F : Pair (Pos h w) → T),
        Supported (BinaryRelation.pairs R) F → Normalized (maps h w) F →
          ∀ d : Input (Pos h w) (Key h), (∀ i, split (maps h w) d.data.1 i ∈ L) →
            sumTest F (maps h w) (labels h w (by omega)) τ code seed q d =
              if target (maps h w) d then 1 else 0 := by
  let : NeZero w := ⟨by omega⟩
  have hw' : h ≤ w := by omega
  have hpos : 1 ≤ 2^h*w := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨ht,_,ha,hk⟩ := alphabet_bounds hh rfl hw hL
  have hcontains := BinaryRelation.contains hR
  obtain ⟨seed,q,hq⟩ := sound (rounds _) he hr hs ht (BinaryRelation.size_lower hcontains)
    (BinaryRelation.size_upper hR) (maps h w) (labels h w hw') ha hk
  obtain ⟨G,hg,hcheck⟩ := circuit hc hw' τ R seed q
  refine ⟨seed,q,G,hg.trans (queryBudget_le le_rfl hpos),?_,?_⟩
  · intro d hd
    constructor
    · intro he'
      exact (hcheck d).mpr ((failures_empty.mp he').accepts hcontains)
    · intro he'
      simp only [failures_card]
      have h := hq _ _ rfl rfl (mem_allowed.mpr hd) ((hcheck d).mp he')
      rwa [Fintype.card_fin] at h
  · intro T inst F hf hn d hd
    apply exact_at seed q d hf hn
    intro w' ha'
    exact hq _ _ rfl rfl (mem_allowed.mpr hd) ha'

end SuperlinearMcsp.RecordPins
