/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CodeEncoder
import SuperlinearMcsp.ShortCompiler

/-! # The recursive code supplies the short-compiler encoder interface -/

namespace SuperlinearMcsp.CodeShortCompiler

open SuperlinearMcsp.CodeEncoder SuperlinearMcsp.CodeRecursive

lemma zmod2_add_eq_zero_iff_eq (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod_two_eq_zero_or_one a with ha | ha
  · rcases zmod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
  · rcases zmod_two_eq_zero_or_one b with hb | hb
    · simp [ha, hb]
    · subst a
      subst b
      constructor
      · intro _
        rfl
      · intro _
        calc
          (1 : ZMod 2) + 1 = 2 := one_add_one_eq_two
          _ = 0 := ZMod.natCast_self 2

lemma zmod2_add_ne_zero_iff_ne (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b := by
  simp only [ne_eq, zmod2_add_eq_zero_iff_eq]

theorem encoders : SuperlinearMcsp.ShortCompiler.Encoders 65568 0 := by
  intro w hw
  obtain ⟨vectorCode, hlin, hmin, hsc⟩ := exists_linear_encoder w
  let flatten : Fin 8 × Fin w ≃ Fin (8 * w) := finProdFinEquiv
  let code : SuperlinearMcsp.Disagreements.Code
      (SuperlinearMcsp.Disagreements.Binary (Fin w)) (Fin w) :=
    fun x r i => vectorCode x (flatten (r, i))
  have hencoder : SuperlinearMcsp.Wires.Encoder code (65568 * w) := by
    have h := hsc.reindex_out flatten
    change DenseMcsp.SC
      (fun x (p : Fin 8 × Fin w) => code x p.1 p.2) (65568 * w)
    simpa [code, flatten, SuperlinearMcsp.Wires.Encoder] using h
  have hseparates : SuperlinearMcsp.Disagreements.Separates code := by
    intro u v huv
    have hsum : u + v ≠ 0 := by
      intro hz
      apply huv
      funext i
      exact (zmod2_add_eq_zero_iff_eq (u i) (v i)).mp (congrFun hz i)
    have hweight : weight (vectorCode (u + v)) =
        ∑ r : Fin 8, SuperlinearMcsp.Disagreements.dist
          (fun i : Fin w => code u r i) (fun i : Fin w => code v r i) := by
      calc
        weight (vectorCode (u + v)) =
            ∑ p : Fin 8 × Fin w,
              if vectorCode (u + v) (flatten p) ≠ 0 then 1 else 0 := by
                unfold weight
                exact (Equiv.sum_comp flatten
                  (fun j => if vectorCode (u + v) j ≠ 0 then 1 else 0)).symm
        _ = ∑ r : Fin 8, ∑ i : Fin w,
              if vectorCode (u + v) (flatten (r, i)) ≠ 0 then 1 else 0 :=
                Fintype.sum_prod_type _
        _ = ∑ r : Fin 8, SuperlinearMcsp.Disagreements.dist
              (fun i : Fin w => code u r i) (fun i : Fin w => code v r i) := by
                rw [hlin]
                simp only [code, flatten, Pi.add_apply]
                apply Finset.sum_congr rfl
                intro r hr
                apply Finset.sum_congr rfl
                intro i hi
                simp [SuperlinearMcsp.Disagreements.bit, zmod2_add_ne_zero_iff_ne]
    have hmin' := hmin (u + v) hsum
    calc
      Fintype.card (Fin w) = w := Fintype.card_fin w
      _ ≤ 4096 * weight (vectorCode (u + v)) := hmin'
      _ = 2 ^ 12 * ∑ r : Fin 8,
            SuperlinearMcsp.Disagreements.dist
              (fun i : Fin w => code u r i) (fun i : Fin w => code v r i) := by
              rw [hweight]
              norm_num
  exact ⟨code, hseparates, hencoder⟩

end SuperlinearMcsp.CodeShortCompiler
