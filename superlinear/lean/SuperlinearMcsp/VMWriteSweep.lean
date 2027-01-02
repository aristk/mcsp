/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteColumn
import SuperlinearMcsp.VMWritePasses

/-!
# The group sweep pays once per external bit
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} {S : Spec D N M g k base frames W a f w c ro Inv}

def charges (D N g U : ℕ) (f : Control.Format) (w : Wiring) :=
  List.ofFn (fun b : Fin N ↦ columnCharge D g U f w b.val)

theorem countdown_sum (n : ℕ) (h : ℕ → ℕ) :
    ((List.range n).map (fun i ↦ h (n-i-1))).sum = ∑ i : Fin n, h i.val := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Fin.sum_univ_eq_sum_range,
    ← Finset.sum_range_reflect h]
  apply Finset.sum_congr rfl
  intro i _
  rw [show n-i-1=n-1-i by omega]

theorem column_charge (D g U : ℕ) (f : Control.Format) (w : Wiring) (b : ℕ) :
    columnCharge D g U f w b = 15 + 5*2^g + 2^g*((D+1)*U+11*D+97) +
      (U+72) * ∑ i : Fin (2^g), (externalBits w f (i.val+2^g*b)).length := by
  rw [columnCharge,countdown_sum]
  simp only [rowCharge,rowTime,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
  ring

theorem charges_total (D N g U : ℕ) (f : Control.Format) (w : Wiring) :
    (charges D N g U f w).sum + 5 = groupLimit D N g U (externalBitTotal N g f w) := by
  have he : (∑ b : Fin N, ∑ i : Fin (2^g), (externalBits w f (i.val+2^g*b.val)).length) =
      externalBitTotal N g f w := by
    let h := fun i : Fin (N*2^g) ↦ (externalBits w f i.val).length
    have hh := Fintype.sum_equiv (finProdFinEquiv (m := N) (n := 2^g))
      (h ∘ finProdFinEquiv) h (fun _ ↦ rfl)
    rw [Fintype.sum_prod_type] at hh
    rw [externalBitTotal,List.sum_ofFn]
    exact hh
  simp only [charges,List.sum_ofFn,column_charge,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,he,groupLimit]
  ring

theorem group_pass (step : RowStep S U)
    (hstack : localSize a + 3 ≤ half a) (hg : 2^g < 2^a)
    (h : Prefix S 0 s) (hz : Countdown.Value s 9 0) :
    ∃ t, Effect (groupPhase g k base frames W a c) ro s
      (groupLimit D N g U (externalBitTotal N g f w)) (Expr.set t 8 (N*2^g)) 1 ∧ Placed S t := by
  let I := fun i (u : Data a) ↦ Prefix S (2^g*i) u ∧ Countdown.Value u 9 0
  let R (i : ℕ) (u v : Data a) := ∀ hi : i < N,
    Effect (groupColumn D N g k base frames W c ⟨i,hi⟩) ro u
      (columnCharge D g U f w i) v 1
  have h₀ : I 0 s := ⟨by simpa using h,hz⟩
  have hstep : ∀ i < N, ∀ u, I i u → ∃ v, R i u v ∧ I (i+1) v := by
    intro i hi u hu
    obtain ⟨v,hv,hp⟩ := one_column step hstack hg ⟨i,hi⟩ hu.1
    exact ⟨v,fun _ ↦ hv,hp⟩
  obtain ⟨states,hi,hall,hh⟩ := history I R h₀ hstep
  obtain ⟨hf,hz'⟩ := hall N le_rfl
  rw [mul_comm] at hf
  refine ⟨states N,?_,hf.complete hz'⟩
  have hs := S.table_end
  have ht := set_effect ro (states N) (by omega : 8 < localSize a)
    (by omega : N*2^g < 2^a) hstack
  rw [← charges_total]
  refine serial_prefix_effect _ _ _ _ _ _ states _ hi ?_ ?_ ?_
  · simp [charges]
  · intro i hil
    rw [List.getElem_ofFn]
    unfold charges
    rw [List.getElem_ofFn]
    have hiN : i < N := by simpa using hil
    exact hh i hiN hiN
  · rw [List.length_ofFn]
    exact ht

end SuperlinearMcsp.WordBlock.VM.Write
