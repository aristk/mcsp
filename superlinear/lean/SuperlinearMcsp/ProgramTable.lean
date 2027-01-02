/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramShift

/-! # A gate bound for a static finite table indexed by a word -/

namespace SuperlinearMcsp.ProgramTable

open ParityCost ProgramPins ProgramShift ProgramISA
open Research.B2 Research.WireBuild Research.LookupBank Wires
open scoped Classical

private theorem prepares_congr {U V : Type} {P : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (hf : Prepares P Q f cost)
    (he : ∀ u, f u = g u) : Prepares P Q g cost := by
  intro n A j x hx hA
  obtain ⟨B, hAB, hB, hfg⟩ := hf x hx hA
  have hfun : f ∘ x = g ∘ x := by funext u; exact he (x u)
  exact ⟨B, hAB, hB, hfun ▸ hfg⟩

private theorem field_val (b : ℕ) (x : Fin (2 ^ b)) :
    AccessKeys.field b x.val = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

private def highIndex (k : ℕ) (x : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨x.val / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by
    rw [← Nat.pow_succ]
    exact x.isLt)⟩

private def evenIndex (k : ℕ) (x : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * x.val, by
    rw [Nat.pow_succ]
    nlinarith [x.isLt]⟩

private def oddIndex (k : ℕ) (x : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * x.val + 1, by
    rw [Nat.pow_succ]
    nlinarith [x.isLt]⟩

/-- Reading a constant `2^k`-entry table at a `k`-bit address takes at most
`3*w*(2^k-1)` gates when each entry is a `w`-bit word. -/
theorem lookup (k w : ℕ) (table : Fin (2 ^ k) → Fin (2 ^ w)) :
    Prepares (integer (2 ^ k) k) (integer (2 ^ w) w)
      (fun x ↦ table x) (3 * w * (2 ^ k - 1)) := by
  induction k with
  | zero =>
      have hconst : Prepares (integer (2 ^ 0) 0) (integer (2 ^ w) w)
          (fun _ ↦ table ⟨0, by decide⟩) 0 := by
        apply Prepares.fixed
        intro n A x hc hx i
        exact hc ((table ⟨0, by decide⟩).val.testBit i.val)
      have heq : ∀ x : Fin (2 ^ 0), table x = table ⟨0, by decide⟩ := by
        intro x
        have hx0 : x = 0 := by
          apply Fin.ext
          have hx := x.isLt
          norm_num at hx
          omega
        subst x
        rfl
      have h := prepares_congr hconst (by intro x; exact (heq x).symm)
      simpa using h
  | succ k ih =>
      let leftTable : Fin (2 ^ k) → Fin (2 ^ w) := fun x ↦ table (evenIndex k x)
      let rightTable : Fin (2 ^ k) → Fin (2 ^ w) := fun x ↦ table (oddIndex k x)
      have hhigh : Prepares (integer (2 ^ (k + 1)) (k + 1)) (integer (2 ^ k) k)
          (fun x ↦ highIndex k x) 0 := by
        apply Prepares.free
        intro n A x hx
        change ∀ i : Fin k, (fun b ↦ (highIndex k (x b)).val.testBit i.val) ∈ A
        intro i
        have hbit := hx ⟨i.val + 1, by omega⟩
        have he : (fun b ↦ (highIndex k (x b)).val.testBit i.val) =
            (fun b ↦ (x b).val.testBit (i.val + 1)) := by
          funext b
          simp [highIndex, Nat.testBit_div_two]
        rw [he]
        exact hbit
      have hcontrol : Prepares (integer (2 ^ (k + 1)) (k + 1)) (integer 2 1)
          (fun x ↦ AccessKeys.field 1 x.val) 0 := by
        exact ProgramOps.lowBit (a := k + 1) (by omega)
      have hleft : Prepares (integer (2 ^ (k + 1)) (k + 1)) (integer (2 ^ w) w)
          (fun x ↦ leftTable (highIndex k x)) (3 * w * (2 ^ k - 1)) := by
        simpa [Function.comp_def] using hhigh.then_do (ih leftTable)
      have hright : Prepares (integer (2 ^ (k + 1)) (k + 1)) (integer (2 ^ w) w)
          (fun x ↦ rightTable (highIndex k x)) (3 * w * (2 ^ k - 1)) := by
        simpa [Function.comp_def] using hhigh.then_do (ih rightTable)
      have hinputs := hcontrol.both (hleft.both hright)
      have hmux := hinputs.then_do (WordOps.muxWords_prepares w)
      have hsem : ∀ x : Fin (2 ^ (k + 1)),
          AccessKeys.field w
              (if (AccessKeys.field 1 x.val).val.testBit 0 then
                (rightTable (highIndex k x)).val else
                (leftTable (highIndex k x)).val) = table x := by
        intro x
        have hbit : (AccessKeys.field 1 x.val).val.testBit 0 = (x.val % 2 = 1) := by
          change (x.val % 2).testBit 0 = decide (x.val % 2 = 1)
          rw [Nat.testBit_eq_decide_div_mod_eq]
          simp
        by_cases hlow : x.val % 2 = 1
        · have hxval : x.val = 2 * (highIndex k x).val + 1 := by
            have hd := Nat.div_add_mod x.val 2
            change x.val = 2 * (x.val / 2) + 1
            omega
          have hidx : x = oddIndex k (highIndex k x) := by
            apply Fin.ext
            simpa [oddIndex] using hxval
          have hcontrol : (AccessKeys.field 1 x.val).val.testBit 0 = true := by
            rw [hbit, hlow]
            rfl
          rw [hcontrol]
          have hselected : rightTable (highIndex k x) = table x := by
            dsimp [rightTable]
            exact (congrArg table hidx).symm
          simp only [ite_true]
          rw [field_val, hselected]
        · have hmod : x.val % 2 = 0 := by
            have hlt := Nat.mod_lt x.val (by decide : 0 < 2)
            omega
          have hxval : x.val = 2 * (highIndex k x).val := by
            have hd := Nat.div_add_mod x.val 2
            change x.val = 2 * (x.val / 2)
            omega
          have hidx : x = evenIndex k (highIndex k x) := by
            apply Fin.ext
            simpa [evenIndex] using hxval
          have hcontrol : (AccessKeys.field 1 x.val).val.testBit 0 = false := by
            rw [hbit]
            simp [hlow]
          rw [hcontrol]
          have hselected : leftTable (highIndex k x) = table x := by
            dsimp [leftTable]
            exact (congrArg table hidx).symm
          simp
          rw [field_val, hselected]
      have hfinal := prepares_congr hmux hsem
      have hsub : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      have hpow : 2 ^ k = (2 ^ k - 1) + 1 := by
        have hp := Nat.two_pow_pos k
        omega
      have hcost : 3 * w * (2 ^ (k + 1) - 1) =
          3 * w * (2 ^ k - 1) + (3 * w * (2 ^ k - 1)) + 3 * w := by
        have hmul : 3 * w * 2 ^ k = 3 * w * (2 ^ k - 1) + 3 * w := by
          calc
            3 * w * 2 ^ k = 3 * w * ((2 ^ k - 1) + 1) :=
              congrArg (fun t ↦ 3 * w * t) hpow
            _ = 3 * w * (2 ^ k - 1) + 3 * w * 1 := Nat.mul_add _ _ _
            _ = 3 * w * (2 ^ k - 1) + 3 * w := by simp
        calc
          3 * w * (2 ^ (k + 1) - 1) = 3 * w * ((2 ^ k - 1) + 2 ^ k) := by rw [hsub]
          _ = 3 * w * (2 ^ k - 1) + 3 * w * 2 ^ k := Nat.mul_add _ _ _
          _ = 3 * w * (2 ^ k - 1) + (3 * w * (2 ^ k - 1) + 3 * w) := by rw [hmul]
          _ = 3 * w * (2 ^ k - 1) + 3 * w * (2 ^ k - 1) + 3 * w := by omega
      rw [hcost]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinal

end SuperlinearMcsp.ProgramTable
