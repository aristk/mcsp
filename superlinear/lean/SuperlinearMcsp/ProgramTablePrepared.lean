/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramTable

/-! # Selecting among a fixed family of prepared word operations -/

namespace SuperlinearMcsp.ProgramTable

open ParityCost ProgramOps
open Research.B2 Research.WireBuild Research.LookupBank Wires
open scoped Classical

private theorem prepares_congr {U V : Type} {P : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (hf : Prepares P Q f cost)
    (he : ∀ u, f u = g u) : Prepares P Q g cost := by
  intro n A j x hx hA
  obtain ⟨B, hAB, hB, hfg⟩ := hf x hx hA
  have hfun : f ∘ x = g ∘ x := by funext u; exact he (x u)
  exact ⟨B, hAB, hB, hfun ▸ hfg⟩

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

private theorem field_val (w : ℕ) (x : Fin (2 ^ w)) :
    AccessKeys.field w x.val = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

/-- If each entry is itself prepared at cost `d`, an indexed family of `2^k`
operations can be selected at total cost `2^k*d + 3*w*(2^k-1)`. -/
theorem lookupPrepared {U : Type} (P : Ports U) (k w d : ℕ)
    (table : Fin (2 ^ k) → U → Fin (2 ^ w))
    (hentry : ∀ i, Prepares P (integer (2 ^ w) w) (table i) d) :
    Prepares (P.pair (integer (2 ^ k) k)) (integer (2 ^ w) w)
      (fun z ↦ table z.2 z.1) (2 ^ k * d + 3 * w * (2 ^ k - 1)) := by
  induction k with
  | zero =>
      have hproj : Prepares (P.pair (integer (2 ^ 0) 0)) P Prod.fst 0 :=
        Prepares.free (fun hx ↦ hx.1)
      have hbase := hproj.then_do (hentry ⟨0, by decide⟩)
      have heq : ∀ z : U × Fin (2 ^ 0), table ⟨0, by decide⟩ z.1 = table z.2 z.1 := by
        intro z
        have hz : z.2 = 0 := by
          apply Fin.ext
          have hlt := z.2.isLt
          norm_num at hlt
          omega
        rw [hz]
        rfl
      have hfinal := prepares_congr hbase (by intro z; exact heq z)
      simpa using hfinal
  | succ k ih =>
      let leftTable : Fin (2 ^ k) → U → Fin (2 ^ w) :=
        fun i u ↦ table (evenIndex k i) u
      let rightTable : Fin (2 ^ k) → U → Fin (2 ^ w) :=
        fun i u ↦ table (oddIndex k i) u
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
      have hhigh' : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1)))
          (P.pair (integer (2 ^ k) k))
          (fun z ↦ (z.1, highIndex k z.2)) 0 := by
        apply Prepares.free
        intro n A z hz
        change P.live A (fun b ↦ (z b).1) ∧
          (integer (2 ^ (k + 1)) (k + 1)).live A (fun b ↦ (z b).2) at hz
        refine ⟨hz.1, ?_⟩
        change ∀ i : Fin k, (fun b ↦ (highIndex k (z b).2).val.testBit i.val) ∈ A
        intro i
        have hbit := hz.2 ⟨i.val + 1, by omega⟩
        have he : (fun b ↦ (highIndex k (z b).2).val.testBit i.val) =
            (fun b ↦ (z b).2.val.testBit (i.val + 1)) := by
          funext b
          simp [highIndex, Nat.testBit_div_two]
        rw [he]
        exact hbit
      have hpc : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1)))
          (integer (2 ^ (k + 1)) (k + 1)) (fun z ↦ z.2) 0 :=
        Prepares.free (fun hz ↦ hz.2)
      have hcontrol := hpc.then_do (ProgramOps.lowBit (a := k + 1) (by omega))
      have hleft : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1)))
          (integer (2 ^ w) w) (fun z ↦ leftTable (highIndex k z.2) z.1)
          (2 ^ k * d + 3 * w * (2 ^ k - 1)) := by
        have h := hhigh'.then_do (ih leftTable (fun i ↦ hentry (evenIndex k i)))
        simpa [Function.comp_def, leftTable, Nat.zero_add] using h
      have hright : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1)))
          (integer (2 ^ w) w) (fun z ↦ rightTable (highIndex k z.2) z.1)
          (2 ^ k * d + 3 * w * (2 ^ k - 1)) := by
        have h := hhigh'.then_do (ih rightTable (fun i ↦ hentry (oddIndex k i)))
        simpa [Function.comp_def, rightTable, Nat.zero_add] using h
      have hinputs := hcontrol.both (hleft.both hright)
      have hmux := hinputs.then_do (WordOps.muxWords_prepares w)
      have hsem : ∀ z : U × Fin (2 ^ (k + 1)),
          AccessKeys.field w
              (if (AccessKeys.field 1 z.2.val).val.testBit 0 then
                (rightTable (highIndex k z.2) z.1).val else
                (leftTable (highIndex k z.2) z.1).val) = table z.2 z.1 := by
        intro z
        have hbit : (AccessKeys.field 1 z.2.val).val.testBit 0 = (z.2.val % 2 = 1) := by
          change (z.2.val % 2).testBit 0 = decide (z.2.val % 2 = 1)
          rw [Nat.testBit_eq_decide_div_mod_eq]
          simp
        by_cases hlow : z.2.val % 2 = 1
        · have hxval : z.2.val = 2 * (highIndex k z.2).val + 1 := by
            have hd := Nat.div_add_mod z.2.val 2
            change z.2.val = 2 * (z.2.val / 2) + 1
            omega
          have hidx : z.2 = oddIndex k (highIndex k z.2) := by
            apply Fin.ext
            simpa [oddIndex] using hxval
          have hcontrol : (AccessKeys.field 1 z.2.val).val.testBit 0 = true := by
            rw [hbit, hlow]
            rfl
          rw [hcontrol]
          have hselected : rightTable (highIndex k z.2) z.1 = table z.2 z.1 := by
            dsimp [rightTable]
            exact congrArg (fun i ↦ table i z.1) hidx |>.symm
          simp only [ite_true]
          rw [field_val, hselected]
        · have hmod : z.2.val % 2 = 0 := by
            have hlt := Nat.mod_lt z.2.val (by decide : 0 < 2)
            omega
          have hxval : z.2.val = 2 * (highIndex k z.2).val := by
            have hd := Nat.div_add_mod z.2.val 2
            change z.2.val = 2 * (z.2.val / 2)
            omega
          have hidx : z.2 = evenIndex k (highIndex k z.2) := by
            apply Fin.ext
            simpa [evenIndex] using hxval
          have hcontrol : (AccessKeys.field 1 z.2.val).val.testBit 0 = false := by
            rw [hbit]
            simp [hlow]
          rw [hcontrol]
          have hselected : leftTable (highIndex k z.2) z.1 = table z.2 z.1 := by
            dsimp [leftTable]
            exact congrArg (fun i ↦ table i z.1) hidx |>.symm
          simp
          rw [field_val, hselected]
      have hfinal := prepares_congr hmux hsem
      have hsub : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      have hpow : 2 ^ k = (2 ^ k - 1) + 1 := by
        have hp := Nat.two_pow_pos k
        omega
      have hcost : 2 ^ (k + 1) * d + 3 * w * (2 ^ (k + 1) - 1) =
          (2 ^ k * d + 3 * w * (2 ^ k - 1)) +
          (2 ^ k * d + 3 * w * (2 ^ k - 1)) + 3 * w := by
        have hmul : 3 * w * 2 ^ k = 3 * w * (2 ^ k - 1) + 3 * w := by
          calc
            3 * w * 2 ^ k = 3 * w * ((2 ^ k - 1) + 1) :=
              congrArg (fun t ↦ 3 * w * t) hpow
            _ = 3 * w * (2 ^ k - 1) + 3 * w * 1 := Nat.mul_add _ _ _
            _ = 3 * w * (2 ^ k - 1) + 3 * w := by simp
        calc
          2 ^ (k + 1) * d + 3 * w * (2 ^ (k + 1) - 1) =
              2 * (2 ^ k * d) + 3 * w * ((2 ^ k - 1) + 2 ^ k) := by
            rw [hsub, Nat.pow_succ]
            ring
          _ = 2 ^ k * d + 2 ^ k * d +
              (3 * w * (2 ^ k - 1) + 3 * w * 2 ^ k) := by
                rw [Nat.mul_add]
                ring
          _ = (2 ^ k * d + 3 * w * (2 ^ k - 1)) +
              (2 ^ k * d + 3 * w * (2 ^ k - 1)) + 3 * w := by
                rw [hmul]
                omega
      rw [hcost]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinal

/-- General form of `lookupPrepared`: the output type only needs a prepared
two-way mux. -/
theorem lookupPreparedGeneral {U V : Type} (P : Ports U) (Q : Ports V)
    (k d cmux : ℕ) (table : Fin (2 ^ k) → U → V)
    (hentry : ∀ i, Prepares P Q (table i) d)
    (hmux : Prepares ((integer 2 1).pair (Q.pair Q)) Q
      (fun z ↦ if z.1.val.testBit 0 then z.2.2 else z.2.1) cmux) :
    Prepares (P.pair (integer (2 ^ k) k)) Q
      (fun z ↦ table z.2 z.1) (2 ^ k * d + cmux * (2 ^ k - 1)) := by
  induction k with
  | zero =>
      have hproj : Prepares (P.pair (integer (2 ^ 0) 0)) P Prod.fst 0 :=
        Prepares.free (fun hx ↦ hx.1)
      have hbase := hproj.then_do (hentry ⟨0, by decide⟩)
      have heq : ∀ z : U × Fin (2 ^ 0), table ⟨0, by decide⟩ z.1 = table z.2 z.1 := by
        intro z
        have hz : z.2 = 0 := by
          apply Fin.ext
          have hlt := z.2.isLt
          norm_num at hlt
          omega
        rw [hz]
        rfl
      have hfinal := prepares_congr hbase (by intro z; exact heq z)
      simpa using hfinal
  | succ k ih =>
      let leftTable : Fin (2 ^ k) → U → V := fun i u ↦ table (evenIndex k i) u
      let rightTable : Fin (2 ^ k) → U → V := fun i u ↦ table (oddIndex k i) u
      have hhigh' : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1)))
          (P.pair (integer (2 ^ k) k))
          (fun z ↦ (z.1, highIndex k z.2)) 0 := by
        apply Prepares.free
        intro n A z hz
        change P.live A (fun b ↦ (z b).1) ∧
          (integer (2 ^ (k + 1)) (k + 1)).live A (fun b ↦ (z b).2) at hz
        refine ⟨hz.1, ?_⟩
        change ∀ i : Fin k, (fun b ↦ (highIndex k (z b).2).val.testBit i.val) ∈ A
        intro i
        have hbit := hz.2 ⟨i.val + 1, by omega⟩
        have he : (fun b ↦ (highIndex k (z b).2).val.testBit i.val) =
            (fun b ↦ (z b).2.val.testBit (i.val + 1)) := by
          funext b
          simp [highIndex, Nat.testBit_div_two]
        rw [he]
        exact hbit
      have hpc : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1)))
          (integer (2 ^ (k + 1)) (k + 1)) (fun z ↦ z.2) 0 :=
        Prepares.free (fun hz ↦ hz.2)
      have hcontrol := hpc.then_do (ProgramOps.lowBit (a := k + 1) (by omega))
      have hleft : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1))) Q
          (fun z ↦ leftTable (highIndex k z.2) z.1)
          (2 ^ k * d + cmux * (2 ^ k - 1)) := by
        have h := hhigh'.then_do (ih leftTable (fun i ↦ hentry (evenIndex k i)))
        simpa [Function.comp_def, leftTable, Nat.zero_add] using h
      have hright : Prepares (P.pair (integer (2 ^ (k + 1)) (k + 1))) Q
          (fun z ↦ rightTable (highIndex k z.2) z.1)
          (2 ^ k * d + cmux * (2 ^ k - 1)) := by
        have h := hhigh'.then_do (ih rightTable (fun i ↦ hentry (oddIndex k i)))
        simpa [Function.comp_def, rightTable, Nat.zero_add] using h
      have hinputs := hcontrol.both (hleft.both hright)
      have hmuxed := hinputs.then_do hmux
      have hsem : ∀ z : U × Fin (2 ^ (k + 1)),
          (if (AccessKeys.field 1 z.2.val).val.testBit 0 then
            rightTable (highIndex k z.2) z.1 else
            leftTable (highIndex k z.2) z.1) = table z.2 z.1 := by
        intro z
        have hbit : (AccessKeys.field 1 z.2.val).val.testBit 0 = (z.2.val % 2 = 1) := by
          change (z.2.val % 2).testBit 0 = decide (z.2.val % 2 = 1)
          rw [Nat.testBit_eq_decide_div_mod_eq]
          simp
        by_cases hlow : z.2.val % 2 = 1
        · have hxval : z.2.val = 2 * (highIndex k z.2).val + 1 := by
            have hd := Nat.div_add_mod z.2.val 2
            change z.2.val = 2 * (z.2.val / 2) + 1
            omega
          have hidx : z.2 = oddIndex k (highIndex k z.2) := by
            apply Fin.ext
            simpa [oddIndex] using hxval
          have hcontrol : (AccessKeys.field 1 z.2.val).val.testBit 0 = true := by
            rw [hbit, hlow]
            rfl
          rw [hcontrol]
          simp only [ite_true]
          exact congrArg (fun i ↦ table i z.1) hidx |>.symm
        · have hmod : z.2.val % 2 = 0 := by
            have hlt := Nat.mod_lt z.2.val (by decide : 0 < 2)
            omega
          have hxval : z.2.val = 2 * (highIndex k z.2).val := by
            have hd := Nat.div_add_mod z.2.val 2
            change z.2.val = 2 * (z.2.val / 2)
            omega
          have hidx : z.2 = evenIndex k (highIndex k z.2) := by
            apply Fin.ext
            simpa [evenIndex] using hxval
          have hcontrol : (AccessKeys.field 1 z.2.val).val.testBit 0 = false := by
            rw [hbit]
            simp [hlow]
          rw [hcontrol]
          simp
          exact congrArg (fun i ↦ table i z.1) hidx |>.symm
      have hfinal := prepares_congr hmuxed hsem
      have hsub : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      have hpow : 2 ^ k = (2 ^ k - 1) + 1 := by
        have hp := Nat.two_pow_pos k
        omega
      have hcost : 2 ^ (k + 1) * d + cmux * (2 ^ (k + 1) - 1) =
          (2 ^ k * d + cmux * (2 ^ k - 1)) +
          (2 ^ k * d + cmux * (2 ^ k - 1)) + cmux := by
        have hmul : cmux * 2 ^ k = cmux * (2 ^ k - 1) + cmux := by
          calc
            cmux * 2 ^ k = cmux * ((2 ^ k - 1) + 1) :=
              congrArg (fun t ↦ cmux * t) hpow
            _ = cmux * (2 ^ k - 1) + cmux * 1 := Nat.mul_add _ _ _
            _ = cmux * (2 ^ k - 1) + cmux := by simp
        calc
          2 ^ (k + 1) * d + cmux * (2 ^ (k + 1) - 1) =
              2 * (2 ^ k * d) + cmux * ((2 ^ k - 1) + 2 ^ k) := by
            rw [hsub, Nat.pow_succ]
            ring
          _ = 2 ^ k * d + 2 ^ k * d +
              (cmux * (2 ^ k - 1) + cmux * 2 ^ k) := by
            rw [Nat.mul_add]
            ring
          _ = (2 ^ k * d + cmux * (2 ^ k - 1)) +
              (2 ^ k * d + cmux * (2 ^ k - 1)) + cmux := by
            rw [hmul]
            omega
      rw [hcost]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinal

end SuperlinearMcsp.ProgramTable
