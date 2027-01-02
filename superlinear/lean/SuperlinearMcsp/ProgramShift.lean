/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ProgramOps
import SuperlinearMcsp.ShiftPrepares

/-! # Low-field projections for bounded word shifts -/

namespace SuperlinearMcsp.ProgramShift

open ParityCost
open Research.B2
open Research.WireBuild Research.LookupBank Wires
open WordOps
open scoped Classical

private def andFold : (n : ℕ) → (Fin n → ZMod 2) → ZMod 2
  | 0, _ => 1
  | n + 1, x => x 0 * andFold n (fun i ↦ x i.succ)

private theorem zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  by_cases hz : x.val = 0
  · left
    exact ZMod.val_injective 2 hz
  · right
    apply ZMod.val_injective 2
    have hlt := x.val_lt
    have h1 : (1 : ZMod 2).val = 1 := by decide
    omega

private theorem andFold_one_iff (n : ℕ) (x : Fin n → ZMod 2) :
    andFold n x = 1 ↔ ∀ i, x i = 1 := by
  induction n with
  | zero => simp [andFold]
  | succ n ih =>
      rw [andFold, Fin.forall_fin_succ]
      constructor
      · intro h
        have hzero := zmod2_zero_or_one (x 0)
        rcases hzero with hz | hz
        · rw [hz] at h
          simp at h
        · have htail : andFold n (fun i ↦ x i.succ) = 1 := by
            simpa [hz] using h
          exact ⟨hz, (ih (fun i ↦ x i.succ)).mp htail⟩
      · rintro ⟨h0, htail⟩
        rw [h0, (ih (fun i ↦ x i.succ)).mpr htail]
        norm_num

/-- A linear-size circuit for the AND of a bundle of bits. -/
theorem andFold_sc (n : ℕ) :
    DenseMcsp.SC (fun x : Fin n → ZMod 2 ↦ fun _ : Fin 1 ↦ andFold n x) n := by
  induction n with
  | zero =>
      simpa [andFold] using
        (constantSC (fun _ : Fin 1 ↦ (1 : ZMod 2)))
  | succ n ih =>
      have hfirst : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 ↦ fun _ : Fin 1 ↦ x 0) 0 :=
        DenseMcsp.SC.wire (fun _ : Fin 1 ↦ (0 : Fin (n + 1)))
      have htail := ih.reindex_in (fun i : Fin n ↦ i.succ)
      have hpair := hfirst.pair htail
      have hgate := hpair.comp (DenseMcsp.SC.and_layer (I := Fin 1))
      have heq :
          (fun x : Fin (n + 1) → ZMod 2 ↦
            (fun z : (Fin 1 ⊕ Fin 1) → ZMod 2 ↦
              fun i : Fin 1 ↦ z (Sum.inl i) * z (Sum.inr i))
              (Sum.elim (fun _ : Fin 1 ↦ x 0)
                (fun _ : Fin 1 ↦ andFold n (fun j ↦ x j.succ)))) =
          (fun x ↦ fun _ : Fin 1 ↦ andFold (n + 1) x) := by
        funext x i
        fin_cases i
        rfl
      simpa [Nat.add_comm] using DenseMcsp.SC.congr hgate heq

private def highIndex (a h : ℕ) (hh : h ≤ a) : Fin (a - h) → Fin a :=
  fun i ↦ ⟨h + i.val, by omega⟩

/-- The high-field-zero predicate on a bit bundle. -/
private def highZeroBits (a h : ℕ) (hh : h ≤ a) (x : Fin a → ZMod 2) :
    Fin 1 → ZMod 2 := fun _ ↦
      andFold (a - h) (fun i ↦ 1 + x (highIndex a h hh i))

private def highZeroWord (a h : ℕ) (hh : h ≤ a) (x : Fin (2 ^ a)) : Fin 2 :=
  AccessKeys.field 1
    ((bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0)).toNat)

private theorem prepares_congr {U V : Type} {P : Ports U} {Q : Ports V}
    {f g : U → V} {cost : ℕ} (hf : Prepares P Q f cost)
    (he : ∀ u, f u = g u) : Prepares P Q g cost := by
  intro n A j x hx hA
  obtain ⟨B, hAB, hB, hfg⟩ := hf x hx hA
  have hfun : f ∘ x = g ∘ x := by funext u; exact he (x u)
  exact ⟨B, hAB, hB, hfun ▸ hfg⟩

private theorem highZeroBits_one_iff (a h : ℕ) (hh : h ≤ a) (x : Fin (2 ^ a)) :
    highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0 = 1 ↔
      ∀ i : Fin (a - h), x.val.testBit (h + i.val) = false := by
  unfold highZeroBits
  rw [andFold_one_iff]
  constructor
  · intro hz i
    cases hb : x.val.testBit (h + i.val)
    · rfl
    · have hbad := hz i
      simp [highIndex, hb, Research.WireBuild.val] at hbad
  · intro hz i
    have hi : x.val.testBit (h + i.val) = false := hz i
    simp [Research.WireBuild.val, highIndex, hi]

private theorem bit_eq_true_iff_one (z : ZMod 2) : bit z = true ↔ z = 1 := by
  rcases zmod2_zero_or_one z with hz | hz
  · subst z
    simp [Research.WireBuild.bit]
  · subst z
    simp [Research.WireBuild.bit]

/-- Detecting that all bits above h are zero costs at most twice their count. -/
theorem highZeroBits_sc (a h : ℕ) (hh : h ≤ a) :
    DenseMcsp.SC (highZeroBits a h hh) (2 * (a - h)) := by
  let m := a - h
  have hslice : DenseMcsp.SC
      (fun x : Fin a → ZMod 2 ↦ fun i : Fin m ↦ x (highIndex a h hh i)) 0 :=
    DenseMcsp.SC.wire (highIndex a h hh)
  have hone : DenseMcsp.SC (fun _ : Fin a → ZMod 2 ↦ fun _ : Fin m ↦ (1 : ZMod 2)) 0 :=
    constantSC (fun _ : Fin m ↦ (1 : ZMod 2))
  have hneg : DenseMcsp.SC
      (fun x : Fin a → ZMod 2 ↦ fun i : Fin m ↦ 1 + x (highIndex a h hh i)) m := by
    have hcirc := (hslice.pair hone).comp (DenseMcsp.SC.xor_layer (I := Fin m))
    have heq :
        (fun x : Fin a → ZMod 2 ↦
          (fun z : (Fin m ⊕ Fin m) → ZMod 2 ↦ fun i ↦ z (Sum.inl i) + z (Sum.inr i))
            (Sum.elim (fun i ↦ x (highIndex a h hh i)) (fun _ ↦ 1))) =
          (fun x ↦ fun i : Fin m ↦ 1 + x (highIndex a h hh i)) := by
      funext x i
      simp [add_comm]
    simpa [Fintype.card_fin] using DenseMcsp.SC.congr hcirc heq
  have hAnd := andFold_sc m
  have hcirc := hneg.comp hAnd
  have heq :
      (fun x : Fin a → ZMod 2 ↦
        (fun z : Fin m → ZMod 2 ↦ fun _ : Fin 1 ↦ andFold m z)
          (fun i ↦ 1 + x (highIndex a h hh i))) = highZeroBits a h hh := by
    funext x i
    rfl
  simpa [m, Nat.two_mul] using DenseMcsp.SC.congr hcirc heq

private theorem prepares_of_bitCircuit {a b cost : ℕ}
    (F : (Fin a → ZMod 2) → Fin b → ZMod 2)
    (g : Fin (2 ^ a) → Fin (2 ^ b))
    (hc : DenseMcsp.SC F cost)
    (hs : ∀ (x : Fin (2 ^ a)) (i : Fin b),
      bit (F (fun j ↦ val (x.val.testBit j.val)) i) = (g x).val.testBit i.val) :
    Prepares (integer (2 ^ a) a) (integer (2 ^ b) b) g cost := by
  intro n A j x hx hA
  let input : Bits n → Fin a → ZMod 2 := fun u i ↦ val ((x u).val.testBit i.val)
  let output : Bits n → Fin b → ZMod 2 := fun u ↦ F (input u)
  have hready : Ready A input := by
    intro i
    change (fun u ↦ bit (val ((x u).val.testBit i.val))) ∈ A
    simpa [Research.WireBuild.right] using hx i
  have hcost : Wires.Cost A output cost := hready.compute hc
  let B := Set.range (Wires.encoded output) ∪ A
  refine ⟨B, Set.subset_union_right, hcost A j (Set.Subset.refl _) hA, ?_⟩
  intro i
  have hbits : Wires.encoded output i = fun u ↦ (g (x u)).val.testBit i.val := by
    funext u
    simp only [Wires.encoded, output, input]
    exact hs (x u) i
  change (fun u ↦ (g (x u)).val.testBit i.val) ∈ B
  rw [← hbits]
  exact Or.inl ⟨i, rfl⟩

private theorem noBits_lt_pow (n x : ℕ) (hx : x < 2 ^ n)
    (hbits : ∀ i, i < n → x.testBit i = false) : x = 0 := by
  induction n generalizing x with
  | zero =>
      have : x < 1 := by simpa using hx
      omega
  | succ n ih =>
      have htop := hbits n (by omega)
      have hq : x / 2 ^ n < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).2 (by
          simpa [pow_succ, Nat.mul_comm] using hx)
      have hq0 : x / 2 ^ n = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at htop
        have hne : x / 2 ^ n % 2 ≠ 1 := by simpa using htop
        have hmodEq : x / 2 ^ n % 2 = x / 2 ^ n := Nat.mod_eq_of_lt hq
        rw [hmodEq] at hne
        omega
      have hx' : x < 2 ^ n :=
        (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).1 hq0
      exact ih x hx' (fun i hi ↦ hbits i (by omega))

private theorem highBitsZero_iff_lt (a h : ℕ) (hh : h ≤ a) (x : Fin (2 ^ a)) :
    (∀ i : Fin (a - h), x.val.testBit (h + i.val) = false) ↔ x.val < 2 ^ h := by
  let q := x.val / 2 ^ h
  have hp : 2 ^ a = 2 ^ (a - h) * 2 ^ h := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hqbound : q < 2 ^ (a - h) := by
    dsimp [q]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).2
    simpa [hp, Nat.mul_comm] using x.isLt
  have hbit (i : Fin (a - h)) : q.testBit i.val = x.val.testBit (h + i.val) := by
    dsimp [q]
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hqzero : q = 0 ↔ ∀ i : Fin (a - h), q.testBit i.val = false := by
    constructor
    · intro hz i
      rw [hz]
      simp
    · intro hz
      apply noBits_lt_pow (a - h) q hqbound
      intro i hi
      exact hz ⟨i, hi⟩
  have hbits :
      (∀ i : Fin (a - h), x.val.testBit (h + i.val) = false) ↔ q = 0 := by
    constructor
    · intro hz
      apply hqzero.mpr
      intro i
      rw [hbit]
      exact hz i
    · intro hz i
      rw [← hbit, hz]
      simp
  exact hbits.trans (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos h))

private theorem highZeroWord_testBit (a h : ℕ) (hh : h ≤ a) (x : Fin (2 ^ a)) :
    (highZeroWord a h hh x).val.testBit 0 = decide (x.val < 2 ^ h) := by
  have hfield : (highZeroWord a h hh x).val.testBit 0 =
      bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0) := by
    cases hb : bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0) <;>
      simp [highZeroWord, AccessKeys.field, hb]
  rw [hfield]
  cases hb : bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0)
  · have hnot : ¬ x.val < 2 ^ h := by
      intro hlt
      have hbits := (highBitsZero_iff_lt a h hh x).2 hlt
      have hOne := (highZeroBits_one_iff a h hh x).2 hbits
      have hone := (bit_eq_true_iff_one _).2 hOne
      simp [hb] at hone
    simp [hnot]
  · have hlt : x.val < 2 ^ h := by
      apply (highBitsZero_iff_lt a h hh x).1
      exact (highZeroBits_one_iff a h hh x).1
        ((bit_eq_true_iff_one _).1 hb)
    simp [hlt]

/-- Expose the high-zero reduction as one prepared Boolean word. -/
theorem highZero_word_prepares (a h : ℕ) (hh : h ≤ a) :
    Prepares (integer (2 ^ a) a) (integer 2 1)
      (fun (x : Fin (2 ^ a)) ↦ AccessKeys.field 1
        ((bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0)).toNat))
      (2 * (a - h)) := by
  have hs : ∀ (x : Fin (2 ^ a)) (i : Fin 1),
      bit (highZeroBits a h hh (fun j ↦ val (x.val.testBit j.val)) i) =
        (AccessKeys.field 1
          ((bit (highZeroBits a h hh (fun j ↦ val (x.val.testBit j.val)) 0)).toNat)).val.testBit
          i.val := by
    intro x i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    let z := highZeroBits a h hh (fun j ↦ val (x.val.testBit j.val)) 0
    have hor : z = 0 ∨ z = 1 := by
      by_cases hz : z.val = 0
      · left
        exact ZMod.val_injective 2 hz
      · right
        apply ZMod.val_injective 2
        have hlt := z.val_lt
        have h1 : (1 : ZMod 2).val = 1 := by decide
        omega
    have hprop : bit z = (AccessKeys.field 1 (bit z).toNat).val.testBit 0 := by
      rcases hor with hz | hz
      · rw [hz]
        simp [AccessKeys.field, Research.WireBuild.bit]
      · rw [hz]
        simp [AccessKeys.field, Research.WireBuild.bit]
    simpa [z] using hprop
  exact prepares_of_bitCircuit (highZeroBits a h hh)
    (fun (x : Fin (2 ^ a)) ↦ AccessKeys.field 1
      ((bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0)).toNat))
    (highZeroBits_sc a h hh) hs

/-- A word-zero flag costs at most two gates per input bit. -/
theorem zeroFlag_prepares (a : ℕ) :
    Prepares (integer (2 ^ a) a) (integer 2 1)
      (fun x ↦ highZeroWord a 0 (Nat.zero_le a) x) (2 * a) := by
  have h := highZero_word_prepares a 0 (Nat.zero_le a)
  exact prepares_congr h (by intro x; rfl)

/-- The zero flag has its usual word semantics. -/
theorem zeroFlag_testBit (a : ℕ) (x : Fin (2 ^ a)) :
    (highZeroWord a 0 (Nat.zero_le a) x).val.testBit 0 = decide (x.val = 0) := by
  simpa [Nat.pow_zero] using highZeroWord_testBit a 0 (Nat.zero_le a) x

/-- Project the low `h` bits of an `a`-bit word at zero gate cost. -/
theorem lowBits {h a : ℕ} (ha : h ≤ a) :
    Prepares (integer (2 ^ a) a) (integer (2 ^ h) h)
      (fun x ↦ AccessKeys.field h x.val) 0 := by
  apply Prepares.free
  intro n A x hx
  change ∀ i : Fin h,
    (fun b ↦ (AccessKeys.field h (x b).val).val.testBit i.val) ∈ A
  intro i
  let hi : Fin a := ⟨i.val, lt_of_lt_of_le i.isLt ha⟩
  have hival : hi.val = i.val := rfl
  have hbit := hx hi
  have he :
      (fun b ↦ (AccessKeys.field h (x b).val).val.testBit i.val) =
        (fun b ↦ (x b).val.testBit hi.val) := by
    funext b
    simp [AccessKeys.field, Nat.testBit_mod_two_pow, i.isLt]
    rw [hival]
  rw [he]
  exact hbit

/-- Shift by the low h amount bits; a separate high-bit guard can zero the
result when the full amount is at least 2^h. -/
theorem shiftRightLow {w a h : ℕ} (hh : h ≤ a) :
    Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ w) w)
      (fun x ↦ AccessKeys.field w (x.1.val >>> (x.2.val % 2 ^ h))) (3 * w * h) := by
  have hdata : Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ w) w) (fun x ↦ x.1) 0 := by
    exact Prepares.free (fun x ↦ x.1)
  have hsecond : Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun x ↦ x.2) 0 := by
    exact Prepares.free (fun x ↦ x.2)
  have hamount : Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ h) h) (fun x ↦ AccessKeys.field h x.2.val) 0 := by
    exact hsecond.then_do (lowBits hh)
  have hin := hdata.both hamount
  have hout := hin.then_do (WordOps.shiftRight_prepares w h)
  simpa [TickCost.digits, Nat.zero_add, Function.comp_def, AccessKeys.field] using hout

/-- Left-shift by the low h amount bits; a separate high-bit guard can zero
the result when the full amount is at least 2^h. -/
theorem shiftLeftLow {w a h : ℕ} (hh : h ≤ a) :
    Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ w) w)
      (fun x ↦ AccessKeys.field w (x.1.val <<< (x.2.val % 2 ^ h))) (3 * w * h) := by
  have hdata : Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ w) w) (fun x ↦ x.1) 0 := by
    exact Prepares.free (fun x ↦ x.1)
  have hsecond : Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun x ↦ x.2) 0 := by
    exact Prepares.free (fun x ↦ x.2)
  have hamount : Prepares ((integer (2 ^ w) w).pair (integer (2 ^ a) a))
      (integer (2 ^ h) h) (fun x ↦ AccessKeys.field h x.2.val) 0 := by
    exact hsecond.then_do (lowBits hh)
  have hin := hdata.both hamount
  have hout := hin.then_do (WordOps.shiftLeft_prepares w h)
  simpa [TickCost.digits, Nat.zero_add, Function.comp_def, AccessKeys.field] using hout

/-- Full natural-number right shifts use logarithmic-width barrel controls;
the high amount bits force a zero result. -/
theorem shiftRight_bounded {a h : ℕ} (hh : h ≤ a) (ha : a ≤ 2 ^ h) :
    Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.shift a .right x.1 x.2)
      (2 * (a - h) + 3 * a * h + 3 * a) := by
  have hdata : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun x ↦ x.1) 0 := by
    exact Prepares.free (fun x ↦ x.1)
  have hsecond : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun x ↦ x.2) 0 := by
    exact Prepares.free (fun x ↦ x.2)
  have hflag0 := hsecond.then_do (highZero_word_prepares a h hh)
  have hflag : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer 2 1) (fun x ↦ highZeroWord a h hh x.2) (2 * (a - h)) := by
    have hc : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
        (integer 2 1) ((fun x ↦ AccessKeys.field 1
          ((bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0)).toNat)) ∘
          fun x ↦ x.2) (2 * (a - h)) := by
      simpa [Nat.zero_add] using hflag0
    exact prepares_congr hc (by intro x; rfl)
  have hshift := shiftRightLow (w := a) (a := a) hh
  have hzero : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun _ ↦ (0 : Fin (2 ^ a))) 0 := by
    apply Prepares.fixed
    intro n A x hc hx i
    simpa [AccessKeys.field] using hc false
  have hchoices := hzero.both hshift
  have hin := hflag.both hchoices
  have hout := hin.then_do (WordOps.muxWords_prepares a)
  have hsem : ∀ x : Fin (2 ^ a) × Fin (2 ^ a),
      AccessKeys.field a
        (if (highZeroWord a h hh x.2).val.testBit 0 = true then
          (AccessKeys.field a (x.1.val >>> (x.2.val % 2 ^ h))).val else 0) =
        ProgramISA.shift a .right x.1 x.2 := by
    intro x
    by_cases hctl : (highZeroWord a h hh x.2).val.testBit 0 = true
    · have hlt : x.2.val < 2 ^ h := by
        rw [highZeroWord_testBit] at hctl
        simpa using hctl
      have hmod : x.2.val % 2 ^ h = x.2.val := Nat.mod_eq_of_lt hlt
      apply Fin.ext
      simp [hctl, ProgramISA.shift, ProgramISA.wordOfNat, AccessKeys.field, hmod,
        Nat.shiftRight_eq_div_pow]
    · have hnot : ¬ x.2.val < 2 ^ h := by
        intro hlt
        rw [highZeroWord_testBit] at hctl
        simp [hlt] at hctl
      have hge : a ≤ x.2.val := by omega
      have hpow : 2 ^ a ≤ 2 ^ x.2.val :=
        Nat.pow_le_pow_right (by decide) hge
      have hxlt : x.1.val < 2 ^ x.2.val := x.1.isLt.trans_le hpow
      have hdiv : x.1.val / 2 ^ x.2.val = 0 :=
        (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos x.2.val)).2 hxlt
      apply Fin.ext
      simp [hctl, ProgramISA.shift, ProgramISA.wordOfNat, AccessKeys.field, hdiv]
  have hfinal := prepares_congr hout hsem
  simpa [TickCost.digits, Nat.add_assoc] using hfinal

/-- A zero-controlled register selection uses one zero flag and one word mux. -/
theorem selectZero {r c a : ℕ} (test whenZero whenNonzero : Fin r) :
    Prepares (ProgramPins.configPorts r c a) (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.selected x test whenZero whenNonzero) (5 * a) := by
  have hcontrol0 :=
    (ProgramOps.register (r := r) (c := c) (a := a) test).then_do (zeroFlag_prepares a)
  have hcontrol : Prepares (ProgramPins.configPorts r c a) (integer 2 1)
      (fun x ↦ highZeroWord a 0 (Nat.zero_le a) (x.regs test)) (2 * a) := by
    simpa [Nat.zero_add] using prepares_congr hcontrol0 (by intro x; rfl)
  have hchoices : Prepares (ProgramPins.configPorts r c a)
      ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (fun x ↦ (x.regs whenNonzero, x.regs whenZero)) 0 :=
    (ProgramOps.register (r := r) (c := c) (a := a) whenNonzero).both
      (ProgramOps.register (r := r) (c := c) (a := a) whenZero)
  have hinputs := hcontrol.both hchoices
  have hout := hinputs.then_do (WordOps.muxWords_prepares a)
  have heq : ∀ x : ProgramISA.Config r c a,
      AccessKeys.field a
        (if (highZeroWord a 0 (Nat.zero_le a) (x.regs test)).val.testBit 0 then
          (x.regs whenZero).val else (x.regs whenNonzero).val) =
        ProgramISA.selected x test whenZero whenNonzero := by
    intro x
    rw [zeroFlag_testBit]
    by_cases hz : x.regs test = 0
    · apply Fin.ext
      simp [ProgramISA.selected, hz, AccessKeys.field]
      exact Nat.mod_eq_of_lt (x.regs whenZero).isLt
    · apply Fin.ext
      simp [ProgramISA.selected, hz, AccessKeys.field]
      exact Nat.mod_eq_of_lt (x.regs whenNonzero).isLt
  have hfinal := prepares_congr hout heq
  have hcost : 2 * a + 0 + 3 * a = 5 * a := by ring
  rw [hcost] at hfinal
  simpa [TickCost.digits] using hfinal

/-- Updating only the program counter preserves all register wires for free. -/
theorem setPC_prepares {r c a : ℕ} {f : ProgramISA.Config r c a → Fin (2 ^ c)}
    {cost : ℕ}
    (hf : Prepares (ProgramPins.configPorts r c a) (integer (2 ^ c) c) f cost) :
    Prepares (ProgramPins.configPorts r c a) (ProgramPins.configPorts r c a)
      (fun x ↦ x.setPC (f x)) cost := by
  have hregs : Prepares (ProgramPins.configPorts r c a)
      ((integer (2 ^ a) a).family (Fin r)) (fun x ↦ x.regs) 0 := by
    apply Prepares.free
    intro n A x hx
    change (ProgramPins.configFields r c a).live A
      (fun b ↦ ((x b).pc, (x b).regs)) at hx
    exact hx.2
  have hfields : Prepares (ProgramPins.configPorts r c a)
      (ProgramPins.configFields r c a) (fun x ↦ (f x, x.regs)) cost := by
    simpa [ProgramPins.configFields, Nat.zero_add] using hf.both hregs
  have he : Prepares (ProgramPins.configFields r c a) (ProgramPins.configPorts r c a)
      (ProgramPins.configEquiv r c a) 0 := by
    apply Prepares.free
    intro n A x hx
    change (ProgramPins.configFields r c a).live A
      (fun b ↦ ((ProgramPins.configEquiv r c a (x b)).pc,
        (ProgramPins.configEquiv r c a (x b)).regs))
    exact hx
  exact prepares_congr (hfields.then_do he) (by intro x; rfl)

/-- A zero branch selects its next program-counter label in O(a+c) gates. -/
theorem branchZero {r c a : ℕ} (src : Fin r)
    (zeroTarget nonzeroTarget : Fin (2 ^ c)) :
    Prepares (ProgramPins.configPorts r c a) (ProgramPins.configPorts r c a)
      (fun x ↦ x.setPC
        (if x.regs src = 0 then zeroTarget else nonzeroTarget)) (2 * a + 3 * c) := by
  have hcontrol0 := (ProgramOps.register (r := r) (c := c) (a := a) src).then_do
    (zeroFlag_prepares a)
  have hcontrol : Prepares (ProgramPins.configPorts r c a) (integer 2 1)
      (fun x ↦ highZeroWord a 0 (Nat.zero_le a) (x.regs src)) (2 * a) := by
    have hc : Prepares (ProgramPins.configPorts r c a) (integer 2 1)
        ((fun x ↦ highZeroWord a 0 (Nat.zero_le a) x) ∘ fun x ↦ x.regs src)
        (2 * a) := by simpa [Nat.zero_add] using hcontrol0
    exact prepares_congr hc (by intro x; rfl)
  have hzero : Prepares (ProgramPins.configPorts r c a) (integer (2 ^ c) c)
      (fun _ ↦ zeroTarget) 0 := by
    apply Prepares.fixed
    intro n A x hc hx i
    exact hc (zeroTarget.val.testBit i.val)
  have hnonzero : Prepares (ProgramPins.configPorts r c a) (integer (2 ^ c) c)
      (fun _ ↦ nonzeroTarget) 0 := by
    apply Prepares.fixed
    intro n A x hc hx i
    exact hc (nonzeroTarget.val.testBit i.val)
  have hchoices := hnonzero.both hzero
  have hinputs := hcontrol.both hchoices
  have hpc0 := hinputs.then_do (WordOps.muxWords_prepares c)
  have hpc : Prepares (ProgramPins.configPorts r c a) (integer (2 ^ c) c)
      (fun x ↦ if x.regs src = 0 then zeroTarget else nonzeroTarget) (2 * a + 3 * c) := by
    have heq : ∀ x : ProgramISA.Config r c a,
        AccessKeys.field c
          (if (highZeroWord a 0 (Nat.zero_le a) (x.regs src)).val.testBit 0 then
            zeroTarget.val else nonzeroTarget.val) =
          (if x.regs src = 0 then zeroTarget else nonzeroTarget) := by
      intro x
      rw [zeroFlag_testBit]
      by_cases hz : x.regs src = 0
      · apply Fin.ext
        simp [hz, AccessKeys.field]
        exact Nat.mod_eq_of_lt zeroTarget.isLt
      · apply Fin.ext
        simp [hz, AccessKeys.field]
        exact Nat.mod_eq_of_lt nonzeroTarget.isLt
    have hfinal := prepares_congr hpc0 heq
    simpa [TickCost.digits, Nat.add_assoc] using hfinal
  exact setPC_prepares hpc

/-- A zero-selected register write includes the ordinary fixed-target update. -/
theorem selectZero_step {r c a : ℕ} (dst test whenZero whenNonzero : Fin r)
    (target : Fin (2 ^ c)) :
    Prepares (ProgramPins.configPorts r c a) (ProgramPins.configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.selected x test whenZero whenNonzero) target)
      (r * (5 * a)) :=
  ProgramOps.write_prepares dst target (selectZero test whenZero whenNonzero)

/-- Full natural-number left shifts use logarithmic-width barrel controls;
the high amount bits force a zero result. -/
theorem shiftLeft_bounded {a h : ℕ} (hh : h ≤ a) (ha : a ≤ 2 ^ h) :
    Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a)
      (fun x ↦ ProgramISA.shift a .left x.1 x.2)
      (2 * (a - h) + 3 * a * h + 3 * a) := by
  have hdata : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun x ↦ x.1) 0 := by
    exact Prepares.free (fun x ↦ x.1)
  have hsecond : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun x ↦ x.2) 0 := by
    exact Prepares.free (fun x ↦ x.2)
  have hflag0 := hsecond.then_do (highZero_word_prepares a h hh)
  have hflag : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer 2 1) (fun x ↦ highZeroWord a h hh x.2) (2 * (a - h)) := by
    have hc : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
        (integer 2 1) ((fun x ↦ AccessKeys.field 1
          ((bit (highZeroBits a h hh (fun i ↦ val (x.val.testBit i.val)) 0)).toNat)) ∘
          fun x ↦ x.2) (2 * (a - h)) := by
      simpa [Nat.zero_add] using hflag0
    exact prepares_congr hc (by intro x; rfl)
  have hshift := shiftLeftLow (w := a) (a := a) hh
  have hzero : Prepares ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (integer (2 ^ a) a) (fun _ ↦ (0 : Fin (2 ^ a))) 0 := by
    apply Prepares.fixed
    intro n A x hc hx i
    simpa [AccessKeys.field] using hc false
  have hchoices := hzero.both hshift
  have hin := hflag.both hchoices
  have hout := hin.then_do (WordOps.muxWords_prepares a)
  have hsem : ∀ x : Fin (2 ^ a) × Fin (2 ^ a),
      AccessKeys.field a
        (if (highZeroWord a h hh x.2).val.testBit 0 = true then
          (AccessKeys.field a (x.1.val <<< (x.2.val % 2 ^ h))).val else 0) =
        ProgramISA.shift a .left x.1 x.2 := by
    intro x
    by_cases hctl : (highZeroWord a h hh x.2).val.testBit 0 = true
    · have hlt : x.2.val < 2 ^ h := by
        rw [highZeroWord_testBit] at hctl
        simpa using hctl
      have hmod : x.2.val % 2 ^ h = x.2.val := Nat.mod_eq_of_lt hlt
      apply Fin.ext
      simp [hctl, ProgramISA.shift, ProgramISA.wordOfNat, AccessKeys.field, hmod,
        Nat.shiftLeft_eq]
    · have hnot : ¬ x.2.val < 2 ^ h := by
        intro hlt
        rw [highZeroWord_testBit] at hctl
        simp [hlt] at hctl
      have hge : a ≤ x.2.val := by omega
      have hpow : 2 ^ a ∣ 2 ^ x.2.val := Nat.pow_dvd_pow 2 hge
      have hmul : 2 ^ a ∣ x.1.val * 2 ^ x.2.val := by
        apply dvd_trans hpow
        simp
      have hmod : x.1.val * 2 ^ x.2.val % 2 ^ a = 0 := Nat.mod_eq_zero_of_dvd hmul
      apply Fin.ext
      simp [hctl, ProgramISA.shift, ProgramISA.wordOfNat, AccessKeys.field, hmod]
  have hfinal := prepares_congr hout hsem
  simpa [TickCost.digits, Nat.add_assoc] using hfinal

/-- The two variable-shift ISA instructions have transition cost
O(r*a*h), where h is the number of low shift-control bits. -/
theorem shiftStep {r c a h : ℕ} (dst src amount : Fin r) (target : Fin (2 ^ c))
    (hh : h ≤ a) (ha : a ≤ 2 ^ h) (dir : ProgramISA.ShiftDir) :
    Prepares (ProgramPins.configPorts r c a) (ProgramPins.configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.shift a dir (x.regs src) (x.regs amount)) target)
      (r * (2 * (a - h) + 3 * a * h + 3 * a)) := by
  have hpair : Prepares (ProgramPins.configPorts r c a)
      ((integer (2 ^ a) a).pair (integer (2 ^ a) a))
      (fun x ↦ (x.regs src, x.regs amount)) 0 :=
    (ProgramOps.register (r := r) (c := c) (a := a) src).both
      (ProgramOps.register (r := r) (c := c) (a := a) amount)
  cases dir with
  | left =>
      have hw := hpair.then_do (shiftLeft_bounded hh ha)
      have hw' : Prepares (ProgramPins.configPorts r c a) (integer (2 ^ a) a)
          (fun x ↦ ProgramISA.shift a .left (x.regs src) (x.regs amount))
          (2 * (a - h) + 3 * a * h + 3 * a) := by
        simpa [Nat.zero_add] using prepares_congr hw (by intro x; rfl)
      exact ProgramOps.write_prepares dst target hw'
  | right =>
      have hw := hpair.then_do (shiftRight_bounded hh ha)
      have hw' : Prepares (ProgramPins.configPorts r c a) (integer (2 ^ a) a)
          (fun x ↦ ProgramISA.shift a .right (x.regs src) (x.regs amount))
          (2 * (a - h) + 3 * a * h + 3 * a) := by
        simpa [Nat.zero_add] using prepares_congr hw (by intro x; rfl)
      exact ProgramOps.write_prepares dst target hw'

/-- Choose the logarithmic barrel width h = ⌊log₂ a⌋+1 automatically. -/
theorem shiftStep_log {r c a : ℕ} (dst src amount : Fin r) (target : Fin (2 ^ c))
    (ha : 2 ≤ a) (dir : ProgramISA.ShiftDir) :
    Prepares (ProgramPins.configPorts r c a) (ProgramPins.configPorts r c a)
      (fun x ↦ x.write dst (ProgramISA.shift a dir (x.regs src) (x.regs amount)) target)
      (r * (2 * (a - (a.log2 + 1)) + 3 * a * (a.log2 + 1) + 3 * a)) := by
  have hlog : a.log2 < a := (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
  have hh : a.log2 + 1 ≤ a := by omega
  have hpow : a ≤ 2 ^ (a.log2 + 1) := by
    have hlt : a.log2 < a.log2 + 1 := by omega
    have := (Nat.log2_lt (by omega)).1 hlt
    omega
  exact shiftStep dst src amount target hh hpow dir

end SuperlinearMcsp.ProgramShift
