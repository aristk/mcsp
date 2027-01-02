/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowLayout
import SuperlinearMcsp.ShallowLookup

/-!
# Shallow interval tests and masked lookups
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open scoped Classical
open ColumnLayout (address redirect)

variable {α : Type}

private def lowInput {r k : ℕ} (f : Fin r → α → Bool) (h : k ≤ r) :
    Fin k → α → Bool := fun i ↦ f (Fin.castLE h i)

private def highInput {r k : ℕ} (f : Fin r → α → Bool) (h : k ≤ r) :
    Fin (r-k) → α → Bool := fun i ↦ f ⟨k+i.val, by omega⟩

private theorem code_cast {r s : ℕ} (h : r = s) (f : Fin r → Bool) :
    (code r f).val = (code s (fun i ↦ f (Fin.cast h.symm i))).val := by
  cases h
  rfl

private theorem code_split (r k : ℕ) (h : k ≤ r) (f : Fin r → α → Bool) (x₀ : α) :
    (code r (fun i ↦ f i x₀)).val = (code k (fun i ↦ lowInput f h i x₀)).val +
      2^k * (code (r-k) (fun i ↦ highInput f h i x₀)).val := by
  let q := r-k
  let heq : k+q = r := Nat.add_sub_of_le h
  let x : Fin (k+q) → Bool := fun i ↦ f (Fin.cast heq i) x₀
  have hg := code_grid (h := k) (r := q) x
  have hlow : (fun i ↦ lowInput f h i x₀) = fun i ↦ x (Fin.castAdd q i) := by
    funext i
    congr 1
  have hhigh : (fun i ↦ highInput f h i x₀) = fun i ↦ x (Fin.natAdd k i) := by
    funext i
    congr 1
  have hmain : (code r (fun i ↦ f i x₀)).val = (code (k+q) x).val := by
    simpa [x] using code_cast heq.symm (fun i ↦ f i x₀)
  calc
    (code r (fun i ↦ f i x₀)).val = (code (k+q) x).val := hmain
    _ = (code k (fun i ↦ x (Fin.castAdd q i))).val +
        2^k * (code q (fun i ↦ x (Fin.natAdd k i))).val := by
          exact hg
    _ = (code k (fun i ↦ lowInput f h i x₀)).val +
        2^k * (code q (fun i ↦ highInput f h i x₀)).val := by rw [← hlow, ← hhigh]

private theorem split_lt_iff {A x₀ x₁ y₀ y₁ : ℕ}
    (hx : x₀ < A) (hy : y₀ < A) :
    x₀ + A*x₁ < y₀ + A*y₁ ↔ x₁ < y₁ ∨ (x₁ = y₁ ∧ x₀ < y₀) := by
  constructor
  · intro h
    by_cases hhi : x₁ < y₁
    · exact Or.inl hhi
    · have hge : y₁ ≤ x₁ := by omega
      by_cases heq : x₁ = y₁
      · subst x₁
        exact Or.inr ⟨rfl, by omega⟩
      · have hsucc : y₁+1 ≤ x₁ := by omega
        have hmul : A*y₁+A ≤ A*x₁ := by
          calc
            A*y₁+A = A*(y₁+1) := by ring
            _ ≤ A*x₁ := Nat.mul_le_mul_left _ hsucc
        omega
  · rintro (hhi | ⟨rfl,hlo⟩)
    · have hsucc : x₁+1 ≤ y₁ := by omega
      have hmul : A*x₁+A ≤ A*y₁ := by
        calc
          A*x₁+A = A*(x₁+1) := by ring
          _ ≤ A*y₁ := Nat.mul_le_mul_left _ hsucc
      omega
    · omega

private theorem split_eq_iff {A x₀ x₁ y₀ y₁ : ℕ}
    (hx : x₀ < A) (hy : y₀ < A) :
    x₀ + A*x₁ = y₀ + A*y₁ ↔ x₁ = y₁ ∧ x₀ = y₀ := by
  constructor
  · intro h
    by_cases heq : x₁ = y₁
    · subst x₁
      exact ⟨rfl, by omega⟩
    · by_cases hlt : x₁ < y₁
      · have hsucc : x₁+1 ≤ y₁ := by omega
        have hmul : A*x₁+A ≤ A*y₁ := by
          calc
            A*x₁+A = A*(x₁+1) := by ring
            _ ≤ A*y₁ := Nat.mul_le_mul_left _ hsucc
        omega
      · have hgt : y₁+1 ≤ x₁ := by omega
        have hmul : A*y₁+A ≤ A*x₁ := by
          calc
            A*y₁+A = A*(y₁+1) := by ring
            _ ≤ A*x₁ := Nat.mul_le_mul_left _ hgt
        omega
  · rintro ⟨rfl,rfl⟩
    rfl

private def compareSmall : (r : ℕ) → (Fin r → α → Bool) → ℕ →
    (α → Bool) × (α → Bool)
  | 0, _, c => (fun _ ↦ decide (c = 0), fun _ ↦ decide (0 < c))
  | 1, f, c =>
      let b := f ⟨0, by omega⟩
      (fun x ↦ if c = 0 then !b x else if c = 1 then b x else false,
        fun x ↦ if c = 0 then false else if c = 1 then !b x else true)
  | n+2, _, _ => (fun _ ↦ false, fun _ ↦ false)

private def compareAt : (l r : ℕ) → (Fin r → α → Bool) → ℕ →
    (α → Bool) × (α → Bool)
  | 0, r, f, c =>
      if h : r ≤ 1 then compareSmall r f c else (fun _ ↦ false, fun _ ↦ false)
  | l+1, r, f, c =>
      if hsmall : r ≤ 1 then compareSmall r f c else
        let m := r/2
        let h : m ≤ r := by omega
        let cmpH := compareAt l (r-m) (highInput f h) (c/2^m)
        let cmpL := compareAt l m (lowInput f h) (c%2^m)
        (fun x ↦ cmpH.1 x && cmpL.1 x,
          fun x ↦ cmpH.2 x || (cmpH.1 x && cmpL.2 x))

private theorem compareAt_succ_eq (l r : ℕ) (f : Fin r → α → Bool) (c : ℕ)
    (hr : 1 < r) :
    compareAt (l+1) r f c =
      let m := r/2
      let h : m ≤ r := by omega
      let cmpH := compareAt l (r-m) (highInput f h) (c/2^m)
      let cmpL := compareAt l m (lowInput f h) (c%2^m)
      (fun x ↦ cmpH.1 x && cmpL.1 x,
        fun x ↦ cmpH.2 x || (cmpH.1 x && cmpL.2 x)) := by
  cases r with
  | zero => omega
  | succ r =>
      cases r with
      | zero => omega
      | succ n => simp [compareAt]

private theorem compareSmall_spec (r : ℕ) (f : Fin r → α → Bool) (c : ℕ)
    (x : α) (hr : r ≤ 1) :
    (compareSmall r f c).1 x = decide ((code r (fun i ↦ f i x)).val = c) ∧
      (compareSmall r f c).2 x = decide ((code r (fun i ↦ f i x)).val < c) := by
  cases r with
  | zero => simp [compareSmall, code, eq_comm]
  | succ r =>
      have hr0 : r = 0 := by omega
      subst r
      have hval : (code 1 (fun i ↦ f i x)).val = (f 0 x).toNat := by
        rw [code_succ_val]
        simp [code]
      cases c with
      | zero =>
          cases hb : f 0 x <;> simp [compareSmall, hval, hb]
      | succ c =>
          cases c with
          | zero =>
              cases hb : f 0 x <;> simp [compareSmall, hval, hb]
          | succ c =>
              cases hb : f 0 x <;> simp [compareSmall, hval, hb]

private theorem compareAt_spec (l r : ℕ) (f : Fin r → α → Bool) (c : ℕ)
    (x : α) (hr : r ≤ 2^l) :
    (compareAt l r f c).1 x = decide ((code r (fun i ↦ f i x)).val = c) ∧
      (compareAt l r f c).2 x = decide ((code r (fun i ↦ f i x)).val < c) := by
  induction l generalizing r f c with
  | zero =>
      have hs : r ≤ 1 := by simpa using hr
      simpa [compareAt, hs] using compareSmall_spec r f c x hs
  | succ l ih =>
      by_cases hs : r ≤ 1
      · simpa [compareAt, hs] using compareSmall_spec r f c x hs
      · let m := r/2
        have hm : m ≤ r := by omega
        have hr' : r ≤ 2^l*2 := by rw [Nat.pow_succ] at hr; exact hr
        have hlow : m ≤ 2^l := by omega
        have hhigh : r-m ≤ 2^l := by omega
        let fH := highInput f hm
        let fL := lowInput f hm
        let cH := c/2^m
        let cL := c%2^m
        have hh := ih (r-m) fH cH hhigh
        have hl := ih m fL cL hlow
        have hx := code_split r m hm f x
        have hc : cL + 2^m*cH = c := Nat.mod_add_div _ _
        have hxl : (code m (fun i ↦ fL i x)).val < 2^m :=
          (code m (fun i ↦ fL i x)).isLt
        have hcl : cL < 2^m := Nat.mod_lt _ (by positivity)
        have hEq := split_eq_iff (x₀ := (code m (fun i ↦ fL i x)).val)
          (x₁ := (code (r-m) (fun i ↦ fH i x)).val) (y₀ := cL) (y₁ := cH) hxl hcl
        have hLt := split_lt_iff (x₀ := (code m (fun i ↦ fL i x)).val)
          (x₁ := (code (r-m) (fun i ↦ fH i x)).val) (y₀ := cL) (y₁ := cH) hxl hcl
        rw [compareAt_succ_eq l r f c (by omega)]
        dsimp only
        constructor
        · rw [hh.1, hl.1]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [hx, ← hc]
          exact hEq.symm
        · rw [hh.2, hh.1, hl.2]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          rw [hx, ← hc]
          exact hLt.symm
private theorem compareAt_ready_base {P : (α → Bool) → Prop}
    (r : ℕ) (f : Fin r → α → Bool) (c : ℕ)
    (hr : r ≤ 1) (hf : ∀ i, P (f i)) :
    Ready P (compareSmall r f c).1 1 ∧ Ready P (compareSmall r f c).2 1 := by
  cases r with
  | zero =>
      exact ⟨(Ready.const _).mono (by omega), (Ready.const _).mono (by omega)⟩
  | succ r =>
      have hr0 : r = 0 := by omega
      subst r
      let bit := f ⟨0, by omega⟩
      have hb : Ready P bit 0 := Ready.input (hf ⟨0, by omega⟩)
      constructor
      · simpa [compareSmall, bit] using (Ready.gate
          (fun b _ ↦ if c = 0 then !b else if c = 1 then b else false)
          hb (Ready.const false))
      · simpa [compareSmall, bit] using (Ready.gate
          (fun b _ ↦ if c = 0 then false else if c = 1 then !b else true)
          hb (Ready.const false))

private theorem compareAt_ready {P : (α → Bool) → Prop} (l r : ℕ)
    (f : Fin r → α → Bool) (c : ℕ) (hr : r ≤ 2^l)
    (hf : ∀ i, P (f i)) :
    Ready P (compareAt l r f c).1 (2*l+1) ∧ Ready P (compareAt l r f c).2 (2*l+1) := by
  induction l generalizing r f c with
  | zero =>
      have hb := compareAt_ready_base r f c (by simpa using hr) hf
      simpa [compareAt, (by simpa using hr : r ≤ 1)] using hb
  | succ l ih =>
      cases r with
      | zero =>
          have hb := compareAt_ready_base 0 f c (by omega) hf
          exact ⟨hb.1.mono (by omega), hb.2.mono (by omega)⟩
      | succ r =>
          cases r with
          | zero =>
              have hb := compareAt_ready_base 1 f c (by omega) hf
              exact ⟨hb.1.mono (by omega), hb.2.mono (by omega)⟩
          | succ n =>
              let m := (n+2)/2
              have hm : m ≤ n+2 := by omega
              have hr' : n+2 ≤ 2^l*2 := by rw [Nat.pow_succ] at hr; exact hr
              have hlow : m ≤ 2^l := by omega
              have hhigh : n+2-m ≤ 2^l := by omega
              have hfL : ∀ i, P (lowInput f hm i) := fun i ↦ hf _
              have hfH : ∀ i, P (highInput f hm i) := fun i ↦ hf _
              have hL := ih m (lowInput f hm) (c%2^m) hlow hfL
              have hH := ih (n+2-m) (highInput f hm) (c/2^m) hhigh hfH
              constructor
              · rw [compareAt_succ_eq l (n+2) f c (by omega)]
                have h := hH.1.boolAnd hL.1
                exact h.mono (by omega)
              · rw [compareAt_succ_eq l (n+2) f c (by omega)]
                have h := hH.1.boolAnd hL.2
                have h' := (hH.2.mono (by omega)).boolOr h
                exact h'.mono (by omega)

private theorem eight_mul_le_pow_half {t : ℕ} (ht : 32 ≤ t) :
    8*t ≤ 2^(t/2) := by
  have hpoly : ∀ q : ℕ, 8*(2*(16+q)+1) ≤ 2^(16+q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
        rw [show 16+(q+1) = (16+q)+1 by omega, Nat.pow_succ]
        nlinarith
  let q := t/2-16
  have hdecomp : t/2 = 16+q := by dsimp [q]; omega
  rw [hdecomp]
  calc
    8*t ≤ 8*(2*(16+q)+1) := Nat.mul_le_mul_left 8 (by omega)
    _ ≤ 2^(16+q) := hpoly q

private theorem compare_depth_le {t : ℕ} : 2*(t/2)+1 ≤ t+1 := by omega

theorem Ready.interval {α : Type} {P : (α → Bool) → Prop} {r t : ℕ}
    (f : Fin r → α → Bool) (lo hi : ℕ) (ht : 32 ≤ t) (htr : t ≤ r)
    (hr : r ≤ 8*t) (hf : ∀ i, P (f i)) :
    Ready P (fun x ↦ decide (lo ≤ (code r (fun i ↦ f i x)).val ∧
      (code r (fun i ↦ f i x)).val < hi)) (t+4) := by
  have _hrpos : 0 < r := by omega
  let l := t/2
  have hrpow : r ≤ 2^l := by
    dsimp [l]
    exact (Nat.le_trans hr (eight_mul_le_pow_half ht))
  have hltLo : Ready P (compareAt l r f lo).2 (2*l+1) :=
    (compareAt_ready l r f lo hrpow hf).2
  have hltHi : Ready P (compareAt l r f hi).2 (2*l+1) :=
    (compareAt_ready l r f hi hrpow hf).2
  have hnotLo : Ready P (fun x ↦ !(compareAt l r f lo).2 x) (2*l+2) := by
    have h := hltLo.mono (by omega : 2*l+1 ≤ 2*l+1)
    have hc : Ready P (fun _ ↦ false) (2*l+1) :=
      (Ready.const false).mono (by omega)
    exact Ready.gate (fun b _ ↦ !b) h hc
  have hnotLo' : Ready P (fun x ↦ !(compareAt l r f lo).2 x) (2*l+2) := hnotLo
  have hltHi' : Ready P (compareAt l r f hi).2 (2*l+2) := hltHi.mono (by omega)
  have hboth : Ready P (fun x ↦ !(compareAt l r f lo).2 x &&
      (compareAt l r f hi).2 x) (2*l+3) := hnotLo'.boolAnd hltHi'
  have hout : Ready P (fun x ↦ !(compareAt l r f lo).2 x &&
      (compareAt l r f hi).2 x) (t+4) := hboth.mono (by dsimp [l]; omega)
  apply Ready.congr hout
  intro x
  have hsLo := compareAt_spec l r f lo x hrpow
  have hsHi := compareAt_spec l r f hi x hrpow
  change (!(compareAt l r f lo).2 x && (compareAt l r f hi).2 x) =
    decide (lo ≤ (code r (fun i ↦ f i x)).val ∧ (code r (fun i ↦ f i x)).val < hi)
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, hsLo.2, hsHi.2]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq]

theorem Ready.redirect {α : Type} {P : (α → Bool) → Prop} {r t : ℕ}
    (f : Fin r → α → Bool) (w : ℕ) (ht : 32 ≤ t) (htr : t ≤ r)
    (hr : r ≤ 8*t) (hf : ∀ i, P (f i)) :
    Ready P (fun x ↦ decide (ColumnLayout.redirect w (code r (fun i ↦ f i x)).val)) (t+4) := by
  have h := Ready.interval f w (w+w) ht htr hr hf
  apply Ready.congr h
  intro x
  simp [ColumnLayout.redirect]

private def wrapOffset (T rem u : ℕ) : ℕ :=
  if rem ≤ u then u-rem else T-rem+u

private theorem interval_blocks {T A len H u q rem : ℕ}
    (hu : u < T) (hrem : rem < T) (hlen : len ≤ T)
    (hA : A = rem + T*q) :
    (A ≤ u + T*H ∧ u + T*H < A+len) ↔
      (H = q ∧ rem ≤ u ∧ u-rem < len) ∨
      (H = q+1 ∧ u < rem ∧ T-rem+u < len) := by
  constructor
  · intro ⟨hlo, hhi⟩
    by_cases heq : H = q
    · subst H
      left
      refine ⟨rfl, ?_, ?_⟩ <;> rw [hA] at hlo hhi <;> omega
    · by_cases hlt : H < q
      · have hmul : T*(H+1) ≤ T*q := Nat.mul_le_mul_left T (by omega)
        have hnext : T*(H+1) = T*H+T := by rw [Nat.mul_add, Nat.mul_one]
        rw [hnext] at hmul
        rw [hA] at hlo
        omega
      · have hgt : q < H := by omega
        by_cases heq1 : H = q+1
        · subst H
          right
          have hq1 : T*(q+1) = T*q+T := by ring
          rw [hq1, hA] at hlo hhi
          exact ⟨rfl, by omega, by omega⟩
        · have htwo : q+2 ≤ H := by omega
          have hmul : T*(q+2) ≤ T*H := Nat.mul_le_mul_left T htwo
          have htwo' : T*(q+2) = T*q+T+T := by ring
          rw [htwo'] at hmul
          rw [hA] at hhi
          omega
  · rintro (⟨rfl, hlow, hoff⟩ | ⟨rfl, hlow, hoff⟩)
    · rw [hA]
      omega
    · have hq1 : T*(q+1) = T*q+T := by ring
      rw [hq1, hA]
      omega

private def sideTable (t A len v : ℕ) (hlen : len ≤ v) (b : Fin v → Bool)
    (bits : Fin t → Bool) : Bool :=
  let T := 2^t
  let rem := A%T
  let u := (code t bits).val
  let off := wrapOffset T rem u
  if h : off < len then b ⟨off, h.trans_le hlen⟩ else false

private def sideFormula {α : Type} (r t : ℕ) (htr : t ≤ r)
    (A len v : ℕ) (hlen : len ≤ v) (f : Fin r → α → Bool) (b : Fin v → Bool) : α → Bool :=
  let low := lowInput f htr
  let high := highInput f htr
  let q := A/(2^t)
  let rem := A%(2^t)
  let cLow := compareAt (t/2) t low rem
  let cHigh0 := compareAt (t/2) (r-t) high q
  let cHigh1 := compareAt (t/2) (r-t) high (q+1)
  fun x ↦ (cHigh0.1 x && !cLow.2 x || cHigh1.1 x && cLow.2 x) &&
    sideTable t A len v hlen b (fun i ↦ low i x)

private def sideAt (A len v : ℕ) (hlen : len ≤ v) (b : Fin v → Bool) (z : ℕ) : Bool :=
  if h : A ≤ z ∧ z < A+len then b ⟨z-A, by omega⟩ else false

private def leftLen (w a v : ℕ) : ℕ := min v (w-a)

private theorem leftInterval {w a v z : ℕ} (hz : z < w) :
    (a ≤ z ∧ z < a+leftLen w a v) ↔ (a ≤ z ∧ z < a+v) := by
  by_cases hvw : v ≤ w-a
  · simp [leftLen, min_eq_left hvw]
  · have hwa : w-a ≤ v := by omega
    rw [leftLen, min_eq_right hwa]
    constructor <;> rintro ⟨ha,hz'⟩ <;> exact ⟨ha, by omega⟩

private theorem sideAt_union (w a v z : ℕ) (b : Fin v → Bool) :
    (sideAt a (leftLen w a v) v (min_le_left _ _) b z ||
      sideAt (w+a) v v (by omega) b z) =
      (let j := ColumnLayout.address w z
       if h : a ≤ j ∧ j < a+v then b ⟨j-a, by omega⟩ else false) := by
  by_cases hz : z < w
  · have hright : ¬ (w+a ≤ z ∧ z < w+a+v) := by omega
    have hEqLeft := leftInterval (w := w) (a := a) (v := v) (z := z) hz
    by_cases h : a ≤ z ∧ z < a+v
    · have hleft : a ≤ z ∧ z < a+leftLen w a v := hEqLeft.mpr h
      simp [ColumnLayout.address, hz, sideAt, h, hleft, hright]
    · have hleft : ¬ (a ≤ z ∧ z < a+leftLen w a v) := mt hEqLeft.mp h
      simp [ColumnLayout.address, hz, sideAt, h, hleft, hright]
  · have hwz : w ≤ z := by omega
    have haddr : ColumnLayout.address w z = z-w := by
      simp [ColumnLayout.address, not_lt.mpr hwz]
    have hleft : ¬ (a ≤ z ∧ z < a+leftLen w a v) := by
      by_cases haw : a ≤ w
      · have hbnd : a+leftLen w a v ≤ w := by
          dsimp [leftLen]
          have hm := min_le_right v (w-a)
          omega
        intro hzleft
        omega
      · have hsub : w-a = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [leftLen, hsub, min_zero] at *
        intro hzleft
        omega
    have hRiff : (w+a ≤ z ∧ z < w+a+v) ↔ (a ≤ z-w ∧ z-w < a+v) := by omega
    by_cases h : a ≤ z-w ∧ z-w < a+v
    · have hright : w+a ≤ z ∧ z < w+a+v := hRiff.mpr h
      simp [sideAt, hleft, hright, h, haddr, Nat.sub_sub]
    · have hright : ¬ (w+a ≤ z ∧ z < w+a+v) := mt hRiff.mp h
      simp [ColumnLayout.address, not_lt.mpr hwz, sideAt, hleft, hright, h]

private theorem sideFormula_sem {α : Type} (r t A len v : ℕ) (htr : t ≤ r)
    (hlen : len ≤ v) (f : Fin r → α → Bool) (b : Fin v → Bool) (x : α)
    (ht : 32 ≤ t) (hr : r ≤ 8*t) (hv : v ≤ 2^t) :
    sideFormula r t htr A len v hlen f b x =
      sideAt A len v hlen b (code r (fun i ↦ f i x)).val := by
  let T := 2^t
  let low := lowInput f htr
  let high := highInput f htr
  let u := (code t (fun i ↦ low i x)).val
  let H := (code (r-t) (fun i ↦ high i x)).val
  let z := (code r (fun i ↦ f i x)).val
  let q := A/T
  let rem := A%T
  have hT : 0 < T := by dsimp [T]; positivity
  have hu : u < T := by dsimp [u, T]; exact (code t _).isLt
  have hrem : rem < T := Nat.mod_lt _ hT
  have hA : A = rem + T*q := by
    calc
      A = T*(A/T) + A%T := (Nat.div_add_mod A T).symm
      _ = A%T + T*(A/T) := by ring
  have hz : z = u+T*H := by
    dsimp [z, u, H, T, low, high]
    exact code_split r t htr f x
  have hblocks := interval_blocks (T := T) (A := A) (len := len) (H := H)
    (u := u) (q := q) (rem := rem) hu hrem (by omega : len ≤ T) hA
  have hlowWidth : t ≤ 2^(t/2) := Nat.le_trans (by omega : t ≤ 8*t) (eight_mul_le_pow_half ht)
  have hhighWidth : r-t ≤ 2^(t/2) :=
    Nat.le_trans (by omega : r-t ≤ 8*t) (eight_mul_le_pow_half ht)
  have hlowCmp := (compareAt_spec (t/2) t low rem x hlowWidth).2
  have hhigh0 := (compareAt_spec (t/2) (r-t) high q x hhighWidth).1
  have hhigh1 := (compareAt_spec (t/2) (r-t) high (q+1) x hhighWidth).1
  have hguard :
      ((compareAt (t/2) (r-t) high q).1 x && !(compareAt (t/2) t low rem).2 x ||
        (compareAt (t/2) (r-t) high (q+1)).1 x &&
          (compareAt (t/2) t low rem).2 x) =
      decide ((H=q ∧ rem≤u) ∨ (H=q+1 ∧ u<rem)) := by
    rw [hhigh0, hhigh1, hlowCmp]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, not_lt, H, u]
  have hdelta0 (hh : H=q) (hl : rem≤u) :
      wrapOffset T rem u = z-A := by
    rw [show wrapOffset T rem u = u-rem by simp [wrapOffset, hl]]
    rw [hz, hh, hA]
    omega
  have hdelta1 (hh : H=q+1) (hl : u<rem) :
      wrapOffset T rem u = z-A := by
    rw [show wrapOffset T rem u = T-rem+u by simp [wrapOffset, Nat.not_le.mpr hl]]
    have hq1 : T*(q+1) = T*q+T := by ring
    rw [hz, hh, hq1, hA]
    omega
  let off := wrapOffset T rem u
  have htabEq : sideTable t A len v hlen b
      (fun i ↦ lowInput f htr i x) =
      (if h : off < len then b ⟨off, h.trans_le hlen⟩ else false) := by
    rfl
  dsimp [low, high, q, rem, T] at hguard
  dsimp only [sideFormula]
  change (((compareAt (t/2) (r-t) (highInput f htr) (A/(2^t))).1 x &&
      !(compareAt (t/2) t (lowInput f htr) (A%(2^t))).2 x ||
      (compareAt (t/2) (r-t) (highInput f htr) (A/(2^t)+1)).1 x &&
        (compareAt (t/2) t (lowInput f htr) (A%(2^t))).2 x) && sideTable t A len v hlen b
          (fun i ↦ lowInput f htr i x)) = sideAt A len v hlen b z
  rw [hguard]
  by_cases hInt : A ≤ z ∧ z < A+len
  · have hcase := hblocks.mp (by simpa [hz] using hInt)
    rcases hcase with ⟨hh, hl, hoff⟩ | ⟨hh, hl, hoff⟩
    · have hδ := hdelta0 hh hl
      have hg : decide (H=q ∧ rem≤u ∨ H=q+1 ∧ u<rem) = true := by
        simp [hh, hl]
      have ho : off < len := by simpa [off, wrapOffset, hl] using hoff
      have htab : sideTable t A len v hlen b (fun i ↦ lowInput f htr i x) =
          b ⟨z-A, by omega⟩ := by
        rw [htabEq, dite_eq_left ho]
        exact congrArg b (Fin.ext hδ)
      rw [hg, htab, sideAt, dite_eq_left hInt]
      rfl
    · have hδ := hdelta1 hh hl
      have hg : decide (H=q ∧ rem≤u ∨ H=q+1 ∧ u<rem) = true := by
        simp [hh, hl]
      have ho : off < len := by
        simpa [off, wrapOffset, Nat.not_le.mpr hl] using hoff
      have htab : sideTable t A len v hlen b (fun i ↦ lowInput f htr i x) =
          b ⟨z-A, by omega⟩ := by
        rw [htabEq, dite_eq_left ho]
        exact congrArg b (Fin.ext hδ)
      rw [hg, htab, sideAt, dite_eq_left hInt]
      rfl
  · have hno : ¬ ((H=q ∧ rem≤u ∧ wrapOffset T rem u < len) ∨
        (H=q+1 ∧ u<rem ∧ wrapOffset T rem u < len)) := by
      intro hb
      rcases hb with ⟨hh, hl, hoff⟩ | ⟨hh, hl, hoff⟩
      · have hoff' : u-rem < len := by simpa [wrapOffset, hl] using hoff
        have := hblocks.mpr (Or.inl ⟨hh, hl, hoff'⟩)
        exact hInt (by simpa [hz] using this)
      · have hoff' : T-rem+u < len := by
          simpa [wrapOffset, Nat.not_le.mpr hl] using hoff
        have := hblocks.mpr (Or.inr ⟨hh, hl, hoff'⟩)
        exact hInt (by simpa [hz] using this)
    have hsideFalse : sideAt A len v hlen b z = false := by simp [sideAt, hInt]
    apply Bool.eq_iff_iff.mpr
    rw [hsideFalse]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, iff_false]
    rintro ⟨hbranches, htab⟩
    have hvalid : off < len := by
      rw [htabEq] at htab
      by_contra hnot
      simp [off, hnot] at htab
    rcases hbranches with ⟨hh, hl⟩ | ⟨hh, hl⟩
    · exact hno (Or.inl ⟨hh, hl, by simpa [off] using hvalid⟩)
    · exact hno (Or.inr ⟨hh, hl, by simpa [off] using hvalid⟩)

private theorem sideFormula_ready {α : Type} {P : (α → Bool) → Prop}
    (r t A len v : ℕ) (htr : t ≤ r) (hlen : len ≤ v)
    (f : Fin r → α → Bool) (b : Fin v → Bool)
    (ht : 32 ≤ t) (hr : r ≤ 8*t) (hf : ∀ i, P (f i)) :
    Ready P (sideFormula r t htr A len v hlen f b) (t+5) := by
  let l := t/2
  have hpow : r ≤ 2^l := by
    dsimp [l]
    exact (Nat.le_trans hr (eight_mul_le_pow_half ht))
  have hwidth : r-t ≤ 2^l := by omega
  have hlowWidth : t ≤ 2^l := by
    exact Nat.le_trans (by omega : t ≤ 8*t) (eight_mul_le_pow_half ht)
  have hfLow : ∀ i, P (lowInput f htr i) := fun i ↦ hf _
  have hfHigh : ∀ i, P (highInput f htr i) := fun i ↦ hf _
  have hLow := compareAt_ready l t (lowInput f htr) (A%(2^t)) hlowWidth hfLow
  have hHigh0 := compareAt_ready l (r-t) (highInput f htr) (A/(2^t)) hwidth hfHigh
  have hHigh1 := compareAt_ready l (r-t) (highInput f htr) (A/(2^t)+1) hwidth hfHigh
  have hDepth : 2*l+1 ≤ t+1 := by dsimp [l]; omega
  have hlt : Ready P (compareAt l t (lowInput f htr) (A%(2^t))).2 (t+1) :=
    hLow.2.mono hDepth
  have heq0 : Ready P (compareAt l (r-t) (highInput f htr) (A/(2^t))).1 (t+1) :=
    hHigh0.1.mono hDepth
  have heq1 : Ready P (compareAt l (r-t) (highInput f htr) (A/(2^t)+1)).1 (t+1) :=
    hHigh1.1.mono hDepth
  have hnotLt : Ready P (fun x ↦ !(compareAt l t (lowInput f htr) (A%(2^t))).2 x) (t+2) := by
    have hc : Ready P (fun _ ↦ false) (t+1) := (Ready.const false).mono (by omega)
    exact Ready.gate (fun b _ ↦ !b) hlt hc
  have hlt' := hlt.mono (by omega : t+1 ≤ t+2)
  have hleft := heq0.mono (by omega : t+1 ≤ t+2) |>.boolAnd hnotLt
  have hright := heq1.mono (by omega : t+1 ≤ t+2) |>.boolAnd hlt'
  have hguard := hleft.boolOr hright
  have hlookup := Ready.lookup (lowInput f htr)
    (sideTable t A len v hlen b) ht hfLow
  have hfinal := hguard.boolAnd hlookup
  simpa [sideFormula, l] using hfinal

theorem Ready.mask {α : Type} {P : (α → Bool) → Prop} {r t v : ℕ}
    (f : Fin r → α → Bool) (w a : ℕ) (b : Fin v → Bool)
    (ht : 32 ≤ t) (htr : t ≤ r) (hr : r ≤ 8*t) (hv : v ≤ 2^t)
    (hf : ∀ i, P (f i)) :
    Ready P
      (fun x ↦ let z := ColumnLayout.address w (code r (fun i ↦ f i x)).val
        if h : a ≤ z ∧ z < a+v then b ⟨z-a, by omega⟩ else false)
      (t+6) := by
  let vl := leftLen w a v
  have hvl : vl ≤ v := by dsimp [vl, leftLen]; exact min_le_left _ _
  have hleft := sideFormula_ready r t a vl v htr hvl f b ht hr hf
  have hright := sideFormula_ready r t (w+a) v v htr (by omega) f b ht hr hf
  have hleft' : Ready P (sideFormula r t htr a vl v hvl f b) (t+5) := hleft
  have hright' : Ready P (sideFormula r t htr (w+a) v v (by omega) f b) (t+5) := hright
  have hboth := hleft'.boolOr hright'
  apply Ready.congr hboth
  intro x
  have hleftSem := sideFormula_sem r t a vl v htr hvl f b x ht hr hv
  have hrightSem := sideFormula_sem r t (w+a) v v htr (by omega) f b x ht hr hv
  rw [hleftSem, hrightSem]
  exact sideAt_union w a v (code r (fun i ↦ f i x)).val b
