/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeBridge

set_option linter.unusedSectionVars false

/-!
# Renormalization after `expose` (fifteenth part of `expose`)

After an exposure the plan is again minimal (its pair of price and number of private gates is
not larger), and `Plan.inl` followed by `zero_lits` gives a minimal plan of the same price in
which no instruction reads a copy and every copy is the constant `false`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section norm

variable {E : System ι} {φ : (ι → Bool) → Bool} {P Q : Plan ι}

/-- A fragment for a plan that is not more expensive is a fragment for `P`. -/
theorem Frag.of_price_le {c : ℤ} (hle : Q.price ≤ P.price) (h : Frag φ Q E c) :
    Frag φ P E c := by
  induction h with
  | stop hc P' hv hcomp hp =>
    exact Frag.stop hc P' hv hcomp (le_trans hp (by exact_mod_cast hle))
  | ask a d hd hvar h0 h1 ih0 ih1 => exact Frag.ask a d hd hvar ih0 ih1

/-- A valid plan with the same output that is no worse than a minimal one is minimal. -/
theorem Minimal.of_le (hM : Minimal E φ P) (hQ : Q.Valid) (hc : Q.Computes E φ)
    (hpr : Q.price ≤ P.price) (hnp : Q.nPriv ≤ P.nPriv) : Minimal E φ Q := by
  have hP := hM.2.2 Q hQ hc
  have heq : P.price = Q.price := by omega
  refine ⟨hQ, hc, fun R hR hRc => ?_⟩
  have := hM.2.2 R hR hRc
  rcases this with h | ⟨h, h'⟩
  · left; omega
  · right; exact ⟨by omega, by omega⟩

theorem res_ref_nonlit {n p : ℕ} {s : Bool} (hn : 0 < n) (h : (P.node p).isLit = false) :
    P.res n (.ref p s) = .ref p s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases hp : P.node p <;> simp_all [Plan.res, Instr.isLit]

/-- After renormalization no copy is read and every copy is the constant `false`. -/
theorem normalize (hM : Minimal E φ P) :
    ∃ P' : Plan ι, Minimal E φ P' ∧ P'.price = P.price ∧ P'.nPriv = P.nPriv ∧
      P'.len = P.len ∧
      (∀ j < P.len, ∀ a, P'.node j = .source a ↔ P.node j = .source a) ∧
      (∀ j < P'.len, (P'.node j).isLit = true → P'.node j = .lit (.const false)) ∧
      (∀ j < P'.len, ∀ z, (P'.node j).Uses z → (P'.node z).isLit = false) ∧
      (∀ j < P.len, ∀ o p s q t, P.node j = .gate o (.ref p s) (.ref q t) →
        (P.node p).isLit = false → (P.node q).isLit = false →
        P'.node j = .gate o (.ref p s) (.ref q t)) ∧
      (∀ j < P.len, ∀ o p s a, P.node j = .priv o (.ref p s) a → (P.node p).isLit = false →
        P'.node j = .priv o (.ref p s) a) ∧
      (∀ j < P.len, (P.node j).isLit = false →
        P'.node j = (P.node j).mapLit (P.res P.len)) ∧
      (∀ c, Frag φ P' E c → Frag φ P E c) := by
  have hI := inl_minimal hM
  have hnr : ∀ k < P.inl.len, ∀ z, (P.inl.node k).Uses z → (P.inl.node z).isLit = false :=
    fun k hk z hu => inl_no_lit_reader hM.1 hk hu
  have hout : ∀ i, P.inl.out.IsRef i → (P.inl.node i).isLit = false := by
    intro i hi
    have hz := res_settled hM.1 P.len P.len le_rfl le_rfl P.out hM.1.2 i hi
    show ((P.node i).mapLit (P.res P.len)).isLit = false
    rw [Instr.isLit_mapLit]
    exact hz
  obtain ⟨P', hM', hlen, hout', hpr, hnp, hkeep, hzero⟩ := zero_lits hI hnr hout
  have hlen' : P'.len = P.len := hlen
  refine ⟨P', hM', ?_, ?_, hlen', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpr]; exact inl_price
  · rw [hnp]; exact inl_nPriv
  · intro j hj a
    by_cases hl : (P.inl.node j).isLit = true
    · rw [hzero j hj hl]
      have : (P.node j).isLit = true := by
        have h2 : ((P.node j).mapLit (P.res P.len)).isLit = true := hl
        rwa [Instr.isLit_mapLit] at h2
      constructor
      · intro h; cases h
      · intro h; rw [h] at this; simp [Instr.isLit] at this
    · have hl' : (P.inl.node j).isLit = false := by simpa using hl
      rw [hkeep j hj hl']
      show (P.node j).mapLit (P.res P.len) = .source a ↔ _
      cases hn : P.node j <;> simp [Instr.mapLit]
  · intro j hj hl
    have hj' : j < P.len := hlen' ▸ hj
    by_cases hl' : (P.inl.node j).isLit = true
    · exact hzero j hj' hl'
    · exfalso
      have hf : (P.inl.node j).isLit = false := by simpa using hl'
      rw [hkeep j hj' hf] at hl
      rw [hl] at hf; exact absurd hf (by simp)
  · intro j hj z hu
    have hj' : j < P.len := hlen' ▸ hj
    have hz' : z < P.len := by
      have := Instr.lt_of_uses (hM'.1.1 j hj) hu
      omega
    by_cases hl : (P.inl.node j).isLit = true
    · rw [hzero j hj' hl] at hu; exact absurd hu (by simp [Instr.Uses, Lit.IsRef])
    · have hf : (P.inl.node j).isLit = false := by simpa using hl
      rw [hkeep j hj' hf] at hu
      have hzf := hnr j hj' z hu
      by_cases hl2 : (P.inl.node z).isLit = true
      · rw [hzf] at hl2; exact absurd hl2 (by simp)
      · have hf2 : (P.inl.node z).isLit = false := by simpa using hl2
        rw [hkeep z hz' hf2]; exact hf2
  · intro j hj o p s q t hn hp hq
    have hl : (P.inl.node j).isLit = false := by
      show ((P.node j).mapLit (P.res P.len)).isLit = false
      rw [Instr.isLit_mapLit, hn]; rfl
    rw [hkeep j hj hl]
    show (P.node j).mapLit (P.res P.len) = _
    rw [hn]
    simp [Instr.mapLit, res_ref_nonlit (lt_of_le_of_lt (Nat.zero_le j) hj) hp,
      res_ref_nonlit (lt_of_le_of_lt (Nat.zero_le j) hj) hq]
  · intro j hj o p s a hn hp
    have hl : (P.inl.node j).isLit = false := by
      show ((P.node j).mapLit (P.res P.len)).isLit = false
      rw [Instr.isLit_mapLit, hn]; rfl
    rw [hkeep j hj hl]
    show (P.node j).mapLit (P.res P.len) = _
    rw [hn]
    simp [Instr.mapLit, res_ref_nonlit (lt_of_le_of_lt (Nat.zero_le j) hj) hp]
  · intro j hj hnl
    have hl : (P.inl.node j).isLit = false := by
      show ((P.node j).mapLit (P.res P.len)).isLit = false
      rw [Instr.isLit_mapLit]; exact hnl
    rw [hkeep j hj hl]; rfl
  · intro c h
    exact Frag.of_inl (Frag.of_price_le (le_of_eq hpr) h)

end norm

end DenseMcsp
