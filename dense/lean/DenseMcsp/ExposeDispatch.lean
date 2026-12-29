/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeNorm
import DenseMcsp.ExposeOrder
import DenseMcsp.CaseSource
import DenseMcsp.CaseReaders
import DenseMcsp.CaseSum
import DenseMcsp.CaseSumPriv
import DenseMcsp.CaseProduct
import DenseMcsp.CaseDistinct
import DenseMcsp.CaseDistinctXor
import DenseMcsp.CaseDistinctAnd
import DenseMcsp.CaseLine

set_option linter.unusedSectionVars false

/-!
# The dispatcher (sixteenth part)

Each theorem handles one kind of chosen gate: expose its arguments, renormalize, and apply the
case theorem to the new plan; the fragment goes back by `Frag.of_price_le`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section dispatch

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

/-- The chosen gate is a private gate. -/
theorem dispatch_priv (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false)
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j)
    {op : Research.B2.Gate} {p : ℕ} {s : Bool} {a' : Form ι}
    (hkn : P.node k = .priv op (.ref p s) a') : Frag φ P E 0 := by
  have hB := hM.1.1 k hk
  rw [hkn] at hB
  have hpk : p < k := by simpa [Instr.Below, Lit.Below] using hB
  have hpl : (P.node p).isLit = false :=
    hnr k hk p (by rw [hkn]; simp [Instr.Uses, Lit.IsRef])
  by_cases hsrc : IsSrc P p
  · obtain ⟨a, ha⟩ := hsrc
    exact case_source_priv hM hne ha hkn hk
  · obtain ⟨Q, pos, hE⟩ := expose_arg hM hz hnr hk hs hmin hpk hpl hsrc (a := p) (Or.inl rfl)
    obtain ⟨hv, hpr, hnp, hc, hsrcQ, hout, hlt, hinj, T, hT, hplain⟩ := hE
    have hMQ : Minimal E φ Q := hM.of_le hv (hc E φ hM.2.1) hpr hnp
    have hkT : k ∉ T := fun h => lt_irrefl _ (hT k h)
    have hQk : Q.node (pos k) = .priv op (.ref (pos p) s) a' := by
      rw [hplain k hk hkT, hkn]; rfl
    obtain ⟨a, ha⟩ := hsrcQ p (by simp)
    obtain ⟨Q', hM', hp', hn', hl', hsrc', -, -, -, hpriv, -, hfrag⟩ := normalize hMQ
    have hpQ : pos p < Q.len := hlt p (lt_trans hpk hk)
    have hkQ : pos k < Q.len := hlt k hk
    have h1 : Q'.node (pos p) = .source a := (hsrc' _ hpQ a).2 ha
    have h2 : Q'.node (pos k) =
        .priv op (.ref (pos p) s) a' :=
      hpriv _ hkQ op _ s a' hQk (by rw [ha]; rfl)
    have := case_source_priv hM' hne h1 h2 (hl' ▸ hkQ)
    exact Frag.of_price_le hpr (hfrag 0 this)

/-- Expose both arguments of the chosen gate. -/
theorem expose_args (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false)
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j)
    {p q : ℕ} (hpk : p < k) (hqk : q < k) (hpq : p ≠ q)
    (hkp : (P.node k).Uses p) (hkq : (P.node k).Uses q) :
    ∃ Q pos, Exposure P Q pos k [p, q] := by
  have hpl := hnr k hk p hkp
  have hql := hnr k hk q hkq
  by_cases hps : IsSrc P p <;> by_cases hqs : IsSrc P q
  · exact ⟨P, id, Exposure.refl hM.1 k [p, q] (by simp [hps, hqs])⟩
  · obtain ⟨Q, pos, h⟩ := expose_arg hM hz hnr hk hs hmin hqk hql hqs (a := p)
      (Or.inr ⟨hps, lt_trans hpk hk⟩)
    exact ⟨Q, pos, h.args_iff fun a ha => by simp at ha ⊢; tauto⟩
  · exact ⟨_, _, (expose_arg hM hz hnr hk hs hmin hpk hpl hps (a := q)
      (Or.inr ⟨hqs, lt_trans hqk hk⟩)).choose_spec.choose_spec⟩
  · exact expose_pair hM hz hnr hk hs hmin hpk hqk hps hqs hpq hkp hkq

omit [Fintype ι] [DecidableEq ι] in
theorem uses_map {I0 : Instr ι} {k : ℕ} (pos : ℕ → ℕ) (h : I0.Uses k) :
    (I0.mapLit (Lit.mapRef pos)).Uses (pos k) := by
  have hl : ∀ u : Lit, u.IsRef k → (Lit.mapRef pos u).IsRef (pos k) := by
    intro u hu; cases u <;> simp_all [Lit.IsRef, Lit.mapRef]
  cases I0 with
  | source a => exact absurd h (by simp [Instr.Uses])
  | lit u => exact hl u h
  | priv o u a => exact hl u h
  | gate o u w =>
    rcases h with h | h
    · exact Or.inl (hl u h)
    · exact Or.inr (hl w h)

omit [Fintype ι] [DecidableEq ι] in
theorem res_ref_nonlit' {Q : Plan ι} {K : ℕ} {t : Bool} (hlen : 0 < Q.len)
    (hK : (Q.node K).isLit = false) : Q.res Q.len (.ref K t) = .ref K t := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
  rw [hm]
  cases hp : Q.node K <;> simp_all [Plan.res, Instr.isLit]

omit [Fintype ι] [DecidableEq ι] in
/-- The shape of a reader of `K` after resolving the copies. -/
theorem reader_shape {Q : Plan ι} {K : ℕ} {J : Instr ι} (hlen : 0 < Q.len)
    (hK : (Q.node K).isLit = false) (hJ : J.isLit = false) (hU : J.Uses K) :
    (∃ o u w t, J.mapLit (Q.res Q.len) = .gate o u w ∧ (u = .ref K t ∨ w = .ref K t)) ∨
    (∃ o t a, J.mapLit (Q.res Q.len) = .priv o (.ref K t) a) := by
  have hl : ∀ u : Lit, u.IsRef K → ∃ t, Q.res Q.len u = .ref K t := by
    intro u hu
    cases u with
    | const b => exact absurd hu (by simp [Lit.IsRef])
    | ref j t =>
      simp only [Lit.IsRef] at hu
      subst hu
      exact ⟨t, res_ref_nonlit' hlen hK⟩
  cases J with
  | source a => exact absurd hU (by simp [Instr.Uses])
  | lit u => simp [Instr.isLit] at hJ
  | priv o u a =>
    right
    obtain ⟨t, ht⟩ := hl u hU
    exact ⟨o, t, a, by simp [Instr.mapLit, ht]⟩
  | gate o u w =>
    left
    rcases hU with h | h
    · obtain ⟨t, ht⟩ := hl u h
      exact ⟨o, _, _, t, rfl, Or.inl ht⟩
    · obtain ⟨t, ht⟩ := hl w h
      exact ⟨o, _, _, t, rfl, Or.inr ht⟩

/-- The chosen gate is an XOR gate with two distinct readers. -/
theorem dispatch_xor (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false)
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j)
    {op : Research.B2.Gate} {p q : ℕ} {s t : Bool}
    (hkn : P.node k = .gate op (.ref p s) (.ref q t)) (hx : XorOp op) (hpq : p ≠ q)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < P.len) (hr₂ : r₂ < P.len) (h12 : r₁ ≠ r₂)
    (hu₁ : (P.node r₁).Uses k) (hu₂ : (P.node r₂).Uses k) : Frag φ P E 0 := by
  have hB := hM.1.1 k hk
  rw [hkn] at hB
  have hpqk : p < k ∧ q < k := by simpa [Instr.Below, Lit.Below] using hB
  obtain ⟨hpk, hqk⟩ := hpqk
  have hkp : (P.node k).Uses p := by rw [hkn]; exact Or.inl (by simp [Lit.IsRef])
  have hkq : (P.node k).Uses q := by rw [hkn]; exact Or.inr (by simp [Lit.IsRef])
  have hpl : p < P.len := lt_trans hpk hk
  have hql : q < P.len := lt_trans hqk hk
  obtain ⟨Q, pos, hE⟩ := expose_args hM hz hnr hk hs hmin hpk hqk hpq hkp hkq
  obtain ⟨hv, hpr, hnp, hc, hsrcQ, hout, hlt, hinj, T, hT, hplain⟩ := hE
  have hMQ : Minimal E φ Q := hM.of_le hv (hc E φ hM.2.1) hpr hnp
  have hkT : k ∉ T := fun h => lt_irrefl _ (hT k h)
  have hQk : Q.node (pos k) = .gate op (.ref (pos p) s) (.ref (pos q) t) := by
    rw [hplain k hk hkT, hkn]; rfl
  obtain ⟨a, ha⟩ := hsrcQ p (by simp)
  obtain ⟨b, hb⟩ := hsrcQ q (by simp)
  obtain ⟨Q', hM', -, -, hl', hsrc', -, -, hgate, -, hform, hfrag'⟩ := normalize hMQ
  have hpQ : pos p < Q.len := hlt p hpl
  have hqQ : pos q < Q.len := hlt q hql
  have hkQ : pos k < Q.len := hlt k hk
  have hS1 : Q'.node (pos p) = .source a := (hsrc' _ hpQ a).2 ha
  have hS2 : Q'.node (pos q) = .source b := (hsrc' _ hqQ b).2 hb
  have hQ'k : Q'.node (pos k) = .gate op (.ref (pos p) s) (.ref (pos q) t) :=
    hgate _ hkQ op _ s _ t hQk (by rw [ha]; rfl) (by rw [hb]; rfl)
  have hne_pq : pos p ≠ pos q := fun h => hpq (hinj p hpl q hql h)
  obtain ⟨Q'', hM'', hpr'', hlen'', -, hsame, ⟨op', x, y, s', t', hn'', hxy, hxyeq, hxor', -⟩,
    hfrag''⟩ := hM'.order_gate (k := pos k) (by rw [hl']; exact hkQ) hQ'k hne_pq
  suffices hfin : Frag φ Q'' E 0 from Frag.of_price_le hpr (hfrag' 0 (hfrag'' 0 hfin))
  have hpk' : pos p ≠ pos k := fun h => (ne_of_lt hpk) (hinj p hpl k hk h)
  have hqk' : pos q ≠ pos k := fun h => (ne_of_lt hqk) (hinj q hql k hk h)
  have hsrc'' : ∀ z, (z = pos p ∨ z = pos q) → ∃ c, Q''.node z = .source c := by
    rintro z (rfl | rfl)
    · exact ⟨a, by rw [hsame _ hpk']; exact hS1⟩
    · exact ⟨b, by rw [hsame _ hqk']; exact hS2⟩
  obtain ⟨ax, hxn⟩ := hsrc'' x (by rcases hxyeq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
  obtain ⟨ay, hyn⟩ := hsrc'' y (by rcases hxyeq with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h])
  have hlenQ : Q''.len = Q.len := hlen''.trans hl'
  have hjl : pos k < Q''.len := by rw [hlenQ]; exact hkQ
  have hyj : y < pos k := by
    have := hM''.1.1 (pos k) hjl
    rw [hn''] at this
    simpa [Instr.Below, Lit.Below] using this.2
  obtain ⟨c, hcc⟩ := hxor' hx
  have rd : ∀ r, r < P.len → (P.node r).Uses k →
      ((∃ o u w t, Q''.node (pos r) = .gate o u w ∧ (u = .ref (pos k) t ∨ w = .ref (pos k) t)) ∨
       (∃ o t a', Q''.node (pos r) = .priv o (.ref (pos k) t) a')) ∧
      pos k < pos r ∧ pos r < Q''.len := by
    intro r hr hu
    have hrk : k < r := Instr.lt_of_uses (hM.1.1 r hr) hu
    have hrT : r ∉ T := fun h => by have := hT r h; omega
    have hQr : Q.node (pos r) = (P.node r).mapLit (Lit.mapRef pos) := hplain r hr hrT
    have hU : (Q.node (pos r)).Uses (pos k) := by rw [hQr]; exact uses_map pos hu
    have hPr : (P.node r).isLit = false := by
      by_contra h
      have h' : (P.node r).isLit = true := by simpa using h
      rw [hz r hr h'] at hu
      simp [Instr.Uses, Lit.IsRef] at hu
    have hnlQ : (Q.node (pos r)).isLit = false := by
      rw [hQr, Instr.isLit_mapLit]; exact hPr
    have hQknl : (Q.node (pos k)).isLit = false := by rw [hQk]; rfl
    have hQr' := hform (pos r) (hlt r hr) hnlQ
    have hrk' : pos r ≠ pos k := fun h => (ne_of_gt hrk) (hinj r hr k hk h)
    have hposlt : pos k < pos r := Instr.lt_of_uses (hv.1 (pos r) (hlt r hr)) hU
    refine ⟨?_, hposlt, by rw [hlenQ]; exact hlt r hr⟩
    rw [hsame _ hrk', hQr']
    exact reader_shape (lt_of_le_of_lt (Nat.zero_le _) hkQ) hQknl hnlQ hU
  obtain ⟨R1, hk1, hl1⟩ := rd r₁ hr₁ hu₁
  obtain ⟨R2, hk2, hl2⟩ := rd r₂ hr₂ hu₂
  rcases R1 with R1 | ⟨o, t', a', h1⟩
  · rcases R2 with R2 | ⟨o, t', a', h2⟩
    · exact case_shared_sum hM'' hne hxn hyn hxy hn'' hyj hcc hk1 hl1 hk2 hl2
        (fun h => h12 (hinj r₁ hr₁ r₂ hr₂ h)) R1 R2
    · exact case_sum_priv hM'' hne hxn hyn hxy hn'' hyj hjl hcc hk2 hl2 h2
  · exact case_sum_priv hM'' hne hxn hyn hxy hn'' hyj hjl hcc hk1 hl1 h1

end dispatch

end DenseMcsp
