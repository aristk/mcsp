/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeDispatch
import DenseMcsp.CaseLine
import DenseMcsp.CaseSum
import DenseMcsp.CaseSumPriv
import DenseMcsp.ExposeOrder

set_option linter.unusedSectionVars false

/-!
# Facts about readers in a minimal plan (eighteenth part)

Facts needed to sort the readers of the arguments of an AND gate: the output is not a source,
every node with a positive price reaches the output, and a source has at least two readers.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section readers

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

/-- The output of a plan that is not final does not read a source. -/
theorem out_not_src (hP : P.Valid) (hnf : ¬ P.Final E) {y : ℕ} {b : Form ι}
    (hy : P.node y = .source b) : ¬ P.out.IsRef y := by
  intro h
  apply hnf
  refine ⟨b, ?_⟩
  cases ho : P.out with
  | const c => rw [ho] at h; exact absurd h (by simp [Lit.IsRef])
  | ref j s =>
    rw [ho] at h
    simp only [Lit.IsRef] at h
    subst h
    have hyl : j < P.len := Lit.lt_of_isRef hP.2 (by rw [ho]; simp [Lit.IsRef])
    refine ⟨s, fun X _ v hv => ?_⟩
    have := hv j hyl
    rw [hy] at this
    simp [Lit.eval, this, Instr.eval]

/-- Every node with a positive price feeds the output through nodes of positive price. -/
theorem Minimal.reaches_out (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false)) :
    ∀ n m, P.len - m ≤ n → m < P.len → 0 < (P.node m).cost →
      ∃ t < P.len, (t = m ∨ Relation.TransGen (Feeds P) m t) ∧ P.out.IsRef t := by
  intro n
  induction n with
  | zero => intro m h hm; omega
  | succ n ih =>
    intro m hn hm hc
    rcases hM.no_dead hm hc with ⟨r, hr, hrm, hu⟩ | hout
    · have hmr : m < r := Instr.lt_of_uses (hM.1.1 r hr) hu
      have hrc : 0 < (P.node r).cost := by
        by_cases hl : (P.node r).isLit = true
        · rw [hz r hr hl] at hu; exact absurd hu (by simp [Instr.Uses, Lit.IsRef])
        · cases hn' : P.node r with
          | source a => rw [hn'] at hu; exact absurd hu (by simp [Instr.Uses])
          | gate o a b => simp [Instr.cost]
          | priv o a f => simp [Instr.cost]
          | lit a => rw [hn'] at hl; simp [Instr.isLit] at hl
      obtain ⟨t, ht, hrt, hto⟩ := ih r (by omega) hr hrc
      refine ⟨t, ht, Or.inr ?_, hto⟩
      have hfeed : Feeds P m r := ⟨hr, hu⟩
      rcases hrt with rfl | hrt
      · exact Relation.TransGen.single hfeed
      · exact Relation.TransGen.head hfeed hrt
    · exact ⟨m, hm, Or.inl rfl, hout⟩

/-- A source read by a gate has another reader or is the output. -/
theorem Minimal.source_other_reader (hM : Minimal E φ P) (hnf : ¬ P.Final E) {y : ℕ}
    {b : Form ι} (hy : P.node y = .source b) {G : ℕ} (hGl : G < P.len)
    {o : Research.B2.Gate} {u w : Lit} {t : Bool} (hGn : P.node G = .gate o u w)
    (h : (u = .ref y t ∧ ¬ w.IsRef y) ∨ (w = .ref y t ∧ ¬ u.IsRef y)) :
    ∃ m < P.len, m ≠ G ∧ (P.node m).Uses y := by
  by_contra hcon
  push Not at hcon
  have hB := hM.1.1 G hGl
  rw [hGn] at hB
  have hyG : y < G := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simpa [Lit.Below] using hB.1
    · simpa [Lit.Below] using hB.2
  have hyl : y < P.len := lt_trans hyG hGl
  obtain ⟨Q, hQv, hQc, hQp⟩ := fold_plan hM.1 hM.2.1 hy (ne_of_lt hyG) hyl hGl hGn h hcon
    (out_not_src hM.1 hnf hy)
  have := hM.2.2 Q hQv hQc
  omega

/-- Feeding goes up. -/
theorem feeds_lt (hP : P.Valid) {a b : ℕ} (h : Relation.TransGen (Feeds P) a b) : a < b := by
  induction h with
  | single h => exact Instr.lt_of_uses (hP.1 _ h.1) h.2
  | tail _ h ih => exact lt_trans ih (Instr.lt_of_uses (hP.1 _ h.1) h.2)

/-- Evaluation of a gate that is an AND up to complements. -/
theorem and_eval {op : Research.B2.Gate} (h : AndOp op) (s t : Bool) :
    ∃ (P Q r : Bool), ∀ a b : Bool, op (xor a s) (xor b t) = xor (decide (a = P ∧ b = Q)) r := by
  obtain ⟨p0, q0, r, h⟩ := h
  refine ⟨xor p0 s, xor q0 t, r, fun a b => ?_⟩
  rw [h]
  cases a <;> cases b <;> cases s <;> cases t <;> cases p0 <;> cases q0 <;> cases r <;> rfl

/-- The configuration of an AND gate over two sources. -/
structure AndCfg (M : Plan ι) (x y G : ℕ) : Prop where
  xy : x < y
  gl : G < M.len
  src_x : ∃ a, M.node x = .source a
  src_y : ∃ b, M.node y = .source b
  gate : ∃ (op : Research.B2.Gate) (s t : Bool),
    M.node G = .gate op (.ref x s) (.ref y t) ∧ AndOp op

theorem AndCfg.yG {M : Plan ι} (hM : M.Valid) {x y G : ℕ} (h : AndCfg M x y G) : y < G := by
  obtain ⟨op, s, t, hn, -⟩ := h.gate
  have := hM.1 G h.gl
  rw [hn] at this
  simpa [Instr.Below, Lit.Below] using this.2

/-- Both sources are read by the same AND gate as well as by `G`. -/
theorem and_shared_and (hM : Minimal E φ P) (hne : ∃ X, InCell E X) (hnf : ¬ P.Final E)
    {x y G : ℕ} (cfg : AndCfg P x y G) {J : ℕ} {o : Research.B2.Gate} {i j : ℕ} {s' t' : Bool}
    (hJl : J < P.len) (hJG : J ≠ G) (hJn : P.node J = .gate o (.ref i s') (.ref j t'))
    (hij : (i = x ∧ j = y) ∨ (i = y ∧ j = x)) (hAnd : AndOp o)
    (hUx : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses x)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses y) : Frag φ P E 0 := by
  obtain ⟨a, ha⟩ := cfg.src_x
  obtain ⟨b, hb⟩ := cfg.src_y
  obtain ⟨op, s, t, hGn, hGand⟩ := cfg.gate
  have hyG := cfg.yG hM.1
  have hBJ := hM.1.1 J hJl
  rw [hJn] at hBJ
  have hij_lt : i < J ∧ j < J := by simpa [Instr.Below, Lit.Below] using hBJ
  have hxJ : x < J := by rcases hij with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> omega
  have hyJ : y < J := by rcases hij with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> omega
  have hxl : x < P.len := lt_trans cfg.xy (lt_trans hyG cfg.gl)
  have hyl : y < P.len := lt_trans hyG cfg.gl
  obtain ⟨P1, Q1, r1, h1⟩ := and_eval hGand s t
  have hGe : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node G).eval X v = xor (decide (v x = P1 ∧ v y = Q1)) r1 := by
    intro X v
    rw [hGn]; exact h1 (v x) (v y)
  obtain ⟨P2, Q2, r2, hJe⟩ : ∃ P2 Q2 r2 : Bool, ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node J).eval X v = xor (decide (v x = P2 ∧ v y = Q2)) r2 := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨P2, Q2, r2, h2⟩ := and_eval hAnd s' t'
      exact ⟨P2, Q2, r2, fun X v => by rw [hJn]; exact h2 (v i) (v j)⟩
    · obtain ⟨P2, Q2, r2, h2⟩ := and_eval hAnd s' t'
      exact ⟨Q2, P2, r2, fun X v => by
        rw [hJn]
        show o (xor (v i) s') (xor (v j) t') = _
        rw [h2 (v i) (v j)]
        simp [and_comm]⟩
  have hxG : x < G := lt_trans cfg.xy hyG
  exact case_two_ands hM hne ha hb hxl hyl cfg.gl hJl (ne_of_lt hxG) (ne_of_lt hxJ)
    (ne_of_lt hyG) (ne_of_lt hyJ) (Ne.symm hJG) (ne_of_lt cfg.xy) cfg.xy hxG hxJ hyG hyJ
    (by rw [hGn]; rfl) (by rw [hJn]; rfl) hUx hUy
    (out_not_src hM.1 hnf ha) (out_not_src hM.1 hnf hb) hGe hJe

omit [Fintype ι] [DecidableEq ι] in
theorem lit_isRef_unique {l : Lit} {a b : ℕ} (ha : l.IsRef a) (hb : l.IsRef b) : a = b := by
  cases l <;> simp_all [Lit.IsRef]

/-- Nothing that reads only `x` and `y` can be reached from `G`; in particular, the output is
not another gate over `x` and `y` while `G` is needed. -/
theorem and_other_not_out (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    {x y G : ℕ} (cfg : AndCfg P x y G) {J : ℕ} (hJG : J ≠ G)
    (hJxy : ∀ n, (P.node J).Uses n → n = x ∨ n = y) : ¬ P.out.IsRef J := by
  intro h
  obtain ⟨op, s, t, hGn, -⟩ := cfg.gate
  have hyG := cfg.yG hM.1
  obtain ⟨t', ht, hrt, hto⟩ := hM.reaches_out hz P.len G (by omega) cfg.gl
    (by rw [hGn]; simp [Instr.cost])
  have htJ : t' = J := lit_isRef_unique hto h
  subst htJ
  rcases hrt with rfl | hrt
  · exact hJG rfl
  · obtain ⟨n, hn, hf⟩ := Relation.TransGen.tail'_iff.1 hrt
    have hnxy := hJxy n hf.2
    have hGn' : G < n ∨ G = n := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hn with h | h
      · exact Or.inr h.symm
      · exact Or.inl (feeds_lt hM.1 h)
    have := cfg.xy
    omega

/-- A reader of `K` is a gate or a private gate, each reading `K` through a reference. -/
theorem reader_kind
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    {r K : ℕ} (hr : r < P.len) (hu : (P.node r).Uses K) :
    (∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node r = .gate o u w ∧
      (u = .ref K t ∨ w = .ref K t)) ∨
    ∃ (o : Research.B2.Gate) (t : Bool) (a' : Form ι), P.node r = .priv o (.ref K t) a' := by
  cases hn : P.node r with
  | source a => rw [hn] at hu; exact absurd hu (by simp [Instr.Uses])
  | lit u =>
    have := hz r hr (by rw [hn]; rfl)
    rw [hn] at this hu
    cases this
    exact absurd hu (by simp [Instr.Uses, Lit.IsRef])
  | gate o u w =>
    left
    rw [hn] at hu
    rcases hu with h | h
    · cases u with
      | const b => exact False.elim h
      | ref j t => simp only [Lit.IsRef] at h; subst h; exact ⟨o, _, _, t, rfl, Or.inl rfl⟩
    · cases w with
      | const b => exact False.elim h
      | ref j t => simp only [Lit.IsRef] at h; subst h; exact ⟨o, _, _, t, rfl, Or.inr rfl⟩
  | priv o u a' =>
    right
    rw [hn] at hu
    cases u with
    | const b => exact False.elim hu
    | ref j t =>
      have hu' : Lit.IsRef K (.ref j t) := hu
      simp only [Lit.IsRef] at hu'
      subst hu'
      exact ⟨o, t, a', rfl⟩

/-- Both sources are read by the same XOR gate `J = x ⊕ y` (arguments in increasing order) and
`G`. -/
theorem and_shared_xor_ord (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    {x y G : ℕ} (cfg : AndCfg P x y G) {J : ℕ} {o : Research.B2.Gate} {s' t' : Bool}
    (hJl : J < P.len) (hJG : J ≠ G) (hJn : P.node J = .gate o (.ref x s') (.ref y t'))
    (hXor : XorOp o) : Frag φ P E 0 := by
  obtain ⟨a, ha⟩ := cfg.src_x
  obtain ⟨b, hb⟩ := cfg.src_y
  obtain ⟨op, s, t, hGn, hGand⟩ := cfg.gate
  have hyG := cfg.yG hM.1
  have hBJ := hM.1.1 J hJl
  rw [hJn] at hBJ
  have hyJ : y < J := by simpa [Instr.Below, Lit.Below] using hBJ.2
  obtain ⟨c, hc⟩ := hXor
  have hout : ¬ P.out.IsRef J := and_other_not_out hM hz cfg hJG (fun n hn => by
    rw [hJn] at hn
    rcases hn with h | h
    · exact Or.inl (by simpa [Lit.IsRef] using h.symm)
    · exact Or.inr (by simpa [Lit.IsRef] using h.symm))
  have hJc : 0 < (P.node J).cost := by rw [hJn]; simp [Instr.cost]
  rcases hM.no_dead hJl hJc with ⟨r, hr, hrJ, hu⟩ | hh
  · have hJr : J < r := Instr.lt_of_uses (hM.1.1 r hr) hu
    have hGr : G ≠ r := by
      intro h
      subst h
      rw [hGn] at hu
      have hxy := cfg.xy
      rcases hu with h | h <;> simp [Lit.IsRef] at h <;> omega
    rcases reader_kind hz hr hu with hRg | ⟨oP, tP, a', hP⟩
    · exact case_product_xor hM hne ha hb cfg.xy hJn hyJ hc hJr hr cfg.gl hyG (Ne.symm hJG) hGr hRg
        ⟨op, _, _, hGn, ⟨s, Or.inl rfl⟩, ⟨t, Or.inr rfl⟩⟩
    · exact case_sum_priv hM hne ha hb cfg.xy hJn hyJ hJl hc hJr hr hP
  · exact absurd hh hout

/-- The same for either order of the arguments of `J`. -/
theorem and_shared_xor (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    {x y G : ℕ} (cfg : AndCfg P x y G) {J : ℕ} {o : Research.B2.Gate} {i j : ℕ} {s' t' : Bool}
    (hJl : J < P.len) (hJG : J ≠ G) (hJn : P.node J = .gate o (.ref i s') (.ref j t'))
    (hij : (i = x ∧ j = y) ∨ (i = y ∧ j = x)) (hXor : XorOp o) : Frag φ P E 0 := by
  have hxy := cfg.xy
  have hijne : i ≠ j := by rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hyG := cfg.yG hM.1
  obtain ⟨P', hM', hpr, hlen, hout, hsame, ⟨op', x', y', s'', t'', hn', hlt, hxy', hxor', -⟩,
    hfrag⟩ := hM.order_gate hJl hJn hijne
  have hJx : J ≠ x := by
    have := hM.1.1 J hJl
    rw [hJn] at this
    have h2 : i < J ∧ j < J := by simpa [Instr.Below, Lit.Below] using this
    omega
  have hJy : J ≠ y := by
    have := hM.1.1 J hJl
    rw [hJn] at this
    have h2 : i < J ∧ j < J := by simpa [Instr.Below, Lit.Below] using this
    omega
  have hxx : x' = x ∧ y' = y := by rcases hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hx', hy'⟩ := hxx
  subst hx'; subst hy'
  have cfg' : AndCfg P' x' y' G := by
    refine ⟨cfg.xy, by rw [hlen]; exact cfg.gl, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := cfg.src_x
      exact ⟨a, by rw [hsame x' (Ne.symm hJx)]; exact ha⟩
    · obtain ⟨b, hb⟩ := cfg.src_y
      exact ⟨b, by rw [hsame y' (Ne.symm hJy)]; exact hb⟩
    · obtain ⟨op, s, t, hGn, hGand⟩ := cfg.gate
      exact ⟨op, s, t, by rw [hsame G hJG.symm]; exact hGn, hGand⟩
  have hz' : ∀ j < P'.len, (P'.node j).isLit = true → P'.node j = .lit (.const false) := by
    intro k hk hl
    rw [hlen] at hk
    by_cases hkJ : k = J
    · subst hkJ; rw [hn'] at hl; simp [Instr.isLit] at hl
    · rw [hsame k hkJ] at hl ⊢; exact hz k hk hl
  exact hfrag 0 (and_shared_xor_ord hM' hne hz' cfg' (by rw [hlen]; exact hJl) hJG hn'
    (hxor' hXor))

end readers

end DenseMcsp
