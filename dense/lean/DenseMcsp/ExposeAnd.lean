/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeVary
import DenseMcsp.CaseDistinct
import DenseMcsp.CaseDistinctXor
import DenseMcsp.CaseDistinctAnd
import DenseMcsp.CaseProduct
import DenseMcsp.CaseReaders
import DenseMcsp.CaseSource

set_option linter.unusedSectionVars false

/-!
# The chosen AND gate (twentieth part)

The chosen gate is an AND gate `G` over two sources `x < y`. Sort the readers of `x`, `y` and
`G` and apply one of the case theorems.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section and

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

omit [Fintype ι] [DecidableEq ι] in
/-- A source feeds nothing: nothing is fed into a source. -/
theorem src_not_fed {a : Form ι} {n : ℕ} (hn : P.node n = .source a) {m : ℕ} :
    ¬ Feeds P m n := by
  rintro ⟨-, h⟩
  rw [hn] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem src_not_reached {a : Form ι} {n : ℕ} (hn : P.node n = .source a) {m : ℕ} :
    ¬ Relation.TransGen (Feeds P) m n := by
  intro h
  obtain ⟨k, -, hk⟩ := Relation.TransGen.tail'_iff.1 h
  exact src_not_fed hn hk

/-- The output is not `G` when a gate `J` that does not read `G` is needed. -/
theorem and_G_not_out (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    {x y G : ℕ} (cfg : AndCfg P x y G) {J : ℕ} (hJl : J < P.len) (hJG : J ≠ G)
    (hJg : ∃ (o : Research.B2.Gate) (u w : Lit), P.node J = .gate o u w)
    (hnJ : ¬ (P.node J).Uses G) : ¬ P.out.IsRef G := by
  intro h
  have hJc : 0 < (P.node J).cost := by
    obtain ⟨o, u, w, hn⟩ := hJg
    rw [hn]; simp [Instr.cost]
  obtain ⟨a, ha⟩ := cfg.src_x
  obtain ⟨b, hb⟩ := cfg.src_y
  obtain ⟨op, s, t, hGn, -⟩ := cfg.gate
  obtain ⟨t', ht, hrt, hto⟩ := hM.reaches_out hz P.len J (by omega) hJl hJc
  have htG : t' = G := lit_isRef_unique hto h
  subst htG
  rcases hrt with rfl | hrt
  · exact hJG rfl
  · obtain ⟨n, hn, hf⟩ := Relation.TransGen.tail'_iff.1 hrt
    have hnxy : n = x ∨ n = y := by
      have := hf.2
      rw [hGn] at this
      rcases this with h | h
      · exact Or.inl (by simpa [Lit.IsRef] using h.symm)
      · exact Or.inr (by simpa [Lit.IsRef] using h.symm)
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hn with h1 | h1
    · subst h1
      rcases hnxy with rfl | rfl
      · obtain ⟨o, u, w, hn⟩ := hJg; rw [ha] at hn; cases hn
      · obtain ⟨o, u, w, hn⟩ := hJg; rw [hb] at hn; cases hn
    · rcases hnxy with rfl | rfl
      · exact src_not_reached ha h1
      · exact src_not_reached hb h1

/-- Distinct second readers of `x` and `y`, neither reading `G`. -/
theorem and_distinct (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnf : ¬ P.Final E) {x y G : ℕ} (cfg : AndCfg P x y G) {Jx Jy : ℕ}
    (hJxl : Jx < P.len) (hJyl : Jy < P.len) (hJxG : Jx ≠ G) (hJyG : Jy ≠ G) (hJxy : Jx ≠ Jy)
    (hJxn : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node Jx = .gate o u w ∧
      (u = .ref x t ∨ w = .ref x t))
    (hJyn : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node Jy = .gate o u w ∧
      ((u = .ref y t ∧ ¬ w.IsRef y) ∨ (w = .ref y t ∧ ¬ u.IsRef y)))
    (hnGx : ¬ (P.node Jx).Uses G) (hnGy : ¬ (P.node Jy).Uses G)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ Jy → ¬ (P.node m).Uses y) : Frag φ P E 0 := by
  classical
  obtain ⟨a, ha⟩ := cfg.src_x
  obtain ⟨b, hb⟩ := cfg.src_y
  obtain ⟨op, s, t, hGn, hGand⟩ := cfg.gate
  have hxy := cfg.xy
  have hyG := cfg.yG hM.1
  have hGl := cfg.gl
  have hyl : y < P.len := lt_trans hyG hGl
  have hxl : x < P.len := lt_trans hxy hyl
  obtain ⟨ox, ux, wx, tx, hxn, hxu⟩ := hJxn
  obtain ⟨oy, uy, wy, ty, hyn, hyu⟩ := hJyn
  have hxJx : x ≠ Jx := fun h => by subst h; rw [ha] at hxn; cases hxn
  have hyJx : y ≠ Jx := fun h => by subst h; rw [hb] at hxn; cases hxn
  have hxJy : x ≠ Jy := fun h => by subst h; rw [ha] at hyn; cases hyn
  have hyJy : y ≠ Jy := fun h => by subst h; rw [hb] at hyn; cases hyn
  have hxG : x ≠ G := by omega
  have hyG' : y ≠ G := by omega
  have houty := out_not_src hM.1 hnf hb
  have hJxn' : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node Jx = .gate o u w ∧
      (u = .ref x t ∨ w = .ref x t) := ⟨ox, ux, wx, tx, hxn, hxu⟩
  have hJyn' : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node Jy = .gate o u w ∧
      ((u = .ref y t ∧ ¬ w.IsRef y) ∨ (w = .ref y t ∧ ¬ u.IsRef y)) :=
    ⟨oy, uy, wy, ty, hyn, hyu⟩
  have hgx : ∃ (o : Research.B2.Gate) (u w : Lit), P.node Jx = .gate o u w := ⟨ox, ux, wx, hxn⟩
  obtain ⟨p0, q0, r0, hAND⟩ := hGand
  by_cases hord : ∃ Pr < P.len, ∃ (o : Research.B2.Gate) (u w : Lit) (t3 : Bool),
      P.node Pr = .gate o u w ∧ (u = .ref G t3 ∨ w = .ref G t3)
  · obtain ⟨Pr, hPrl, o3, u3, w3, t3, hPrn, hPr⟩ := hord
    have hPrU : (P.node Pr).Uses G := by
      rw [hPrn]; rcases hPr with rfl | rfl <;> simp [Instr.Uses, Lit.IsRef]
    have hGPr : G < Pr := Instr.lt_of_uses (hM.1.1 Pr hPrl) hPrU
    have hJxPr : Jx ≠ Pr := fun h => hnGx (h ▸ hPrU)
    have hJyPr : Jy ≠ Pr := fun h => hnGy (h ▸ hPrU)
    exact case_distinct_ordinary hM hne ha hb hxl hyl hGl hJxl hJyl hPrl (ne_of_lt hxy) hxG
      hxJx hxJy (by omega) hyG' hyJx hyJy (by omega) (Ne.symm hJxG) (Ne.symm hJyG)
      (by omega) hJxy hJxPr hJyPr hGn hAND hJxn' hJyn' ⟨o3, u3, w3, t3, hPrn, hPr⟩ hUy houty
  · by_cases hpa : ∃ Pn < P.len, ∃ (opP : Research.B2.Gate) (tP : Bool) (aP : Form ι),
        P.node Pn = .priv opP (.ref G tP) aP ∧ AndOp opP
    · obtain ⟨Pn, hPnl, opP, tP, aP, hPn, hPAnd⟩ := hpa
      obtain ⟨pp, qq, rP, hPAND⟩ := hPAnd
      have hPnU : (P.node Pn).Uses G := by rw [hPn]; simp [Instr.Uses, Lit.IsRef]
      have hGPn : G < Pn := Instr.lt_of_uses (hM.1.1 Pn hPnl) hPnU
      have hJxPn : Jx ≠ Pn := fun h => hnGx (h ▸ hPnU)
      have hJyPn : Jy ≠ Pn := fun h => hnGy (h ▸ hPnU)
      have hvarY : ∀ β : Bool, Varies ((a, β) :: E) b := fun β =>
        hM.second_varies hne ha hb hxy hyl β
      exact case_distinct_and hM hne ha hb hxl hyl hGl hJxl hJyl hPnl (ne_of_lt hxy) hxG
        hxJx hxJy hyG' hyJx hyJy (Ne.symm hJxG) (Ne.symm hJyG) hJxy hGn hAND hJxn' hJyn' hPn
        hPAND hUy houty hvarY
    · let R : Finset ℕ := (range P.len).filter fun m => (P.node m).Uses G
      have hRmem : ∀ m, m ∈ R ↔ m < P.len ∧ (P.node m).Uses G := by
        intro m; simp [R]
      refine case_distinct_xor hM hne R ha hb hxl hyl hGl hJxl hJyl (ne_of_lt hxy) hxG hxJx
        hxJy hyG' hyJx hyJy (Ne.symm hJxG) (Ne.symm hJyG) hJxy hGn hAND hJxn' hJyn'
        (fun m hm => ((hRmem m).1 hm).1) ?_ ?_ (and_G_not_out hM hz cfg hJxl hJxG hgx hnGx)
        hUy houty
      · intro m hm
        obtain ⟨hml, hmu⟩ := (hRmem m).1 hm
        rcases reader_kind hz hml hmu with ⟨o, u, w, t, hn, hh⟩ | ⟨o, t, a', hn⟩
        · exact absurd ⟨m, hml, o, u, w, t, hn, hh⟩ hord
        · rcases hM.priv_class hml hn with hx | hAndOp
          · obtain ⟨c, hc⟩ := hx
            exact ⟨o, t, a', c, hn, hc⟩
          · exact absurd ⟨m, hml, o, t, a', hn, hAndOp⟩ hpa
      · intro m hml hmR hu
        exact hmR ((hRmem m).2 ⟨hml, hu⟩)

/-- A gate that reads `z` reads it once, through a reference. -/
theorem gate_reads_once (hM : Minimal E φ P) {J z : ℕ} (hJl : J < P.len)
    {o : Research.B2.Gate} {u w : Lit} (hn : P.node J = .gate o u w)
    (hu : (P.node J).Uses z) :
    ∃ t, (u = .ref z t ∧ ¬ w.IsRef z) ∨ (w = .ref z t ∧ ¬ u.IsRef z) := by
  obtain ⟨i, j, s, t, rfl, rfl, hij⟩ := hM.gate_args hJl hn
  rw [hn] at hu
  rcases hu with h | h
  · simp only [Lit.IsRef] at h
    subst h
    exact ⟨s, Or.inl ⟨rfl, by simp only [Lit.IsRef]; omega⟩⟩
  · simp only [Lit.IsRef] at h
    subst h
    exact ⟨t, Or.inr ⟨rfl, by simp only [Lit.IsRef]; omega⟩⟩

/-- Both sources have exactly one reader besides `G`. -/
theorem and_two_readers (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnf : ¬ P.Final E) {x y G : ℕ} (cfg : AndCfg P x y G) {Jx Jy : ℕ}
    (hJxl : Jx < P.len) (hJyl : Jy < P.len) (hJxG : Jx ≠ G) (hJyG : Jy ≠ G)
    (hJxu : (P.node Jx).Uses x) (hJyu : (P.node Jy).Uses y)
    (hJxg : ∃ (o : Research.B2.Gate) (u w : Lit), P.node Jx = .gate o u w)
    (hJyg : ∃ (o : Research.B2.Gate) (u w : Lit), P.node Jy = .gate o u w)
    (hUx : ∀ m < P.len, m ≠ G → m ≠ Jx → ¬ (P.node m).Uses x)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ Jy → ¬ (P.node m).Uses y) : Frag φ P E 0 := by
  classical
  obtain ⟨a, ha⟩ := cfg.src_x
  obtain ⟨b, hb⟩ := cfg.src_y
  obtain ⟨op, s, t, hGn, hGand⟩ := cfg.gate
  have hxy := cfg.xy
  have hyG := cfg.yG hM.1
  have hGl := cfg.gl
  obtain ⟨ox, ux, wx, hxn⟩ := hJxg
  obtain ⟨oy, uy, wy, hyn⟩ := hJyg
  have hxy_lt : x < Jx := Instr.lt_of_uses (hM.1.1 Jx hJxl) hJxu
  have hyJy : y < Jy := Instr.lt_of_uses (hM.1.1 Jy hJyl) hJyu
  by_cases hJ : Jx = Jy
  · subst hJ
    obtain ⟨i, j, s', t', hu1, hw1, hij⟩ := hM.gate_args hJxl hxn
    have hUx' : i = x ∨ j = x := by
      rw [hxn] at hJxu
      rcases hJxu with h | h
      · rw [hu1] at h; exact Or.inl (by simpa [Lit.IsRef] using h)
      · rw [hw1] at h; exact Or.inr (by simpa [Lit.IsRef] using h)
    have hUy' : i = y ∨ j = y := by
      rw [hxn] at hJyu
      rcases hJyu with h | h
      · rw [hu1] at h; exact Or.inl (by simpa [Lit.IsRef] using h)
      · rw [hw1] at h; exact Or.inr (by simpa [Lit.IsRef] using h)
    have hij' : (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by omega
    subst hu1; subst hw1
    rcases hM.gate_class hJxl hxn with hX | hA
    · exact and_shared_xor hM hne hz cfg hJxl hJxG hxn hij' hX
    · exact and_shared_and hM hne hnf cfg hJxl hJxG hxn hij' hA hUx hUy
  · by_cases hRx : (P.node Jx).Uses G
    · -- `Jx` reads `x` and `G`
      obtain ⟨i, j, s', t', hu1, hw1, hij⟩ := hM.gate_args hJxl hxn
      have hGJx : G < Jx := Instr.lt_of_uses (hM.1.1 Jx hJxl) hRx
      have hxG' : x ≠ G := by omega
      have hxn' := hxn
      rw [hu1, hw1] at hxn'
      have hUx' : i = x ∨ j = x := by
        rw [hxn] at hJxu
        rcases hJxu with h | h
        · rw [hu1] at h; exact Or.inl (by simpa [Lit.IsRef] using h)
        · rw [hw1] at h; exact Or.inr (by simpa [Lit.IsRef] using h)
      have hUG' : i = G ∨ j = G := by
        rw [hxn] at hRx
        rcases hRx with h | h
        · rw [hu1] at h; exact Or.inl (by simpa [Lit.IsRef] using h)
        · rw [hw1] at h; exact Or.inr (by simpa [Lit.IsRef] using h)
      obtain ⟨oy', uy', wy', t2, hyn', hyu'⟩ : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool),
          P.node Jy = .gate o u w ∧ (u = .ref y t ∨ w = .ref y t) := by
        obtain ⟨t2, h2⟩ := gate_reads_once hM hJyl hyn hJyu
        exact ⟨oy, uy, wy, t2, hyn, by rcases h2 with h | h; exact Or.inl h.1; exact Or.inr h.1⟩
      refine case_product_reader hM hne ha hb (lt_trans hxy hyG) hxy_lt hyG hGl
        (lt_trans hyG hGJx) hJxl hyJy hJyl (ne_of_lt hGJx) (Ne.symm hJyG) hJ
        ⟨op, _, _, s, t, hGn, Or.inl ⟨rfl, rfl⟩⟩ ?_ ⟨oy', uy', wy', t2, hyn', hyu'⟩
      have hi : i = x ∨ i = G := by omega
      have hj : j = x ∨ j = G := by omega
      refine ⟨ox, _, _, hxn', ⟨s', ?_⟩, ⟨t', ?_⟩⟩
      · rcases hi with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h])
      · rcases hj with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h])
    · by_cases hRy : (P.node Jy).Uses G
      · obtain ⟨i, j, s', t', hu1, hw1, hij⟩ := hM.gate_args hJyl hyn
        have hGJy : G < Jy := Instr.lt_of_uses (hM.1.1 Jy hJyl) hRy
        have hyn' := hyn
        rw [hu1, hw1] at hyn'
        have hUy' : i = y ∨ j = y := by
          rw [hyn] at hJyu
          rcases hJyu with h | h
          · rw [hu1] at h; exact Or.inl (by simpa [Lit.IsRef] using h)
          · rw [hw1] at h; exact Or.inr (by simpa [Lit.IsRef] using h)
        have hUG' : i = G ∨ j = G := by
          rw [hyn] at hRy
          rcases hRy with h | h
          · rw [hu1] at h; exact Or.inl (by simpa [Lit.IsRef] using h)
          · rw [hw1] at h; exact Or.inr (by simpa [Lit.IsRef] using h)
        obtain ⟨ox', ux', wx', t1, hxn', hxu'⟩ : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool),
            P.node Jx = .gate o u w ∧ (u = .ref x t ∨ w = .ref x t) := by
          obtain ⟨t1, h1⟩ := gate_reads_once hM hJxl hxn hJxu
          exact ⟨ox, ux, wx, t1, hxn, by rcases h1 with h | h; exact Or.inl h.1; exact Or.inr h.1⟩
        have hi : i = y ∨ i = G := by omega
        have hj : j = y ∨ j = G := by omega
        refine case_product_reader hM hne hb ha hyG hyJy (lt_trans hxy hyG) hGl
          (lt_trans hxy hyJy) hJyl hxy_lt hJxl (ne_of_lt hGJy) (Ne.symm hJxG) (Ne.symm hJ)
          ⟨op, _, _, t, s, hGn, Or.inr ⟨rfl, rfl⟩⟩ ?_ ⟨ox', ux', wx', t1, hxn', hxu'⟩
        refine ⟨oy, _, _, hyn', ⟨s', ?_⟩, ⟨t', ?_⟩⟩
        · rcases hi with h | h
          · exact Or.inl (by rw [h])
          · exact Or.inr (by rw [h])
        · rcases hj with h | h
          · exact Or.inl (by rw [h])
          · exact Or.inr (by rw [h])
      · exact and_distinct hM hne hz hnf cfg hJxl hJyl hJxG hJyG hJ
          (by obtain ⟨t1, h1⟩ := gate_reads_once hM hJxl hxn hJxu
              exact ⟨ox, ux, wx, t1, hxn, by rcases h1 with h | h; exact Or.inl h.1; exact Or.inr h.1⟩)
          (by obtain ⟨t2, h2⟩ := gate_reads_once hM hJyl hyn hJyu
              exact ⟨oy, uy, wy, t2, hyn, h2⟩) hRx hRy hUy

/-- Counting the readers of a source: either a private reader or three ordinary readers settle
the case, otherwise there is exactly one more reader. -/
theorem source_readers (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnf : ¬ P.Final E) {x : ℕ} {a : Form ι} (hx : P.node x = .source a) (hxl : x < P.len)
    {G : ℕ} (hGl : G < P.len) {o : Research.B2.Gate} {u w : Lit} {t : Bool}
    (hGn : P.node G = .gate o u w)
    (hh : (u = .ref x t ∧ ¬ w.IsRef x) ∨ (w = .ref x t ∧ ¬ u.IsRef x)) :
    Frag φ P E 0 ∨ ∃ J < P.len, J ≠ G ∧ (P.node J).Uses x ∧
      (∃ (o : Research.B2.Gate) (u w : Lit), P.node J = .gate o u w) ∧
      ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses x := by
  classical
  by_cases hp : ∃ m < P.len, ∃ (o : Research.B2.Gate) (s : Bool) (a' : Form ι),
      P.node m = .priv o (.ref x s) a'
  · obtain ⟨m, hml, o', s', a', hmn⟩ := hp
    exact Or.inl (case_source_priv hM hne hx hmn hml)
  · let R : Finset ℕ := (range P.len).filter fun m => (P.node m).Uses x
    have hRmem : ∀ m, m ∈ R ↔ m < P.len ∧ (P.node m).Uses x := by intro m; simp [R]
    have hgate : ∀ m, m < P.len → (P.node m).Uses x →
        ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node m = .gate o u w ∧
          (u = .ref x t ∨ w = .ref x t) := by
      intro m hm hu
      rcases reader_kind hz hm hu with h | ⟨o', t', a', hn⟩
      · exact h
      · exact absurd ⟨m, hm, o', t', a', hn⟩ hp
    by_cases h3 : 3 ≤ R.card
    · exact Or.inl (case_source_readers hM hne hx hxl (R := R)
        (fun m hm => ((hRmem m).1 hm).1) (fun m hm => by
          obtain ⟨hml, hmu⟩ := (hRmem m).1 hm
          exact hgate m hml hmu) h3)
    · have hGR : G ∈ R := by
        rw [hRmem]
        refine ⟨hGl, ?_⟩
        rw [hGn]
        rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Instr.Uses, Lit.IsRef]
      obtain ⟨J, hJl, hJG, hJu⟩ := hM.source_other_reader hnf hx hGl hGn hh
      refine Or.inr ⟨J, hJl, hJG, hJu, ?_, ?_⟩
      · obtain ⟨o', u', w', t', hn, -⟩ := hgate J hJl hJu
        exact ⟨o', u', w', hn⟩
      · intro m hml hmG hmJ hmu
        apply h3
        have hsub : ({G, J, m} : Finset ℕ) ⊆ R := by
          intro z hz'
          simp only [mem_insert, mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact hGR
          · exact (hRmem _).2 ⟨hJl, hJu⟩
          · exact (hRmem _).2 ⟨hml, hmu⟩
        calc 3 = ({G, J, m} : Finset ℕ).card :=
              (Finset.card_eq_three.2 ⟨G, J, m, Ne.symm hJG, Ne.symm hmG, Ne.symm hmJ, rfl⟩).symm
          _ ≤ R.card := card_le_card hsub

/-- The chosen gate is an AND gate over two sources. -/
theorem and_core (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnf : ¬ P.Final E) {x y G : ℕ} (cfg : AndCfg P x y G) : Frag φ P E 0 := by
  obtain ⟨a, ha⟩ := cfg.src_x
  obtain ⟨b, hb⟩ := cfg.src_y
  obtain ⟨op, s, t, hGn, hGand⟩ := cfg.gate
  have hxy := cfg.xy
  have hyG := cfg.yG hM.1
  have hGl := cfg.gl
  have hyl : y < P.len := lt_trans hyG hGl
  have hxl : x < P.len := lt_trans hxy hyl
  rcases source_readers hM hne hz hnf ha hxl hGl hGn
      (Or.inl ⟨rfl, by simp only [Lit.IsRef]; omega⟩) with h | ⟨Jx, hJxl, hJxG, hJxu, hJxg, hUx⟩
  · exact h
  rcases source_readers hM hne hz hnf hb hyl hGl hGn
      (Or.inr ⟨rfl, by simp only [Lit.IsRef]; omega⟩) with h | ⟨Jy, hJyl, hJyG, hJyu, hJyg, hUy⟩
  · exact h
  exact and_two_readers hM hne hz hnf ⟨hxy, hGl, ⟨a, ha⟩, ⟨b, hb⟩, ⟨op, s, t, hGn, hGand⟩⟩
    hJxl hJyl hJxG hJyG hJxu hJyu hJxg hJyg hUx hUy

/-- The chosen gate is an AND gate. -/
theorem dispatch_and (hM : Minimal E φ P) (hne : ∃ X, InCell E X) (hnf : ¬ P.Final E)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false)
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j)
    {op : Research.B2.Gate} {p q : ℕ} {s t : Bool}
    (hkn : P.node k = .gate op (.ref p s) (.ref q t)) (hand : AndOp op) (hpq : p ≠ q) :
    Frag φ P E 0 := by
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
  obtain ⟨Q', hM', -, -, hl', hsrc', hzero', -, hgate, -, -, hfrag'⟩ := normalize hMQ
  have hpQ : pos p < Q.len := hlt p hpl
  have hqQ : pos q < Q.len := hlt q hql
  have hkQ : pos k < Q.len := hlt k hk
  have hS1 : Q'.node (pos p) = .source a := (hsrc' _ hpQ a).2 ha
  have hS2 : Q'.node (pos q) = .source b := (hsrc' _ hqQ b).2 hb
  have hQ'k : Q'.node (pos k) = .gate op (.ref (pos p) s) (.ref (pos q) t) :=
    hgate _ hkQ op _ s _ t hQk (by rw [ha]; rfl) (by rw [hb]; rfl)
  have hne_pq : pos p ≠ pos q := fun h => hpq (hinj p hpl q hql h)
  obtain ⟨Q'', hM'', hpr'', hlen'', -, hsame, ⟨op', x, y, s', t', hn'', hxy, hxyeq, -, hand'⟩,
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
  have hz'' : ∀ j < Q''.len, (Q''.node j).isLit = true → Q''.node j = .lit (.const false) := by
    intro j hj hl
    rw [hlenQ] at hj
    by_cases hjk : j = pos k
    · subst hjk; rw [hn''] at hl; simp [Instr.isLit] at hl
    · rw [hsame j hjk] at hl ⊢
      exact hzero' j (hl' ▸ hj) hl
  have hnf'' : ¬ Q''.Final E := fun hF =>
    hnf (Plan.final_transfer hM''.1 hM''.2.1 hM.2.1 hF)
  exact and_core hM'' hne hz'' hnf'' (x := x) (y := y) (G := pos k)
    ⟨hxy, hjl, ⟨ax, hxn⟩, ⟨ay, hyn⟩, ⟨op', s', t', hn'', hand' hand⟩⟩

end and

end DenseMcsp
