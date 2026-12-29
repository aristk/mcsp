/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseSumPriv

set_option linter.unusedSectionVars false

/-!
# A product of sources whose second reader uses the product (§3.3)

The chosen gate `G` reads the sources `x < y`. A reader `Jx` of `x` also reads `G`, and a
reader `Jy` of `y` is another ordinary gate. Ask the source `y`. On either answer `y` is a
constant, `G` is a literal of `x`, and then `Jx` is a function of `x` alone, hence a literal,
and `Jy` is unary. The savings are `y` (6), `G`, `Jx`, `Jy` (1 each): credits `9, 9`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A literal that is a constant or a literal of `x`. -/
def XLit (x : ℕ) (l : Lit) : Prop := (∃ k, l = .const k) ∨ (∃ k, l = .ref x k)

set_option maxRecDepth 100000 in
theorem gate_lin : ∀ (o : Research.B2.Gate) (au aw ku kw : Bool),
    (∃ k, ∀ p, o (xor (au && p) ku) (xor (aw && p) kw) = k) ∨
      (∃ k, ∀ p, o (xor (au && p) ku) (xor (aw && p) kw) = xor p k) := by
  decide

/-- The gate of `x` and `y`, after fixing `y = β`, is a literal of `x`. -/
theorem gate_fix_x {r x y : ℕ} {o : Research.B2.Gate} {u w : Lit} (hxr : x < r) (β : Bool)
    (h : ∃ s t, (u = .ref x s ∧ w = .ref y t) ∨ (u = .ref y t ∧ w = .ref x s)) :
    ∃ l : Lit, XLit x l ∧ l.Below r ∧ ∀ (X : ι → Bool) (v : ℕ → Bool), v y = β →
      (Instr.gate o u w : Instr ι).eval X v = l.eval v := by
  obtain ⟨s, t, h | h⟩ := h
  · obtain ⟨rfl, rfl⟩ := h
    rcases gate_fix_right o (xor β t) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨.const k, Or.inl ⟨k, rfl⟩, trivial, fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
    · refine ⟨.ref x (xor s k), Or.inr ⟨_, rfl⟩, hxr, fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      rw [hk]
      exact Bool.xor_assoc _ _ _
  · obtain ⟨rfl, rfl⟩ := h
    rcases gate_fix_left o (xor β t) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨.const k, Or.inl ⟨k, rfl⟩, trivial, fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
    · refine ⟨.ref x (xor s k), Or.inr ⟨_, rfl⟩, hxr, fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      rw [hk]
      exact Bool.xor_assoc _ _ _

/-- A gate of `x` and `G`, where `G` is already a literal of `x`, is a literal of `x`. -/
theorem gate_lin_simp {r x G : ℕ} (hxr : x < r) (o : Research.B2.Gate) {u w lG : Lit}
    (hG : XLit x lG) (hu : ∃ s, u = .ref x s ∨ u = .ref G s)
    (hw : ∃ s, w = .ref x s ∨ w = .ref G s) :
    ∃ l : Lit, l.Below r ∧ ∀ v : ℕ → Bool, v G = lG.eval v →
      o (u.eval v) (w.eval v) = l.eval v := by
  have key : ∀ z : Lit, (∃ s, z = .ref x s ∨ z = .ref G s) →
      ∃ a k : Bool, ∀ v : ℕ → Bool, v G = lG.eval v → z.eval v = xor (a && v x) k := by
    intro z ⟨s, h⟩
    rcases h with h | h
    · exact ⟨true, s, fun v _ => by rw [h]; simp [Lit.eval]⟩
    · rcases hG with ⟨k0, rfl⟩ | ⟨k0, rfl⟩
      · exact ⟨false, xor k0 s, fun v hv => by rw [h]; simp [Lit.eval, hv]⟩
      · exact ⟨true, xor k0 s, fun v hv => by
          rw [h]; simp only [Lit.eval, hv]; simp⟩
  obtain ⟨au, ku, hu'⟩ := key u hu
  obtain ⟨aw, kw, hw'⟩ := key w hw
  rcases gate_lin o au aw ku kw with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨.const k, trivial, fun v hv => ?_⟩
    rw [hu' v hv, hw' v hv]
    exact hk _
  · refine ⟨.ref x k, hxr, fun v hv => ?_⟩
    rw [hu' v hv, hw' v hv]
    exact hk _

theorem case_product_reader {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y G Jx Jy : ℕ} {a b : Form ι}
    (_hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxG : x < G) (hxJx : x < Jx) (hyG : y < G) (hGl : G < P.len) (hyJx : y < Jx) (hJxl : Jx < P.len)
    (hyJy : y < Jy) (hJyl : Jy < P.len) (hGJx : G ≠ Jx) (hGJy : G ≠ Jy) (hJxy : Jx ≠ Jy)
    (hGn : ∃ (o : Research.B2.Gate) (u w : Lit) (s t : Bool), P.node G = .gate o u w ∧
      ((u = .ref x s ∧ w = .ref y t) ∨ (u = .ref y t ∧ w = .ref x s)))
    (hJxn : ∃ (o : Research.B2.Gate) (u w : Lit), P.node Jx = .gate o u w ∧
      (∃ s, u = .ref x s ∨ u = .ref G s) ∧ (∃ s, w = .ref x s ∨ w = .ref G s))
    (hJyn : ∃ (o : Research.B2.Gate) (u w : Lit) (t : Bool), P.node Jy = .gate o u w ∧
      (u = .ref y t ∨ w = .ref y t)) : Frag φ P E 0 := by
  have hyl : y < P.len := lt_trans hyG hGl
  have hxl : x < P.len := lt_trans hxG hGl
  have hcost : (P.node y).cost = 6 := by rw [hy]; rfl
  -- the source varies
  have hvar : Varies E b := by
    by_contra hnv
    obtain ⟨X0, hX0⟩ := hne
    refine hM.improve hyl (.lit (.const (b.bit X0))) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hyl _ ?_
    intro X hX v _
    rw [hy]
    exact const_of_not_varies hnv hX hX0
  have branch : ∀ β : Bool, ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((b, β) :: E) φ ∧
      Q.price + 9 = P.price := by
    intro β
    obtain ⟨oG, uG, wG, sG, tG, hnG, hshape⟩ := hGn
    obtain ⟨oX, uX, wX, hnX, huX, hwX⟩ := hJxn
    obtain ⟨oY, uY, wY, tY, hnY, huY⟩ := hJyn
    obtain ⟨lG, hlGx, hlGB, hlG⟩ := gate_fix_x (ι := ι) (o := oG) (r := G) hxG
      β ⟨sG, tG, hshape⟩
    obtain ⟨lX, hlXB, hlX⟩ := gate_lin_simp (r := Jx) hxJx oX hlGx huX hwX
    have hBY : (Instr.gate oY uY wY : Instr ι).Below Jy := by
      have := hM.1.1 Jy hJyl
      rwa [hnY] at this
    obtain ⟨lY, hlYB, hlY⟩ := gate_fix_simp (ι := ι) β tY hBY huY
    let g : ℕ → Instr ι := fun m =>
      if m = y then .lit (.const β) else if m = G then .lit lG
      else if m = Jx then .lit lX else .lit lY
    have gy : g y = .lit (.const β) := by simp [g]
    have gG : g G = .lit lG := by simp [g, show G ≠ y by omega]
    have gX : g Jx = .lit lX := by
      simp [g, show Jx ≠ y by omega, Ne.symm hGJx]
    have gY : g Jy = .lit lY := by
      simp [g, show Jy ≠ y by omega, Ne.symm hGJy, Ne.symm hJxy]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ ({y, G, Jx, Jy} : Finset ℕ), h m =
        h y + (h G + (h Jx + h Jy)) := by
      intro h
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_pair hJxy]
    have hS : ({y, G, Jx, Jy} : Finset ℕ) ⊆ range P.len := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have hmem : ∀ m, m ∈ ({y, G, Jx, Jy} : Finset ℕ) ↔
        (m = y ∨ m = G ∨ m = Jx ∨ m = Jy) := by
      intro m
      simp
    refine ⟨P.over {y, G, Jx, Jy} g, ?_, ?_, ?_⟩
    · refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h | h
      · rw [h, gy]; simp [Instr.Below, Lit.Below]
      · rw [h, gG]; exact hlGB
      · rw [h, gX]; exact hlXB
      · rw [h, gY]; exact hlYB
    · refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : b.bit X = β := ((inCell_cons _ _ _ _).1 hX).1
      have hvy : v y = β := by
        have := hv y hyl
        rw [Plan.over_node_of_mem _ ((hmem y).2 (Or.inl rfl)), gy] at this
        simpa [Instr.eval, Lit.eval] using this
      have hvG : v G = lG.eval v := by
        have := hv G hGl
        rw [Plan.over_node_of_mem _ ((hmem G).2 (Or.inr (Or.inl rfl))), gG] at this
        simpa [Instr.eval] using this
      rcases (hmem m).1 hm with h | h | h | h
      · rw [h, gy, hy]
        exact hXb
      · rw [h, gG, hnG]
        exact hlG X v hvy
      · rw [h, gX, hnX]
        exact hlX v hvG
      · rw [h, gY, hnY, hlY X v hvy]
        rfl
    · have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({y, G, Jx, Jy} : Finset ℕ), (P.node m).cost =
          (P.node y).cost + ((P.node G).cost + ((P.node Jx).cost + (P.node Jy).cost)) :=
        hsum _
      have e2 : ∑ m ∈ ({y, G, Jx, Jy} : Finset ℕ), (g m).cost =
          (g y).cost + ((g G).cost + ((g Jx).cost + (g Jy).cost)) := hsum _
      have c1 : (P.node G).cost = 1 := by rw [hnG]; rfl
      have c2 : (P.node Jx).cost = 1 := by rw [hnX]; rfl
      have c3 : (P.node Jy).cost = 1 := by rw [hnY]; rfl
      have d1 : (g y).cost = 0 := by rw [gy]; rfl
      have d2 : (g G).cost = 0 := by rw [gG]; rfl
      have d3 : (g Jx).cost = 0 := by rw [gX]; rfl
      have d4 : (g Jy).cost = 0 := by rw [gY]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {y, G, Jx, Jy} g)
      rw [e1, e2] at h
      omega
  obtain ⟨Q0, hQ0v, hQ0c, hQ0p⟩ := branch false
  obtain ⟨Q1, hQ1v, hQ1c, hQ1p⟩ := branch true
  exact Frag.ask b 0 (by norm_num) hvar
    (Frag.stop (by norm_num) Q0 hQ0v hQ0c (by omega))
    (Frag.stop (by norm_num) Q1 hQ1v hQ1c (by omega))

end DenseMcsp
