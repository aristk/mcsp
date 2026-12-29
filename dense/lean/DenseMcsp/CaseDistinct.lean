/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Fold

set_option linter.unusedSectionVars false

/-!
# A product of sources with distinct readers and an ordinary reader of the product (§3.3)

`G` is an AND of two sources `x`, `y`. The other readers `Jx` of `x` and `Jy` of `y` are
distinct and neither reads `G`, and `Pr` is an ordinary reader of `G`. Ask `x`.

* On the answer that lets `G` pass, `G` is a literal of `y`: `x` (6), `G` and `Jx` (1 each)
  disappear. This saves 8.
* On the blocking answer `G` is constant, `Pr` becomes unary and `y` has the only reader
  `Jy`, so it is folded into `Jy`. This saves `6+1+1+1+1 = 10`.

The credits are `8` and `10`, that is `e = 1` in `frag_bp`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bool_aux6 (vy t q0 r : Bool) :
    xor (decide (xor vy t = q0)) r = xor vy (xor t (xor (!q0) r)) := by
  cases vy <;> cases t <;> cases q0 <;> cases r <;> decide

theorem case_distinct_ordinary {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y G Jx Jy Pr : ℕ} {a b : Form ι}
    (hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxl : x < P.len) (hyl : y < P.len) (hGl : G < P.len) (hJxl : Jx < P.len)
    (hJyl : Jy < P.len) (hPrl : Pr < P.len)
    (hxy : x ≠ y) (hxG : x ≠ G) (hxJx : x ≠ Jx) (hxJy : x ≠ Jy) (hxPr : x ≠ Pr)
    (hyG : y ≠ G) (hyJx : y ≠ Jx) (hyJy : y ≠ Jy) (hyPr : y ≠ Pr)
    (hGJx : G ≠ Jx) (hGJy : G ≠ Jy) (hGPr : G ≠ Pr) (hJxJy : Jx ≠ Jy) (hJxPr : Jx ≠ Pr)
    (hJyPr : Jy ≠ Pr)
    {op : Research.B2.Gate} {s t p0 q0 r : Bool}
    (hGn : P.node G = .gate op (.ref x s) (.ref y t))
    (hAND : ∀ p q, op p q = xor (decide (p = p0 ∧ q = q0)) r)
    (hJxn : ∃ (o : Research.B2.Gate) (u w : Lit) (t1 : Bool), P.node Jx = .gate o u w ∧
      (u = .ref x t1 ∨ w = .ref x t1))
    (hJyn : ∃ (o : Research.B2.Gate) (u w : Lit) (t2 : Bool), P.node Jy = .gate o u w ∧
      ((u = .ref y t2 ∧ ¬ w.IsRef y) ∨ (w = .ref y t2 ∧ ¬ u.IsRef y)))
    (hPrn : ∃ (o : Research.B2.Gate) (u w : Lit) (t3 : Bool), P.node Pr = .gate o u w ∧
      (u = .ref G t3 ∨ w = .ref G t3))
    (hUy : ∀ m < P.len, m ≠ G → m ≠ Jy → ¬ (P.node m).Uses y) (hout : ¬ P.out.IsRef y) :
    Frag φ P E 0 := by
  have hcostx : (P.node x).cost = 6 := by rw [hx]; rfl
  have hcostG : (P.node G).cost = 1 := by rw [hGn]; rfl
  -- the source `x` varies
  have hvar : Varies E a := by
    by_contra hnv
    obtain ⟨X0, hX0⟩ := hne
    refine hM.improve hxl (.lit (.const (a.bit X0))) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hcostx]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hxl _ ?_
    intro X hX v _
    rw [hx]
    exact const_of_not_varies hnv hX hX0
  obtain ⟨oX, uX, wX, t1, hnX, huX⟩ := hJxn
  obtain ⟨oY, uY, wY, t2, hnY, hfold⟩ := hJyn
  obtain ⟨oP, uP, wP, t3, hnP, huP⟩ := hPrn
  have hBX : (Instr.gate oX uX wX : Instr ι).Below Jx := by
    have := hM.1.1 Jx hJxl
    rwa [hnX] at this
  have hBP : (Instr.gate oP uP wP : Instr ι).Below Pr := by
    have := hM.1.1 Pr hPrl
    rwa [hnP] at this
  have hBG : (Instr.gate op (.ref x s) (.ref y t) : Instr ι).Below G := by
    have := hM.1.1 G hGl
    rwa [hGn] at this
  have hyG' : y < G := hBG.2
  -- the passing answer
  have passQ : ∀ β : Bool, xor β s = p0 → ∃ Q : Plan ι, Q.Valid ∧
      Q.Computes ((a, β) :: E) φ ∧ Q.price + 8 = P.price := by
    intro β hβ
    obtain ⟨lX, hlXB, -, hlX⟩ := gate_fix_simp2 (ι := ι) β t1 hBX huX
    let g : ℕ → Instr ι := fun m =>
      if m = x then .lit (.const β) else if m = G then .lit (.ref y (xor t (xor (!q0) r)))
      else .lit lX
    have gx : g x = .lit (.const β) := by simp [g]
    have gG : g G = .lit (.ref y (xor t (xor (!q0) r))) := by simp [g, Ne.symm hxG]
    have gX : g Jx = .lit lX := by simp [g, Ne.symm hxJx, Ne.symm hGJx]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ ({x, G, Jx} : Finset ℕ), h m = h x + (h G + h Jx) := by
      intro h
      rw [sum_insert (by simp; omega), sum_pair hGJx]
    have hS : ({x, G, Jx} : Finset ℕ) ⊆ range P.len := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have hmem : ∀ m, m ∈ ({x, G, Jx} : Finset ℕ) ↔ (m = x ∨ m = G ∨ m = Jx) := by
      intro m
      simp
    refine ⟨P.over {x, G, Jx} g, ?_, ?_, ?_⟩
    · refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx]; simp [Instr.Below, Lit.Below]
      · rw [h, gG]; exact hyG'
      · rw [h, gX]; exact hlXB
    · refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : a.bit X = β := ((inCell_cons _ _ _ _).1 hX).1
      have hvx : v x = β := by
        have := hv x hxl
        rw [Plan.over_node_of_mem _ ((hmem x).2 (Or.inl rfl)), gx] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx, hx]
        exact hXb
      · rw [h, gG, hGn]
        simp only [Instr.eval, Lit.eval, hvx, hAND, hβ, true_and]
        exact bool_aux6 _ _ _ _
      · rw [h, gX, hnX]
        exact hlX X v hvx
    · have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({x, G, Jx} : Finset ℕ), (P.node m).cost =
          (P.node x).cost + ((P.node G).cost + (P.node Jx).cost) := hsum _
      have e2 : ∑ m ∈ ({x, G, Jx} : Finset ℕ), (g m).cost =
          (g x).cost + ((g G).cost + (g Jx).cost) := hsum _
      have c3 : (P.node Jx).cost = 1 := by rw [hnX]; rfl
      have d1 : (g x).cost = 0 := by rw [gx]; rfl
      have d2 : (g G).cost = 0 := by rw [gG]; rfl
      have d3 : (g Jx).cost = 0 := by rw [gX]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {x, G, Jx} g)
      rw [e1, e2] at h
      omega
  -- the blocking answer
  have blockQ : ∀ β : Bool, xor β s ≠ p0 → ∃ Q : Plan ι, Q.Valid ∧
      Q.Computes ((a, β) :: E) φ ∧ Q.price + 10 = P.price := by
    intro β hβ
    obtain ⟨lX, hlXB, hlXr, hlX⟩ := gate_fix_simp2 (ι := ι) β t1 hBX huX
    obtain ⟨lP, hlPB, hlPr, hlP⟩ := gate_fix_simp2 (ι := ι) r t3 hBP huP
    let g : ℕ → Instr ι := fun m =>
      if m = x then .lit (.const β) else if m = G then .lit (.const r)
      else if m = Jx then .lit lX else .lit lP
    have gx : g x = .lit (.const β) := by simp [g]
    have gG : g G = .lit (.const r) := by simp [g, Ne.symm hxG]
    have gX : g Jx = .lit lX := by simp [g, Ne.symm hxJx, Ne.symm hGJx]
    have gP : g Pr = .lit lP := by
      simp [g, Ne.symm hxPr, Ne.symm hGPr, Ne.symm hJxPr]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ ({x, G, Jx, Pr} : Finset ℕ), h m =
        h x + (h G + (h Jx + h Pr)) := by
      intro h
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_pair hJxPr]
    have hS : ({x, G, Jx, Pr} : Finset ℕ) ⊆ range P.len := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have hmem : ∀ m, m ∈ ({x, G, Jx, Pr} : Finset ℕ) ↔
        (m = x ∨ m = G ∨ m = Jx ∨ m = Pr) := by
      intro m
      simp
    have hQ1v : (P.over {x, G, Jx, Pr} g).Valid := by
      refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h | h
      · rw [h, gx]; simp [Instr.Below, Lit.Below]
      · rw [h, gG]; simp [Instr.Below, Lit.Below]
      · rw [h, gX]; exact hlXB
      · rw [h, gP]; exact hlPB
    have hQ1c : (P.over {x, G, Jx, Pr} g).Computes ((a, β) :: E) φ := by
      refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : a.bit X = β := ((inCell_cons _ _ _ _).1 hX).1
      have hvx : v x = β := by
        have := hv x hxl
        rw [Plan.over_node_of_mem _ ((hmem x).2 (Or.inl rfl)), gx] at this
        simpa [Instr.eval, Lit.eval] using this
      have hvG : v G = r := by
        have := hv G hGl
        rw [Plan.over_node_of_mem _ ((hmem G).2 (Or.inr (Or.inl rfl))), gG] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases (hmem m).1 hm with h | h | h | h
      · rw [h, gx, hx]
        exact hXb
      · rw [h, gG, hGn]
        simp only [Instr.eval, Lit.eval, hvx, hAND]
        have : ¬ (xor β s = p0) := hβ
        simp [this]
      · rw [h, gX, hnX]
        exact hlX X v hvx
      · rw [h, gP, hnP]
        exact hlP X v hvG
    have hQ1p : (P.over {x, G, Jx, Pr} g).price + 9 = P.price := by
      have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({x, G, Jx, Pr} : Finset ℕ), (P.node m).cost =
          (P.node x).cost + ((P.node G).cost + ((P.node Jx).cost + (P.node Pr).cost)) :=
        hsum _
      have e2 : ∑ m ∈ ({x, G, Jx, Pr} : Finset ℕ), (g m).cost =
          (g x).cost + ((g G).cost + ((g Jx).cost + (g Pr).cost)) := hsum _
      have c3 : (P.node Jx).cost = 1 := by rw [hnX]; rfl
      have c4 : (P.node Pr).cost = 1 := by rw [hnP]; rfl
      have d1 : (g x).cost = 0 := by rw [gx]; rfl
      have d2 : (g G).cost = 0 := by rw [gG]; rfl
      have d3 : (g Jx).cost = 0 := by rw [gX]; rfl
      have d4 : (g Pr).cost = 0 := by rw [gP]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {x, G, Jx, Pr} g)
      rw [e1, e2] at h
      omega
    -- fold `y` into `Jy`
    have hynot : y ∉ ({x, G, Jx, Pr} : Finset ℕ) := by simp; omega
    have hJynot : Jy ∉ ({x, G, Jx, Pr} : Finset ℕ) := by simp; omega
    have hyQ : (P.over {x, G, Jx, Pr} g).node y = .source b := by
      rw [Plan.over_node_of_not_mem _ hynot, hy]
    have hnQ : (P.over {x, G, Jx, Pr} g).node Jy = .gate oY uY wY := by
      rw [Plan.over_node_of_not_mem _ hJynot, hnY]
    have husesQ : ∀ m < (P.over {x, G, Jx, Pr} g).len, m ≠ Jy →
        ¬ ((P.over {x, G, Jx, Pr} g).node m).Uses y := by
      intro m hm hmJy
      by_cases hmS : m ∈ ({x, G, Jx, Pr} : Finset ℕ)
      · rw [Plan.over_node_of_mem _ hmS]
        rcases (hmem m).1 hmS with h | h | h | h
        · rw [h, gx]; simp [Instr.Uses, Lit.IsRef]
        · rw [h, gG]; simp [Instr.Uses, Lit.IsRef]
        · rw [h, gX]
          intro hu
          rcases hlXr y hu with h' | h'
          · exact hUy Jx hJxl hGJx.symm hJxJy (by rw [hnX]; exact Or.inl h')
          · exact hUy Jx hJxl hGJx.symm hJxJy (by rw [hnX]; exact Or.inr h')
        · rw [h, gP]
          intro hu
          rcases hlPr y hu with h' | h'
          · exact hUy Pr hPrl hGPr.symm hJyPr.symm (by rw [hnP]; exact Or.inl h')
          · exact hUy Pr hPrl hGPr.symm hJyPr.symm (by rw [hnP]; exact Or.inr h')
      · rw [Plan.over_node_of_not_mem _ hmS]
        have hmG : m ≠ G := fun h => hmS (by simp [h])
        exact hUy m hm hmG hmJy
    obtain ⟨Qb, hQbv, hQbc, hQbp⟩ := fold_plan hQ1v hQ1c hyQ hyJy hyl hJyl hnQ hfold
      husesQ (by simpa using hout)
    exact ⟨Qb, hQbv, hQbc, by omega⟩
  -- the question
  let bb : Bool := xor (!p0) s
  have hbb : xor bb s ≠ p0 := by
    cases p0 <;> cases s <;> decide
  have hpp : xor (!bb) s = p0 := by
    cases p0 <;> cases s <;> decide
  obtain ⟨Qb, hQbv, hQbc, hQbp⟩ := blockQ bb hbb
  obtain ⟨Qp, hQpv, hQpc, hQpp⟩ := passQ (!bb) hpp
  exact frag_bp 1 (by norm_num) (by norm_num) hvar Qb Qp hQbv hQpv hQbc hQpc
    (by omega) (by omega)

end DenseMcsp
