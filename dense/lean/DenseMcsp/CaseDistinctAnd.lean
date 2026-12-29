/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseLine

set_option linter.unusedSectionVars false

/-!
# A product of sources with distinct readers and a private AND reader of the product (§3.3)

`G` is an AND of two sources `x`, `y`; the readers `Jx`, `Jy` of `x`, `y` are distinct and
neither reads `G`; `Pn` is a private AND reader of `G`. The first question asks `x` with credits
`9, 9`.

* `x` blocks `G`: `x`, `Jx`, `G` become literals and `y` is folded into `Jy`: saving `9`.
* `x` passes `G`: retain the plan and ask `y` (`y` varies by independence, a hypothesis here).
  Then `x`, `y`, `Jx`, `Jy`, `G` become literals, saving `15`; on the answer that blocks `Pn`
  the node `Pn` is constant, saving `6` more: `21`. The second question has credits `6, 12`
  on top of the `9` already paid.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_block (q0 r t tP pp : Bool) :
    ∃ γ : Bool, xor (xor (decide (xor γ t = q0)) r) tP ≠ pp := by
  cases q0 <;> cases r <;> cases t <;> cases tP <;> cases pp <;> decide

theorem frag_split {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι} (a : Form ι)
    (hvar : Varies E a) (βb : Bool) (Fb : Frag φ P ((a, βb) :: E) 9)
    (Fp : Frag φ P ((a, !βb) :: E) 9) : Frag φ P E 0 := by
  cases βb
  · exact Frag.ask a 0 (by norm_num) hvar (by simpa using Fb) (by simpa using Fp)
  · exact Frag.ask a 0 (by norm_num) hvar (by simpa using Fp) (by simpa using Fb)

theorem frag_bp_c {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι} {a : Form ι} {bb : Bool}
    {c : ℤ} (hc : 0 ≤ c) (e : ℤ) (he0 : 0 ≤ e) (he3 : e ≤ 3) (hvar : Varies E a)
    (Qb Qp : Plan ι) (hQb : Qb.Valid) (hQp : Qp.Valid)
    (cb : Qb.Computes ((a, bb) :: E) φ) (cp : Qp.Computes ((a, !bb) :: E) φ)
    (pb : (Qb.price : ℤ) + (c + (9 + e)) ≤ P.price)
    (pp : (Qp.price : ℤ) + (c + (9 - e)) ≤ P.price) : Frag φ P E c := by
  cases bb
  · exact Frag.ask a (-e) (by rw [abs_le]; constructor <;> linarith) hvar
      (Frag.stop (by linarith) Qb hQb cb (by linarith))
      (Frag.stop (by linarith) Qp hQp cp (by linarith))
  · exact Frag.ask a e (by rw [abs_le]; constructor <;> linarith) hvar
      (Frag.stop (by linarith) Qp hQp cp (by linarith))
      (Frag.stop (by linarith) Qb hQb cb (by linarith))

theorem case_distinct_and {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y G Jx Jy Pn : ℕ} {a b : Form ι}
    (hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxl : x < P.len) (hyl : y < P.len) (hGl : G < P.len) (hJxl : Jx < P.len)
    (hJyl : Jy < P.len) (hPl : Pn < P.len)
    (hxy : x ≠ y) (hxG : x ≠ G) (hxJx : x ≠ Jx) (hxJy : x ≠ Jy)
    (hyG : y ≠ G) (hyJx : y ≠ Jx) (hyJy : y ≠ Jy)
    (hGJx : G ≠ Jx) (hGJy : G ≠ Jy) (hJxJy : Jx ≠ Jy)
    {op : Research.B2.Gate} {s t p0 q0 r : Bool}
    (hGn : P.node G = .gate op (.ref x s) (.ref y t))
    (hAND : ∀ p q, op p q = xor (decide (p = p0 ∧ q = q0)) r)
    (hJxn : ∃ (o : Research.B2.Gate) (u w : Lit) (t1 : Bool), P.node Jx = .gate o u w ∧
      (u = .ref x t1 ∨ w = .ref x t1))
    (hJyn : ∃ (o : Research.B2.Gate) (u w : Lit) (t2 : Bool), P.node Jy = .gate o u w ∧
      ((u = .ref y t2 ∧ ¬ w.IsRef y) ∨ (w = .ref y t2 ∧ ¬ u.IsRef y)))
    {opP : Research.B2.Gate} {tP : Bool} {aP : Form ι} {pp qq rP : Bool}
    (hPn : P.node Pn = .priv opP (.ref G tP) aP)
    (hPAND : ∀ p q, opP p q = xor (decide (p = pp ∧ q = qq)) rP)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ Jy → ¬ (P.node m).Uses y) (hout : ¬ P.out.IsRef y)
    (hvarY : ∀ β : Bool, Varies ((a, β) :: E) b) :
    Frag φ P E 0 := by
  classical
  have hcostx : (P.node x).cost = 6 := by rw [hx]; rfl
  have hcosty : (P.node y).cost = 6 := by rw [hy]; rfl
  have hcostG : (P.node G).cost = 1 := by rw [hGn]; rfl
  have hcostP : (P.node Pn).cost = 6 := by rw [hPn]; rfl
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
  have hBX : (Instr.gate oX uX wX : Instr ι).Below Jx := by
    have := hM.1.1 Jx hJxl
    rwa [hnX] at this
  have hBY : (Instr.gate oY uY wY : Instr ι).Below Jy := by
    have := hM.1.1 Jy hJyl
    rwa [hnY] at this
  have hyuY : uY = .ref y t2 ∨ wY = .ref y t2 := by
    rcases hfold with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hxP : x ≠ Pn := fun h => by rw [← h, hx] at hPn; simp at hPn
  have hyP : y ≠ Pn := fun h => by rw [← h, hy] at hPn; simp at hPn
  have hGP : G ≠ Pn := fun h => by rw [← h, hGn] at hPn; simp at hPn
  have hJxP : Jx ≠ Pn := fun h => by rw [← h, hnX] at hPn; simp at hPn
  have hJyP : Jy ≠ Pn := fun h => by rw [← h, hnY] at hPn; simp at hPn
  obtain ⟨βp, hpass, hblock⟩ : ∃ βp : Bool, xor βp s = p0 ∧ xor (!βp) s ≠ p0 :=
    ⟨xor p0 s, by cases p0 <;> cases s <;> decide, by cases p0 <;> cases s <;> decide⟩
  -- `x` blocks `G`
  have leafA : ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a, !βp) :: E) φ ∧ Q.price + 9 = P.price := by
    obtain ⟨lX, hlXB, hlXr, hlX⟩ := gate_fix_simp2 (ι := ι) (!βp) t1 hBX huX
    let S1 : Finset ℕ := insert x (insert Jx {G})
    let g : ℕ → Instr ι := fun m =>
      if m = x then .lit (.const (!βp)) else if m = Jx then .lit lX else .lit (.const r)
    have gx : g x = .lit (.const (!βp)) := by simp [g]
    have gJx : g Jx = .lit lX := by simp [g, Ne.symm hxJx]
    have gG : g G = .lit (.const r) := by simp [g, Ne.symm hxG, hGJx]
    have hmem : ∀ m, m ∈ S1 ↔ (m = x ∨ m = Jx ∨ m = G) := by
      intro m
      simp [S1]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ S1, h m = h x + (h Jx + h G) := by
      intro h
      simp only [S1]
      rw [sum_insert (by simp [hxJx, hxG]), sum_pair hGJx.symm]
    have hS : S1 ⊆ range P.len := by
      intro m hm
      rw [mem_range]
      rcases (hmem m).1 hm with h | h | h
      · rw [h]; exact hxl
      · rw [h]; exact hJxl
      · rw [h]; exact hGl
    have hQv : (P.over S1 g).Valid := by
      refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx]; simp [Instr.Below, Lit.Below]
      · rw [h, gJx]; exact hlXB
      · rw [h, gG]; simp [Instr.Below, Lit.Below]
    have hQc : (P.over S1 g).Computes ((a, !βp) :: E) φ := by
      refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : a.bit X = !βp := ((inCell_cons _ _ _ _).1 hX).1
      have hvx : v x = !βp := by
        have := hv x hxl
        rw [Plan.over_node_of_mem _ ((hmem x).2 (Or.inl rfl)), gx] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx, hx]
        exact hXb
      · rw [h, gJx, hnX]
        exact hlX X v hvx
      · rw [h, gG, hGn]
        simp only [Instr.eval, Lit.eval, hvx, hAND]
        have : ¬ (xor (!βp) s = p0 ∧ xor (v y) t = q0) := fun h => hblock h.1
        rw [decide_eq_false this]
        simp
    have hQp : (P.over S1 g).price + 8 = P.price := by
      have h := Plan.tot_over Instr.cost P hS g
      rw [hsum, hsum] at h
      have c2 : (P.node Jx).cost = 1 := by rw [hnX]; rfl
      have d1 : (g x).cost = 0 := by rw [gx]; rfl
      have d2 : (g Jx).cost = 0 := by rw [gJx]; rfl
      have d3 : (g G).cost = 0 := by rw [gG]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over S1 g)
      omega
    -- fold `y` into `Jy`
    have hyS : y ∉ S1 := by simp [S1, Ne.symm hxy, hyJx, hyG]
    have hJyS : Jy ∉ S1 := by simp [S1, Ne.symm hxJy, Ne.symm hJxJy, Ne.symm hGJy]
    have hyQ : (P.over S1 g).node y = .source b := by
      rw [Plan.over_node_of_not_mem _ hyS, hy]
    have hnQ : (P.over S1 g).node Jy = .gate oY uY wY := by
      rw [Plan.over_node_of_not_mem _ hJyS, hnY]
    have husesQ : ∀ k < (P.over S1 g).len, k ≠ Jy → ¬ ((P.over S1 g).node k).Uses y := by
      intro k hk hkJy
      by_cases hkS : k ∈ S1
      · rw [Plan.over_node_of_mem _ hkS]
        rcases (hmem k).1 hkS with h | h | h
        · rw [h, gx]; simp [Instr.Uses, Lit.IsRef]
        · rw [h, gJx]
          intro hu
          rcases hlXr y hu with h' | h'
          · exact hUy Jx hJxl hGJx.symm hJxJy (by rw [hnX]; exact Or.inl h')
          · exact hUy Jx hJxl hGJx.symm hJxJy (by rw [hnX]; exact Or.inr h')
        · rw [h, gG]; simp [Instr.Uses, Lit.IsRef]
      · rw [Plan.over_node_of_not_mem _ hkS]
        exact hUy k hk (fun h => hkS ((hmem k).2 (Or.inr (Or.inr h)))) hkJy
    obtain ⟨Q3, hQ3v, hQ3c, hQ3p⟩ := fold_plan hQv hQc hyQ hyJy hyl hJyl hnQ
      hfold husesQ (by simpa using hout)
    exact ⟨Q3, hQ3v, hQ3c, by omega⟩
  -- `x` passes `G`: ask `y` next
  obtain ⟨lX, hlXB, hlXr, hlX⟩ := gate_fix_simp2 (ι := ι) βp t1 hBX huX
  have leaf2 : ∀ (γ : Bool) (IP : Instr ι), IP.Below Pn →
      (∀ (X : ι → Bool) (v : ℕ → Bool), v G = op (xor βp s) (xor γ t) →
        (P.node Pn).eval X v = IP.eval X v) →
      ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((b, γ) :: (a, βp) :: E) φ ∧
        Q.price + 21 = P.price + IP.cost := by
    intro γ IP hIPB hIP
    obtain ⟨lY, hlYB, hlYr, hlY⟩ := gate_fix_simp2 (ι := ι) γ t2 hBY hyuY
    let S2 : Finset ℕ := insert x (insert y (insert Jx (insert Jy (insert G {Pn}))))
    let g : ℕ → Instr ι := fun m =>
      if m = x then .lit (.const βp) else if m = y then .lit (.const γ)
      else if m = Jx then .lit lX else if m = Jy then .lit lY
      else if m = G then .lit (.const (op (xor βp s) (xor γ t))) else IP
    have gx : g x = .lit (.const βp) := by simp [g]
    have gy : g y = .lit (.const γ) := by simp [g, Ne.symm hxy]
    have gJx : g Jx = .lit lX := by simp [g, Ne.symm hxJx, Ne.symm hyJx]
    have gJy : g Jy = .lit lY := by simp [g, Ne.symm hxJy, Ne.symm hyJy, Ne.symm hJxJy]
    have gG : g G = .lit (.const (op (xor βp s) (xor γ t))) := by
      simp [g, Ne.symm hxG, Ne.symm hyG, hGJx, hGJy]
    have gP : g Pn = IP := by
      simp [g, Ne.symm hxP, Ne.symm hyP, Ne.symm hJxP, Ne.symm hJyP, Ne.symm hGP]
    have hmem : ∀ m, m ∈ S2 ↔ (m = x ∨ m = y ∨ m = Jx ∨ m = Jy ∨ m = G ∨ m = Pn) := by
      intro m
      simp [S2]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ S2, h m = h x + (h y + (h Jx + (h Jy + (h G + h Pn)))) := by
      intro h
      simp only [S2]
      rw [sum_insert (by simp [hxy, hxJx, hxJy, hxG, hxP]),
        sum_insert (by simp [hyJx, hyJy, hyG, hyP]),
        sum_insert (by simp [hJxJy, hGJx.symm, hJxP]),
        sum_insert (by simp [hGJy.symm, hJyP]), sum_pair hGP]
    have hS : S2 ⊆ range P.len := by
      intro m hm
      rw [mem_range]
      rcases (hmem m).1 hm with h | h | h | h | h | h <;> rw [h] <;> assumption
    have hQv : (P.over S2 g).Valid := by
      refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h | h | h | h
      · rw [h, gx]; simp [Instr.Below, Lit.Below]
      · rw [h, gy]; simp [Instr.Below, Lit.Below]
      · rw [h, gJx]; exact hlXB
      · rw [h, gJy]; exact hlYB
      · rw [h, gG]; simp [Instr.Below, Lit.Below]
      · rw [h, gP]; exact hIPB
    have hQc : (P.over S2 g).Computes ((b, γ) :: (a, βp) :: E) φ := by
      refine Plan.computes_over hM.2.1
        (fun X hX => ((inCell_cons _ _ _ _).1 ((inCell_cons _ _ _ _).1 hX).2).2) g ?_
      intro X hX v hv m hm
      have hXb : b.bit X = γ := ((inCell_cons _ _ _ _).1 hX).1
      have hXa : a.bit X = βp := ((inCell_cons _ _ _ _).1 ((inCell_cons _ _ _ _).1 hX).2).1
      have hvx : v x = βp := by
        have := hv x hxl
        rw [Plan.over_node_of_mem _ ((hmem x).2 (Or.inl rfl)), gx] at this
        simpa [Instr.eval, Lit.eval] using this
      have hvy : v y = γ := by
        have := hv y hyl
        rw [Plan.over_node_of_mem _ ((hmem y).2 (Or.inr (Or.inl rfl))), gy] at this
        simpa [Instr.eval, Lit.eval] using this
      have hvG : v G = op (xor βp s) (xor γ t) := by
        have := hv G hGl
        rw [Plan.over_node_of_mem _ ((hmem G).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
          gG] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases (hmem m).1 hm with h | h | h | h | h | h
      · rw [h, gx, hx]
        exact hXa
      · rw [h, gy, hy]
        exact hXb
      · rw [h, gJx, hnX]
        exact hlX X v hvx
      · rw [h, gJy, hnY]
        exact hlY X v hvy
      · rw [h, gG, hGn]
        simp only [Instr.eval, Lit.eval, hvx, hvy]
      · rw [h, gP]
        exact hIP X v hvG
    refine ⟨P.over S2 g, hQv, hQc, ?_⟩
    have h := Plan.tot_over Instr.cost P hS g
    rw [hsum, hsum] at h
    have c2 : (P.node Jx).cost = 1 := by rw [hnX]; rfl
    have c3 : (P.node Jy).cost = 1 := by rw [hnY]; rfl
    have d1 : (g x).cost = 0 := by rw [gx]; rfl
    have d2 : (g y).cost = 0 := by rw [gy]; rfl
    have d3 : (g Jx).cost = 0 := by rw [gJx]; rfl
    have d4 : (g Jy).cost = 0 := by rw [gJy]; rfl
    have d5 : (g G).cost = 0 := by rw [gG]; rfl
    have d6 : (g Pn).cost = IP.cost := by rw [gP]
    have p1 := Plan.price_eq P
    have p2 := Plan.price_eq (P.over S2 g)
    omega
  -- the answer to `y` that blocks `Pn`
  obtain ⟨γb, hγb⟩ := exists_block q0 r t tP pp
  have hg1 : op (xor βp s) (xor γb t) = xor (decide (xor γb t = q0)) r := by
    rw [hAND, hpass]
    simp
  obtain ⟨QB, hQBv, hQBc, hQBp⟩ := leaf2 γb (.lit (.const rP)) (by simp [Instr.Below, Lit.Below])
    (by
      intro X v hvG
      rw [hPn]
      simp only [Instr.eval, Lit.eval, hPAND, hvG, hg1]
      rw [decide_eq_false (fun h => hγb h.1)]
      simp)
  obtain ⟨QP, hQPv, hQPc, hQPp⟩ := leaf2 (!γb) (P.node Pn) (by
      have := hM.1.1 Pn hPl
      exact this)
    (fun X v _ => rfl)
  have F2 : Frag φ P ((a, βp) :: E) 9 := by
    refine frag_bp_c (bb := γb) (by norm_num) 3 (by norm_num) (by norm_num) (hvarY βp) QB QP
      hQBv hQPv hQBc hQPc ?_ ?_
    · simp only [Instr.cost] at hQBp
      omega
    · omega
  obtain ⟨QA, hQAv, hQAc, hQAp⟩ := leafA
  exact frag_split a hvar (!βp) (Frag.stop (by norm_num) QA hQAv hQAc (by omega))
    (by rw [Bool.not_not]; exact F2)

end DenseMcsp
