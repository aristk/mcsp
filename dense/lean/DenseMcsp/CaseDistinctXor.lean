/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Dead

set_option linter.unusedSectionVars false

/-!
# A product of sources with distinct readers, all readers of the product private XORs (§3.3)

`G` is an AND of two sources `x`, `y`, the readers `Jx`, `Jy` of `x`, `y` are distinct and do
not read `G`, and all readers of `G` are private XOR gates (the set `R`). Ask `x`. On either
answer `G` is an affine form of `y`. Each reader in `R` is replaced by a source for the
resulting form, at the same price. Then `G` has no readers and is removed, `y` has the only
reader `Jy` and is folded into it. The savings are `x` (6), `Jx` (1), `G` (1) and the fold (1):
credits `9, 9`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant form. -/
def Form.constF (r : Bool) : Form ι := ⟨fun _ => 0, val r⟩

theorem Form.constF_bit (r : Bool) (X : ι → Bool) : (Form.constF (ι := ι) r).bit X = r := by
  unfold Form.bit Form.value Form.constF
  simp [decide_val]

theorem case_distinct_xor {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y G Jx Jy : ℕ} {a b : Form ι} (R : Finset ℕ)
    (hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxl : x < P.len) (hyl : y < P.len) (hGl : G < P.len) (hJxl : Jx < P.len)
    (hJyl : Jy < P.len)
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
    (hRl : ∀ m ∈ R, m < P.len)
    (hR : ∀ m ∈ R, ∃ (opm : Research.B2.Gate) (tm : Bool) (am : Form ι) (cm : Bool),
      P.node m = .priv opm (.ref G tm) am ∧ ∀ p q, opm p q = xor (xor p q) cm)
    (hUG : ∀ m < P.len, m ∉ R → ¬ (P.node m).Uses G) (hGout : ¬ P.out.IsRef G)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ Jy → ¬ (P.node m).Uses y) (hout : ¬ P.out.IsRef y) :
    Frag φ P E 0 := by
  classical
  have hcostx : (P.node x).cost = 6 := by rw [hx]; rfl
  have hcostG : (P.node G).cost = 1 := by rw [hGn]; rfl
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
  have hBG : (Instr.gate op (.ref x s) (.ref y t) : Instr ι).Below G := by
    have := hM.1.1 G hGl
    rwa [hGn] at this
  -- the readers of `G`
  have hR' : ∀ m, ∃ (opm : Research.B2.Gate) (tm : Bool) (am : Form ι) (cm : Bool),
      m ∈ R → (P.node m = .priv opm (.ref G tm) am ∧ ∀ p q, opm p q = xor (xor p q) cm) := by
    intro m
    by_cases hm : m ∈ R
    · obtain ⟨opm, tm, am, cm, h1, h2⟩ := hR m hm
      exact ⟨opm, tm, am, cm, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ _ => false, false, ⟨fun _ => 0, 0⟩, false, fun h => absurd h hm⟩
  choose opm tm am cm hRm using hR'
  have hxR : x ∉ R := fun h => by have := (hRm x h).1; rw [hx] at this; simp at this
  have hyR : y ∉ R := fun h => by have := (hRm y h).1; rw [hy] at this; simp at this
  have hGR : G ∉ R := fun h => by have := (hRm G h).1; rw [hGn] at this; simp at this
  have hJxR : Jx ∉ R := fun h => by have := (hRm Jx h).1; rw [hnX] at this; simp at this
  have hJyR : Jy ∉ R := fun h => by have := (hRm Jy h).1; rw [hnY] at this; simp at this
  -- the answer
  have branch : ∀ β : Bool, ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a, β) :: E) φ ∧
      Q.price + 9 = P.price := by
    intro β
    let Gf : Form ι := if xor β s = p0 then b.addConst (xor t (xor (!q0) r))
      else Form.constF r
    have hGf : ∀ X : ι → Bool, op (xor β s) (xor (b.bit X) t) = Gf.bit X := by
      intro X
      by_cases hb : xor β s = p0
      · simp only [Gf, hb, ite_true, hAND, true_and, Form.bit_addConst]
        exact bool_aux6 _ _ _ _
      · simp only [Gf, hb, ite_false, hAND, Form.constF_bit]
        simp
    obtain ⟨lX, hlXB, hlXr, hlX⟩ := gate_fix_simp2 (ι := ι) β t1 hBX huX
    let S1 : Finset ℕ := insert x (insert Jx R)
    let g : ℕ → Instr ι := fun m =>
      if m = x then .lit (.const β) else if m = Jx then .lit lX
      else .source ((Gf.add (am m)).addConst (xor (tm m) (cm m)))
    have gx : g x = .lit (.const β) := by simp [g]
    have gX : g Jx = .lit lX := by simp [g, Ne.symm hxJx]
    have gR : ∀ m ∈ R, g m = .source ((Gf.add (am m)).addConst (xor (tm m) (cm m))) := by
      intro m hm
      have h1 : m ≠ x := fun h => hxR (h ▸ hm)
      have h2 : m ≠ Jx := fun h => hJxR (h ▸ hm)
      simp [g, h1, h2]
    have hmem : ∀ m, m ∈ S1 ↔ (m = x ∨ m = Jx ∨ m ∈ R) := by
      intro m
      simp [S1]
    have hxn : x ∉ insert Jx R := by simp [hxJx, hxR]
    have hJxn' : Jx ∉ R := hJxR
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ S1, h m = h x + (h Jx + ∑ m ∈ R, h m) := by
      intro h
      simp only [S1]
      rw [sum_insert hxn, sum_insert hJxn']
    have hS : S1 ⊆ range P.len := by
      intro m hm
      rw [mem_range]
      rcases (hmem m).1 hm with h | h | h
      · rw [h]; exact hxl
      · rw [h]; exact hJxl
      · exact hRl m h
    have hQv : (P.over S1 g).Valid := by
      refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx]; simp [Instr.Below, Lit.Below]
      · rw [h, gX]; exact hlXB
      · rw [gR m h]; simp [Instr.Below]
    have hQc : (P.over S1 g).Computes ((a, β) :: E) φ := by
      refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : a.bit X = β := ((inCell_cons _ _ _ _).1 hX).1
      have hvx : v x = β := by
        have := hv x hxl
        rw [Plan.over_node_of_mem _ ((hmem x).2 (Or.inl rfl)), gx] at this
        simpa [Instr.eval, Lit.eval] using this
      have hvy : v y = b.bit X := by
        have := hv y hyl
        rw [Plan.over_node_of_not_mem _ (by
          rw [hmem]; push Not; exact ⟨hxy.symm, hyJx, hyR⟩), hy] at this
        simpa [Instr.eval] using this
      have hvG : v G = Gf.bit X := by
        have := hv G hGl
        rw [Plan.over_node_of_not_mem _ (by
          rw [hmem]; push Not; exact ⟨hxG.symm, hGJx, hGR⟩), hGn] at this
        rw [this]
        simp only [Instr.eval, Lit.eval, hvx, hvy]
        exact hGf X
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx, hx]
        exact hXb
      · rw [h, gX, hnX]
        exact hlX X v hvx
      · obtain ⟨hnm, hcm⟩ := hRm m h
        rw [gR m h, hnm]
        simp only [Instr.eval, Lit.eval, hcm, hvG, Form.bit_addConst, Form.bit_add]
        exact bool_aux5 _ _ _ _
    have hQp : (P.over S1 g).price + 7 = P.price := by
      have h := Plan.tot_over Instr.cost P hS g
      rw [hsum, hsum] at h
      have hRsum : ∑ m ∈ R, (P.node m).cost = ∑ m ∈ R, (g m).cost := by
        refine sum_congr rfl fun m hm => ?_
        obtain ⟨hnm, -⟩ := hRm m hm
        rw [gR m hm, hnm]
        rfl
      have c2 : (P.node Jx).cost = 1 := by rw [hnX]; rfl
      have d1 : (g x).cost = 0 := by rw [gx]; rfl
      have d2 : (g Jx).cost = 0 := by rw [gX]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over S1 g)
      omega
    -- nobody reads `G`
    have hunQ : ∀ k < (P.over S1 g).len, k ≠ G → ¬ ((P.over S1 g).node k).Uses G := by
      intro k hk _
      by_cases hkS : k ∈ S1
      · rw [Plan.over_node_of_mem _ hkS]
        rcases (hmem k).1 hkS with h | h | h
        · rw [h, gx]; simp [Instr.Uses, Lit.IsRef]
        · rw [h, gX]
          intro hu
          rcases hlXr G hu with h' | h'
          · exact hUG Jx hJxl hJxR (by rw [hnX]; exact Or.inl h')
          · exact hUG Jx hJxl hJxR (by rw [hnX]; exact Or.inr h')
        · rw [gR k h]; simp [Instr.Uses]
      · rw [Plan.over_node_of_not_mem _ hkS]
        have hkR : k ∉ R := fun h => hkS ((hmem k).2 (Or.inr (Or.inr h)))
        exact hUG k hk hkR
    obtain ⟨hQ2v, hQ2c, hQ2p⟩ := dead_plan hQv hQc (m := G) hGl hunQ (by simpa using hGout)
    have hQG : ((P.over S1 g).node G).cost = 1 := by
      rw [Plan.over_node_of_not_mem _ (by
        rw [hmem]; push Not; exact ⟨hxG.symm, hGJx, hGR⟩)]
      exact hcostG
    -- fold `y` into `Jy`
    have hGs : G ∉ S1 := by rw [hmem]; push Not; exact ⟨hxG.symm, hGJx, hGR⟩
    have hyS : y ∉ S1 := by rw [hmem]; push Not; exact ⟨hxy.symm, hyJx, hyR⟩
    have hJyS : Jy ∉ S1 := by rw [hmem]; push Not; exact ⟨hxJy.symm, hJxJy.symm, hJyR⟩
    have hyQ : ((P.over S1 g).over {G} (fun _ => .lit (.const false))).node y = .source b := by
      rw [Plan.over_node_of_not_mem _ (by simp [hyG]), Plan.over_node_of_not_mem _ hyS, hy]
    have hnQ : ((P.over S1 g).over {G} (fun _ => .lit (.const false))).node Jy =
        .gate oY uY wY := by
      rw [Plan.over_node_of_not_mem _ (by simp [Ne.symm hGJy]),
        Plan.over_node_of_not_mem _ hJyS, hnY]
    have husesQ : ∀ k < ((P.over S1 g).over {G} (fun _ => .lit (.const false))).len,
        k ≠ Jy → ¬ (((P.over S1 g).over {G} (fun _ => .lit (.const false))).node k).Uses y := by
      intro k hk hkJy
      by_cases hkG : k = G
      · subst hkG
        rw [Plan.over_node_of_mem _ (by simp)]
        simp [Instr.Uses, Lit.IsRef]
      · rw [Plan.over_node_of_not_mem _ (by simp [hkG])]
        by_cases hkS : k ∈ S1
        · rw [Plan.over_node_of_mem _ hkS]
          rcases (hmem k).1 hkS with h | h | h
          · rw [h, gx]; simp [Instr.Uses, Lit.IsRef]
          · rw [h, gX]
            intro hu
            rcases hlXr y hu with h' | h'
            · exact hUy Jx hJxl hGJx.symm hJxJy (by rw [hnX]; exact Or.inl h')
            · exact hUy Jx hJxl hGJx.symm hJxJy (by rw [hnX]; exact Or.inr h')
          · rw [gR k h]; simp [Instr.Uses]
        · rw [Plan.over_node_of_not_mem _ hkS]
          exact hUy k hk hkG hkJy
    obtain ⟨Q3, hQ3v, hQ3c, hQ3p⟩ := fold_plan hQ2v hQ2c hyQ hyJy hyl hJyl hnQ hfold husesQ
      (by simpa using hout)
    exact ⟨Q3, hQ3v, hQ3c, by omega⟩
  obtain ⟨Q0, hQ0v, hQ0c, hQ0p⟩ := branch false
  obtain ⟨Q1, hQ1v, hQ1c, hQ1p⟩ := branch true
  exact Frag.ask a 0 (by norm_num) hvar
    (Frag.stop (by norm_num) Q0 hQ0v hQ0c (by omega))
    (Frag.stop (by norm_num) Q1 hQ1v hQ1c (by omega))

end DenseMcsp
