/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseDistinctXor

set_option linter.unusedSectionVars false

/-!
# A product of sources with a common AND reader (§3.3, case (i), second half)

The chosen gate `G` and the second reader `J` of the two sources `x`, `y` are both ANDs up to
complements. Each singles out one corner of the square of `(x, y)`: `G` the corner
`(P1, Q1)` and `J` the corner `(P2, Q2)`. Ask whether the point lies on the line through the
two corners. This is a question about `x` (if `P1 = P2`), about `y` (if `Q1 = Q2`), or about
`x + y`.

* Off the line both gates are constants, and `x`, `y` are no longer read: `off_line` saves
  `2 + 6 + 6 = 14`.
* On the line one coordinate determines the other, both gates become literals of a kept
  source, and the other source is dropped: this saves `8`.

The credits are `12` on the blocking (off) answer and `6` on the other: `e = 3` in `frag_bp`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `[c = P ∧ y = Q] + r` as a literal of `y`, when the value `c` of `x` is known. -/
def cornerLit (y : ℕ) (c P Q r : Bool) : Lit :=
  if c = P then .ref y (xor (!Q) r) else .const r

theorem cornerLit_eval (y : ℕ) (c P Q r : Bool) (v : ℕ → Bool) :
    (cornerLit y c P Q r).eval v = xor (decide (c = P ∧ v y = Q)) r := by
  cases c <;> cases P <;> cases Q <;> cases r <;> cases hv : v y <;>
    simp [cornerLit, Lit.eval, hv]

theorem cornerLit_below {y k : ℕ} (h : y < k) (c P Q r : Bool) :
    (cornerLit y c P Q r).Below k := by
  unfold cornerLit
  split_ifs
  · exact h
  · trivial

/-- `[x = P ∧ y = Q] + r` as a literal of `x`, when `y = x + cc`. -/
def diagLit (x : ℕ) (cc P Q r : Bool) : Lit :=
  if cc = xor P Q then .ref x (xor (!P) r) else .const r

theorem diagLit_eval' (x y : ℕ) (cc P Q r : Bool) (v : ℕ → Bool) (hv : v y = xor (v x) cc) :
    (diagLit x cc P Q r).eval v = xor (decide (v x = P ∧ v y = Q)) r := by
  rw [hv]
  cases cc <;> cases P <;> cases Q <;> cases r <;> cases hx : v x <;>
    simp [diagLit, Lit.eval, hx]

theorem diagLit_below {x k : ℕ} (h : x < k) (cc P Q r : Bool) :
    (diagLit x cc P Q r).Below k := by
  unfold diagLit
  split_ifs
  · exact h
  · trivial

theorem corner_off (vx vy P Q : Bool) (h : xor vx vy ≠ xor P Q) :
    decide (vx = P ∧ vy = Q) = false := by
  cases vx <;> cases vy <;> cases P <;> cases Q <;> simp_all

/-! ### Off the line -/

theorem off_line {φ : (ι → Bool) → Bool} {E E' : System ι} {P : Plan ι}
    (hP : P.Valid) (hc : P.Computes E φ) (sub : ∀ X, InCell E' X → InCell E X)
    {x y G J : ℕ} {a b : Form ι}
    (hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxl : x < P.len) (hyl : y < P.len) (hGl : G < P.len) (hJl : J < P.len)
    (hxG : x ≠ G) (hxJ : x ≠ J) (hyG : y ≠ G) (hyJ : y ≠ J) (hGJ : G ≠ J) (hxy : x ≠ y)
    (hcG : (P.node G).cost = 1) (hcJ : (P.node J).cost = 1)
    (hUx : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses x)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses y)
    (houtx : ¬ P.out.IsRef x) (houty : ¬ P.out.IsRef y) (r1 r2 : Bool)
    (hoff : ∀ X, InCell E' X → ∀ v : ℕ → Bool, v x = a.bit X → v y = b.bit X →
      (P.node G).eval X v = r1 ∧ (P.node J).eval X v = r2) :
    ∃ Q : Plan ι, Q.Valid ∧ Q.Computes E' φ ∧ Q.price + 14 = P.price := by
  let g : ℕ → Instr ι := fun m => if m = G then .lit (.const r1) else .lit (.const r2)
  have gG : g G = .lit (.const r1) := by simp [g]
  have gJ : g J = .lit (.const r2) := by simp [g, Ne.symm hGJ]
  have hS : ({G, J} : Finset ℕ) ⊆ range P.len := by
    intro m hm
    simp only [mem_insert, mem_singleton] at hm
    rw [mem_range]
    omega
  have hmem : ∀ m, m ∈ ({G, J} : Finset ℕ) ↔ (m = G ∨ m = J) := by
    intro m
    simp
  have hxS : x ∉ ({G, J} : Finset ℕ) := by simp; omega
  have hyS : y ∉ ({G, J} : Finset ℕ) := by simp; omega
  have hQ0v : (P.over {G, J} g).Valid :=
    Plan.valid_over hP fun m hm => by
      rcases (hmem m).1 hm with h | h
      · rw [h, gG]; simp [Instr.Below, Lit.Below]
      · rw [h, gJ]; simp [Instr.Below, Lit.Below]
  have hQ0c : (P.over {G, J} g).Computes E' φ := by
    refine Plan.computes_over hc sub g ?_
    intro X hX v hv m hm
    have hvx : v x = a.bit X := by
      have := hv x hxl
      rw [Plan.over_node_of_not_mem _ hxS, hx] at this
      simpa [Instr.eval] using this
    have hvy : v y = b.bit X := by
      have := hv y hyl
      rw [Plan.over_node_of_not_mem _ hyS, hy] at this
      simpa [Instr.eval] using this
    obtain ⟨e1, e2⟩ := hoff X hX v hvx hvy
    rcases (hmem m).1 hm with h | h
    · rw [h, gG, e1]; rfl
    · rw [h, gJ, e2]; rfl
  have hQ0p : (P.over {G, J} g).price + 2 = P.price := by
    have h := Plan.tot_over Instr.cost P hS g
    rw [sum_pair hGJ, sum_pair hGJ] at h
    have d1 : (g G).cost = 0 := by rw [gG]; rfl
    have d2 : (g J).cost = 0 := by rw [gJ]; rfl
    have p1 := Plan.price_eq P
    have p2 := Plan.price_eq (P.over {G, J} g)
    omega
  -- remove `x`
  obtain ⟨hQ1v, hQ1c, hQ1p⟩ := dead_plan hQ0v hQ0c (m := x) hxl (by
    intro k hk hkx
    by_cases hkS : k ∈ ({G, J} : Finset ℕ)
    · rw [Plan.over_node_of_mem _ hkS]
      rcases (hmem k).1 hkS with h | h
      · rw [h, gG]; simp [Instr.Uses, Lit.IsRef]
      · rw [h, gJ]; simp [Instr.Uses, Lit.IsRef]
    · rw [Plan.over_node_of_not_mem _ hkS]
      exact hUx k hk (fun h => hkS (by simp [h])) (fun h => hkS (by simp [h]))) (by
    simpa using houtx)
  -- remove `y`
  obtain ⟨hQ2v, hQ2c, hQ2p⟩ := dead_plan hQ1v hQ1c (m := y) hyl (by
    intro k hk hky
    by_cases hkx : k = x
    · subst hkx
      rw [Plan.over_node_of_mem _ (by simp)]
      simp [Instr.Uses, Lit.IsRef]
    · rw [Plan.over_node_of_not_mem _ (by simp [hkx])]
      by_cases hkS : k ∈ ({G, J} : Finset ℕ)
      · rw [Plan.over_node_of_mem _ hkS]
        rcases (hmem k).1 hkS with h | h
        · rw [h, gG]; simp [Instr.Uses, Lit.IsRef]
        · rw [h, gJ]; simp [Instr.Uses, Lit.IsRef]
      · rw [Plan.over_node_of_not_mem _ hkS]
        exact hUy k hk (fun h => hkS (by simp [h])) (fun h => hkS (by simp [h]))) (by
    simpa using houty)
  refine ⟨_, hQ2v, hQ2c, ?_⟩
  have cx : ((P.over {G, J} g).node x).cost = 6 := by
    rw [Plan.over_node_of_not_mem _ hxS, hx]; rfl
  have cy : (((P.over {G, J} g).over {x} (fun _ => .lit (.const false))).node y).cost = 6 := by
    rw [Plan.over_node_of_not_mem _ (by simp [Ne.symm hxy]), Plan.over_node_of_not_mem _ hyS, hy]
    rfl
  omega

/-! ### The line is a question about `x` -/

theorem case_line_x {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y G J : ℕ} {a b : Form ι}
    (hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxl : x < P.len) (hyl : y < P.len) (hGl : G < P.len) (hJl : J < P.len)
    (hxG : x ≠ G) (hxJ : x ≠ J) (hyG' : y ≠ G) (hyJ' : y ≠ J) (hGJ : G ≠ J) (hxy : x ≠ y)
    (hyG : y < G) (hyJ : y < J)
    (hcG : (P.node G).cost = 1) (hcJ : (P.node J).cost = 1)
    (hUx : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses x)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses y)
    (houtx : ¬ P.out.IsRef x) (houty : ¬ P.out.IsRef y)
    {P1 Q1 Q2 r1 r2 : Bool}
    (hGe : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node G).eval X v = xor (decide (v x = P1 ∧ v y = Q1)) r1)
    (hJe : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node J).eval X v = xor (decide (v x = P1 ∧ v y = Q2)) r2) :
    Frag φ P E 0 := by
  have hGs : ({G, J} : Finset ℕ) ⊆ range P.len := by
    intro m hm
    simp only [mem_insert, mem_singleton] at hm
    rw [mem_range]
    omega
  have hmemGJ : ∀ m, m ∈ ({G, J} : Finset ℕ) ↔ (m = G ∨ m = J) := by
    intro m
    simp
  have hxS : x ∉ ({G, J} : Finset ℕ) := by simp; omega
  -- the question varies
  have hvar : Varies E a := by
    by_contra hnv
    obtain ⟨X0, hX0⟩ := hne
    let g : ℕ → Instr ι := fun m =>
      if m = G then .lit (cornerLit y (a.bit X0) P1 Q1 r1)
      else .lit (cornerLit y (a.bit X0) P1 Q2 r2)
    have gG : g G = .lit (cornerLit y (a.bit X0) P1 Q1 r1) := by simp [g]
    have gJ : g J = .lit (cornerLit y (a.bit X0) P1 Q2 r2) := by simp [g, Ne.symm hGJ]
    refine hM.improve_over hGs g (fun m hm => ?_) ?_ (Or.inl ?_)
    · rcases (hmemGJ m).1 hm with h | h
      · rw [h, gG]; exact cornerLit_below hyG _ _ _ _
      · rw [h, gJ]; exact cornerLit_below hyJ _ _ _ _
    · refine Plan.computes_over hM.2.1 (fun _ h => h) g ?_
      intro X hX v hv m hm
      have hvx : v x = a.bit X0 := by
        have := hv x hxl
        rw [Plan.over_node_of_not_mem _ hxS, hx] at this
        rw [this]
        exact const_of_not_varies hnv hX hX0
      rcases (hmemGJ m).1 hm with h | h
      · rw [h, gG, hGe, hvx]
        exact (cornerLit_eval y _ _ _ _ v).symm
      · rw [h, gJ, hJe, hvx]
        exact (cornerLit_eval y _ _ _ _ v).symm
    · rw [sum_pair hGJ, sum_pair hGJ, gG, gJ, hcG, hcJ]
      simp [Instr.cost]
  -- on the line: `x = P1`
  have onQ : ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a, P1) :: E) φ ∧ Q.price + 8 = P.price := by
    let g : ℕ → Instr ι := fun m =>
      if m = x then .lit (.const P1)
      else if m = G then .lit (cornerLit y P1 P1 Q1 r1)
      else .lit (cornerLit y P1 P1 Q2 r2)
    have gx : g x = .lit (.const P1) := by simp [g]
    have gG : g G = .lit (cornerLit y P1 P1 Q1 r1) := by simp [g, Ne.symm hxG]
    have gJ : g J = .lit (cornerLit y P1 P1 Q2 r2) := by
      simp [g, Ne.symm hxJ, Ne.symm hGJ]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ ({x, G, J} : Finset ℕ), h m = h x + (h G + h J) := by
      intro h
      rw [sum_insert (by simp; omega), sum_pair hGJ]
    have hS : ({x, G, J} : Finset ℕ) ⊆ range P.len := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have hmem : ∀ m, m ∈ ({x, G, J} : Finset ℕ) ↔ (m = x ∨ m = G ∨ m = J) := by
      intro m
      simp
    refine ⟨P.over {x, G, J} g, ?_, ?_, ?_⟩
    · refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx]; simp [Instr.Below, Lit.Below]
      · rw [h, gG]; exact cornerLit_below hyG _ _ _ _
      · rw [h, gJ]; exact cornerLit_below hyJ _ _ _ _
    · refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : a.bit X = P1 := ((inCell_cons _ _ _ _).1 hX).1
      have hvx : v x = P1 := by
        have := hv x hxl
        rw [Plan.over_node_of_mem _ ((hmem x).2 (Or.inl rfl)), gx] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gx, hx]
        exact hXb
      · rw [h, gG, hGe, hvx]
        exact (cornerLit_eval y _ _ _ _ v).symm
      · rw [h, gJ, hJe, hvx]
        exact (cornerLit_eval y _ _ _ _ v).symm
    · have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({x, G, J} : Finset ℕ), (P.node m).cost =
          (P.node x).cost + ((P.node G).cost + (P.node J).cost) := hsum _
      have e2 : ∑ m ∈ ({x, G, J} : Finset ℕ), (g m).cost =
          (g x).cost + ((g G).cost + (g J).cost) := hsum _
      have c1 : (P.node x).cost = 6 := by rw [hx]; rfl
      have d1 : (g x).cost = 0 := by rw [gx]; rfl
      have d2 : (g G).cost = 0 := by rw [gG]; rfl
      have d3 : (g J).cost = 0 := by rw [gJ]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {x, G, J} g)
      rw [e1, e2] at h
      omega
  -- off the line: `x = !P1`
  have offQ : ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a, !P1) :: E) φ ∧ Q.price + 14 = P.price := by
    refine off_line hM.1 hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) hx hy hxl hyl hGl
      hJl hxG hxJ hyG' hyJ' hGJ hxy hcG hcJ hUx hUy houtx houty r1 r2 ?_
    intro X hX v hvx hvy
    have hXb : a.bit X = !P1 := ((inCell_cons _ _ _ _).1 hX).1
    have hne' : v x ≠ P1 := by
      rw [hvx, hXb]
      cases P1 <;> decide
    refine ⟨?_, ?_⟩
    · rw [hGe]; simp [hne']
    · rw [hJe]; simp [hne']
  obtain ⟨Qb, hQbv, hQbc, hQbp⟩ := offQ
  obtain ⟨Qp, hQpv, hQpc, hQpp⟩ := onQ
  have hQpc' : Qp.Computes ((a, !(!P1)) :: E) φ := by rw [Bool.not_not]; exact hQpc
  exact frag_bp 3 (by norm_num) (by norm_num) hvar Qb Qp hQbv hQpv hQbc hQpc'
    (by omega) (by omega)

/-! ### The line is a question about `x + y` -/

theorem bool_aux7 (P2 Q2 P1 Q1 : Bool) (h1 : P2 ≠ P1) (h2 : Q2 ≠ Q1) :
    xor P2 Q2 = xor P1 Q1 := by
  cases P2 <;> cases Q2 <;> cases P1 <;> cases Q1 <;> simp_all

theorem case_line_diag {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y G J : ℕ} {a b : Form ι}
    (hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxl : x < P.len) (hyl : y < P.len) (hGl : G < P.len) (hJl : J < P.len)
    (hxG' : x ≠ G) (hxJ' : x ≠ J) (hyG' : y ≠ G) (hyJ' : y ≠ J) (hGJ : G ≠ J) (hxy' : x ≠ y)
    (hxy : x < y) (hxG : x < G) (hxJ : x < J)
    (hcG : (P.node G).cost = 1) (hcJ : (P.node J).cost = 1)
    (hUx : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses x)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses y)
    (houtx : ¬ P.out.IsRef x) (houty : ¬ P.out.IsRef y)
    {P1 Q1 P2 Q2 r1 r2 : Bool} (hxor : xor P2 Q2 = xor P1 Q1)
    (hGe : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node G).eval X v = xor (decide (v x = P1 ∧ v y = Q1)) r1)
    (hJe : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node J).eval X v = xor (decide (v x = P2 ∧ v y = Q2)) r2) :
    Frag φ P E 0 := by
  have hGs : ({G, J} : Finset ℕ) ⊆ range P.len := by
    intro m hm
    simp only [mem_insert, mem_singleton] at hm
    rw [mem_range]
    omega
  have hmemGJ : ∀ m, m ∈ ({G, J} : Finset ℕ) ↔ (m = G ∨ m = J) := by
    intro m
    simp
  have hxS : x ∉ ({G, J} : Finset ℕ) := by simp; omega
  have hyS : y ∉ ({G, J} : Finset ℕ) := by simp; omega
  let c0 : Bool := xor P1 Q1
  -- the question varies
  have hvar : Varies E (a.add b) := by
    by_contra hnv
    obtain ⟨X0, hX0⟩ := hne
    let cc : Bool := (a.add b).bit X0
    let g : ℕ → Instr ι := fun m =>
      if m = G then .lit (diagLit x cc P1 Q1 r1) else .lit (diagLit x cc P2 Q2 r2)
    have gG : g G = .lit (diagLit x cc P1 Q1 r1) := by simp [g]
    have gJ : g J = .lit (diagLit x cc P2 Q2 r2) := by simp [g, Ne.symm hGJ]
    refine hM.improve_over hGs g (fun m hm => ?_) ?_ (Or.inl ?_)
    · rcases (hmemGJ m).1 hm with h | h
      · rw [h, gG]; exact diagLit_below hxG _ _ _ _
      · rw [h, gJ]; exact diagLit_below hxJ _ _ _ _
    · refine Plan.computes_over hM.2.1 (fun _ h => h) g ?_
      intro X hX v hv m hm
      have hvx : v x = a.bit X := by
        have := hv x hxl
        rw [Plan.over_node_of_not_mem _ hxS, hx] at this
        simpa [Instr.eval] using this
      have hvy : v y = b.bit X := by
        have := hv y hyl
        rw [Plan.over_node_of_not_mem _ hyS, hy] at this
        simpa [Instr.eval] using this
      have hrel : v y = xor (v x) cc := by
        have h1 := const_of_not_varies hnv hX hX0
        rw [hvx, hvy]
        exact bool_aux1 _ _ _ ((Form.bit_add a b X).symm.trans h1)
      rcases (hmemGJ m).1 hm with h | h
      · rw [h, gG, hGe]
        exact (diagLit_eval' x y _ _ _ _ v hrel).symm
      · rw [h, gJ, hJe]
        exact (diagLit_eval' x y _ _ _ _ v hrel).symm
    · rw [sum_pair hGJ, sum_pair hGJ, gG, gJ, hcG, hcJ]
      simp [Instr.cost]
  -- on the line
  have onQ : ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a.add b, c0) :: E) φ ∧
      Q.price + 8 = P.price := by
    let g : ℕ → Instr ι := fun m =>
      if m = y then .lit (.ref x c0)
      else if m = G then .lit (diagLit x c0 P1 Q1 r1)
      else .lit (diagLit x c0 P2 Q2 r2)
    have gy : g y = .lit (.ref x c0) := by simp [g]
    have gG : g G = .lit (diagLit x c0 P1 Q1 r1) := by simp [g, Ne.symm hyG']
    have gJ : g J = .lit (diagLit x c0 P2 Q2 r2) := by
      simp [g, Ne.symm hyJ', Ne.symm hGJ]
    have hsum : ∀ h : ℕ → ℕ, ∑ m ∈ ({y, G, J} : Finset ℕ), h m = h y + (h G + h J) := by
      intro h
      rw [sum_insert (by simp; omega), sum_pair hGJ]
    have hS : ({y, G, J} : Finset ℕ) ⊆ range P.len := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have hmem : ∀ m, m ∈ ({y, G, J} : Finset ℕ) ↔ (m = y ∨ m = G ∨ m = J) := by
      intro m
      simp
    refine ⟨P.over {y, G, J} g, ?_, ?_, ?_⟩
    · refine Plan.valid_over hM.1 fun m hm => ?_
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gy]; exact hxy
      · rw [h, gG]; exact diagLit_below hxG _ _ _ _
      · rw [h, gJ]; exact diagLit_below hxJ _ _ _ _
    · refine Plan.computes_over hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) g ?_
      intro X hX v hv m hm
      have hXb : (a.add b).bit X = c0 := ((inCell_cons _ _ _ _).1 hX).1
      have hvx : v x = a.bit X := by
        have := hv x hxl
        rw [Plan.over_node_of_not_mem _ (by simp; omega), hx] at this
        simpa [Instr.eval] using this
      have hvy : v y = xor (v x) c0 := by
        have := hv y hyl
        rw [Plan.over_node_of_mem _ ((hmem y).2 (Or.inl rfl)), gy] at this
        simpa [Instr.eval, Lit.eval] using this
      rcases (hmem m).1 hm with h | h | h
      · rw [h, gy, hy]
        simp only [Instr.eval, Lit.eval, hvx]
        exact bool_aux1 _ _ _ ((Form.bit_add a b X).symm.trans hXb)
      · rw [h, gG, hGe]
        exact (diagLit_eval' x y _ _ _ _ v hvy).symm
      · rw [h, gJ, hJe]
        exact (diagLit_eval' x y _ _ _ _ v hvy).symm
    · have h := Plan.tot_over Instr.cost P hS g
      have e1 : ∑ m ∈ ({y, G, J} : Finset ℕ), (P.node m).cost =
          (P.node y).cost + ((P.node G).cost + (P.node J).cost) := hsum _
      have e2 : ∑ m ∈ ({y, G, J} : Finset ℕ), (g m).cost =
          (g y).cost + ((g G).cost + (g J).cost) := hsum _
      have c1 : (P.node y).cost = 6 := by rw [hy]; rfl
      have d1 : (g y).cost = 0 := by rw [gy]; rfl
      have d2 : (g G).cost = 0 := by rw [gG]; rfl
      have d3 : (g J).cost = 0 := by rw [gJ]; rfl
      have p1 := Plan.price_eq P
      have p2 := Plan.price_eq (P.over {y, G, J} g)
      rw [e1, e2] at h
      omega
  -- off the line
  have offQ : ∃ Q : Plan ι, Q.Valid ∧ Q.Computes ((a.add b, !c0) :: E) φ ∧
      Q.price + 14 = P.price := by
    refine off_line hM.1 hM.2.1 (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) hx hy hxl hyl hGl
      hJl hxG' hxJ' hyG' hyJ' hGJ hxy' hcG hcJ hUx hUy houtx houty r1 r2 ?_
    intro X hX v hvx hvy
    have hXb : (a.add b).bit X = !c0 := ((inCell_cons _ _ _ _).1 hX).1
    rw [Form.bit_add] at hXb
    have hne1 : xor (v x) (v y) ≠ xor P1 Q1 := by
      rw [hvx, hvy, hXb]
      cases P1 <;> cases Q1 <;> decide
    have hne2 : xor (v x) (v y) ≠ xor P2 Q2 := by
      rw [hxor]
      exact hne1
    refine ⟨?_, ?_⟩
    · rw [hGe, corner_off _ _ _ _ hne1]; simp
    · rw [hJe, corner_off _ _ _ _ hne2]; simp
  obtain ⟨Qb, hQbv, hQbc, hQbp⟩ := offQ
  obtain ⟨Qp, hQpv, hQpc, hQpp⟩ := onQ
  have hQpc' : Qp.Computes ((a.add b, !(!c0)) :: E) φ := by rw [Bool.not_not]; exact hQpc
  exact frag_bp 3 (by norm_num) (by norm_num) hvar Qb Qp hQbv hQpv hQbc hQpc'
    (by omega) (by omega)

/-! ### Two ANDs on the same two sources -/

theorem case_two_ands {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E φ P) (hne : ∃ X, InCell E X)
    {x y G J : ℕ} {a b : Form ι}
    (hx : P.node x = .source a) (hy : P.node y = .source b)
    (hxl : x < P.len) (hyl : y < P.len) (hGl : G < P.len) (hJl : J < P.len)
    (hxG' : x ≠ G) (hxJ' : x ≠ J) (hyG' : y ≠ G) (hyJ' : y ≠ J) (hGJ : G ≠ J) (hxy' : x ≠ y)
    (hxy : x < y) (hxG : x < G) (hxJ : x < J) (hyG : y < G) (hyJ : y < J)
    (hcG : (P.node G).cost = 1) (hcJ : (P.node J).cost = 1)
    (hUx : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses x)
    (hUy : ∀ m < P.len, m ≠ G → m ≠ J → ¬ (P.node m).Uses y)
    (houtx : ¬ P.out.IsRef x) (houty : ¬ P.out.IsRef y)
    {P1 Q1 P2 Q2 r1 r2 : Bool}
    (hGe : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node G).eval X v = xor (decide (v x = P1 ∧ v y = Q1)) r1)
    (hJe : ∀ (X : ι → Bool) (v : ℕ → Bool),
      (P.node J).eval X v = xor (decide (v x = P2 ∧ v y = Q2)) r2) :
    Frag φ P E 0 := by
  by_cases hP : P2 = P1
  · subst hP
    exact case_line_x hM hne hx hy hxl hyl hGl hJl hxG' hxJ' hyG' hyJ' hGJ hxy' hyG hyJ hcG
      hcJ hUx hUy houtx houty hGe hJe
  · by_cases hQ : Q2 = Q1
    · subst hQ
      refine case_line_x (x := y) (y := x) (a := b) (b := a) hM hne hy hx hyl hxl hGl hJl hyG'
        hyJ' hxG' hxJ' hGJ hxy'.symm hxG hxJ hcG hcJ hUy hUx houty houtx
        (P1 := Q2) (Q1 := P1) (Q2 := P2) (r1 := r1) (r2 := r2) ?_ ?_
      · intro X v; rw [hGe]; simp [and_comm]
      · intro X v; rw [hJe]; simp [and_comm]
    · exact case_line_diag hM hne hx hy hxl hyl hGl hJl hxG' hxJ' hyG' hyJ' hGJ hxy' hxy hxG
        hxJ hcG hcJ hUx hUy houtx houty (bool_aux7 _ _ _ _ hP hQ) hGe hJe

end DenseMcsp
