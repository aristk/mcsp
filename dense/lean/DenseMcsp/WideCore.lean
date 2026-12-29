/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideOut
import Mathlib.Algebra.Group.Action.Defs
import DenseMcsp.WideBatch

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The wide lookup (Store level)

`wide_core`: with all row-address bits available, all `d` columns of a table of `2^a` rows are
computed with `wideCost` gates, whenever the rows fit injectively into the slots and there are
enough input gates for the batches of the reuse step.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

/-- The number of labels of length `x - hgt C` over all classes. -/
def Alab (w x : ℕ) : ℕ := ∑ C : Fin (2 * w + 1), 2 ^ (x - hgt C.val)

theorem card_lab (w x : ℕ) : Fintype.card (Lab w x) = Alab w x := by
  simp [Lab, Alab, Fintype.card_sigma, Bits]

theorem card_Pos' (w : ℕ) : Fintype.card (Pos w) = 3 * 2 ^ w - 2 := by
  have := card_Pos w
  omega

theorem card_gt (w q d : ℕ) : Fintype.card (Gt w q d) = q * (d * (3 * 2 ^ w - 2)) := by
  have := card_Pos w
  simp only [Gt, Fintype.card_prod, Fintype.card_fin]
  congr 2
  omega

/-- The exact number of gates of the wide lookup. -/
def wideCost (w ℓ₁ ℓ₂ q m a d : ℕ) : ℕ :=
  2 * 2 ^ a + ((2 * w + 1) * ℓ₁ + (2 * w + 1) * ℓ₂ + (2 * w + 1) * ℓ₁ + (2 * w + 1) * w +
      3 * (2 * w + 1) + (q + m)) * 2 ^ a
    + (Alab w ℓ₁ + Alab w ℓ₂ + Alab w ℓ₁ + (2 * w + 1) * 2 ^ w)
    + Alab w ℓ₁ + Alab w ℓ₂ * ((2 * w + 1) * 2 ^ w)
    + q * (d * (3 * 2 ^ w - 2)) + (q + m) * d * (3 * 2 ^ w - 3) + (q + m) * d + d * (q + m - 1)

section Fam

attribute [local irreducible] XL YL HL ZL Gv maskP constP maskZ

variable {w ℓ₁ ℓ₂ q m : ℕ}

/-- The families of masks and constants. -/
noncomputable def fMX : Fin (2 * w + 1) × Fin ℓ₁ → Slot w ℓ₁ ℓ₂ q m → Bool :=
  fun c => maskP 0 c.1.val c.2.val
noncomputable def fMY : Fin (2 * w + 1) × Fin ℓ₂ → Slot w ℓ₁ ℓ₂ q m → Bool :=
  fun c => maskP 1 c.1.val c.2.val
noncomputable def fMH : Fin (2 * w + 1) × Fin ℓ₁ → Slot w ℓ₁ ℓ₂ q m → Bool :=
  fun c => maskP 2 c.1.val c.2.val
noncomputable def fMZ : Fin (2 * w + 1) × Fin w → Slot w ℓ₁ ℓ₂ q m → Bool :=
  fun c => maskZ ℓ₁ c.1.val c.2.val
noncomputable def fK0 : Fin (2 * w + 1) → Slot w ℓ₁ ℓ₂ q m → Bool := fun c => constP 0 c.val
noncomputable def fK1 : Fin (2 * w + 1) → Slot w ℓ₁ ℓ₂ q m → Bool := fun c => constP 1 c.val
noncomputable def fK2 : Fin (2 * w + 1) → Slot w ℓ₁ ℓ₂ q m → Bool := fun c => constP 2 c.val
def fII : Fin (q + m) → Slot w ℓ₁ ℓ₂ q m → Bool := fun b => indB b

theorem sub_le_self' (x y : ℕ) : x - y ≤ x := Nat.sub_le _ _

set_option hygiene false in
macro "inW" : tactic => `(tactic| solve_by_elim (maxDepth := 40) only
  [Or.inl, Or.inr, Set.mem_range_self, hMX, hMY, hMH, hMZ])

end Fam

theorem pre_spec {w ℓ₁ q d : ℕ} (asg : Lab w ℓ₁ × Bits w → Gt w q d) (g : Gt w q d)
    (pt : Lab w ℓ₁ × Bits w) (h : pre asg g = some pt) : asg pt = g := by
  unfold pre at h
  by_cases hex : ∃ pt', asg pt' = g
  · rw [dite_eq_left hex] at h
    have := Option.some.inj h
    rw [← this]
    exact hex.choose_spec
  · rw [dite_eq_right hex] at h
    exact absurd h (by simp)

section Gates

variable {w ℓ₁ ℓ₂ q m a d : ℕ} (idx : Bits a → Slot w ℓ₁ ℓ₂ q m) (data : Bits a → Fin d → Bool)
  (asg : Lab w ℓ₁ × Bits w → Gt w q d)

/-- The shared signal `X ⊕ H` of a batch. -/
noncomputable def F1 (p : Lab w ℓ₁) : Slot w ℓ₁ ℓ₂ q m → Bool := fun s =>
  XL (lL idx data (asg (p, fun _ => false))) s ^^ HL ℓ₁ p s

/-- The signal `Y ⊕ Z`. -/
noncomputable def F2 (yz : Lab w ℓ₂ × LabZ w) : Slot w ℓ₁ ℓ₂ q m → Bool := fun s =>
  YL yz.1 s ^^ ZL ℓ₁ yz.2 s

noncomputable def GL (g : Gt w q d) : Slot w ℓ₁ ℓ₂ q m → Bool :=
  match pre asg g with
  | none => XL (lL idx data g)
  | some (p, _) => F1 idx data asg p

noncomputable def GR (g : Gt w q d) : Slot w ℓ₁ ℓ₂ q m → Bool :=
  match pre asg g with
  | none => YL (lR idx data g)
  | some (p, t) => F2 (lR idx data g, (p.1, t))

theorem Gv_eq (hlab : ∀ p t t', lL idx data (asg (p, t)) = lL idx data (asg (p, t')))
    (g : Gt w q d) (s : Slot w ℓ₁ ℓ₂ q m) :
    Gv idx data asg g s = (GL idx data asg g s ^^ GR idx data asg g s) := by
  unfold Gv GL GR
  rcases hp : pre asg g with _ | ⟨p, t⟩
  · rfl
  · have hg := pre_spec asg g (p, t) hp
    simp only [F1, F2]
    rw [hlab p (fun _ => false) t, hg]

end Gates

attribute [local irreducible] XL YL HL ZL Gv maskP constP maskZ Dv F1 F2 GL GR

set_option maxHeartbeats 4000000 in
theorem wide_stage1 {n a d w ℓ₁ ℓ₂ q m : ℕ} (hw : w ≤ ℓ₁)
    {A : Set (Table n)} {k : ℕ}
    (hs : Store A k) (rt : Fin a → Table n) (hrt : ∀ t, rt t ∈ A)
    (idx : Bits a → Slot w ℓ₁ ℓ₂ q m) (hinj : Function.Injective idx)
    (data : Bits a → Fin d → Bool)
    (hbatch : 2 ^ w * (Alab w ℓ₁ + Alab w ℓ₁) ≤ q * (d * (3 * 2 ^ w - 2))) :
    ∃ (asg : Lab w ℓ₁ × Bits w → Gt w q d) (P : Set (Slot w ℓ₁ ℓ₂ q m → Bool)),
      Function.Injective asg ∧ (∀ g, Gv idx data asg g ∈ P) ∧ (∀ b, fII b ∈ P) ∧
      Reach rt idx (Set.range (test rt) ∪ A)
        (k + (2 * 2 ^ a + ((2 * w + 1) * ℓ₁ + (2 * w + 1) * ℓ₂ + (2 * w + 1) * ℓ₁ +
        (2 * w + 1) * w + 3 * (2 * w + 1) + (q + m)) * 2 ^ a
        + (Alab w ℓ₁ + Alab w ℓ₂ + Alab w ℓ₁ + (2 * w + 1) * 2 ^ w)
        + Alab w ℓ₁ + Alab w ℓ₂ * ((2 * w + 1) * 2 ^ w)
        + q * (d * (3 * 2 ^ w - 2)))) P := by
  classical
  -- the assignment of batches
  obtain ⟨asg, hinjA, hlab⟩ := batching (Pf := Lab w ℓ₁) (Sf := Bits w) (lL idx data)
    (by simp [Bits]) (by
      simp only [card_lab, card_gt, Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact hbatch)
  have hdec0 := hs.decoder rt hrt
  set A₀ : Set (Table n) := Set.range (test rt) ∪ A with hA₀
  have hdec : ∀ ω : Bits a, test rt ω ∈ A₀ := fun ω => Or.inl ⟨ω, rfl⟩
  have S0 : Reach rt idx A₀ (k + 2 * 2 ^ a) (∅ : Set (Slot w ℓ₁ ℓ₂ q m → Bool)) := Reach.start hdec0
  have S1 := S0.masks hdec (fMX (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  have S2 := S1.masks hdec (fMY (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  have S3 := S2.masks hdec (fMH (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  have S4 := S3.masks hdec (fMZ (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  have S5a := S4.masks hdec (fK0 (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  have S5b := S5a.masks hdec (fK1 (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  have S5 := S5b.masks hdec (fK2 (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  have S6 := S5.masks hdec (fII (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
  simp only [Fintype.card_prod, Fintype.card_fin] at S6
  have hMX : ∀ (c : Fin (2 * w + 1)) (o : Fin (ℓ₁ - hgt c.val)),
      maskP 0 c.val o.val ∈ Set.range (fMX (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m)) :=
    fun c o => ⟨(c, ⟨o.val, lt_of_lt_of_le o.2 (Nat.sub_le _ _)⟩), rfl⟩
  have hMY : ∀ (c : Fin (2 * w + 1)) (o : Fin (ℓ₂ - hgt c.val)),
      maskP 1 c.val o.val ∈ Set.range (fMY (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m)) :=
    fun c o => ⟨(c, ⟨o.val, lt_of_lt_of_le o.2 (Nat.sub_le _ _)⟩), rfl⟩
  have hMH : ∀ (c : Fin (2 * w + 1)) (o : Fin (ℓ₁ - hgt c.val)),
      maskP 2 c.val o.val ∈ Set.range (fMH (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m)) :=
    fun c o => ⟨(c, ⟨o.val, lt_of_lt_of_le o.2 (Nat.sub_le _ _)⟩), rfl⟩
  have hMZ : ∀ (c : Fin (2 * w + 1)) (o : Fin w),
      maskZ ℓ₁ c.val o.val ∈ Set.range (fMZ (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m)) :=
    fun c o => ⟨(c, o), rfl⟩
  have T1 := S6.xorFam' (C := Fin (2 * w + 1)) (fun c => ℓ₁ - hgt c.val) (fun c => constP 0 c.val)
    (fun c o => maskP 0 c.val o.val)
    (fun c => by inW) (fun c o => by inW)
    (fun lb : Lab w ℓ₁ => (XL lb : Slot w ℓ₁ ℓ₂ q m → Bool))
    (fun lb => ⟨lb.1, lb.2, (XL_eq lb.1 lb.2).symm⟩)
  have T2 := T1.xorFam' (C := Fin (2 * w + 1)) (fun c => ℓ₂ - hgt c.val) (fun c => constP 1 c.val)
    (fun c o => maskP 1 c.val o.val) (fun c => by inW) (fun c o => by inW)
    (fun lb : Lab w ℓ₂ => (YL lb : Slot w ℓ₁ ℓ₂ q m → Bool))
    (fun lb => ⟨lb.1, lb.2, (YL_eq lb.1 lb.2).symm⟩)
  have T3 := T2.xorFam' (C := Fin (2 * w + 1)) (fun c => ℓ₁ - hgt c.val) (fun c => constP 2 c.val)
    (fun c o => maskP 2 c.val o.val) (fun c => by inW) (fun c o => by inW)
    (fun lb : Lab w ℓ₁ => (HL ℓ₁ lb : Slot w ℓ₁ ℓ₂ q m → Bool))
    (fun lb => ⟨lb.1, lb.2, (HL_eq lb.1 lb.2).symm⟩)
  have T3c := T3.const false
  have T4 := T3c.xorFam' (C := Fin (2 * w + 1)) (fun c => w) (fun c => fun _ => false)
    (fun c o => maskZ ℓ₁ c.val o.val) (fun c => Set.mem_insert _ _) (fun c o => by inW)
    (fun z : LabZ w => (ZL ℓ₁ z : Slot w ℓ₁ ℓ₂ q m → Bool))
    (fun z => ⟨z.1, z.2, (ZL_eq z.1 z.2).symm⟩)
  have G1 := T4.gates (I := Lab w ℓ₁) (F1 idx data asg) (fun _ => xor)
    (fun p => XL (lL idx data (asg (p, fun _ => false)))) (fun p => HL ℓ₁ p)
    (fun p => by inW) (fun p => by inW) (fun p s => by unfold F1; rfl)
  have G2 := G1.gates (I := Lab w ℓ₂ × LabZ w) (F2 (w := w) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (q := q) (m := m))
    (fun _ => xor) (fun yz => YL yz.1) (fun yz => ZL ℓ₁ yz.2)
    (fun yz => Or.inl (Or.inl (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨yz.1, rfl⟩)))))
    (fun yz => Or.inl (Or.inr ⟨yz.2, rfl⟩)) (fun p s => by unfold F2; rfl)
  have G3 := G2.gates (I := Gt w q d) (Gv idx data asg) (fun _ => xor) (GL idx data asg)
    (GR idx data asg)
    (fun g => by unfold GL; split <;> inW) (fun g => by unfold GR; split <;> inW)
    (fun g s => Gv_eq idx data asg hlab g s)
  refine ⟨asg, _, hinjA, fun g => by inW, fun b => by inW, G3.mono (fun f hf => hf) (le_of_eq ?_)⟩
  have hA1 : ∑ x : Fin (2 * w + 1), 2 ^ (ℓ₁ - hgt x.val) = Alab w ℓ₁ := rfl
  have hA2 : ∑ x : Fin (2 * w + 1), 2 ^ (ℓ₂ - hgt x.val) = Alab w ℓ₂ := rfl
  simp only [Fintype.card_prod, Fintype.card_fin, card_lab, card_Pos', Bits, Fintype.card_fun,
    Fintype.card_bool, hA1, hA2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

end DenseMcsp
