/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideMask

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Slots of the wide lookup

The rows of the table are placed injectively into *slots*. A slot lies in one of three kinds of
blocks: the `X` part of an initial block (segments of lengths `ℓ₁ - hgt`), the `Y` part of an
initial block (lengths `ℓ₂ - hgt`) or a later block (lengths `ℓ₁ + w - hgt`). Inside a block each
position `π` of `Φ` owns one segment, of length depending on the class of `π`.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

/-- A block of one kind: a segment of length `x - hgt (cls π)` for each position `π`. -/
def Seg (w x : ℕ) : Type := Σ π : Pos w, Fin (x - hgt (cls w π))

instance (w x : ℕ) : Fintype (Seg w x) := inferInstanceAs (Fintype (Σ π : Pos w, Fin _))
instance (w x : ℕ) : DecidableEq (Seg w x) := inferInstanceAs (DecidableEq (Σ π : Pos w, Fin _))

/-- All slots: `q` initial blocks (an `X` and a `Y` part) and `m` later blocks. -/
def Slot (w ℓ₁ ℓ₂ q m : ℕ) : Type :=
  (Fin q × (Seg w ℓ₁ ⊕ Seg w ℓ₂)) ⊕ (Fin m × Seg w (ℓ₁ + w))

instance (w ℓ₁ ℓ₂ q m : ℕ) : Fintype (Slot w ℓ₁ ℓ₂ q m) :=
  inferInstanceAs (Fintype ((Fin q × (Seg w ℓ₁ ⊕ Seg w ℓ₂)) ⊕ (Fin m × Seg w (ℓ₁ + w))))
instance (w ℓ₁ ℓ₂ q m : ℕ) : DecidableEq (Slot w ℓ₁ ℓ₂ q m) :=
  inferInstanceAs (DecidableEq ((Fin q × (Seg w ℓ₁ ⊕ Seg w ℓ₂)) ⊕ (Fin m × Seg w (ℓ₁ + w))))

namespace Slot

variable {w ℓ₁ ℓ₂ q m : ℕ}

/-- `0` for the `X` part, `1` for the `Y` part, `2` for a later block. -/
def part : Slot w ℓ₁ ℓ₂ q m → ℕ
  | Sum.inl (_, Sum.inl _) => 0
  | Sum.inl (_, Sum.inr _) => 1
  | Sum.inr _ => 2

def pos : Slot w ℓ₁ ℓ₂ q m → Pos w
  | Sum.inl (_, Sum.inl ⟨π, _⟩) => π
  | Sum.inl (_, Sum.inr ⟨π, _⟩) => π
  | Sum.inr (_, ⟨π, _⟩) => π

def off : Slot w ℓ₁ ℓ₂ q m → ℕ
  | Sum.inl (_, Sum.inl ⟨_, o⟩) => o.val
  | Sum.inl (_, Sum.inr ⟨_, o⟩) => o.val
  | Sum.inr (_, ⟨_, o⟩) => o.val

/-- The block index: initial blocks `0, …, q-1`, later blocks `q, …, q+m-1`. -/
def blk : Slot w ℓ₁ ℓ₂ q m → ℕ
  | Sum.inl (β, _) => β.val
  | Sum.inr (μ, _) => q + μ.val

/-- The class of the position of a slot. -/
def cl (s : Slot w ℓ₁ ℓ₂ q m) : ℕ := cls w s.pos

end Slot

/-- The constants selecting the position `π`: `csel w π k` for a class `k`. -/
noncomputable def csel (w : ℕ) (π : Pos w) (k : ℕ) : Bool := Classical.choose (phi_select w π) k

theorem csel_spec (w : ℕ) (π : Pos w) (σ : Pos w → Bool)
    (h : ∀ π', cls w π' ≠ cls w π → σ π' = csel w π (cls w π')) : phi w σ = σ π :=
  Classical.choose_spec (phi_select w π) σ h

/-- Words as total functions on `ℕ`. -/
def ext {k : ℕ} (u : Bits k) : ℕ → Bool := fun i => if h : i < k then u ⟨i, h⟩ else false

section Signals

variable {w ℓ₁ ℓ₂ q m : ℕ}

/-- The four kinds of signals, as functions of a slot. -/
noncomputable def Xv (C : ℕ) (u : ℕ → Bool) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  if s.part = 0 then (if s.cl = C then u s.off else csel w s.pos C) else false

noncomputable def Yv (C : ℕ) (u : ℕ → Bool) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  if s.part = 1 then (if s.cl = C then u s.off else csel w s.pos C) else false

noncomputable def Hv (ℓ₁ C : ℕ) (u : ℕ → Bool) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  if s.part = 2 then
    (if s.cl = C then (if s.off < ℓ₁ - hgt C then u s.off else false) else csel w s.pos C)
  else false

noncomputable def Zv (ℓ₁ C : ℕ) (t : ℕ → Bool) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  if s.part = 2 ∧ s.cl = C ∧ ℓ₁ - hgt C ≤ s.off then t (s.off - (ℓ₁ - hgt C)) else false

/-- Labels: a class and a word of the length of its segments. -/
abbrev Lab (w x : ℕ) : Type := Σ C : Fin (2 * w + 1), Bits (x - hgt C.val)

/-- Suffix labels: a class and a word of length `w`. -/
abbrev LabZ (w : ℕ) : Type := Fin (2 * w + 1) × Bits w

noncomputable def XL (lb : Lab w ℓ₁) : Slot w ℓ₁ ℓ₂ q m → Bool := Xv lb.1.val (ext lb.2)
noncomputable def YL (lb : Lab w ℓ₂) : Slot w ℓ₁ ℓ₂ q m → Bool := Yv lb.1.val (ext lb.2)
noncomputable def HL (ℓ₁ : ℕ) (lb : Lab w ℓ₁) : Slot w ℓ₁ ℓ₂ q m → Bool :=
  Hv ℓ₁ lb.1.val (ext lb.2)
noncomputable def ZL (ℓ₁ : ℕ) (z : LabZ w) : Slot w ℓ₁ ℓ₂ q m → Bool :=
  Zv ℓ₁ z.1.val (ext z.2)

/-- The class of a position as an element of `Fin (2w+1)`. -/
def clsF (w : ℕ) (π : Pos w) : Fin (2 * w + 1) := ⟨cls w π, cls_lt w π⟩

end Signals

theorem hgt_cls_le (w : ℕ) (π : Pos w) : hgt (cls w π) ≤ w := by
  have := cls_lt w π; unfold hgt; omega

section Gates

variable {w ℓ₁ ℓ₂ q m a d : ℕ}

/-- The gates feeding `Φ`: an initial block, a column and a position. -/
abbrev Gt (w q d : ℕ) : Type := Fin q × Fin d × Pos w

variable (idx : Bits a → Slot w ℓ₁ ℓ₂ q m) (data : Bits a → Fin d → Bool)

/-- The data bit of column `j` at a slot (zero on slots that carry no row). -/
noncomputable def Dv (j : Fin d) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  if h : ∃ ρ, idx ρ = s then data h.choose j else false

theorem Dv_idx (hinj : Function.Injective idx) (ρ : Bits a) (j : Fin d) :
    Dv idx data j (idx ρ) = data ρ j := by
  have h : ∃ ρ', idx ρ' = idx ρ := ⟨ρ, rfl⟩
  rw [Dv, dite_eq_left h, hinj h.choose_spec]

/-- Left and right labels of an initial gate. -/
noncomputable def lL (g : Gt w q d) : Lab w ℓ₁ :=
  ⟨clsF w g.2.2, fun o => Dv idx data g.2.1 (Sum.inl (g.1, Sum.inl ⟨g.2.2, o⟩))⟩

noncomputable def lR (g : Gt w q d) : Lab w ℓ₂ :=
  ⟨clsF w g.2.2, fun o => Dv idx data g.2.1 (Sum.inl (g.1, Sum.inr ⟨g.2.2, o⟩))⟩

/-- The label of a later block, split into prefix and suffix. -/
noncomputable def lPre (μ : Fin m) (j : Fin d) (π : Pos w) : Lab w ℓ₁ :=
  ⟨clsF w π, fun o => Dv idx data j (Sum.inr (μ, ⟨π, ⟨o.1, by
    have : o.1 < ℓ₁ - hgt (cls w π) := o.2
    omega⟩⟩))⟩

noncomputable def lSuf (hw : w ≤ ℓ₁) (μ : Fin m) (j : Fin d) (π : Pos w) : Bits w :=
  fun i => Dv idx data j (Sum.inr (μ, ⟨π, ⟨ℓ₁ - hgt (cls w π) + i.1, by
    have := hgt_cls_le w π; have := i.2; omega⟩⟩))

variable (asg : Lab w ℓ₁ × Bits w → Gt w q d)

/-- The preimage of a gate under the assignment. -/
noncomputable def pre (g : Gt w q d) : Option (Lab w ℓ₁ × Bits w) :=
  if h : ∃ pt, asg pt = g then some h.choose else none

theorem pre_asg (hinj : Function.Injective asg) (pt : Lab w ℓ₁ × Bits w) :
    pre asg (asg pt) = some pt := by
  have h : ∃ pt', asg pt' = asg pt := ⟨pt, rfl⟩
  rw [pre, dite_eq_left h, hinj h.choose_spec]

/-- The value of a gate at a slot. -/
noncomputable def Gv (g : Gt w q d) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  match pre asg g with
  | none => XL (lL idx data g) s ^^ YL (lR idx data g) s
  | some (p, t) => (XL (lL idx data g) s ^^ HL ℓ₁ p s) ^^ (YL (lR idx data g) s ^^ ZL ℓ₁ (p.1, t) s)

/-- On the `X` part only the left signal is nonzero. -/
theorem Gv_X (g : Gt w q d) (s : Slot w ℓ₁ ℓ₂ q m) (h0 : s.part = 0) :
    Gv idx data asg g s = XL (lL idx data g) s := by
  have hY : YL (lR idx data g) s = false := by simp [YL, Yv, h0]
  have hH : ∀ p, HL ℓ₁ p s = false := by intro p; simp [HL, Hv, h0]
  have hZ : ∀ z, ZL ℓ₁ z s = false := by intro z; simp [ZL, Zv, h0]
  unfold Gv
  rcases hp : pre asg g with _ | ⟨p, t⟩ <;> simp [hY, hH, hZ]

theorem Gv_Y (g : Gt w q d) (s : Slot w ℓ₁ ℓ₂ q m) (h0 : s.part = 1) :
    Gv idx data asg g s = YL (lR idx data g) s := by
  have hX : XL (lL idx data g) s = false := by simp [XL, Xv, h0]
  have hH : ∀ p, HL ℓ₁ p s = false := by intro p; simp [HL, Hv, h0]
  have hZ : ∀ z, ZL ℓ₁ z s = false := by intro z; simp [ZL, Zv, h0]
  unfold Gv
  rcases hp : pre asg g with _ | ⟨p, t⟩ <;> simp [hX, hH, hZ]

theorem Gv_L (g : Gt w q d) (s : Slot w ℓ₁ ℓ₂ q m) (h0 : s.part = 2) (p : Lab w ℓ₁ × Bits w)
    (hp : pre asg g = some p) :
    Gv idx data asg g s = (HL ℓ₁ p.1 s ^^ ZL ℓ₁ (p.1.1, p.2) s) := by
  have hX : XL (lL idx data g) s = false := by simp [XL, Xv, h0]
  have hY : YL (lR idx data g) s = false := by simp [YL, Yv, h0]
  unfold Gv
  rw [hp]
  simp [hX, hY]

/-- `Φ` applied to the gates of block `β`, column `j` returns the data bit at an `X` slot. -/
theorem phi_X (β : Fin q) (j : Fin d) (π₀ : Pos w) (o₀ : Fin (ℓ₁ - hgt (cls w π₀))) :
    phi w (fun π => Gv idx data asg (β, j, π) (Sum.inl (β, Sum.inl ⟨π₀, o₀⟩) : Slot w ℓ₁ ℓ₂ q m)) =
      Dv idx data j (Sum.inl (β, Sum.inl ⟨π₀, o₀⟩) : Slot w ℓ₁ ℓ₂ q m) := by
  set s : Slot w ℓ₁ ℓ₂ q m := Sum.inl (β, Sum.inl ⟨π₀, o₀⟩) with hs
  have h0 : s.part = 0 := rfl
  rw [csel_spec w π₀]
  · rw [Gv_X idx data asg _ _ h0]
    simp only [XL, Xv, h0, ite_true]
    have : s.cl = (lL idx data (β, j, π₀)).1.val := rfl
    rw [ite_eq_left this]
    have hlt : s.off < ℓ₁ - hgt (lL idx data (β, j, π₀)).1.val := o₀.2
    simp only [ext]
    rw [dite_eq_left hlt]
    rfl
  · intro π hπ
    rw [Gv_X idx data asg _ _ h0]
    simp only [XL, Xv, h0, ite_true]
    have : ¬ s.cl = (lL idx data (β, j, π)).1.val := by
      show ¬ cls w π₀ = cls w π
      exact fun e => hπ e.symm
    rw [ite_eq_right this]
    rfl

theorem phi_Y (β : Fin q) (j : Fin d) (π₀ : Pos w) (o₀ : Fin (ℓ₂ - hgt (cls w π₀))) :
    phi w (fun π => Gv idx data asg (β, j, π) (Sum.inl (β, Sum.inr ⟨π₀, o₀⟩) : Slot w ℓ₁ ℓ₂ q m)) =
      Dv idx data j (Sum.inl (β, Sum.inr ⟨π₀, o₀⟩) : Slot w ℓ₁ ℓ₂ q m) := by
  set s : Slot w ℓ₁ ℓ₂ q m := Sum.inl (β, Sum.inr ⟨π₀, o₀⟩) with hs
  have h0 : s.part = 1 := rfl
  rw [csel_spec w π₀]
  · rw [Gv_Y idx data asg _ _ h0]
    simp only [YL, Yv, h0, ite_true]
    have : s.cl = (lR idx data (β, j, π₀)).1.val := rfl
    rw [ite_eq_left this]
    have hlt : s.off < ℓ₂ - hgt (lR idx data (β, j, π₀)).1.val := o₀.2
    simp only [ext]
    rw [dite_eq_left hlt]
    rfl
  · intro π hπ
    rw [Gv_Y idx data asg _ _ h0]
    simp only [YL, Yv, h0, ite_true]
    have : ¬ s.cl = (lR idx data (β, j, π)).1.val := by
      show ¬ cls w π₀ = cls w π
      exact fun e => hπ e.symm
    rw [ite_eq_right this]
    rfl

theorem Dv_L_congr (μ : Fin m) (j : Fin d) (π : Pos w) (o o' : Fin (ℓ₁ + w - hgt (cls w π)))
    (h : o.val = o'.val) :
    Dv idx data j (Sum.inr (μ, ⟨π, o⟩) : Slot w ℓ₁ ℓ₂ q m) =
      Dv idx data j (Sum.inr (μ, ⟨π, o'⟩) : Slot w ℓ₁ ℓ₂ q m) := by
  have : o = o' := Fin.ext h
  rw [this]

/-- The gate of a later block, column and position. -/
noncomputable def lg (hw : w ≤ ℓ₁) (μ : Fin m) (j : Fin d) (π : Pos w) : Gt w q d :=
  asg (lPre idx data μ j π, lSuf idx data hw μ j π)

/-- `Φ` applied to the gates of a later block returns the data bit at a later slot. -/
theorem phi_L (hw : w ≤ ℓ₁) (hinj : Function.Injective asg) (μ : Fin m) (j : Fin d) (π₀ : Pos w)
    (o₀ : Fin (ℓ₁ + w - hgt (cls w π₀))) :
    phi w (fun π => Gv idx data asg (lg idx data asg hw μ j π)
        (Sum.inr (μ, ⟨π₀, o₀⟩) : Slot w ℓ₁ ℓ₂ q m)) =
      Dv idx data j (Sum.inr (μ, ⟨π₀, o₀⟩) : Slot w ℓ₁ ℓ₂ q m) := by
  set s : Slot w ℓ₁ ℓ₂ q m := Sum.inr (μ, ⟨π₀, o₀⟩) with hs
  have h0 : s.part = 2 := rfl
  have hgate : ∀ π, Gv idx data asg (lg idx data asg hw μ j π) s =
      (HL ℓ₁ (lPre idx data μ j π) s ^^ ZL ℓ₁ (clsF w π, lSuf idx data hw μ j π) s) := by
    intro π
    exact Gv_L idx data asg _ _ h0 _ (pre_asg asg hinj _)
  rw [csel_spec w π₀]
  · rw [hgate]
    simp only [HL, Hv, ZL, Zv, h0, ite_true]
    have hcl : s.cl = (lPre idx data μ j π₀).1.val := rfl
    rw [ite_eq_left hcl]
    have hzc : s.cl = (clsF w π₀).val := rfl
    have hh := hgt_cls_le w π₀
    have ho : o₀.val < ℓ₁ + w - hgt (cls w π₀) := o₀.2
    by_cases hlt : s.off < ℓ₁ - hgt (lPre idx data μ j π₀).1.val
    · have hlt' : s.off < ℓ₁ - hgt (cls w π₀) := hlt
      rw [ite_eq_left hlt]
      have : ¬ (ℓ₁ - hgt (clsF w π₀).val ≤ s.off) := by
        show ¬ (ℓ₁ - hgt (cls w π₀) ≤ o₀.val)
        have : s.off = o₀.val := rfl
        omega
      simp only [this, and_false, ite_false, Bool.xor_false]
      simp only [ext]
      rw [dite_eq_left hlt]
      rfl
    · have hge : ℓ₁ - hgt (cls w π₀) ≤ s.off := by
        have : ¬ s.off < ℓ₁ - hgt (cls w π₀) := hlt
        omega
      rw [ite_eq_right hlt]
      have hz : True ∧ s.cl = (clsF w π₀).val ∧ ℓ₁ - hgt (clsF w π₀).val ≤ s.off :=
        ⟨trivial, hzc, hge⟩
      rw [ite_eq_left hz]
      have hi : s.off - (ℓ₁ - hgt (clsF w π₀).val) < w := by
        have : s.off = o₀.val := rfl
        show s.off - (ℓ₁ - hgt (cls w π₀)) < w
        omega
      simp only [ext]
      rw [dite_eq_left hi]
      simp only [Bool.false_xor]
      unfold lSuf
      apply Dv_L_congr
      have hso : s.off = o₀.val := rfl
      show ℓ₁ - hgt (cls w π₀) + (s.off - (ℓ₁ - hgt (cls w π₀))) = o₀.val
      omega
  · intro π hπ
    rw [hgate]
    simp only [HL, Hv, ZL, Zv, h0, ite_true]
    have hne : ¬ s.cl = (lPre idx data μ j π).1.val := by
      show ¬ cls w π₀ = cls w π
      exact fun e => hπ e.symm
    rw [ite_eq_right hne]
    have hne' : ¬ s.cl = (clsF w π).val := hne
    have hz : ¬ (True ∧ s.cl = (clsF w π).val ∧ ℓ₁ - hgt (clsF w π).val ≤ s.off) :=
      fun h => hne' h.2.1
    rw [ite_eq_right hz]
    simp only [Bool.xor_false]
    rfl

end Gates

end DenseMcsp
