/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MovePrepare
import SuperlinearMcsp.LeafCost

/-!
# Comparing each occupied request with its returned claim
-/

noncomputable section

namespace SuperlinearMcsp.Mismatch

open ParityCost LookupRows ChoicePorts
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {U : Type} {P : Ports U} {m q n a w : ℕ} {p : Collector m q}

theorem all_fields {n : ℕ} {A : Set (Table n)} {x y : Bits n → Fin 5 → Fin w → ZMod 2}
    (hx : (fields w).live A x) (hy : (fields w).live A y) :
    Build A (fun b ↦ decide (x b = y b)) (10*w) := by
  let f (z : Bits n → Fin 5 → Fin w → ZMod 2) (b : Bits n) (i : Fin 5 × Fin w) :=
    z b i.1 i.2
  have ha : Ready A (f x) := fun i ↦ hx i.1 i.2
  have hb : Ready A (f y) := fun i ↦ hy i.1 i.2
  have hh := Leaf.compare_all ha hb
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  convert Build_mono hh (by omega : 5*w*2 ≤ 10*w) using 1
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h ↦ by unfold f; rw [h],fun h ↦ funext fun i ↦ funext fun j ↦
    congrFun h (i,j)⟩

abbrev mask (q : ℕ) := SlotBits.boolean.family (Fin q)
abbrev tests (q w : ℕ) := (mask q).pair ((bank q w).pair (bank (q+q) w))

theorem check (q w : ℕ) :
    Checks (tests q w)
      (fun z ↦ ∀ i, z.1 i = true → z.2.2 (halves q (.inl i)) ≠ z.2.1 i)
      (q*(10*w+1+1)) := by
  have h (i : Fin q) : Checks (tests q w)
      (fun z ↦ z.1 i = true → z.2.2 (halves q (.inl i)) ≠ z.2.1 i) (10*w+1) := by
    intro n A x hx
    have hu := all_fields (hx.2.2 (halves q (.inl i))) (hx.2.1 i)
    have ht := gate (ready (hx.1 i)) hu (fun b y ↦ !(b && y))
    rw [zero_add] at ht
    convert ht using 1
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Function.comp_apply,Bool.not_eq_true',Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    cases (x b).1 i <;> simp
  have h' := Checks.all h
  rw [Fintype.card_fin] at h'
  exact h'

theorem valid (s : Finset (Fin m)) (v : Rows m w) (z : Rows (q+q) w) :
    (∀ i, selected p s i = true → z (halves q (.inl i)) ≠ moved p s v i) ↔
      compares (p s) v z := by
  constructor
  · intro h i j hj
    simpa [moved,hj] using h i (by simp [selected,hj])
  · intro h i hi
    cases he : p s i with
    | none => simp [selected,he] at hi
    | some j => simpa [moved,he] using h i j he

def budget (a q w : ℕ) := a+(5*a+0)+q*(10*w+1+1)

theorem build (hm : Moves p w a) (hw : 0 < w)
    {s : U → Finset (Fin m)} {v : U → Rows m w} {z : U → Rows (q+q) w}
    (hs : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, P.live A x →
      (flags (Fin m)).live A (s ∘ x))
    (hv : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      (bank m w).live A (v ∘ x))
    (hz : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, P.live A x →
      (bank (q+q) w).live A (z ∘ x)) :
    Checks P (fun u ↦ compares (p (s u)) (v u) (z u)) (budget a q w) := by
  have h₁ := hm.occupied hw hs
  have h₂ := hm.fields (s := s) (v := v) (P := P)
    (fun hc hx ↦ ⟨hs hx,hv hc hx⟩)
  have h₃ : Prepares P (bank (q+q) w) z 0 := Prepares.free hz
  have hh := (check q w).pre (h₁.both (h₂.both h₃))
  exact hh.congr (fun u ↦ valid (p := p) (s u) (v u) (z u))

end SuperlinearMcsp.Mismatch
