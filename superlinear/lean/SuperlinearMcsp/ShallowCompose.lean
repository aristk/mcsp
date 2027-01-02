/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowIndicators
import SuperlinearMcsp.ShallowRows
import SuperlinearMcsp.ShallowSelector
import SuperlinearMcsp.ShallowInterval
import SuperlinearMcsp.ColumnCircuit

/-!
# Simultaneous size and depth bounds for the complete inner circuit
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler ColumnBank ColumnCircuit
open ColumnLayout (address columns redirect read)
open scoped Classical

variable {h r n t v B w F : ℕ}

def grid (h r : ℕ) :
    Bits (h+r) ≃ Fin (2^h) × Fin (2^r) :=
  (fields h r).trans (Equiv.prodCongr (code h) (code r))

def lookup (r : ℕ) (π : Equiv.Perm (Fin (2^h)))
    (data : Fin (columns (2^h) w F) → Fin (2^h) → Bool) : Table (h+r) :=
  fun x ↦ read (F := F) (w := w) data π (grid h r x).1 (grid h r x).2.val

/-- Circuit size includes the masked lookup bank, the redirection bit,
the OR gates within rows, all row indicators and the output selection. -/
def cost (h t v B : ℕ) := B*2^v*2^(t+6) + 2^(t+4) + 2^h*(B-1) + 7*2^h

theorem assemble (π : Equiv.Perm (Fin (2^h)))
    (data : Fin (columns (2^h) w F) → Fin (2^h) → Bool)
    (htr : t ≤ r) (hwide : 2*r+4 ≤ h) (hv : 0 < v)
    (hc : columns (2^h) w F ≤ B*v) (hb : B ≤ 2^(r-t+1))
    (hr : 1 ≤ r) (ha : h ≤ 2^r)
    (hm : ∀ a (b : Bits v), Ready (fun g ↦ (g,0) ∈ pins (h+r))
      (fun x ↦ block v a b (address w (grid h r x).2.val)) (t+6))
    (hf : Ready (fun g ↦ (g,0) ∈ pins (h+r))
      (fun x ↦ decide (redirect w (grid h r x).2.val)) (t+4)) :
    small (lookup r (w := w) (F := F) π data) (h+r+8) (cost h t v B) := by
  let R := rows h r
  let u := fun x ↦ (grid h r x).1
  let col := fun x ↦ (grid h r x).2.val
  let flag := fun x ↦ decide (redirect w (col x))
  let D := fun i x ↦ padded data i (address w (col x))
  let A := family D (r+7) ∪ pins (h+r)
  let A' := insert (flag,t+4) A
  let A'' := family (indicator R) (r+1) ∪ A'
  have h₁ := (Bank.start (h+r)).read_all (fun x ↦ address w (col x)) data hv hc htr hb hm
  have h₂ := hf.make Set.subset_union_right h₁
  have h₃ := h₂.indicators R hwide hr ha (fun i ↦
    Set.mem_insert_of_mem _ (Or.inr (mem_pins (i.castAdd r))))
  have hflag : Make A'' flag (r+4) 0 :=
    (Make.input (show (flag,t+4) ∈ A'' from Or.inr (Set.mem_insert _ _))).mono (by omega) le_rfl
  have hu (i : Fin (2^h)) : Make A'' (fun x ↦ decide (u x = i)) (r+4) 0 := by
    have hg : (indicator R ((code h).symm i),r+1) ∈ A'' := Or.inl (mem_family _ _ _)
    refine ((Make.input hg).mono (by omega) le_rfl).congr ?_
    intro x
    change decide (vector R x = (code h).symm i) =
      decide (code h (vector R x) = i)
    simp [Equiv.eq_symm_apply]
  have hd (i : Fin (2^h)) : (D i,r+7) ∈ A'' :=
    Or.inr (Set.mem_insert_of_mem _ (Or.inl (mem_family _ _ _)))
  obtain ⟨C,hC,hdepth,hcost⟩ := h₃.read_selected π u flag D hflag hu hd
  refine ⟨C,?_,by omega,by unfold cost; omega⟩
  rw [hC]
  funext x
  simp only [D,padded,flag,decide_eq_true_eq,u,col,lookup,ColumnLayout.read]

end SuperlinearMcsp.Shallow
