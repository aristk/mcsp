/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CompareSwitch
import SuperlinearMcsp.BatchProgram
import SuperlinearMcsp.RecordPins

/-!
# A native record sorter for the batch leaf

Two address fields of h bits and a w-bit payload are compared as
one lexicographically ordered record. Equal destinations are ordered
by the original position, so the payload does not affect the order.
-/

noncomputable section

namespace SuperlinearMcsp.Leaf

open OddEven RecordPins Compare BatchRows Subcalls
open Research.B2 Research.LookupBank Wires

abbrev Item (h w : ℕ) := Key h ×ₗ (Key h ×ₗ Key w)
abbrev Field (h w : ℕ) := Fin h ⊕ Fin h ⊕ Fin w
abbrev Call (h w : ℕ) := Instance (Key h) (Fin w)

variable {h w : ℕ}

def encode (h w : ℕ) : Item h w → Field h w → ZMod 2 :=
  both (bits h) (both (bits h) (bits w))

theorem injective (h w : ℕ) : Function.Injective (encode h w) := by
  intro u v he
  refine Prod.ext ((addressEquiv h).injective ?_) (Prod.ext
    ((addressEquiv h).injective ?_) ((addressEquiv w).injective ?_))
  · exact funext fun i ↦ congrFun he (.inl i)
  · exact funext fun i ↦ congrFun he (.inr (.inl i))
  · exact funext fun i ↦ congrFun he (.inr (.inr i))

theorem comparator (h w : ℕ) :
    Comparator (encode h w) (7*(2*h+w)) := by
  have he := Available.comparator (Available.lex (available_bits h)
    (Available.lex (available_bits h) (available_bits w)))
  rw [show 7*(2*h+w) = 4*h+(4*h+4*w) + Fintype.card (Field h w) * 3 by
    simp only [Field,Fintype.card_sum,Fintype.card_fin]; omega]
  exact he

def record (a i : Key h) (x : BinaryAddress w) : Item h w :=
  toLex (a,toLex (i,(addressEquiv w).symm x))

def source (c : Call h w) : Line h (Item h w) :=
  fun i ↦ record (c.a i) i (c.x i)

def target (c : Call h w) : Line h (Item h w) :=
  fun i ↦ record i (c.p i) (c.y i)

theorem record_inj {a i b j : Key h} {x y : BinaryAddress w} :
    record a i x = record b j y ↔ (a,i,x) = (b,j,y) := by
  change (a,i,(addressEquiv w).symm x) = (b,j,(addressEquiv w).symm y) ↔ _
  simp only [Prod.mk.injEq,Equiv.apply_eq_iff_eq]

theorem source_sort (c : Call h w) : Tuple.sort (source c) = Tuple.sort c.a := by
  symm
  have hm : StrictMono (source c ∘ Tuple.sort c.a) := by
    intro i j hij
    have hu := (Tuple.eq_sort_iff' (σ := Tuple.sort c.a) (f := c.a)).mp rfl hij
    have he : toLex (c.a (Tuple.sort c.a i),Tuple.sort c.a i) <
        toLex (c.a (Tuple.sort c.a j),Tuple.sort c.a j) := hu
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases Prod.Lex.toLex_lt_toLex.mp he with h|⟨h,h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,Prod.Lex.toLex_lt_toLex.mpr (Or.inl h')⟩
  have hi : Function.Injective (source c) :=
    fun _ _ he ↦ congrArg (fun z : Item h w ↦ (ofLex (ofLex z).2).1) he
  exact Tuple.eq_sort_iff.mpr ⟨hm.monotone,fun _ _ _ he ↦ (hi he).le⟩

theorem leaf_iff (c : Call h w) :
    OddEven.sort h (source c) = target c ↔ BatchRows.sorted c := by
  rw [sort_eq,source_sort,funext_iff]
  exact forall_congr' fun _ ↦ record_inj

theorem payload (a i : Key h) (x : BinaryAddress w) (j : Fin w) :
    encode h w (record a i x) (.inr (.inr j)) = x j :=
  congrFun ((addressEquiv w).apply_symm_apply x) j

end SuperlinearMcsp.Leaf
