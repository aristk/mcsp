/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Encodes
import Mathlib.Order.WithBot

/-!
# A blank flag with a forced payload

The default payload has a fixed encoding. Its bits are selected by the
flag with one gate per bit, even on invalid guesses. This makes the
remaining input wires available on every branch of the computation.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {U : Type} {a k n : ℕ} {P : Ports U}

def blank (v : WithTop U) : Bool := WithTop.recTopCoe true (fun _ ↦ false) v

theorem blank_true (v : WithTop U) : blank v = true ↔ v = ⊤ := by
  induction v using WithTop.recTopCoe
  · simp [blank]
  · simp [blank]

def Ports.marked (P : Ports U) (d : U) : Ports (WithTop U) where
  live A x := (blank ∘ x) ∈ A ∧ P.live A (WithTop.untopD d ∘ x)
  more hx h := ⟨h hx.1,P.more hx.2 h⟩

def Guess.marked (g : Guess U k) (d : U) : Guess (WithTop U) (k+1) where
  encode x := Fin.cons (blank x) (g.encode (x.untopD d))
  decode z := if z 0 then ⊤ else ↑(g.decode (z ∘ Fin.succ))
  exact x := by
    induction x using WithTop.recTopCoe
    · simp [blank]
    · rename_i u
      simp only [blank,WithTop.untopD_coe,WithTop.recTopCoe_coe,Fin.cons_zero,
        Bool.false_eq_true,↓reduceIte]
      rw [show (Fin.cons false (g.encode u) : Bits (k+1)) ∘ Fin.succ = g.encode u from
        funext (fun i ↦ Fin.cons_succ _ _ _),g.exact u]

theorem Guess.marked_legal (g : Guess U k) (d : U) (z : Bits (k+1)) :
    (g.marked d).Legal z ↔ g.Legal (z ∘ Fin.succ) ∧
      ∀ i : Fin k, z 0 = true → z i.succ = g.encode d i := by
  have hc : ∀ b : Bool, ∀ v : Bits k,
      (Fin.cons b v : Bits (k+1)) = z ↔ b = z 0 ∧ v = z ∘ Fin.succ := by
    intro b v
    constructor
    · intro he
      refine ⟨by rw [← he,Fin.cons_zero],?_⟩
      funext i
      rw [← he,Function.comp_apply,Fin.cons_succ]
    · rintro ⟨rfl,rfl⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact Fin.cons_zero ..
      · exact fun _ ↦ Fin.cons_succ ..
  by_cases hz : z 0 = true
  · simp only [Guess.Legal,Guess.marked,hz,↓reduceIte,hc,blank,WithTop.untopD_top,
      WithTop.recTopCoe_top,true_and,forall_const]
    have he : (∀ i : Fin k, z i.succ = g.encode d i) ↔ z ∘ Fin.succ = g.encode d :=
      funext_iff.symm
    rw [he]
    constructor
    · intro h
      rw [← h,g.exact d]
      exact ⟨rfl,rfl⟩
    · exact fun h ↦ h.2.symm
  · have hf : z 0 = false := Bool.eq_false_iff.mpr hz
    simp [Guess.Legal,Guess.marked,hf,hc,blank]

def overwrite (v : Bits k) (z : Bits (k+1)) : Bits k :=
  fun i ↦ if z 0 then v i else z i.succ

theorem overwrite_gates (v : Bits k) : Prepares (wires (k+1)) (wires k) (overwrite v) k := by
  intro n A j x hx hs
  let f (i : Fin k) (b : Bits n) := overwrite v (x b) i
  have hg (i : Fin k) : Build A (f i) 1 :=
    gate (ready (hx 0)) (ready (hx i.succ)) (fun p y ↦ if p then v i else y)
  have he := hs.bulk f 1 hg
  rw [Fintype.card_fin,Nat.mul_one] at he
  exact ⟨_,Set.subset_union_right,he,fun i ↦ Or.inl ⟨i,rfl⟩⟩

theorem Guess.decode_marked (g : Guess U k) (hd : Prepares (wires k) P g.decode a)
    (d : U) : Prepares (wires (k+1)) (P.marked d) (g.marked d).decode (k+a) := by
  have he := (overwrite_gates (g.encode d)).then_do hd
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hr⟩ := he x hx hs
  refine ⟨B,hAB,hB,?_,?_⟩
  · have h : blank ∘ ((g.marked d).decode ∘ x) = fun b ↦ x b 0 := by
      funext b
      cases hh : x b 0 <;> simp [Guess.marked,hh,blank]
    rw [h]
    exact hAB (hx 0)
  · have h : WithTop.untopD d ∘ ((g.marked d).decode ∘ x) =
        (g.decode ∘ overwrite (g.encode d)) ∘ x := by
      funext b
      unfold overwrite
      cases hh : x b 0 <;> simp [Guess.marked,hh,Function.comp_def,g.exact d]
    rw [h]
    exact hr

theorem Encodes.marked (hu : Encodes P k a) (d : U) :
    Encodes (P.marked d) (k+1) (a+2*k+1) := by
  obtain ⟨g,hd,hl⟩ := hu
  refine ⟨g.marked d,?_,?_⟩
  · exact (g.decode_marked hd d).mono (by omega)
  · have hm : Prepares (wires (k+1)) (wires k) (fun z ↦ z ∘ Fin.succ) 0 :=
      Prepares.free (fun hx i ↦ hx i.succ)
    have hc (i : Fin k) : Checks (wires (k+1))
        (fun z ↦ z 0 = true → z i.succ = g.encode d i) 1 := by
      intro n A x hx
      convert gate (ready (hx 0)) (ready (hx i.succ))
        (fun p y ↦ decide (p = true → y = g.encode d i)) using 1
      funext b
      exact Bool.eq_iff_iff.mpr (by simp)
    have ht := (hl.free hm).and (Checks.all hc)
    rw [Fintype.card_fin,Nat.mul_comm k] at ht
    exact ht.congr (fun z ↦ (g.marked_legal d z).symm)

end SuperlinearMcsp.ParityCost
