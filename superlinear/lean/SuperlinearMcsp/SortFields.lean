/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortPins

/-!
# The field wires of the sorting certificate

Real entries use the unmodified H low bits. A blank is the extra
alphabet symbol 2^H. Its three payloads are all zero.
-/

noncomputable section

namespace SuperlinearMcsp.SortPins

open ParityCost ThreeStage Router Padding
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {N H w s n ℓ t : ℕ} {A : Set (Table n)}

def select (z : Triple N) (j : Fin 3) : Fin N :=
  if j = 0 then (ofLex z).1
  else if j = 1 then (ofLex (ofLex z).2).1 else (ofLex (ofLex z).2).2

theorem real (u : Triple N) (j : Fin 3) :
    (ThreeStage.encode (u : WithTop (Triple N)) j).val = (select u j).val := by
  simp only [ThreeStage.encode,WithTop.recTopCoe_coe,select]
  split <;> first | rfl | split <;> rfl

theorem high (hn : N = 2^H) (u : WithTop (Triple N)) (j : Fin 3) :
    (ThreeStage.encode u j).val.testBit H = blank u := by
  induction u using WithTop.recTopCoe
  · change N.testBit H = true
    rw [hn,Nat.testBit_two_pow_self]
  · rename_i v
    rw [real]
    exact Nat.testBit_lt_two_pow ((select v j).isLt.trans_eq hn)

theorem low (hn : N = 2^H) (u : WithTop (Triple N)) (j : Fin 3) (i : Fin H) :
    (ThreeStage.encode u j).val.testBit i.val =
      (select (u.untopD (nilRow hn)) j).val.testBit i.val := by
  induction u using WithTop.recTopCoe
  · change N.testBit i.val = (select (nilRow hn) j).val.testBit i.val
    have hz : (select (nilRow hn) j).val = 0 := by
      unfold select
      split <;> first | rfl | split <;> rfl
    rw [hz,hn,Nat.testBit_two_pow_of_ne i.isLt.ne']
    simp
  · rw [real]; rfl

theorem selected {x : Bits n → Triple N} (hx : (triples N H).live A x) (j : Fin 3) :
    (integer N H).live A (fun b ↦ select (x b) j) := by
  fin_cases j
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

variable {hn : N = 2^H}

theorem symbol {x : Bits n → WithTop (Triple N)} (hx : (padded hn).live A x) (j : Fin 3) :
    (integer (N+1) (H+1)).live A (fun b ↦ ThreeStage.encode (x b) j) := by
  intro i
  by_cases hi : i.val = H
  · simp only [hi,high hn]
    exact hx.1
  · let r : Fin H := ⟨i.val,by omega⟩
    change (fun b ↦ (ThreeStage.encode (x b) j).val.testBit r.val) ∈ A
    simp only [low hn _ j r]
    exact selected hx.2 j r

theorem address {x : Bits n → WithTop (Triple N)} (hc : Constants A)
    (hx : (padded hn).live A x) (hw : N+1 ≤ 2^w) (j : Fin 3) :
    Ready A (fun b ↦ Records.address (N+1) w hw (ThreeStage.encode (x b) j)) := by
  have hb : N+1 ≤ 2^(H+1) := by rw [pow_succ]; have := Nat.two_pow_pos H; omega
  exact live_address hc (symbol hx j) hb hw

theorem pad {x : Bits n → Fin s → Triple N} (hc : Constants A)
    (hx : ((triples N H).family (Fin s)).live A x) (j : Fin (s+s)) :
    (padded hn).live A (fun b ↦ Padding.pad (x b) j) := by
  unfold Padding.pad
  simp only [Function.comp_apply]
  cases finSumFinEquiv.symm j with
  | inl i => exact ⟨hc false,hx i⟩
  | inr i => exact ⟨hc true,fixed_word hc (zero hn),fixed_word hc (zero hn),
      fixed_word hc (zero hn)⟩

abbrev rows (hn : Length ℓ s = 2^H) :=
  ((padded hn).family (Fin (s+s))).family (Word ℓ)

theorem block_rows {hn : Length ℓ s = 2^H} {x : Bits n → Data ℓ s (Triple (Length ℓ s))}
    (hc : Constants A) (hx : (allLocal ℓ s H).live A x) :
    (rows hn).live A (block ∘ x) :=
  fun i j ↦ pad (x := fun b l ↦ x b (i,l)) hc (fun l ↦ hx (i,l)) j

theorem flat_rows {hn : Length ℓ s = 2^H} (e : Slots ℓ s t)
    {x : Bits n → Runs ℓ t (Triple (Length ℓ s))} (hx : (allRows t hn).live A x) :
    (rows hn).live A (flat e ∘ x) :=
  fun i j ↦ hx i (e.symm j).1 (e.symm j).2

end SuperlinearMcsp.SortPins
