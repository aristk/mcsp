/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRequest

/-!
# Grouping and padding the score sums for a single layout decision
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open BundleIndex

variable {z : T → Column.Tape S L} {N B b base : ℕ}

def embed [Fintype I] (hI : Fintype.card I ≤ N) : I ↪ Fin N :=
  (Function.Embedding.nonempty_of_card_le (show Fintype.card I ≤ Fintype.card (Fin N)
    by rwa [Fintype.card_fin])).some

def nilScore (z : T → Column.Tape S L) (n N B : ℕ) : Score z n N B :=
  ⟨Empty,by simp,fun _ _ _ ↦ 0,(Local.constant _).mono (Nat.zero_le _),
    fun _ _ _ ↦ Nat.zero_le _⟩

theorem standardize {P : T → Prop} (hp : Decides z (fun _ ↦ True) n N B P) :
    ∃ (A : Fin n → Bool → Score z n N B) (D : (Fin n → Bool) → Prop),
      ∀ t, P t ↔ D (fun i ↦ decide ((A i false).value t ≤ (A i true).value t)) := by
  obtain ⟨K,_,hk,l,r,f,hf⟩ := hp
  let e := embed hk
  let seq := Function.extend e (fun i b ↦ if b = true then r i else l i)
    (fun _ _ ↦ nilScore z n N B)
  refine ⟨seq,fun v ↦ f (v ∘ e),fun t ↦ (hf t trivial).trans ?_⟩
  apply iff_of_eq
  apply congrArg f
  funext i
  simp only [Function.comp_apply,seq,e.injective.extend_apply,Bool.false_eq_true,
    ↓reduceIte]

namespace Sums

variable (h : L = g+j) (A : Score z n N B)

def row (h : L = g+j) (A : Score z n N B) (i : A.I) (x : Word g) (t : T) : ℕ :=
  ∑ y : Word j, A.term i (join h (x,y)) t

def term (i : Fin N) : Word g → T → ℕ :=
  Function.extend (embed A.card) (row h A) (fun _ _ _ ↦ 0) i

theorem total (t : T) : ∑ i, ∑ x, term h A i x t = A.value t := by
  symm
  refine Fintype.sum_of_injective (embed A.card) (embed A.card).injective _ _ ?_ ?_
  · intro i hi
    simp only [term,Function.extend_apply' _ _ _ hi,Finset.sum_const_zero]
  · intro i
    simp only [term,(embed A.card).injective.extend_apply,row]
    rw [← Fintype.sum_prod_type (fun u : Word g × Word j ↦ A.term i (join h u) t)]
    exact (Fintype.sum_equiv (join h) _ _ (fun _ ↦ rfl)).symm

theorem single (t : T) (i : Fin N) (x : Word g) :
    term h A i x t ≤ A.value t := by
  rw [← total h]
  refine le_trans (b := ∑ y, term h A i y t) ?_ ?_
  · exact Finset.single_le_sum (f := fun m ↦ term h A i m t) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
  · exact Finset.single_le_sum (f := fun m ↦ ∑ y, term h A m y t) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)

variable [Fintype S]

theorem rows : Computes h z (fun _ ↦ True) n (row h A) :=
  grouped h A.localTerm (fun _ u ↦ ∑ i, u i) 0

def ask := (rows h A).choose

def expr (k p base : ℕ) (i : Fin N) :=
  Function.extend (embed A.card) ((ask h A).expr h k p base) (fun _ ↦ .const 0) i

theorem cost (i : Fin N) : (expr h A k p base i).cost ≤ 64*(n+1)+3 := by
  by_cases hi : ∃ v, embed A.card v = i
  · obtain ⟨v,rfl⟩ := hi
    rw [expr,(embed A.card).injective.extend_apply]
    exact Request.expr_cost _ _ _
  · rw [expr,Function.extend_apply' _ _ _ hi,Expr.cost];omega

theorem equal (i : Fin N) (b' : ℕ) :
    (expr h A k p base i).cost = (expr h A k p b' i).cost := by
  by_cases hi : ∃ v, embed A.card v = i
  · obtain ⟨v,rfl⟩ := hi
    rw [expr,expr,(embed A.card).injective.extend_apply,(embed A.card).injective.extend_apply]
    rfl
  · rw [expr,expr,Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi]

theorem gives {x : Word g} {t : T} (hs : Safe a k p g j L S)
    (ht : Slices.Tape s k p (packed (z t))) (hx : Countdown.Value s 8 x.val)
    (hb : keyWidth g j n ≤ b) (ha : b ≤ a) (hr : Loaded ro base b (ask h A).table)
    (hm : N*(2^L*B) < 2^a) (i : Fin N) :
    Gives ro s (expr h A k p base i) (term h A i x t) := by
  have ht' := (single h A t i x).trans_lt ((A.bound t).trans_lt hm)
  by_cases hi : ∃ v, embed A.card v = i
  · obtain ⟨v,rfl⟩ := hi
    rw [term,(embed A.card).injective.extend_apply] at ht'
    rw [term,expr,(embed A.card).injective.extend_apply,(embed A.card).injective.extend_apply]
    exact Request.gives h _ hs ht hx hb ha hr ((rows h A).choose_spec v x t trivial) ht'
  · rw [expr,term,Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi]
    exact Gives.constant _ _ (Nat.two_pow_pos a)

end Sums

end SuperlinearMcsp.WordBlock.VM.Columns
