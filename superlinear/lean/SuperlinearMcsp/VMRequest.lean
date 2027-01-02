/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMFetch
import SuperlinearMcsp.VMTable

/-!
# One lookup for all the low indices of a column
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open BundleIndex

variable {b base : ℕ} {ι : Type} {ok : T → Prop} {z : T → Column.Tape S L}

/-- A bank at any legal location. Its base can be chosen after code sizing. -/
def Loaded (ro : Data a) (base b : ℕ) (table : ℕ → ℕ) :=
  ∀ ⦃s x i⦄, Gives ro s x i → i < 2 ^ b → table i < 2 ^ a →
    Gives ro s (peek (bin .plus (.const base) x)) (table i)

theorem load [Fintype ι] {F : ι → ℕ → ℕ} (h : Tables.Loaded ro base (2^b) F) (t : ι) :
    Loaded ro (Tables.slot base (2^b) t) b (F t) :=
  fun _ _ _ hx hi hm ↦ Tables.read h t hi hx rfl hm

structure Request (I S : Type) (L n : ℕ) (X : Type) where
  plan : Plan I S L n
  table : ℕ → X

variable [Fintype S] (h : L = g+j)

def Computes (z : T → Column.Tape S L) (ok : T → Prop) (n : ℕ)
    (f : I → Word g → T → X) : Prop :=
  ∃ q : Request I S L n X, ∀ i x t, ok t → q.table (key h q.plan i x (z t)).val = f i x t

theorem grouped {f : I → Word L → T → X} {Y : Type} (hf : Local z ok n f)
    (u : Word g → (Word j → X) → Y) (fallback : Y) :
    Computes h z ok n (fun i x t ↦ u x fun y ↦ f i (join h (x,y)) t) := by
  obtain ⟨P,hP⟩ := hf
  let pred (r : ℕ) (v : Y) := ∃ i x t, ok t ∧ (key h P i x (z t)).val = r ∧
    u x (fun y ↦ f i (join h (x,y)) t) = v
  let D (r : ℕ) := if hv : ∃ v, pred r v then hv.choose else fallback
  refine ⟨⟨P,D⟩,?_⟩
  intro i x t ht
  change D (key h P i x (z t)).val = _
  unfold D
  split
  next hv =>
    obtain ⟨i',x',t',ht',he,hv'⟩ := hv.choose_spec
    obtain ⟨rfl,he'⟩ := key_eq h (Fin.ext he)
    exact hv'.symm.trans (congrArg (u _) (funext fun y ↦ hP _ _ _ _ _ ht' ht (he' y)))
  next hv => exact (hv ⟨_,i,x,t,ht,rfl,rfl⟩).elim

variable {h} {f f' : I → Word g → T → X}

theorem Computes.congr (hf : Computes h z ok n f)
    (he : ∀ i x t, ok t → f i x t = f' i x t) : Computes h z ok n f' := by
  obtain ⟨q,hq⟩ := hf
  exact ⟨q,fun i x t ht ↦ (hq _ _ _ ht).trans (he _ _ _ ht)⟩

theorem Computes.pre {J : Type} (hf : Computes h z ok n f) (e : J → I) :
    Computes h z ok n (fun i ↦ f (e i)) := by
  obtain ⟨q,hq⟩ := hf
  exact ⟨⟨⟨q.plan.tag ∘ e,q.plan.src ∘ e⟩,q.table⟩,fun i ↦ hq (e i)⟩

namespace Request

variable (h : L = g+j)

def expr (q : Request I S L n ℕ) (k p base : ℕ) (i : I) :=
  peek (bin .plus (.const base) (address h k p q.plan i))

theorem expr_cost (q : Request I S L n ℕ) (i : I) :
    (q.expr h k p base i).cost ≤ 64*(n+1)+3 := by
  simp only [expr,cost]
  have := address_cost (k := k) (p := p) h q.plan i
  omega

theorem expr_eq (q : Request I S L n ℕ) (i : I) (b' : ℕ) :
    (q.expr h k p base i).cost = (q.expr h k p b' i).cost := rfl

theorem gives (q : Request I S L n ℕ) {x : Word g} {u : Column.Tape S L}
    (hs : Safe a k p g j L S) (ht : Slices.Tape s k p (packed u)) (hx : Countdown.Value s 8 x.val)
    (hb : keyWidth g j n ≤ b) (ha : b ≤ a) (hr : Loaded ro base b q.table)
    {i : I} (he : q.table (key h q.plan i x u).val = M) (hm : M < 2^a) :
    Gives ro s (q.expr h k p base i) M := by
  subst M
  exact hr (read_address h hs ht hx ro q.plan i (hb.trans ha))
    ((key h q.plan i x u).isLt.trans_le (Nat.pow_le_pow_right (by decide) hb)) hm

end Request

end SuperlinearMcsp.WordBlock.VM.Columns
