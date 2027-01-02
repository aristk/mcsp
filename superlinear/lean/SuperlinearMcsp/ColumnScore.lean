/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnWidths

/-!
# Deciding layout prefixes by comparisons of local sums
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose GlobalPrice
open scoped Classical

variable {V E I X K T S : Type} {L p q g t n d m r b N B : ℕ}
  {z : T → Tape S L} {ok : T → Prop}

namespace Plan

def recover (P : Plan I S L n) (z : T → Tape S L) (ok : T → Prop)
    (f : I → Word L → T → X) (fallback : X) (tag : Word n) (x : Word L)
    (values : Fin n → Bool) : X :=
  let pred := fun y : X ↦ ∃ i u, ok u ∧ P.tag i = tag ∧
    (∀ k, sample (z u) x (P.src i k) = values k) ∧ f i x u = y
  if h : ∃ y, pred y then h.choose else fallback

theorem decoder {f : I → Word L → T → X} (hf : Local z ok n f) (fallback : X) :
    ∃ (P : Plan I S L n) (D : Word n → Word L → (Fin n → Bool) → X),
      ∀ i x u, ok u → D (P.tag i) x (fun k ↦ sample (z u) x (P.src i k)) = f i x u := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨P,P.recover z ok f fallback,?_⟩
  intro i x u hu
  unfold recover
  dsimp only
  split
  next h =>
    obtain ⟨j,v,hv,ht,he,eq⟩ := h.choose_spec
    exact eq.symm.trans (hP j i x v u hv hu ⟨ht,he⟩)
  next h => exact (h ⟨f i x u,i,u,hu,rfl,fun _ ↦ rfl,rfl⟩).elim

end Plan

/-- All scores, including those for unreachable layout prefixes, can be
evaluated without overflow. Only the reachable scores must agree with the
mathematical selection rule. -/
structure Score (z : T → Tape S L) (n N B : ℕ) where
  I : Type
  [finite : Fintype I]
  card : Fintype.card I ≤ N
  term : I → Word L → T → ℕ
  localTerm : Local z (fun _ ↦ True) n term
  limit : ∀ i x t, term i x t ≤ B

attribute [instance] Score.finite

namespace Score

def value (A : Score z n N B) (t : T) := ∑ i, ∑ x, A.term i x t

theorem bound (A : Score z n N B) (t : T) : A.value t ≤ N*(2^L*B) := by
  refine le_trans (b := ∑ _i : A.I, ∑ _x : Word L, B) ?_ ?_
  · exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ A.limit i x _
  · simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ A.card

def extend (A : Score z n N B) (h : n ≤ m) : Score z m N B :=
  ⟨A.I,A.card,A.term,A.localTerm.mono h,A.limit⟩

def lift {T' S' : Type} {z' : T' → Tape S' L} (A : Score z n N B)
    (e : T' → T) (s : S → S') (hs : ∀ u i x, z' u (s i) x = z (e u) i x) : Score z' n N B :=
  ⟨A.I,A.card,fun i x t ↦ A.term i x (e t),A.localTerm.lift e s (fun _ _ ↦ trivial) hs,
    fun i x t ↦ A.limit i x (e t)⟩

theorem of_local [Fintype I] (hc : Fintype.card I ≤ N) {f : I → Word L → T → ℕ}
    (hf : Local z ok n f) (hb : ∀ i x t, ok t → f i x t ≤ B) :
    ∃ A : Score z n N B, ∀ t, ok t → A.value t = ∑ i, ∑ x, f i x t := by
  obtain ⟨P,D,hD⟩ := Plan.decoder hf 0
  let term (i : I) (x : Word L) (t : T) :=
    min (D (P.tag i) x (fun k ↦ sample (z t) x (P.src i k))) B
  have ht : Local z (fun _ ↦ True) n term := by
    refine ⟨P,?_⟩
    intro i j x u v _ _ he
    unfold term
    rw [he.1,funext he.2]
  refine ⟨⟨I,hc,term,ht,fun _ _ _ ↦ min_le_right _ _⟩,?_⟩
  intro t ho
  change (∑ i, ∑ x, term i x t) = _
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    unfold term
    rw [hD i x t ho,min_eq_left (hb i x t ho)]

theorem of_layer [Fintype V] (hl : L ≤ p) (hc : Fintype.card (Group p V) ≤ N*2^L)
    {f : T → Group p V → ℕ} (hf : Layer z ok n f)
    (hb : ∀ t, ok t → ∀ i, f t i ≤ B) :
    ∃ A : Score z n N B, ∀ t, ok t → A.value t = ∑ i, f t i := by
  have hn : Fintype.card (Bases L p V) ≤ N := by
    rw [Fintype.card_congr (split hl V),Fintype.card_prod,Fintype.card_fin] at hc
    exact Nat.le_of_mul_le_mul_right hc (Nat.two_pow_pos _)
  have he := hf.pre (fun i ↦ (split hl V).symm (i,0))
  obtain ⟨A,hA⟩ := of_local hn he (B := B) (fun _ _ t ht ↦ hb t ht _)
  refine ⟨A,fun t ht ↦ ?_⟩
  rw [hA t ht,← Equiv.sum_comp (split hl V).symm]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
    congrArg (f t) (split_inv hl x i).symm

end Score

/-- The decoder sees only comparison bits. This is important for ties. -/
def Decides (z : T → Tape S L) (ok : T → Prop) (n N B : ℕ) (P : T → Prop) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K ≤ n ∧
    ∃ (l r : K → Score z n N B) (out : (K → Bool) → Prop),
      ∀ t, ok t → (P t ↔ out (fun i ↦ decide ((l i).value t ≤ (r i).value t)))

namespace Decides

variable {P Q : T → Prop}

theorem trivial (h : ∀ t, ok t → P t) : Decides z ok n N B P :=
  ⟨Empty,inferInstance,by simp,Empty.elim,Empty.elim,fun _ ↦ True,
    fun t ht ↦ iff_true_intro (h t ht)⟩

theorem congr (a : Decides z ok n N B P) (h : ∀ t, ok t → (P t ↔ Q t)) :
    Decides z ok n N B Q := by
  obtain ⟨K,k,hk,l,r,f,hf⟩ := a
  exact ⟨K,k,hk,l,r,f,fun t ht ↦ (h _ ht).symm.trans (hf _ ht)⟩

theorem mono (a : Decides z ok n N B P) (h : n ≤ m) : Decides z ok m N B P := by
  obtain ⟨K,k,hk,l,r,f,hf⟩ := a
  exact ⟨K,k,hk.trans h,fun i ↦ (l i).extend h,fun i ↦ (r i).extend h,f,hf⟩

theorem lift {T' S' : Type} {z' : T' → Tape S' L} {ok' : T' → Prop}
    (a : Decides z ok n N B P) (e : T' → T) (s : S → S')
    (ho : ∀ u, ok' u → ok (e u)) (hs : ∀ u i x, z' u (s i) x = z (e u) i x) :
    Decides z' ok' n N B (P ∘ e) := by
  obtain ⟨K,k,hk,l,r,f,hf⟩ := a
  exact ⟨K,k,hk,fun i ↦ (l i).lift e s hs,fun i ↦ (r i).lift e s hs,
    f,fun t ht ↦ hf _ (ho _ ht)⟩

theorem append (a : Decides z ok n N B P)
    (b : Decides z (fun t ↦ ok t ∧ P t) m N B Q) :
    Decides z ok (n+m) N B (fun t ↦ P t ∧ Q t) := by
  obtain ⟨K,k,hk,l,r,f,hf⟩ := a
  obtain ⟨J,j,hj,u,v,g,hg⟩ := b
  let pair (x : K → Score z n N B) (y : J → Score z m N B) :=
    Sum.elim (fun i ↦ (x i).extend (Nat.le_add_right n m))
      (fun i ↦ (y i).extend (Nat.le_add_left m n))
  refine ⟨K ⊕ J,inferInstance,by rw [Fintype.card_sum]; exact Nat.add_le_add hk hj,
    pair l u,pair r v,fun x ↦ f (x ∘ Sum.inl) ∧ g (x ∘ Sum.inr),?_⟩
  intro t ht
  exact and_congr_right_iff.mpr (fun hp ↦ hg t ⟨ht,hp⟩) |>.trans
    (and_congr (hf _ ht) Iff.rfl)

theorem one (hn : 1 ≤ n) (l r : Score z n N B) (f : Bool → Prop)
    (h : ∀ t, ok t → (P t ↔ f (decide (l.value t ≤ r.value t)))) :
    Decides z ok n N B P :=
  ⟨Unit,inferInstance,by simpa using hn,fun _ ↦ l,fun _ ↦ r,fun g ↦ f (g ()),h⟩

/-- Every realization with the same comparison matrix chooses the very
same maximizer, even if several shifts tie. -/
theorem maximum [Fintype K] [Nonempty K] (hn : Fintype.card K * Fintype.card K ≤ n)
    (l : K → Score z n N B) (pick : T → K)
    (h : ∀ t u, ok t → ok u →
      (∀ i j, (l i).value t ≤ (l j).value t ↔ (l i).value u ≤ (l j).value u) → pick t = pick u)
    (a : K) : Decides z ok n N B (fun t ↦ pick t = a) := by
  let table (t : T) (i : K × K) := decide ((l i.1).value t ≤ (l i.2).value t)
  refine ⟨K × K,inferInstance,by rw [Fintype.card_prod];exact hn,
    l ∘ Prod.fst,l ∘ Prod.snd,fun b ↦ ∃ u, ok u ∧ table u = b ∧ pick u = a,?_⟩
  intro t ht
  refine ⟨fun ha ↦ ⟨t,ht,rfl,ha⟩,?_⟩
  rintro ⟨u,hu,he,ha⟩
  refine (h t u ht hu fun i j ↦ ?_).trans ha
  have hh : table t (i,j) = table u (i,j) := (congrFun he _).symm
  simpa only [table,decide_eq_decide] using hh

end Decides

end SuperlinearMcsp.Column
