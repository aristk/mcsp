/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Frame
import SuperlinearMcsp.ListCode

/-!
# Local dependence on translated columns of the binary choice tape
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router ShiftLeg RegularNetwork
open scoped Classical

variable {I I' T T' X Y S S' K : Type} {L n m : ℕ}

/-- An address in the plan names a whole column. Its displacement is
relative to the surviving high bits of the copy number. -/
abbrev Query (S : Type) (L : ℕ) := Option (S × Word L)
abbrev Tape (S : Type) (L : ℕ) := S → Word L → Bool

def sample (z : Tape S L) (x : Word L) : Query S L → Bool
  | none => false
  | some (s,u) => z s (xor x u)

def offset (u : Word L) (q : Query S L) : Query S L :=
  q.map fun p ↦ (p.1,xor u p.2)

theorem sample_offset (z : Tape S L) (x u : Word L) (q : Query S L) :
    sample z x (offset u q) = sample z (xor x u) q := by
  cases q with
  | none => rfl
  | some p => simp only [offset,Option.map_some,sample,Shape.xor_assoc]

/-- The two budgets are independent. The label is transmitted to the
lookup table, whereas column numbers stay in the static plan. -/
structure Plan (I S : Type) (L n : ℕ) where
  tag : I → Word n
  src : I → Fin n → Query S L

def Plan.equal (p : Plan I S L n) (i j : I) (x : Word L) (u v : Tape S L) :=
  p.tag i = p.tag j ∧ ∀ k, sample u x (p.src i k) = sample v x (p.src j k)

/-- The predicate permits a fixed layout prefix. All the source addresses
are chosen before the high index and the term are known. -/
def Local (z : T → Tape S L) (ok : T → Prop) (n : ℕ) (f : I → Word L → T → X) : Prop :=
  ∃ p : Plan I S L n, ∀ i j x u v, ok u → ok v →
    p.equal i j x (z u) (z v) → f i x u = f j x v

namespace Local

variable {z : T → Tape S L} {ok : T → Prop}
  {f : I → Word L → T → X} {g : I → Word L → T → Y}

theorem mono (hf : Local z ok n f) (hn : n ≤ m) : Local z ok m f := by
  obtain ⟨p,hp⟩ := hf
  let e : Word n ↪ Word m := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hn)
  let src (i : I) (k : Fin m) :=
    if h : k.val < n then p.src i ⟨k.val,h⟩ else none
  refine ⟨⟨fun i ↦ e (p.tag i),src⟩,?_⟩
  intro i j x u v hu hv he
  refine hp _ _ _ _ _ hu hv ⟨e.injective he.1,fun k ↦ ?_⟩
  simpa only [src,Fin.val_castLE,dite_eq_left k.isLt,Fin.eta] using he.2 (k.castLE hn)

theorem implies (hf : Local z ok n f) {ok' : T → Prop} (h : ∀ t, ok' t → ok t) :
    Local z ok' n f := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p,fun i j x u v hu hv ↦ hp i j x u v (h u hu) (h v hv)⟩

theorem determines (hf : Local z ok n f)
    (h : ∀ i j x u v, ok u → ok v → f i x u = f j x v → g i x u = g j x v) :
    Local z ok n g := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p,fun i j x u v hu hv he ↦ h i j x u v hu hv (hp _ _ _ _ _ hu hv he)⟩

theorem map (hf : Local z ok n f) (b : X → Y) :
    Local z ok n (fun i x u ↦ b (f i x u)) :=
  hf.determines fun _ _ _ _ _ _ _ he ↦ congrArg b he

theorem congr (hf : Local z ok n f) {f' : I → Word L → T → X}
    (h : ∀ i x u, ok u → f i x u = f' i x u) : Local z ok n f' :=
  hf.determines fun i j x u v hu hv he ↦ (h i x u hu).symm.trans (he.trans (h j x v hv))

theorem pre (hf : Local z ok n f) (e : I' → I) :
    Local z ok n (fun i ↦ f (e i)) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨⟨p.tag ∘ e,p.src ∘ e⟩,fun i j ↦ hp (e i) (e j)⟩

theorem lift (hf : Local z ok n f) {z' : T' → Tape S' L} {ok' : T' → Prop}
    (e : T' → T) (s : S → S') (ho : ∀ u, ok' u → ok (e u))
    (hs : ∀ u i x, z' u (s i) x = z (e u) i x) :
    Local z' ok' n (fun i x u ↦ f i x (e u)) := by
  obtain ⟨p,hp⟩ := hf
  let src (i : I) (k : Fin n) := (p.src i k).map (Prod.map s id)
  have read (u : T') (i : I) (k : Fin n) (x : Word L) :
      sample (z' u) x (src i k) = sample (z (e u)) x (p.src i k) := by
    unfold src
    cases p.src i k <;> simp [sample,hs]
  refine ⟨⟨p.tag,src⟩,?_⟩
  intro i j x u v hu hv he
  exact hp _ _ _ _ _ (ho u hu) (ho v hv)
    ⟨he.1,fun k ↦ (read u i k x).symm.trans ((he.2 k).trans (read v j k x))⟩

theorem pair (hf : Local z ok n f) (hg : Local z ok m g) :
    Local z ok (n+m) (fun i x u ↦ (f i x u,g i x u)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨⟨fun i ↦ addr n m (p.tag i,q.tag i),fun i ↦ Fin.append (p.src i) (q.src i)⟩,?_⟩
  intro i j x u v hu hv he
  have hh : (p.tag i,q.tag i) = (p.tag j,q.tag j) := (addr n m).injective he.1
  refine Prod.ext (hp _ _ _ _ _ hu hv ⟨congrArg Prod.fst hh,fun k ↦ ?_⟩)
    (hq _ _ _ _ _ hu hv ⟨congrArg Prod.snd hh,fun k ↦ ?_⟩)
  · simpa only [Fin.append_left] using he.2 (Fin.castAdd m k)
  · simpa only [Fin.append_right] using he.2 (Fin.natAdd n k)

theorem shift (hf : Local z ok n f) (u : I → Word L) :
    Local z ok (n+L) (fun i x ↦ f i (xor x (u i))) := by
  obtain ⟨p,hp⟩ := hf
  let src (i : I) := Fin.append (fun k ↦ offset (u i) (p.src i k))
    (fun _ : Fin L ↦ (none : Query S L))
  refine ⟨⟨fun i ↦ addr n L (p.tag i,u i),src⟩,?_⟩
  intro i j x a b ha hb he
  have hh : (p.tag i,u i) = (p.tag j,u j) := (addr n L).injective he.1
  have hu : u j = u i := congrArg Prod.snd hh.symm
  dsimp only
  rw [hu]
  refine hp _ _ _ _ _ ha hb ⟨congrArg Prod.fst hh,fun k ↦ ?_⟩
  simpa only [src,Fin.append_left,sample_offset,hu] using he.2 (Fin.castAdd L k)

theorem static (e : I → Word n) (h : ∀ i j, e i = e j → ∀ x u v, f i x u = f j x v) :
    Local z ok n f :=
  ⟨⟨e,fun _ _ ↦ none⟩,fun i j x u v _ _ he ↦ h i j he.1 x u v⟩

theorem constant (b : X) : Local z ok 0 (fun _ : I ↦ fun _ _ ↦ b) :=
  static (fun _ ↦ 0) fun _ _ _ _ _ _ ↦ rfl

theorem coord : Local z ok 0 (fun _ : I ↦ fun x _ ↦ x) :=
  static (fun _ ↦ 0) fun _ _ _ _ _ _ ↦ rfl

theorem small [Fintype X] (h : Fintype.card X ≤ 2^n) (b : I → X) :
    Local z ok n (fun i _ _ ↦ b i) := by
  let e := Fin.castLEEmb h
  exact static (fun i ↦ e (Fintype.equivFin X (b i)))
    fun _ _ he _ _ _ ↦ (Fintype.equivFin X).injective (e.injective he)

theorem variableBit (s : I → S) (u : I → Word L) :
    Local z ok 1 (fun i x t ↦ z t (s i) (xor x (u i))) :=
  ⟨⟨fun _ ↦ 0,fun i _ ↦ some (s i,u i)⟩,fun _ _ _ _ _ _ _ he ↦ he.2 0⟩

theorem vector [Fintype K] {F : I → Word L → T → K → X}
    (h : ∀ k, Local z ok n (fun i x t ↦ F i x t k)) :
    Local z ok (Fintype.card K * n) F := by
  choose p hp using h
  let e : (K → Word n) ↪ Word (Fintype.card K * n) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
      simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul,Nat.mul_comm,le_refl]))
  let r := (Equiv.prodCongr (Fintype.equivFin K) (Equiv.refl (Fin n))).trans finProdFinEquiv
  let src (i : I) (a : Fin (Fintype.card K*n)) :=
    let b := r.symm a
    (p b.1).src i b.2
  refine ⟨⟨fun i ↦ e (fun k ↦ (p k).tag i),src⟩,?_⟩
  intro i j x u v hu hv he
  funext k
  have htag : (fun k ↦ (p k).tag i) = fun k ↦ (p k).tag j := e.injective he.1
  refine hp k _ _ _ _ _ hu hv ⟨congrFun htag k,fun a ↦ ?_⟩
  simpa only [src,Equiv.symm_apply_apply] using he.2 (r (k,a))

end Local

end SuperlinearMcsp.Column
