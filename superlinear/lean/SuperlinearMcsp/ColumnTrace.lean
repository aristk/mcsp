/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnSelect
import SuperlinearMcsp.FirstLabels

/-!
# Tracing external input bits without carrying absolute addresses
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape WordRead
open scoped Classical

variable {V E I I' K T S : Type} {L p q g t n d m r b N B A v ℓ H : ℕ}
  {z : T → Tape S L} {ok : T → Prop}

abbrev Ref (ℓ H : ℕ) := Option (VerifierPanel.Input ℓ H)
abbrev Source (ℓ n : ℕ) := Fin n × Word ℓ

def query (D : Bits) (x : Word ℓ) : Ref ℓ H → Bool
  | none => false
  | some i => VerifierPanel.input (H := H) (ParityCost.prefixBits _ D) x i

def read (r : Fin n → Ref ℓ H) (D : Bits) (s : Source ℓ n) := query D s.2 (r s.1)

/-- The decoder returns relative input indices. Every alternative, including a
source that is unused for this copy, is described just once per column. -/
def Trace (ℓ H : ℕ) (z : T → Tape S L) (ok : T → Prop) (n : ℕ)
    (f : I → Word L → T → Bits → Bits) : Prop :=
  ∃ (r : I → Fin n → Ref ℓ H) (l : I → Word L → T → List (Source ℓ n)),
    Local z ok n l ∧ ∀ i x t, ok t → ∀ D, f i x t D = (l i x t).map (read (r i) D)

namespace Trace

variable {f : I → Word L → T → Bits → Bits}

theorem length (h : Trace ℓ H z ok n f) :
    Local z ok n (fun i x t ↦ (f i x t []).length) := by
  obtain ⟨r,l,hl,he⟩ := h
  exact (hl.map List.length).congr fun i x t ht ↦ by
    rw [he _ _ _ ht,List.length_map]

theorem mono (hf : Trace ℓ H z ok n f) (hn : n ≤ m) : Trace ℓ H z ok m f := by
  obtain ⟨r,l,hl,he⟩ := hf
  let R (i : I) (a : Fin m) : Ref ℓ H := if h : a.val < n then r i ⟨a.val,h⟩ else none
  let j : Source ℓ n → Source ℓ m := Prod.map (Fin.castLE hn) id
  refine ⟨R,_,((hl.map (List.map j)).mono hn),?_⟩
  intro i x t ht D
  rw [he _ _ _ ht,List.map_map]
  apply List.map_congr_left
  rintro ⟨a,y⟩ _
  simp [read,j,R,a.isLt]

theorem implies (hf : Trace ℓ H z ok n f) {ok' : T → Prop} (h : ∀ t, ok' t → ok t) :
    Trace ℓ H z ok' n f := by
  obtain ⟨r,l,hl,he⟩ := hf
  exact ⟨r,l,hl.implies h,fun i x t ht ↦ he _ _ _ (h t ht)⟩

theorem lift {T' S' : Type} {z' : T' → Tape S' L} {ok' : T' → Prop}
    (hf : Trace ℓ H z ok n f) (e : T' → T) (s : S → S')
    (ho : ∀ u, ok' u → ok (e u)) (hs : ∀ u i x, z' u (s i) x = z (e u) i x) :
    Trace ℓ H z' ok' n (fun i x t ↦ f i x (e t)) := by
  obtain ⟨r,l,hl,he⟩ := hf
  exact ⟨r,_,hl.lift e s ho hs,fun i x t ht ↦ he _ _ _ (ho t ht)⟩

theorem pre (hf : Trace ℓ H z ok n f) (b : I' → I) :
    Trace ℓ H z ok n (fun i ↦ f (b i)) := by
  obtain ⟨r,l,hl,he⟩ := hf
  exact ⟨fun i ↦ r (b i),_,hl.pre b,fun i ↦ he (b i)⟩

theorem congr (hf : Trace ℓ H z ok n f) {g : I → Word L → T → Bits → Bits}
    (h : ∀ i x t, ok t → ∀ D, f i x t D = g i x t D) : Trace ℓ H z ok n g := by
  obtain ⟨r,l,hl,he⟩ := hf
  exact ⟨r,l,hl,fun i x t ht D ↦ (h _ _ _ ht _).symm.trans (he _ _ _ ht D)⟩

def stack (r : K → Fin n → Ref ℓ H) [Fintype K] (a : Fin (Fintype.card K*n)) :=
  let v := finProdFinEquiv.symm a
  r ((Fintype.equivFin K).symm v.1) v.2

def embed [Fintype K] (k : K) (s : Source ℓ n) : Source ℓ (Fintype.card K*n) :=
  (finProdFinEquiv (Fintype.equivFin K k,s.1),s.2)

theorem read_stack [Fintype K] (r : K → Fin n → Ref ℓ H) (k : K) (s : Source ℓ n) (D : Bits) :
    read (stack r) D (embed k s) = read (r k) D s := by
  simp only [read,stack,embed,Equiv.symm_apply_apply]

theorem select [Fintype K] {F : I → Word L → T → K → Bits → Bits}
    (h : ∀ k, Trace ℓ H z ok n (fun i x t ↦ F i x t k))
    {b : I → Word L → T → K} (hb : Local z ok m b) :
    Trace ℓ H z ok (Fintype.card K*n+m) (fun i x t ↦ F i x t (b i x t)) := by
  choose r l hl he using h
  have hh : Local z ok (Fintype.card K*n+m)
      (fun i x t ↦ (l (b i x t) i x t).map (embed (b i x t))) :=
    Local.select (F := fun i x t k ↦ (l k i x t).map (embed k))
      (fun k ↦ (hl k).map _) hb
  let j : Fin (Fintype.card K*n) → Fin (Fintype.card K*n+m) := Fin.castAdd m
  let R (i : I) := Fin.append (stack fun k ↦ r k i) (fun _ : Fin m ↦ none)
  refine ⟨R,_,hh.map (List.map (Prod.map j id)),?_⟩
  intro i x t ht D
  rw [he _ _ _ _ ht,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [j,Function.comp_apply,read,Prod.map,R,Fin.append_left,id_eq]
  exact (read_stack (fun k ↦ r k i) (b i x t) a D).symm

theorem concat {F : I → Word L → T → Fin m → Bits → Bits}
    (h : ∀ k, Trace ℓ H z ok n (fun i x t ↦ F i x t k)) :
    Trace ℓ H z ok (m*n) (fun i x t D ↦ (List.ofFn fun k ↦ F i x t k D).flatten) := by
  choose r l hl he using h
  let R (i : I) := fun j : Fin (m*n) ↦
    let v := (finProdFinEquiv (m := m) (n := n)).symm j
    r v.1 i v.2
  let e (k : Fin m) (s : Source ℓ n) : Source ℓ (m*n) := (finProdFinEquiv (k,s.1),s.2)
  have hh := Local.fan (F := fun i x t k ↦ l k i x t) hl
  refine ⟨R,_,hh.map (fun v ↦ (List.ofFn fun k ↦ (v k).map (e k)).flatten),?_⟩
  intro i x t ht D
  rw [List.map_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  refine (he k i x t ht D).trans ?_
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [read,e,R,Function.comp_apply,Equiv.symm_apply_apply]

theorem via [Fintype K] {F : T → Bits → Group p V → Bits}
    (hf : Trace ℓ H z ok n (fun i x t D ↦ F t D (step x i))) {v : I → Word L → T → Group p V}
    (hr : Route z ok m K v) :
    Trace ℓ H z ok (Fintype.card K*n+m) (fun i x t D ↦ F t D (v i x t)) := by
  obtain ⟨a,b,hb,he⟩ := hr
  refine (Trace.select (F := fun i x t k D ↦ F t D (step x (a i k)))
    (fun k ↦ hf.pre (fun i ↦ a i k)) hb).congr ?_
  intro i x t ht D
  exact congrArg (F t D) (he _ _ _ ht).symm

end Trace

end SuperlinearMcsp.Column
