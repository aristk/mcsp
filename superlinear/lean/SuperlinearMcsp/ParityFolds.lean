/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityCost

/-!
# Products of independent tests and non-power-of-two guesses
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires Finset
open scoped Classical

variable {U V I : Type} {a b k : ℕ} {P : Ports U} {Q : Ports V}

theorem Computes.one (P : Ports U) : Computes P (fun _ ↦ 1) 0 :=
  Computes.deterministic (P := P) (fun _ ↦ true) (fun _ _ ↦ constant true)

theorem Computes.prod {F : I → U → ZMod 2} (h : ∀ i, Computes P (F i) a) (S : Finset I) :
    Computes P (fun u ↦ ∏ i ∈ S, F i u) (S.card * (a+1)) := by
  induction S using Finset.induction_on with
  | empty => simpa using Computes.one P
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
    exact (((h i).mul ih).mono (by omega)).congr (by intro u; rw [prod_insert hi])

theorem Computes.all [Fintype I] {F : I → U → ZMod 2} (h : ∀ i, Computes P (F i) a) :
    Computes P (fun u ↦ ∏ i, F i u) (Fintype.card I * (a+1)) := by
  simpa only [card_univ] using Computes.prod h univ

/-- Only legal encodings can contribute. A valid encoding is unique,
including when some fields carry no useful information. -/
structure Guess (V : Type) (k : ℕ) where
  encode : V → Bits k
  decode : Bits k → V
  exact : Function.LeftInverse decode encode

def Guess.Legal (g : Guess V k) (v : Bits k) : Prop := g.encode (g.decode v) = v

theorem Guess.sum [Fintype V] (g : Guess V k) (f : V → ZMod 2) :
    (∑ z, if g.Legal z then f (g.decode z) else 0) = ∑ v, f v := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun v _ ↦ g.encode v) (fun z _ ↦ g.decode z) ?_ ?_ ?_ ?_ ?_
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _,congrArg g.encode (g.exact v)⟩
  · intro z _; exact mem_univ _
  · intro v _; exact g.exact v
  · intro z hz; exact (mem_filter.mp hz).2
  · intro v _; rw [g.exact v]

def Guess.guarded (g : Guess V k) (F : U → V → ZMod 2) (x : U × Bits k) :=
  if g.Legal x.2 then F x.1 (g.decode x.2) else 0

theorem Computes.guess [Fintype V] {F : U → V → ZMod 2} {g : Guess V k}
    (h : Computes (P.privateBits k) (g.guarded F) b) :
    Computes P (fun u ↦ ∑ z, F u z) (k+b) :=
  h.sum.congr (fun u ↦ g.sum (F u))

def Guess.uncurry (e : Fin a × Fin k ≃ Fin (a*k)) (z : Fin a → Bits k) :
    Bits (a*k) := fun i ↦ z (e.symm i).1 (e.symm i).2

def Guess.array (g : Guess V k) (a : ℕ) : Guess (Fin a → V) (a*k) where
  encode x := Guess.uncurry finProdFinEquiv (fun j ↦ g.encode (x j))
  decode y i := g.decode (fun j ↦ y (finProdFinEquiv (i,j)))
  exact := by
    intro x
    funext i
    simp only [Guess.uncurry, Equiv.symm_apply_apply, g.exact _]

theorem Guess.array_legal (g : Guess V k) (z : Bits (a*k)) :
    (g.array a).Legal z ↔ ∀ i : Fin a, g.Legal (fun j ↦ z (finProdFinEquiv (i,j))) := by
  constructor
  · intro h i
    funext j
    have he := congrFun h (finProdFinEquiv (i,j))
    simpa only [array,uncurry,Equiv.symm_apply_apply] using he
  · intro h
    funext i
    obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    simpa only [array,uncurry,Equiv.symm_apply_apply] using congrFun (h j) l

end SuperlinearMcsp.ParityCost
