/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.MessageCost
import SuperlinearMcsp.Codec

/-!
# Lifting typed messages to XOR-connected bit wires

Each element of a table may use a different XOR mask. Pairing tables
forms a disjoint union of wires. No wire permutation depends on data.
-/

noncomputable section

namespace SuperlinearMcsp.XorNetwork

open ParityCost Router Research.B2 Research.LookupBank
open scoped Classical

variable {U V I : Type} {ℓ k l a b : ℕ}

abbrev Exchange (ℓ : ℕ) (U : Type) := (Word ℓ → U) → Word ℓ → U

structure Link (P : Ports U) (action : Exchange ℓ U) (k a : ℕ) where
  M : Type
  [finite : Fintype M]
  size : Fintype.card M = k
  mask : M → Word ℓ
  encode : U → Bus M
  decode : Bus M → U
  wired : ∀ {n} {A : Set (Table n)} {x : Bits n → U},
    P.live A x → (lines M).live A (encode ∘ x)
  read : Prepares (lines M) P decode a
  correct : ∀ u i, decode (fun m ↦ encode (u (ShiftLeg.xor i (mask m))) m) = action u i

attribute [instance] Link.finite

def shiftRows (d : I → Word ℓ) : Exchange ℓ (I → U) :=
  fun x i j ↦ x (ShiftLeg.xor i (d j)) j

def joinRows (f : Exchange ℓ U) (g : Exchange ℓ V) : Exchange ℓ (U × V) :=
  fun x i ↦ (f (Prod.fst ∘ x) i,g (Prod.snd ∘ x) i)

variable {P : Ports U} {Q : Ports V} {f : Exchange ℓ U} {g : Exchange ℓ V}

theorem shift [Fintype I] (hp : Codec P k a) (d : I → Word ℓ) :
    Nonempty (Link (P.family I) (shiftRows d) (Fintype.card I*k) (Fintype.card I*a)) := by
  obtain ⟨z,he,hd⟩ := hp
  let encode (u : I → U) (j : I × Fin k) := z.encode (u j.1) j.2
  let decode (x : Bus (I × Fin k)) (i : I) := z.decode fun j ↦ x (i,j)
  refine ⟨⟨I × Fin k,by rw [Fintype.card_prod,Fintype.card_fin],d ∘ Prod.fst,
    encode,decode,?_,?_,?_⟩⟩
  · intro n A x hx j
    exact he (hx j.1) j.2
  · have hh : Prepares (lines (I × Fin k)) ((wires k).family I)
        (fun x i j ↦ x (i,j)) 0 := Prepares.free (fun hx i j ↦ hx (i,j))
    exact (Prepares.parallel (I := I) hd).prior hh
  · intro u i
    funext j
    exact z.exact (u (ShiftLeg.xor i (d j)) j)

def Link.pair (p : Link P f k a) (q : Link Q g l b) :
    Link (P.pair Q) (joinRows f g) (k+l) (a+b) where
  M := p.M ⊕ q.M
  size := by rw [Fintype.card_sum,p.size,q.size]
  mask := Sum.elim p.mask q.mask
  encode x := Sum.elim (p.encode x.1) (q.encode x.2)
  decode z := (p.decode (z ∘ Sum.inl),q.decode (z ∘ Sum.inr))
  wired hx := by
    rintro (j|j)
    · exact p.wired hx.1 j
    · exact q.wired hx.2 j
  read := by
    have hu : Prepares (lines (p.M ⊕ q.M)) (lines p.M) (fun x ↦ x ∘ Sum.inl) 0 :=
      Prepares.free (fun hx j ↦ hx (.inl j))
    have hv : Prepares (lines (p.M ⊕ q.M)) (lines q.M) (fun x ↦ x ∘ Sum.inr) 0 :=
      Prepares.free (fun hx j ↦ hx (.inr j))
    exact (p.read.prior hu).both (q.read.prior hv)
  correct x i := Prod.ext (p.correct (Prod.fst ∘ x) i) (q.correct (Prod.snd ∘ x) i)

def parallelRows (f : Exchange ℓ U) : Exchange ℓ (I → U) :=
  fun x i j ↦ f (fun r ↦ x r j) i

def Link.parallel (p : Link P f k a) (I : Type) [Fintype I] :
    Link (P.family I) (parallelRows f) (Fintype.card I*k) (Fintype.card I*a) where
  M := I × p.M
  size := by rw [Fintype.card_prod,p.size]
  mask := p.mask ∘ Prod.snd
  encode x j := p.encode (x j.1) j.2
  decode z i := p.decode fun j ↦ z (i,j)
  wired hx j := p.wired (hx j.1) j.2
  read := by
    have hh : Prepares (lines (I × p.M)) ((lines p.M).family I)
        (fun x i j ↦ x (i,j)) 0 := Prepares.free (fun hx i j ↦ hx (i,j))
    exact (Prepares.parallel (I := I) p.read).prior hh
  correct x i := funext fun j ↦ p.correct (fun r ↦ x r j) i

end SuperlinearMcsp.XorNetwork
