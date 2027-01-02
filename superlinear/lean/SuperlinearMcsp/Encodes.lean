/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Checks

/-!
# Canonical encodings of private records

A decoding is total. The extra check forces every bit in a valid record,
including payload bits of blank slots. Both the decoder and the validity
check have to fit the stated gate bound.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {U V : Type} {a b k l n : ℕ} {P : Ports U} {Q : Ports V}

def Encodes (P : Ports U) (k a : ℕ) :=
  ∃ g : Guess U k, Prepares (wires k) P g.decode a ∧ Checks (wires k) g.Legal a

theorem Encodes.mono (h : Encodes P k a) (hle : a ≤ b) : Encodes P k b := by
  obtain ⟨g,hd,hl⟩ := h
  exact ⟨g,hd.mono hle,hl.mono hle⟩

def Guess.map (g : Guess U k) (e : U ≃ V) : Guess V k where
  encode := g.encode ∘ e.symm
  decode := e ∘ g.decode
  exact v := by simp only [Function.comp_apply,g.exact _,Equiv.apply_symm_apply]

theorem Guess.map_legal (g : Guess U k) (e : U ≃ V) (x : Bits k) :
    (g.map e).Legal x ↔ g.Legal x := by
  simp only [Guess.Legal,Guess.map,Function.comp_apply,Equiv.symm_apply_apply]

theorem Encodes.map (h : Encodes P k a) (e : U ≃ V) (he : Prepares P Q e b) :
    Encodes Q k (a+b) := by
  obtain ⟨g,hd,hl⟩ := h
  exact ⟨g.map e,hd.then_do he,(hl.congr (fun x ↦ (g.map_legal e x).symm)).mono (by omega)⟩

theorem Encodes.rewire (h : Encodes P k a) (e : U ≃ V)
    (he : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, P.live A x → Q.live A (e ∘ x)) :
    Encodes Q k a :=
  h.map e (Prepares.free he)

def Guess.pair (g : Guess U k) (h : Guess V l) : Guess (U × V) (k+l) where
  encode u := (join k l).symm (g.encode u.1,h.encode u.2)
  decode z := (g.decode (join k l z).1,h.decode (join k l z).2)
  exact u := by simp only [Equiv.apply_symm_apply,g.exact _,h.exact _]

theorem Guess.pair_legal (g : Guess U k) (h : Guess V l) (x : Bits (k+l)) :
    (g.pair h).Legal x ↔ g.Legal (join k l x).1 ∧ h.Legal (join k l x).2 := by
  unfold Guess.Legal
  rw [← (join k l).injective.eq_iff]
  simp only [Guess.pair,Equiv.apply_symm_apply,Prod.ext_iff]

theorem Encodes.pair (hu : Encodes P k a) (hv : Encodes Q l b) :
    Encodes (P.pair Q) (k+l) (a+b+1) := by
  obtain ⟨g,hg,hgu⟩ := hu
  obtain ⟨h,hh,hhv⟩ := hv
  have hf : Prepares (wires (k+l)) (wires k) (fun x ↦ (join k l x).1) 0 :=
    Prepares.free (fun hx i ↦ hx (i.castAdd l))
  have hs : Prepares (wires (k+l)) (wires l) (fun x ↦ (join k l x).2) 0 :=
    Prepares.free (fun hx i ↦ hx (Fin.natAdd k i))
  refine ⟨g.pair h,?_,((hgu.free hf).and (hhv.free hs)).congr (fun x ↦ (g.pair_legal h x).symm)⟩
  intro n A j x hx ht
  obtain ⟨B,hAB,hB,hp⟩ := hg (fun v ↦ (join k l (x v)).1)
    (fun i ↦ hx (i.castAdd l)) ht
  obtain ⟨D,hBD,hD,hq⟩ := hh (fun v ↦ (join k l (x v)).2)
    (fun i ↦ hAB (hx (Fin.natAdd k i))) hB
  exact ⟨D,hAB.trans hBD,hD.keep (Set.Subset.refl _) (by omega),P.more hp hBD,hq⟩

theorem Encodes.array (hu : Encodes P k a) (m : ℕ) :
    Encodes (P.family (Fin m)) (m*k) (m*(a+1)) := by
  obtain ⟨g,hg,hl⟩ := hu
  have hf (i : Fin m) : Prepares (wires (m*k)) (wires k)
      (fun z j ↦ z (finProdFinEquiv (i,j))) 0 :=
    Prepares.free (fun hx j ↦ hx (finProdFinEquiv (i,j)))
  refine ⟨g.array m,?_,?_⟩
  · have hs : Prepares (wires (m*k)) ((wires k).family (Fin m))
        (fun z i j ↦ z (finProdFinEquiv (i,j))) 0 :=
      Prepares.free (fun hx i j ↦ hx (finProdFinEquiv (i,j)))
    have hh := hs.then_do (Prepares.parallel (I := Fin m) hg)
    rw [zero_add,Fintype.card_fin] at hh
    exact hh.mono (Nat.mul_le_mul_left m (by omega))
  · have he := Checks.all (F := fun (i : Fin m) (z : Bits (m*k)) ↦ g.Legal (fun j ↦ z (finProdFinEquiv (i,j))))
      (fun i ↦ hl.free (hf i))
    rw [Fintype.card_fin] at he
    exact he.congr (fun z ↦ (g.array_legal z).symm)

theorem Encodes.guarded (h : Encodes Q k a) {p : U → V → Prop}
    (hp : Checks (P.pair Q) (fun x ↦ p x.1 x.2) b) :
    ∃ g : Guess V k, Prepares (P.privateBits k) (P.pair Q) (fun u ↦ (u.1,g.decode u.2)) a ∧
      Computes (P.privateBits k) (g.guarded (fun u v ↦ if p u v then 1 else 0)) (a+(a+b)+1) := by
  obtain ⟨g,hd,hl⟩ := h
  have hf : Prepares (P.privateBits k) (wires k) Prod.snd 0 :=
    Prepares.free (fun hx ↦ hx.2)
  have he : Prepares (P.privateBits k) (P.pair Q) (fun u ↦ (u.1,g.decode u.2)) a :=
    hd.lift P
  refine ⟨g,he,((hl.free hf).and (hp.pre he)).computes.congr ?_⟩
  intro u
  simp only [Guess.guarded,Function.comp_apply]
  by_cases hv : g.Legal u.2 <;> simp [hv]

end SuperlinearMcsp.ParityCost
