/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Frame
import SuperlinearMcsp.Placement

/-!
# Repeated slots for monochromatic wires

The low digits permute a direction's labels. The other digits shift its
group index. Moving a whole color preserves its total incidence at each
group by the permutation of neighbor ports.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router Energy
open scoped Classical

variable {V E : Type} {q g t d : ℕ}

theorem translate_relocate (G : Shape V E g d) (move b : Bool) (a : Word g)
    (O : Group g V) (i : Fin d) :
    G.relocate move b (translate a O) i = translate a (G.relocate move b O i) := by
  unfold relocate
  split
  · exact G.translate_go a O i
  · rfl

theorem go_sum [Fintype V] (G : Shape V E g d) (f : Group g V → ℕ) :
    (∑ O, ∑ i, f (G.go O i)) = d * ∑ O, f O := by
  have he := Equiv.sum_comp G.neighbor (fun x ↦ f x.1)
  conv_lhs at he => rw [Fintype.sum_prod_type]
  conv_rhs at he => rw [Fintype.sum_prod_type]
  simpa only [go,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.mul_sum] using he

theorem relocate_sum [Fintype V] (G : Shape V E g d) (move b : Bool) (f : Group g V → ℕ) :
    (∑ O, ∑ i, f (G.relocate move b O i)) = d * ∑ O, f O := by
  by_cases hm : (move && b) = true
  · simp only [relocate,hm,ite_true]
    exact G.go_sum f
  · simp [relocate,hm,Finset.mul_sum]

namespace Paint

abbrev MonoBase (d : ℕ) (E : Type) := ((Fin d × E) × Bool) × Fin (mStar d)

variable (A : Shape V E q d) (u : q = g + t) (hd : 2^t = d)

def monoNumber : Word g × MonoBase d E ≃ Mono q d E where
  toFun x := ((((coords u hd).symm (x.1,x.2.1.1.1),x.2.1.1.2),x.2.1.2),x.2.2)
  invFun y := ((coords u hd y.1.1.1).1,((((coords u hd y.1.1.1).2,y.1.1.2),y.1.2),y.2))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def monoLeg (move : Bool) (y : Mono q d E) (k : Fin 2) : Group g V :=
  let z := A.portNumber u hd (y.1.1,k)
  (A.reduced u).relocate move y.1.2 z.1.1 z.1.2

theorem high_coord (a : Word g) (i : Fin d) :
    ((BundleIndex.join u).symm ((coords u hd).symm (a,i))).1 = a :=
  congrArg Prod.fst ((coords u hd).apply_symm_apply (a,i))

theorem low_coord (a : Word g) (i : Fin d) (e : E) (k : Fin 2) :
    (coords u hd (A.side ((coords u hd).symm (a,i)) e k)).2 =
    (coords u hd (A.side ((coords u hd).symm (0,i)) e k)).2 := by
  have hs (b : Word g) : (BundleIndex.join u).symm ((coords u hd).symm (b,i)) =
      (b,(finCongr hd).symm i) := by simp [coords]
  by_cases hk : k = 0
  · simp [side,hk]
  · have hc (z : Word q) : (coords u hd z).2 = finCongr hd ((BundleIndex.join u).symm z).2 := rfl
    simp only [side,hk,ite_false,hc,BundleIndex.split_xor,hs,ShiftLeg.change]

theorem mono_uniform (move : Bool) (a : Word g) (z : MonoBase d E) (k : Fin 2) :
    monoLeg A u hd move (monoNumber u hd (a,z)) k =
    translate a (monoLeg A u hd move (monoNumber u hd (0,z)) k) := by
  obtain ⟨⟨⟨i,e⟩,b⟩,r⟩ := z
  simp only [monoLeg,monoNumber,Equiv.coe_fn_mk,port_number_group,port_number_position,
    top, high_coord, low_coord A u hd a]
  rw [← translate_relocate,← translate_home]
  simp

def monoFrame (move : Bool) : Frame V (MonoBase d E) (Mono q d E) g where
  number := monoNumber u hd
  leg := monoLeg A u hd move
  uniform := mono_uniform A u hd move

variable [Fintype V] [Fintype E]

theorem mono_color_mass (move b : Bool) (r : Fin (mStar d)) (f : Group g V → ℕ) :
    (∑ x : Word q × E, ∑ k, f (monoLeg A u hd move ((x,b),r) k)) = d * (d * ∑ O, f O) := by
  let G := A.reduced u
  let φ : (Group g V × Fin d) × Fin d → ℕ :=
    fun z ↦ f (G.relocate move b z.1.1 z.1.2)
  have he := Equiv.sum_comp (A.portNumber u hd) φ
  conv_lhs at he => rw [Fintype.sum_prod_type]
  conv_rhs at he => rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simpa only [φ,monoLeg,G,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.mul_sum,relocate_sum] using he

def byColor (q d : ℕ) (E : Type) :
    (Bool × Fin (mStar d)) × (Word q × E) ≃ Mono q d E where
  toFun x := ((x.2,x.1.1),x.1.2)
  invFun y := ((y.1.2,y.2),y.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mono_regular (move : Bool) :
    (monoFrame A u hd move).Regular (2 * mStar d * d^2) := by
  intro f
  let φ : Group g V → ℕ := fun O ↦ f O.2
  rw [← Equiv.sum_comp (byColor q d E),Fintype.sum_prod_type]
  have hc (z : Bool × Fin (mStar d)) :
      (∑ x : Word q × E, ∑ k, f ((monoFrame A u hd move).leg (byColor q d E (z,x)) k).2) =
        d * (d * ∑ O, φ O) := mono_color_mass A u hd move z.1 z.2 φ
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,smul_eq_mul,φ]
  ring

end Paint

end SuperlinearMcsp.RegularNetwork.Shape
