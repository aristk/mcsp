/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingCosts

/-!
# Sorting at the short length and choosing the lists before the coefficient ring
-/

noncomputable section

namespace SuperlinearMcsp.MatchingSort

open Finset Subcalls Neighbors Splice Disagreements
open Router ThreeStage SingleBatch
open BatchRows (K W X AllWeights)
open MatchingBatch (Config Count)
open scoped Classical

variable {h w : ℕ}

set_option exponentiation.threshold 300

abbrev width (h : ℕ) := 4 * levels h
abbrev runSize (h : ℕ) := 2^h / 2^width h
abbrev size (h : ℕ) := Length (width h) (halfBlock h)

theorem batch_pow (h : ℕ) : batch h = 2^width h := by rw [width,pow_mul]; rfl

theorem size_eq (hh : 256 ≤ h) : size h = 2^wordBits h := by
  unfold size Length halfBlock width wordBits
  rw [← pow_add]
  exact congrArg (fun i ↦ 2^i) (by omega)

theorem size_bound (hh : 256 ≤ h) : size h + 1 ≤ 2^(2*h) := by
  have ha := (stages hh).2
  have hb : wordBits h + 1 ≤ 2*h := by unfold wordBits; omega
  rw [size_eq hh]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (wordBits h)
  omega

theorem dimension (hh : 256 ≤ h) : 2^width h * 2^width h ≤ halfBlock h := by
  rw [← pow_add]
  have := (stages hh).2
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

def slots (hh : 256 ≤ h) : Slots (width h) (halfBlock h) (runSize h) :=
  finProdFinEquiv.trans (finCongr (by
    rw [block_eq hh]
    have := (stages hh).2
    exact Nat.mul_div_cancel' (pow_dvd_pow 2 (show width h ≤ h by unfold width; omega))))

def toLength (hh : 256 ≤ h) : Word (wordBits h) ≃ Fin (size h) :=
  finCongr (size_eq hh).symm

def asRequest (hh : 256 ≤ h) (z : Instance (wordBits h)) : Long (width h) (halfBlock h) :=
  let e := toLength hh
  relabel e ⟨z.a,z.p,e ∘ z.x,e ∘ z.y⟩

theorem good_asRequest (hh : 256 ≤ h) (z : Instance (wordBits h)) :
    Good (asRequest hh z) ↔ Routes z := by
  rw [asRequest, good_relabel]
  exact one_field (a := z.a) (p := z.p) (x := z.x) (y := z.y) (toLength hh).toEmbedding

def alphabetMap (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    Fin (size h + 1) ↪ Binary (W w) :=
  Records.address _ _ ((size_bound hh).trans (Nat.pow_le_pow_right (by decide) (by omega)))

def alphabet (hw : 2^267*h ≤ w) :=
  univ.image (Records.address (2^(3*h)) w (Nat.pow_le_pow_right (by decide) (by omega : 3*h ≤ w)))

theorem mem {m : ℕ} (hw : 2^267*h ≤ w) (hm : m ≤ 2^(3*h)) (hw' : m ≤ 2^w) (i : Fin m) :
    Records.address m w hw' i ∈ alphabet hw :=
  mem_image.mpr ⟨i.castLE hm,mem_univ _,rfl⟩

theorem ready (D : Config h w) : D.ready (alphabet D.hw) := by
  constructor
  · have h0 := Nat.two_pow_pos (3*h)
    refine mem_image.mpr ⟨⟨0,h0⟩,mem_univ _,?_⟩
    funext j
    change Research.WireBuild.val (Nat.testBit 0 j.val) = 0
    rw [Nat.zero_testBit]
    rfl
  · intro z
    have hm : 2 * (BatchRows.rowCount h * BatchRows.rowCount h) ≤ 2^(3*h) := by
      rw [RoutedFields.tag_width]
      have := D.hh
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hw := D.hw
    exact mem D.hw hm (hm.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (RoutedFields.tagIndex _ z)

def blocks (h : ℕ) : Router.Word (width h) ≃ Count (levels h) :=
  finCongr (batch_pow h).symm

abbrev Lists (h w : ℕ) := MatchingBatch.Lists h w (levels h)

variable {R : Type} [CommRing R] (D : Config h w)

def value (s : Lists h w) (F : Pair (X h w) → R) (z : Instance (wordBits h)) :=
  longTest (slots D.hh) (alphabetMap D.hh D.hw)
    (reindex (blocks h) (finCongr (block_eq D.hh)) (D.run F (levels h) s))
    (asRequest D.hh z)

def Correct (s : Lists h w) (F : Pair (X h w) → R) :=
  ∀ z, value D s F z = if Router.check (wordBits h) (Router.pack z) then 1 else 0

theorem from_support {S : Finset (Pair (X h w))}
    (lo : Records.Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w)) :
    ∃ s : Lists h w, AllWeights S (fun _ _ F ↦ Correct D s F) := by
  have hb : (alphabet D.hw).card ≤ 2^(3*h) :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  obtain ⟨s,hs⟩ := D.all lo hi (levels h) (alphabet D.hw)
    ((Nat.add_le_add_right hb _).trans (SingleBatch.alphabet D.hh)) (ready D)
  refine ⟨s,?_⟩
  intro T inst F hf hn z
  have ha (a) : alphabetMap D.hh D.hw a ∈ alphabet D.hw := by
    have hw := D.hw
    exact mem D.hw ((size_bound D.hh).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      ((size_bound D.hh).trans (Nat.pow_le_pow_right (by decide) (by omega))) a
  have he := reindex_exact (blocks h) (finCongr (block_eq D.hh)) (hs T F hf hn)
  have ht : 2 * halfBlock h / 2^width h ≤ runSize h := by rw [two_mul,block_eq D.hh]
  refine (longTest_eq (slots D.hh) ha he (asRequest D.hh z) (dimension D.hh) ht).trans ?_
  exact if_congr ((good_asRequest D.hh z).trans (Router.check_pack z).symm) rfl rfl

end SuperlinearMcsp.MatchingSort
