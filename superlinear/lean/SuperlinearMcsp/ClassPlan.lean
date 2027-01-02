/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassBank
import SuperlinearMcsp.ClassProject
import SuperlinearMcsp.ShallowMask

/-!
# One plan suffices for every permutation and filler
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Shallow Filler
open ColumnCircuit (cols)

/-- A finite checklist for the column and class construction. -/
structure Plan (n h r w F D Z : ℕ) where
  d : ℕ
  b : ℕ
  t : ℕ
  s : ℕ
  v : ℕ
  L : ℕ
  U : ℕ
  A : ℕ
  B : ℕ
  rows : height d b = h
  large : n/2 ≤ dictionarySize d+b
  group : 2^d ≤ n.log2
  start : 32 ≤ t
  low : t ≤ r
  short : r ≤ 8*t
  length : 0 < L
  length_le : L ≤ 2^t
  width : 0 < U
  width_le : U ≤ 2^t
  lists : w ≤ A*L
  filler : F/2^h+1 ≤ B*U
  pair_bits : (2^d+1)*L ≤ v
  single_bits : 2^d*U ≤ v
  levels : A+B ≤ 2^s
  final_or : 1 ≤ s
  free : 1 ≤ d
  dictionary : 2*d+1+2^d ≤ t+s
  room : 2*(t+s)+4 ≤ b
  cover : b ≤ 2^(t+s)
  depth : t+s+7+(dictionarySize d+b) ≤ D
  gates : cost (dictionarySize d+b) A B t v ≤ Z

variable {n h r w F D Z : ℕ}

theorem Plan.synthesize (z : Plan n h r w F D Z)
    (he : h+r = n) (hr : 2^h*w+F+2^h*w ≤ 2^n) :
    ∃ (a d : ℕ) (e : Split h a d) (idx : Fin (2^n) ≃ Bits n),
      n/2 ≤ a ∧ 2^d ≤ n.log2 ∧ h = a+d ∧
      ∀ (f : Bits F) (x : Bits (2^a*(2^d*w)+2^a*(2^d*w))),
        let X := table idx (2^h*w) f (x ∘ reindex e w)
        ZeroAfter (2^h*w+2^h*w+F) X ∧
          (Permuted (2^a) (2^d*w) x → small X D Z ∧ Lists (2^h) w F X) := by
  obtain ⟨d,b,t,s,v,L,U,A,B,rfl,hl,hg,ht,htr,hrr,hL,hL',hU,hU',hy,hf,hp,hu,hs,hs',
    hd,hr',hb,hb',hdep,hcost⟩ := z
  have hi : Intervals (fun f ↦ (f,0) ∈ pins (height d b+r)) (column (height d b) r) t :=
    fun lo hi ↦ Ready.interval (cols _ _) lo hi ht htr hrr (fun i ↦ mem_pins (Fin.natAdd _ i))
  refine ⟨_,_,split d b,?_⟩
  obtain ⟨idx,hidx⟩ := regroup (D := D) (cost := Z) (split d b) he hr (by
    intro π data
    obtain ⟨C,hC,hc,hg⟩ := assemble (w := w) (F := F) π data hi htr hL hL' hU hU' hy hf
      hp hu hs hs' hd hr' hb hb'
    exact ⟨C,hC,hc.trans hdep,hg.trans hcost⟩)
  exact ⟨idx,hl,hg,Nat.add_comm ..,hidx⟩

end SuperlinearMcsp.RowClass
