/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchInterface
import SuperlinearMcsp.Alphabet

/-!
# Exact batches from one sparse support

The choice of local data is simultaneous over all coefficients supported
by the given relation. In particular it can be made before choosing a
prime shared by two lengths. No smaller instance of the sparse circuit
is required in the induction.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows

open Finset Subcalls Records Splice Disagreements LookupRows Neighbors
open scoped Classical

variable {h w m q : ℕ}

abbrev X (h w : ℕ) := Fin (2^h*w)
abbrev K (h : ℕ) := Fin (2^h)
abbrev W (w : ℕ) := Fin w
abbrev Layer (h w m q : ℕ) := Stage (X h w) (W w) (2^h) m q

structure Layout (h w m q : ℕ) where
  addr : K h ↪ Binary (W w)
  idx : Bool × K h ≃ Fin m
  tag : Slot m ↪ Binary (W w)
  collect : Collector m q
  τ : Fin 48 → Equiv.Perm (W w)
  code : Code (Binary (W w)) (W w)

def Layout.layer (D : Layout h w m q) (seed : Cube (X h w)) (fixed : Prescribed (X h w)) :
    Layer h w m q :=
  ⟨BinaryRelation.layout _ _,D.addr,D.idx,D.tag,D.collect,D.τ,D.code,seed,fixed⟩

set_option exponentiation.threshold 300

structure Works (D : Layout h w m q) : Prop where
  spread : Flow.Spreads D.τ
  rigid : Disagreements.Rigid D.τ
  separates : Separates D.code
  collects : Collects (2^h / 2^20) D.collect

def FixedLayout (D : Layout h w m q) (s : Layer h w m q) :=
  ∃ seed fixed, s = D.layer seed fixed

variable {D : Layout h w m q} {S : Finset (Pair (X h w))}

def AllWeights (S : Finset (Pair (X h w))) (P : ∀ R : Type, [CommRing R] →
    (Pair (X h w) → R) → Prop) :=
  ∀ (R : Type) [CommRing R] (F : Pair (X h w) → R), Supported S F →
    Normalized (BinaryRelation.layout (2^h) w) F → P R F

set_option maxHeartbeats 300000
set_option maxRecDepth 4096

theorem Works.one (hd : Works D) (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (lo : Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w))
    (L : Finset (Binary (W w))) (hl : L.card ≤ 2^(5*h)) :
    ∃ s : Layer h w m q, FixedLayout D s ∧
      AllWeights S (fun _ _ F ↦ CorrectLevel s L F) := by
  let : NeZero w := ⟨by omega⟩
  obtain ⟨ht,_,ha,hk⟩ := alphabet_bounds (show 1 ≤ h by omega) rfl hw hl
  obtain ⟨seed, fixed, hq⟩ := exact_lists (rounds _) hd.spread hd.rigid hd.separates ht
    (BinaryRelation.size_lower lo) hi (BinaryRelation.layout _ _) D.addr ha hk
  let s := D.layer seed fixed
  refine ⟨s,⟨seed,fixed,rfl⟩,?_⟩
  intro R inst F hf hn
  exact fun d h ↦ hq R F hf hn d (mem_allowed.mpr h)

theorem Works.all (hd : Works D) (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (lo : Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w))
    (e : Prefixes (Fin (q+q)) (K h)) (d i : ℕ) (hle : i+d ≤ Transfer.levels h)
    (L : Finset (Binary (W w))) (hl : L.card ≤ cap h i) :
    ∃ s : Fin d → Layer h w m q, (∀ j, FixedLayout D (s j)) ∧
      AllWeights S (fun _ _ F ↦ Exact L (run F e d s)) := by
  induction d generalizing i L with
  | zero =>
    exact ⟨Fin.elim0,fun j ↦ Fin.elim0 j,fun _ _ F _ _ ↦ leaf F e L _⟩
  | succ d ih =>
    obtain ⟨s,hs,hplan⟩ := hd.one hh hw lo hi L (hl.trans (cap_le hh (by omega)))
    have hm : m = 2 * Fintype.card (K h) := by
      simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] using
        (Fintype.card_congr D.idx).symm
    have hc : (s.extend L).card ≤ cap h (i+1) := by
      rw [cap_succ]
      have hsize := s.extend_size L hm Fintype.card_pos
      rw [Fintype.card_fin] at hsize
      exact hsize.trans (Nat.add_le_add_right hl _)
    obtain ⟨t,ht,hex⟩ := ih (i+1) (by omega) _ hc
    refine ⟨Fin.cases s t,?_,?_⟩
    · exact Fin.cases hs ht
    · intro R inst F hf hn
      have hp : Collects (2^h / 2^20) s.collect := by
        obtain ⟨_,_,rfl⟩ := hs
        exact hd.collects
      exact prepend F e s t L hp (hplan R F hf hn) (hex R F hf hn)

end SuperlinearMcsp.BatchRows
