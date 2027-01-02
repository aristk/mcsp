/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingLayer

/-!
# Lists chosen simultaneously for every weight on one sparse support
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open Finset Subcalls Splice Disagreements LookupRows Neighbors
open BatchRows (K W X rowCount slotsPerBank banks lanes AllWeights)
open Records (Prescribed)
open scoped Classical

variable {h w : ℕ}

set_option exponentiation.threshold 300

abbrev Short (h : ℕ) := Fin (slotsPerBank h)
abbrev Data (h w : ℕ) := Layer (X h w) (K h) (W w) (rowCount h) (slotsPerBank h)
abbrev Family (h w d : ℕ) := Count d → Leaf.Call h w
abbrev Lists (h w d : ℕ) := Fin d → Prescribed (X h w)

def intervals (hh : 256 ≤ h) : Prefix (Short h) (K h) :=
  let v : Fin 16 × Fin 4 ≃ Fin 64 := finProdFinEquiv
  ((Equiv.prodCongr v (Equiv.refl _)).trans finProdFinEquiv).trans (finCongr (lanes hh))

structure Config (h w : ℕ) where
  hh : 256 ≤ h
  hw : 2^267*h ≤ w
  τ : Fin 48 → Equiv.Perm (W w)
  wire : ConcreteProbe.Wiring h w
  code : ConcreteProbe.Original h w
  collect : Collector (rowCount h) (slotsPerBank h)
  spread : Flow.Spreads τ
  rigid : Rigid τ
  sep : TaggedProbe.separates (ConcreteProbe.pack wire code)
  covers : Collects (Fintype.card (K h) / 2^20) collect
  encode : Wires.Encoder code (65568 * (w+(h+h)))
  move : ParityCost.Moves collect w (340 * (rowCount h*w))

theorem config (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    Nonempty (Config h w) := by
  obtain ⟨τ,he,hr⟩ := Rigid.exists_spreading_rigid w (by omega)
  obtain ⟨f,c,hc,hsep⟩ := ConcreteProbe.physical hw
  obtain ⟨p,hp,hm⟩ := ShortCompiler.collect RoutingCompiler.collectors hh (by omega : 2*h ≤ w)
  exact ⟨⟨hh,hw,τ,f,c,p,he,hr,hsep,by simpa only [K,Fintype.card_fin] using hp,hc,hm⟩⟩

theorem Layer.keep {X K W : Type} {m q : ℕ} [Fintype K] (s : Layer X K W m q)
    (L : Finset (Binary W)) : L ⊆ s.extend L := subset_union_left

namespace Config

variable (D : Config h w)

theorem short (hh : 256 ≤ h) : slotsPerBank h < rowCount h := by
  have := lanes hh
  have := Nat.two_pow_pos h
  unfold rowCount
  omega

def tag : RoutedFields.Tag (rowCount h) ↪ Binary (W w) :=
  RoutedFields.label (h := h) (w := w) (by have := D.hh; have := D.hw; omega)

def layer (x : Prescribed (X h w)) : Data h w :=
  ⟨BinaryRelation.layout _ _, banks _, short D.hh, D.tag, D.collect,
    D.τ, ConcreteProbe.pack D.wire D.code, x⟩

def ready (L : Finset (Binary (W w))) :=
  0 ∈ L ∧ ∀ z, D.tag z ∈ L

variable {R : Type} [CommRing R]

def run (F : Pair (X h w) → R) :
    (d : ℕ) → Lists h w d → Family h w d → R
  | 0, _, c => if BatchRows.sorted (c 0) then 1 else 0
  | d+1, s, c => step ((D.layer (s 0)).row F) (group d) (intervals D.hh)
      (run F d (fun i ↦ s i.succ)) c

theorem leaf (L : Finset (Binary (W w))) (F : Pair (X h w) → R) (s : Lists h w 0) :
    Exact L (D.run F 0 s) := by
  intro c _
  have he : BatchRows.sorted (c 0) ↔ BundleOK c := (BatchRows.sorted_iff _).trans
    ⟨fun h i ↦ by rw [show i = (0 : Count 0) by exact Subsingleton.elim (α := Fin 1) _ _]; exact h,
      fun h ↦ h 0⟩
  rw [run]
  exact if_congr he rfl rfl

variable {S : Finset (Pair (X h w))}

theorem one (lo : Records.Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w))
    (L : Finset (Binary (W w))) (hl : L.card ≤ 2^(5*h)) (hL : D.ready L) :
    ∃ x : Prescribed (X h w),
      AllWeights S (fun _ _ F ↦ Valid ((D.layer x).row F) L ((D.layer x).extend L)) := by
  have := D.hh
  have := D.hw
  let : NeZero w := ⟨by omega⟩
  obtain ⟨ht,_,ha,hk⟩ := Records.alphabet_bounds (show 1 ≤ h by omega) rfl D.hw hl
  obtain ⟨x,hx⟩ := DirectEvaluation.one_matching (banks _) D.covers D.spread D.rigid D.sep ht
    (BinaryRelation.size_lower lo) hi (BinaryRelation.layout _ _) ha hk
  refine ⟨x,?_⟩
  intro T inst F hf hn
  refine ⟨?_,fun c hc u ↦ (D.layer x).within c u hL.1 hL.2 hc⟩
  intro c hc
  rw [Layer.sum_row]
  have had : (BatchRows.input (BinaryRelation.layout _ _) c).data.1 ∈
      Records.allowed (BinaryRelation.layout _ _) L := by
    apply Records.mem_allowed.mpr
    intro i
    simpa only [BatchRows.input,BatchRows.word] using hc i
  exact (hx T F hf hn _ had).trans (if_congr (BatchRows.target_iff _ c) rfl rfl)

theorem all (lo : Records.Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w))
    (d : ℕ) (L : Finset (Binary (W w))) (hl : L.card + 4*2^h*d ≤ 2^(5*h))
    (hL : D.ready L) :
    ∃ s : Lists h w d, AllWeights S (fun _ _ F ↦ Exact L (D.run F d s)) := by
  induction d generalizing L with
  | zero => exact ⟨Fin.elim0,fun _ _ F _ _ ↦ D.leaf L F _⟩
  | succ d ih =>
    obtain ⟨x,hx⟩ := D.one lo hi L (by omega) hL
    have hc : ((D.layer x).extend L).card + 4*2^h*d ≤ 2^(5*h) := by
      have ha := (D.layer x).extend_size L
      rw [Fintype.card_fin] at ha
      rw [Nat.mul_succ] at hl
      omega
    obtain ⟨s,hs⟩ := ih _ hc ⟨(D.layer x).keep L hL.1,fun v ↦ (D.layer x).keep L (hL.2 v)⟩
    refine ⟨Fin.cases x s,?_⟩
    intro T inst F hf hn c ht
    rw [run]
    simp only [Fin.cases_zero,Fin.cases_succ]
    exact (hx T F hf hn).step (group d) (intervals D.hh) (hs T F hf hn) c ht

end Config

end SuperlinearMcsp.MatchingBatch
