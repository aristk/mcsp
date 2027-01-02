/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LaterScale
import SuperlinearMcsp.HeaderScale
import SuperlinearMcsp.Timeout

/-!
# From bounds on the compressed graph to valid table requests

The same choice of the bit width works for all eligible assignments.
Each port is checked at its own shifted index, even when two ports
read the same stream. A bound on the total size at one position
therefore controls every individual width encoded in the header.
-/

namespace SuperlinearMcsp.LayoutFit

open Accounting Forest Streams LaterScale PrimeScale
open Control (Format)

variable {H₀ H d c C k : ℕ} {w : Wiring} {f : Format}

def format (H d : ℕ) : Format := ⟨H.log2+1,d,j H,J H*U H⟩

theorem width_le {g : Group} {p : Control.Port}
    (hp : p ∈ (w.inputs g).map shape) (hs : p.widths.length = f.positions)
    (hl : p.mask < f.positions) (hb : ∀ i, i < f.positions → widthAt w g i ≤ H/4)
    {v : ℕ} (hv : v ∈ p.widths) : v ≤ H/4 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  have he : i ^^^ p.mask < f.positions :=
    Nat.xor_lt_two_pow (hi.trans_eq hs) hl
  refine le_trans ?_ (hb _ he)
  apply List.le_sum_of_mem
  refine List.mem_map.mpr ⟨p,hp,?_⟩
  simp [Streams.width,Nat.xor_assoc,List.getD_eq_getElem?_getD,hi]

theorem fields {g : Group} (h : w.Valid f) (hg : g ∈ w.groups)
    (hn : g.endpoints.length = f.d) (hs : g.short.length = f.shortBits)
    (hp : f.j ≤ f.b) (hh : H < 2^f.b) (hb : ∀ i, i < f.positions → widthAt w g i ≤ H/4) :
    (Evaluator.group g.short (w.inputs g)).Valid f := by
  refine ⟨by simpa only [Evaluator.group,Wiring.inputs,List.length_map] using hn,hs,?_⟩
  intro p hmem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
  have hu : (shape x).widths.length = f.positions := by
    simpa [shape] using inputs_fields_sized w f g h hg x hx
  have hl : (shape x).mask < f.positions := inputs_masks_low w f g h hg x hx
  refine ⟨hu,hl,hl.trans_le (Nat.pow_le_pow_right (by decide) hp),?_⟩
  exact fun _ hv ↦ (width_le hmem hu hl hb hv).trans_lt ((Nat.div_le_self H 4).trans_lt hh)

structure Size (H₀ H d c : ℕ) (w : Wiring) : Prop where
  shape : w.Valid (format H d)
  count : w.groups.length ≤ groups H₀ H
  degree : ∀ g ∈ w.groups, g.endpoints.length = d
  short : ∀ g ∈ w.groups, g.short.length = J H*U H
  singleton : ∀ g ∈ w.groups, ∀ i, i < J H → widthAt w g i ≤ c*U H*(W H+1)
  shared : w.sharedBits (format H d) * 2^stages H₀ H ≤ c*P H₀ H*(W H+1)
  external : w.externalBits (format H d) ≤ Q H₀ H * (ScheduledRam.given H + index H₀ H)

theorem table (d : ℕ) : ∃ M, ∀ H, M ≤ H →
    Evaluator.Fits (format H d) H ∧ replyBits (format H d)+1 ≤ H := by
  obtain ⟨N,hN⟩ := HeaderScale.query_reply_scale_eventually d 1
  obtain ⟨M,hM⟩ := ScaleTransfer.large_log N
  refine ⟨max M 1,?_⟩
  intro H hh
  exact hN _ H (j H) (U H) (format H d) (hM H (by omega)) (Nat.log2_self_le (by omega))
    Nat.lt_log2_self rfl rfl rfl rfl (by unfold format j; simp only; omega)
    (by simp [format]) (by simp [format,J])

theorem ready (c : ℕ) : ∃ M, ∀ H, M ≤ H → ∀ H₀ d w, Size H₀ H d c w →
    Forest.Ready w (format H d) H := by
  obtain ⟨N,hN⟩ := HeaderScale.singleton_scale_eventually c
  obtain ⟨M,hM⟩ := ScaleTransfer.large_log N
  refine ⟨max M 1,?_⟩
  intro H hh H₀ d w h
  have hu (g) (hg : g ∈ w.groups) (i) (hi : i < J H) : widthAt w g i ≤ H/4 :=
    hN _ H (U H) (W H) _ (hM H (by omega)) (Nat.log2_self_le (by omega))
      Nat.lt_log2_self rfl le_rfl (h.singleton g hg i hi)
  refine ⟨h.shape,?_,hu⟩
  intro g hg
  exact fields h.shape hg (h.degree g hg) (h.short g hg)
    (by simp only [format,j]; omega) Nat.lt_log2_self (hu g hg)

theorem timed (b : FirstScale.Fixed H₀) (c d exponent multiplier : ℕ) :
    ∃ M, ∀ H, M ≤ H → ∀ w, Size H₀ H d c w → ∀ rule,
      multiplier*(H.log2+1)^exponent *
        Timeout.units rule w (format H d) H (wordIndex H) (U H) ≤ Q H₀ H * 2^H := by
  obtain ⟨N,hN⟩ := Timeout.eventual c 8 d exponent multiplier (Trigger.denominator H₀)
    (LaterScale.exponent b)
  obtain ⟨L,hL⟩ := ScaleTransfer.large_log N
  obtain ⟨M,hM⟩ := ready c
  obtain ⟨K,hK⟩ := table d
  obtain ⟨B,hB⟩ := LaterScale.eventual b (le_refl 8) (le_refl 1)
  refine ⟨L+M+K+B+4,?_⟩
  intro H hh w hw rule
  have hi := (hB H (by omega)).indexBound
  have hg := (Nat.mul_le_mul_right (J H) hw.count).trans_eq (grouped H₀ H)
  have he := (rounded (by omega : 2 ≤ H)).2.1
  exact hN _ H (Q H₀ H) (m H₀ H) (P H₀ H) (W H) (index H₀ H) (wordIndex H)
    (format H d) w rule (hL H (by omega)) (Nat.log2_self_le (by omega)) Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) (normalized H₀ H) le_rfl hg
    hw.shared hw.external (by omega) rfl rfl (hK H (by omega)).1
    (hM H (by omega) _ _ _ hw) (by omega)

end SuperlinearMcsp.LayoutFit
