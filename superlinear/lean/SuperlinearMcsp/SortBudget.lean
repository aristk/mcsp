/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortScans

/-!
# The sorting cost from the bound on one blank scan

Every group sees the same decoded evidence. For an upper bound we
charge its full decoding cost to each of the nine projections.
-/

noncomputable section

namespace SuperlinearMcsp.SortPins

open ParityCost ThreeStage Router Padding Transfer RoutingValue
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {b c ℓ s H h t w : ℕ}

theorem scan_le (hb : 1 ≤ b) (hs : 1 ≤ s) (hbs : b ≤ s+s) (ht : b*t = s+s)
    (hH : H+1 ≤ w) (hc : c ≤ (s+s)*(16*w)) :
    scanCost b s t H c ≤ 100 * (b*(s+s)*w) := by
  let Z := b*(s+s)*w
  have hw : 1 ≤ w := by omega
  have hbm : b ≤ b*(s+s) := Nat.le_mul_of_pos_right _ (by omega)
  have hz : b*(s+s) ≤ Z := Nat.le_mul_of_pos_right _ hw
  have hbb : b*b ≤ Z := (Nat.mul_le_mul_left b hbs).trans hz
  have hd : b*(c+1) ≤ 17*Z := by
    have hu : b*c ≤ 16*Z :=
      (Nat.mul_le_mul_left b hc).trans (le_of_eq (by unfold Z; ac_rfl))
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hr : b*(b*(t*(12*H+2+1)+1)+1) ≤ 14*Z := by
    let a := 12*H+2+1
    have hu : b*(s+s)*a ≤ 12*Z := calc
      _ ≤ b*(s+s)*(12*w) := Nat.mul_le_mul_left _ (by unfold a; omega)
      _ = _ := by unfold Z; ac_rfl
    have he : b*(b*(t*(12*H+2+1)+1)+1) = b*(s+s)*a+b*b+b := by
      calc
        _ = b*(b*t)*a+b*b+b := by unfold a; ring
        _ = _ := by rw [ht]
    omega
  have hl : b*s*(12*H+1) ≤ 12*Z := calc
    _ ≤ b*(s+s)*(12*w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by unfold Z; ac_rfl
  have ha : b*(s*(12*H+1)+1) = b*s*(12*H+1)+b := by ring
  change scanCost b s t H c ≤ 100*Z
  unfold scanCost
  dsimp only
  omega

variable {U V : Type} {P : Ports U} {R : Ports (Long ℓ s)} {W : Ports (Evidence ℓ s t)}
  {Q : Ports (SortGate.Family ℓ s V)} {a g : ℕ}

theorem private_input {f : U → Long ℓ s} (h : Prepares P R f 0) (k : ℕ) :
    Prepares (P.privateBits k) (R.privateBits k) (fun u ↦ (f u.1,u.2)) 0 := by
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hr⟩ := h _ hx.1 hs
  exact ⟨B,hAB,hB,hr,fun i ↦ hAB (hx.2 i)⟩

theorem certificate {f : Fin (Length ℓ s+1) ↪ V} {e : Slots ℓ s t}
    {x : U → Long ℓ s} (hp : Prepares P R x 0)
    (hw : Compact W a)
    (hs : ParityCost.Checks (R.pair W) (fun u ↦ scans e u.1 u.2) g)
    (h₁ : SortGate.Connected (R.pair W) Q f
      (fun u ↦ block (before u.1 ∘ finProdFinEquiv))
      (fun u ↦ block u.2.localRows) (fun u ↦ u.2.firstMaps) 0)
    (h₂ : SortGate.Connected (R.pair W) Q f
      (fun u ↦ block (u.2.localRows ∘ (middle _ _).symm))
      (fun u ↦ flat e u.2.log.rows) (fun u ↦ u.2.log.mid) 0)
    (h₃ : SortGate.Connected (R.pair W) Q f
      (fun u ↦ flat e (jump u.2.log.rows))
      (fun u ↦ block (after u.1 ∘ finProdFinEquiv)) (fun u ↦ u.2.log.last) 0)
    (hc : 12*a+g+13 ≤ c) : SortGate.Local P Q e f x c := by
  obtain ⟨k,hk,hg⟩ := hw
  obtain ⟨z,hd,hscore⟩ := hg.guarded (P := R) (p := scans e) hs
  have hu := private_input hp k
  have ha := hu.then_do hd
  have hv := hscore.pre hu
  rw [zero_add] at ha hv
  exact ⟨k,a,a+(a+g)+1,z,by omega,fun j ↦ ha.then_do (h₁ j),
    fun j ↦ ha.then_do (h₂ j),fun j ↦ ha.then_do (h₃ j),hv⟩

set_option exponentiation.threshold 300

theorem sorting {C : ℕ} (hC : 512 ≤ C) (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (ho : Orders (size_eq hh) h c) (hc : c ≤ (halfBlock h+halfBlock h)*(16*w)) :
    LocalCosts.Sorting hh hw C := by
  have ht : 2^indexBits h * runSize h = halfBlock h + halfBlock h := by
    have := Fintype.card_congr (slots hh)
    simpa only [Fintype.card_prod,Fintype.card_fin] using this
  have hs : 1 ≤ halfBlock h := Nat.two_pow_pos _
  have hb : 1 ≤ 2^indexBits h := Nat.two_pow_pos _
  have hb' : 2^indexBits h ≤ halfBlock h + halfBlock h := by
    have hx := (Nat.le_mul_of_pos_left _ hb).trans (dimension hh)
    omega
  have hH : wordBits h+1 ≤ w := by
    have := stage_room hh
    unfold wordBits
    omega
  have ht' := total_le hb hs hb' ht hH (by omega : h+1 ≤ w)
  have hg := scan_le hb hs hb' ht hH hc
  refine certificate (primary hh) (compact_witness _ (size_eq hh) (block_eq hh))
    (scan (slots hh) ho) (first hh hw) (second hh hw) (third hh hw) ?_
  have hE : 2^indexBits h*((halfBlock h+halfBlock h))*w = Transfer.batch h*(2^h*w) := by
    rw [block_eq hh,← batch_pow h,Nat.mul_assoc]
  rw [hE] at ht' hg
  rw [Nat.mul_assoc C]
  have hw' : 1 ≤ w := by omega
  have hi : 1 ≤ Transfer.batch h * (2^h*w) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.two_pow_pos h) hw')
  exact le_trans (by omega) (Nat.mul_le_mul_right _ hC)

end SuperlinearMcsp.SortPins
