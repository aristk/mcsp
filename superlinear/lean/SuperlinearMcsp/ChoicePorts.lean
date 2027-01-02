/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SlotBits
import SuperlinearMcsp.FlagCount
import SuperlinearMcsp.BatchProof

/-!
# Packing a row of guesses for a recursive call

The missing strings, both subsets of marked positions, both address
maps, all slot tags, and the five fields in each direction are private
inputs. All subset bits are present, including in an empty lookup.
-/

noncomputable section

namespace SuperlinearMcsp.ChoicePorts

open ParityCost LookupRows BatchRows
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {m r q k d h w : ℕ}

def flagEquiv (I : Type) [DecidableEq I] [Fintype I] : (I → Bool) ≃ Finset I where
  toFun x := Finset.univ.filter (fun i ↦ x i)
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

theorem compact_flags (I : Type) [DecidableEq I] [Fintype I] :
    Compact (flags I) (Fintype.card I*2) := by
  apply (SlotBits.compact_boolean.table (Fintype.equivFin I)).rewire (flagEquiv I)
  intro n A x hx i
  simp only [flagEquiv,Equiv.coe_fn_mk,Function.comp_apply,Finset.mem_filter,
    Finset.mem_univ,true_and]
  exact hx i

def certificate (k d : ℕ) (hm : m = 2^r) : Ports (Stable.Certificate k (Slot m)) where
  live A x := ∀ i, (integer k d).live A (fun b ↦ (x b).a i) ∧
    (integer k d).live A (fun b ↦ (x b).p i) ∧
    (SlotBits.ports hm).live A (fun b ↦ (x b).rows i)
  more hx hs := fun i ↦ ⟨(integer _ _).more (hx i).1 hs,
    (integer _ _).more (hx i).2.1 hs,(SlotBits.ports hm).more (hx i).2.2 hs⟩

def certificatePair (m k : ℕ) : ((Fin k → Fin k) × (Fin k → Fin k) ×
    (Fin k → Slot m)) ≃ Stable.Certificate k (Slot m) where
  toFun u := ⟨u.1,u.2.1,u.2.2⟩
  invFun u := (u.a,u.p,u.rows)
  left_inv _ := rfl
  right_inv _ := rfl

def certCost (k d r : ℕ) := k*(d+1)+(k*(d+1)+k*(3*(1+r+1)+1+1)+1)+1

theorem compact_certificate (hm : m = 2^r) (hk : k = 2^d) :
    Compact (certificate k d hm) (certCost k d r) := by
  have ha := (Compact.integer hk).array k
  have hb := (SlotBits.compact hm).array k
  exact (ha.pair (ha.pair hb)).rewire (certificatePair _ _)
    (fun hx i ↦ ⟨hx.1 i,hx.2.1 i,hx.2.2 i⟩)

abbrev fields (w : ℕ) := (binary w).family (Fin 5)
abbrev bank (k w : ℕ) := (fields w).family (Fin k)
abbrev trace (k d w : ℕ) (hm : m = 2^r) :=
  (certificate k d hm).pair ((bank k w).pair (bank k w))

def bankCost (k w : ℕ) := k*(5*(w+1)+1)

theorem compact_bank (k w : ℕ) : Compact (bank k w) (bankCost k w) :=
  ((Compact.binary w).array 5).array k

def traceCost (k d r w : ℕ) := certCost k d r + (bankCost k w + bankCost k w+1)+1

theorem compact_trace (w : ℕ) (hm : m = 2^r) (hk : k = 2^d) :
    Compact (trace k d w hm) (traceCost k d r w) :=
  (compact_certificate hm hk).pair ((compact_bank k w).pair (compact_bank k w))

abbrev missing (n : ℕ) : Ports (Records.Missing (Fin n)) :=
  let v := binary n
  v.pair (v.pair (v.pair (v.pair v)))

theorem compact_missing (n : ℕ) : Compact (missing n) (5*n+4) := by
  have hc := Compact.binary n
  exact (hc.pair (hc.pair (hc.pair (hc.pair hc)))).mono (by omega)

abbrev row (h w q d : ℕ) (hm : m = 2^r) :
    Ports (BatchRows.Choice (X h w) (K h) (W w) m q) :=
  (missing (2^h*w)).pair ((flags (Bool × K h)).pair
    ((flags (Fin m)).pair (trace (q+q) d w hm)))

def budget (h w m k d r : ℕ) :=
  5*(2^h*w)+4 + ((2*2^h)*2 + (m*2 + traceCost k d r w + 1)+1)+1

theorem compact_row (h w : ℕ) (hm : m = 2^r) (hk : q+q = 2^d) :
    Compact (row h w q d hm) (budget h w m (q+q) d r) := by
  have ha := compact_flags (Bool × K h)
  have hb := compact_flags (Fin m)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ha
  rw [Fintype.card_fin] at hb
  exact (compact_missing _).pair (ha.pair (hb.pair (compact_trace w hm hk)))

theorem budget_le (hm : m = 2^h+2^h) (hk : k ≤ 2^h) (hr : r ≤ w) (hd : d ≤ w)
    (hw : 1 ≤ w) : budget h w m k d r ≤ 80*(2^h*w) := by
  have hx : 2^h ≤ 2^h*w := Nat.le_mul_of_pos_right _ hw
  have ht := Nat.two_pow_pos h
  have hc : certCost k d r ≤ 18*(2^h*w) := by
    have hu : k*(d+1) ≤ 2*(2^h*w) := calc
      _ ≤ 2^h*(2*w) := Nat.mul_le_mul hk (by omega)
      _ = _ := by ac_rfl
    have hv : k*(3*(1+r+1)+1+1) ≤ 11*(2^h*w) := calc
      _ ≤ 2^h*(11*w) := Nat.mul_le_mul hk (by omega)
      _ = _ := by ac_rfl
    unfold certCost
    omega
  have hb : bankCost k w ≤ 11*(2^h*w) := calc
    _ ≤ 2^h*(11*w) := Nat.mul_le_mul hk (by omega)
    _ = _ := by ac_rfl
  unfold budget traceCost
  omega

end SuperlinearMcsp.ChoicePorts
