/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Forest
import SuperlinearMcsp.Budget

/-!
# From the measured traversal to the branch budget

We count the actual table and stream probes and include the short-data
allowance U once per group. Guessed words are rounded up independently for
each shared stream. The bound tolerates any fixed polynomial in n + 1 per
operation, where n is the integer binary logarithm of H.
-/

namespace SuperlinearMcsp.Timeout

open Accounting Forest Evaluator WordRead
open Control (Format)

def blocks (k len : Nat) := (len + (wordWidth k - 1)) / wordWidth k

theorem blocks_cover (k len : Nat) :
    len ≤ blocks k len * wordWidth k := by
  have hp := Nat.two_pow_pos k
  change 0 < wordWidth k at hp
  have hd := Nat.div_add_mod (len + (wordWidth k - 1)) (wordWidth k)
  have hr := Nat.mod_lt (len + (wordWidth k - 1)) hp
  rw [blocks, Nat.mul_comm]
  omega

theorem blocks_scaled {H k : Nat} (hk : H ≤ wordWidth k) (len : Nat) :
    H * blocks k len ≤ len + H := by
  have he := Nat.mul_div_le (len + (wordWidth k - 1)) (wordWidth k)
  change wordWidth k * blocks k len ≤ _ at he
  cases ht : blocks k len with
  | zero => simp
  | succ r =>
    rw [ht, Nat.mul_succ] at he
    rw [Nat.mul_succ]
    have := Nat.mul_le_mul_right r hk
    omega

def storedWords (w : Wiring) (f : Format) (k : Nat) :=
  (w.shared.map (fun p ↦ blocks k (packetStreamLength f.positions p))).sum

variable {f : Format} {w : Wiring} {H k n U : Nat}

theorem shared_count (hw : Ready w f H) : w.shared.length ≤ w.groups.length * f.d := by
  have hi := hw.shape.incidenceExact.length_eq
  have he : (w.groups.map (fun g ↦ g.endpoints.length)) =
      List.replicate w.groups.length f.d := by
    apply List.map_eq_replicate_iff.mpr
    intro g hg
    have hc := (hw.fields g hg).count
    simpa [group, Wiring.inputs] using hc
  simp only [Wiring.incidence, List.length_map, List.length_flatMap, he,
    List.sum_replicate_nat, Wiring.requiredIncidence, Wiring.sharedRefs,
    Wiring.externalRefs, List.length_append, List.length_range'] at hi
  omega

theorem words_scaled (w : Wiring) (f : Format) (hk : H ≤ wordWidth k) :
    H * storedWords w f k ≤ w.sharedBits f + H * w.shared.length := by
  unfold storedWords Wiring.sharedBits Wiring.sharedStreams
  generalize w.shared = packets
  induction packets with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, Nat.mul_add, List.flatten_cons,
      List.length_append, List.length_cons, Nat.mul_succ]
    have hb := blocks_scaled hk (packetStreamLength f.positions p)
    unfold packetStreamLength at hb ih ⊢
    omega

def units (rule : Rule) (w : Wiring) (f : Format) (H k U : Nat) :=
  w.groups.length * U + storedWords w f k + w.externalBits f +
    probes (evaluateAll rule w f H k)

def size (w : Wiring) (f : Format) (H U : Nat) :=
  H * (w.groups.length * U) + w.sharedBits f + H * w.externalBits f

def coefficient (d : Nat) := 3 + d + 9 * (3 + 2 * d)

theorem units_bound (rule : Rule) (hf : Fits f H) (hw : Ready w f H)
    (hk : H ≤ wordWidth k) (hH : 0 < H) (hj : f.j ≤ n) (hu : 0 < U) :
    H * units rule w f H k U ≤ coefficient f.d * (n + 1) * size w f H U := by
  let S := size w f H U
  have hg : H * w.groups.length ≤ S := by
    have := Nat.mul_le_mul_left H (Nat.le_mul_of_pos_right w.groups.length hu)
    unfold S size
    omega
  have hz : w.sharedBits f ≤ S := by unfold S size; omega
  have hx : H * w.externalBits f ≤ S := by unfold S size; omega
  have hex := Nat.le_mul_of_pos_left (w.externalBits f) hH
  have hslots : H * storedWords w f k ≤ S + f.d * S := by
    refine Nat.le_trans (words_scaled w f hk) (Nat.add_le_add hz ?_)
    refine Nat.le_trans (Nat.mul_le_mul_left H (shared_count hw)) ?_
    rw [Nat.mul_comm w.groups.length, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hg
  have mass : 2 * w.sharedBits f + w.externalBits f ≤ 2 * S := by
    unfold S size at *
    omega
  have hb : H * w.groups.length + 4 * f.j *
      (2 * w.sharedBits f + w.externalBits f) ≤ 9 * ((n + 1) * S) := by
    have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hj) mass
    have he : 4 * n * (2 * S) = 8 * (n * S) := by
      rw [Nat.mul_assoc 4 n, Nat.mul_left_comm n 2 S, ← Nat.mul_assoc]
    rw [he] at ht
    rw [Nat.succ_mul n S]
    omega
  have ha := Nat.le_trans (access_bound rule hf hw (Nat.le_trans (Nat.div_le_self H 4) hk))
    (Nat.mul_le_mul_left _ hb)
  have he : H * (w.groups.length * U) ≤ S := by unfold S size; omega
  have hs : S ≤ (n + 1) * S := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hd := Nat.mul_le_mul_left f.d hs
  rw [show (3 + 2 * f.d) * (9 * ((n + 1) * S)) =
    9 * (3 + 2 * f.d) * ((n + 1) * S) by ac_rfl] at ha
  change _ ≤ coefficient f.d * (n + 1) * S
  rw [units, Nat.mul_add H, Nat.mul_add H, Nat.mul_add H, Nat.mul_assoc (coefficient f.d),
    coefficient, Nat.add_mul, Nat.add_mul 3]
  omega

/-- Any fixed polynomial overhead in the binary length of H is allowed.
Taking multiplier eight gives the branch cutoff. -/
theorem eventual (C c d b multiplier A : Nat) (hA : 101 ≤ A) :
    ∃ N : Nat, ∀ n H Q m0 P W logQ k : Nat, ∀ f : Format, ∀ w : Wiring, ∀ rule : Rule,
      N ≤ n → 2 ^ n ≤ H → H < 2 ^ (n + 1) →
      2 ^ (n / 2) ≤ W → P * W = m0 * Q →
      m0 ≤ 2 ^ H * H * 2 ^ (n / (4 * A) + 1) →
      w.groups.length * 2 ^ (3 * n / 4) ≤ P →
      w.sharedBits f * 2 ^ (n / A) ≤ C * P * (W + 1) →
      w.externalBits f ≤ Q * (2 ^ H / H + logQ) → logQ ≤ c * (n + 1) →
      f.d = d → f.j = 3 * n / 4 → Fits f H → Ready w f H → H ≤ wordWidth k →
      multiplier * (n + 1) ^ b * units rule w f H k (2 ^ (n / 16 + 1)) ≤ Q * 2 ^ H := by
  obtain ⟨N, hn⟩ := Budget.budget_time_bound_eventually C c (b + 1)
    (multiplier * coefficient d) A hA
  refine ⟨N, ?_⟩
  intro n H Q m0 P W logQ k f w rule ht hlo hhi hW hp hm hg hz hx hq hd hj hf hw hk
  have hH := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hbound := hn n H Q m0 P W w.groups.length (w.sharedBits f) (w.externalBits f)
    logQ ht hlo hhi hW hp hm hg hz hx hq
  let U := 2 ^ (n / 16 + 1)
  have he := units_bound rule hf hw hk hH (by omega : f.j ≤ n)
    (by exact Nat.two_pow_pos _ : 0 < U)
  rw [hd] at he
  apply Nat.le_of_mul_le_mul_left _ hH
  calc
    H * (multiplier * (n + 1) ^ b * units rule w f H k U) =
        multiplier * (n + 1) ^ b * (H * units rule w f H k U) := by ac_rfl
    _ ≤ multiplier * (n + 1) ^ b * (coefficient d * (n + 1) * size w f H U) :=
        Nat.mul_le_mul_left _ he
    _ = multiplier * coefficient d * (n + 1) ^ (b + 1) * size w f H U := by
        rw [Nat.pow_succ]
        ac_rfl
    _ ≤ H * (Q * 2 ^ H) := hbound

end SuperlinearMcsp.Timeout
