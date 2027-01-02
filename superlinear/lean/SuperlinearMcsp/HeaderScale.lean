/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Lookup
import SuperlinearMcsp.Growth

/-!
# Eventual sizes of evaluator headers, replies, and singleton payloads
-/

set_option autoImplicit false

namespace SuperlinearMcsp.HeaderScale

open SuperlinearMcsp.Control SuperlinearMcsp.Packet SuperlinearMcsp.Streams
open SuperlinearMcsp.Evaluator

private theorem quarter_le_control (H : Nat) :
    H / 4 ≤ SuperlinearMcsp.Packet.controlWidth H := by
  simp only [SuperlinearMcsp.Packet.controlWidth]
  omega

private theorem pow_sub_two_le_div_four {n H : Nat} (hn : 2 ≤ n)
    (hH : 2 ^ n ≤ H) : 2 ^ (n - 2) ≤ H / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  calc
    2 ^ (n - 2) * 4 = 2 ^ (n - 2) * 2 ^ 2 := by rfl
    _ = 2 ^ ((n - 2) + 2) := by rw [← Nat.pow_add]
    _ = 2 ^ n := by congr 1 <;> omega
    _ ≤ H := hH

theorem query_reply_scale_eventually (d c : Nat) :
    ∃ N : Nat, ∀ n H j U : Nat, ∀ f : Control.Format,
      N ≤ n →
      2 ^ n ≤ H → H < 2 ^ (n + 1) →
      j = 3 * n / 4 → U = 2 ^ (n / 16 + 1) →
      f.d = d → f.j = j → j ≤ f.b → f.b ≤ c * (n + 1) →
      f.shortBits ≤ c * 2 ^ j * U →
      Evaluator.Fits f H ∧ Streams.replyBits f + 1 ≤ H := by
  let headerCoeff := 1 + 3 * c + 2 * d * c
  rcases Growth.polylog_absorbed headerCoeff 1 16 (by decide) with
    ⟨Nheader, hheader⟩
  rcases Growth.polylog_absorbed (4 * d * c + 1) 1 16 (by decide) with
    ⟨Nreply, hreply⟩
  refine ⟨max 24 (max Nheader Nreply), ?_⟩
  intro n H j U f hn hHlo hHhi hj hU hd hfJ hjb hfb hshort
  have hn24 : 24 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnInner : max Nheader Nreply ≤ max 24 (max Nheader Nreply) := Nat.le_max_right _ _
  have hnHeader : Nheader ≤ n :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hnInner) hn
  have hnReply : Nreply ≤ n :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hnInner) hn
  let P := 2 ^ j
  let V := U
  let T := (n + 1) * P * V
  have hPone : 1 ≤ P := by dsimp [P]; exact Nat.one_le_pow _ _ (by decide)
  have hVone : 1 ≤ V := by
    dsimp [V]
    rw [hU]
    exact Nat.one_le_pow _ _ (by decide)
  have hPVone : 1 ≤ P * V := Nat.mul_le_mul hPone hVone
  have hNleT : n + 1 ≤ T := by
    dsimp [T]
    calc
      n + 1 = (n + 1) * 1 := by omega
      _ ≤ (n + 1) * (P * V) := Nat.mul_le_mul_left _ hPVone
      _ = (n + 1) * P * V := by ac_rfl
  have hNPleT : (n + 1) * P ≤ T := by
    dsimp [T]
    calc
      (n + 1) * P = ((n + 1) * P) * 1 := by omega
      _ ≤ ((n + 1) * P) * V := Nat.mul_le_mul_left _ hVone
  have hPVleT : P * V ≤ T := by
    dsimp [T]
    calc
      P * V = 1 * (P * V) := by omega
      _ ≤ (n + 1) * (P * V) := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) * P * V := by ac_rfl
  have hPplus : 2 ^ j + 1 ≤ 2 * (2 ^ j) := by
    have hp : 1 ≤ 2 ^ j := by dsimp [P] at hPone ⊢; exact hPone
    omega
  have hrow : d * ((2 ^ j + 1) * f.b) ≤ 2 * d * c * (n + 1) * 2 ^ j := by
    calc
      d * ((2 ^ j + 1) * f.b) ≤ d * ((2 * (2 ^ j)) * (c * (n + 1))) :=
        Nat.mul_le_mul_left d (Nat.mul_le_mul hPplus hfb)
      _ = 2 * d * c * (n + 1) * 2 ^ j := by ac_rfl
  have hshort : f.shortBits ≤ c * 2 ^ j * V := by simpa [V] using hshort
  have hheaderEq : f.headerBits =
      1 + f.b + f.b + d * ((2 ^ j + 1) * f.b) + f.shortBits := by
    simp [Control.Format.headerBits, Control.Format.cacheBits,
      Control.Format.rowBits, Control.Format.positions, hd, hfJ]
    omega
  have hheaderSimple : f.headerBits ≤
      1 + 2 * (c * (n + 1)) + 2 * d * c * (n + 1) * 2 ^ j + c * 2 ^ j * V := by
    rw [hheaderEq]
    omega
  have hn1 : 1 ≤ n + 1 := by omega
  have h1 : 1 ≤ T := Nat.le_trans hn1 hNleT
  have h2 : 2 * c * (n + 1) ≤ 2 * c * T := by
    calc
      2 * c * (n + 1) = (2 * c) * (n + 1) := by ac_rfl
      _ ≤ (2 * c) * T := Nat.mul_le_mul_left _ hNleT
  have h3 : 2 * d * c * (n + 1) * 2 ^ j ≤ 2 * d * c * T := by
    calc
      2 * d * c * (n + 1) * 2 ^ j = (2 * d * c) * ((n + 1) * P) := by
        dsimp [P]; ac_rfl
      _ ≤ (2 * d * c) * T := Nat.mul_le_mul_left _ hNPleT
  have h4 : c * 2 ^ j * V ≤ c * T := by
    calc
      c * 2 ^ j * V = c * (P * V) := by dsimp [P]; ac_rfl
      _ ≤ c * T := Nat.mul_le_mul_left _ hPVleT
  have hheaderCoeff : 1 + 2 * c + 2 * d * c + c = headerCoeff := by
    dsimp [headerCoeff]
    omega
  have hheaderBound : f.headerBits ≤ headerCoeff * T := by
    calc
      f.headerBits ≤ 1 + 2 * (c * (n + 1)) + 2 * d * c * (n + 1) * 2 ^ j + c * 2 ^ j * V :=
        hheaderSimple
      _ ≤ T + 2 * c * T + 2 * d * c * T + c * T := by
        calc
          _ = (1 + 2 * c * (n + 1)) +
                (2 * d * c * (n + 1) * 2 ^ j + c * 2 ^ j * V) := by ac_rfl
          _ ≤ (T + 2 * c * T) + (2 * d * c * T + c * T) :=
            Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.add_le_add h3 h4)
          _ = T + 2 * c * T + 2 * d * c * T + c * T := by ac_rfl
      _ = (1 + 2 * c + 2 * d * c + c) * T := by
        simp only [Nat.add_mul, Nat.one_mul]
      _ = headerCoeff * T := by rw [hheaderCoeff]
  have hpolyHeader : headerCoeff * (n + 1) ≤ 2 ^ (n / 16) := by
    simpa using hheader n hnHeader
  have hpow16 : 16 * (n / 16) ≤ n := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self n 16
  have hpow4 : 4 * j ≤ 3 * n := by
    simpa [hj, Nat.mul_comm] using Nat.div_mul_le_self (3 * n) 4
  have hexpHeader : n / 16 + j + (n / 16 + 1) ≤ n - 2 := by
    omega
  have hheaderPow : f.headerBits ≤ 2 ^ (n - 2) := by
    calc
      f.headerBits ≤ headerCoeff * T := hheaderBound
      _ = (headerCoeff * (n + 1)) * (2 ^ j * V) := by
        dsimp [T, P]
        ac_rfl
      _ ≤ 2 ^ (n / 16) * (2 ^ j * V) := Nat.mul_le_mul_right _ hpolyHeader
      _ = (2 ^ (n / 16) * 2 ^ j) * 2 ^ (n / 16 + 1) := by
        dsimp [P, V]
        rw [hU]
        ac_rfl
      _ = 2 ^ (n / 16 + j) * 2 ^ (n / 16 + 1) := by
        rw [← Nat.pow_add]
      _ = 2 ^ (n / 16 + j + (n / 16 + 1)) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) hexpHeader
  have hcontrol : 2 ^ (n - 2) ≤ Packet.controlWidth H :=
    Nat.le_trans (pow_sub_two_le_div_four (by omega) hHlo) (quarter_le_control H)
  have hfits : Evaluator.Fits f H := by
    refine ⟨?_, ?_⟩
    · omega
    · exact Nat.le_trans hheaderPow hcontrol
  have hreplySum : f.j + f.b ≤ 2 * (c * (n + 1)) := by omega
  have hdouble : 2 * (2 * (c * (n + 1))) = 4 * c * (n + 1) := by
    calc
      2 * (2 * (c * (n + 1))) = (2 * 2) * (c * (n + 1)) := by ac_rfl
      _ = 4 * (c * (n + 1)) := by rfl
      _ = 4 * c * (n + 1) := by ac_rfl
  have hreplySimple : Streams.replyBits f + 1 ≤ 4 * d * c * (n + 1) + 1 := by
    rw [Streams.replyBits, hd]
    calc
      d * (2 * (f.j + f.b)) + 1 ≤ d * (2 * (2 * (c * (n + 1)))) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.mul_le_mul_left 2 hreplySum)) 1
      _ = d * (4 * c * (n + 1)) + 1 := by rw [hdouble]
      _ = 4 * d * c * (n + 1) + 1 := by ac_rfl
  have hpolyReply : (4 * d * c + 1) * (n + 1) ≤ 2 ^ (n / 16) := by
    simpa using hreply n hnReply
  have hreplyCoeff : 4 * d * c * (n + 1) + 1 ≤ (4 * d * c + 1) * (n + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hreplyBound : Streams.replyBits f + 1 ≤ H := by
    calc
      Streams.replyBits f + 1 ≤ 4 * d * c * (n + 1) + 1 := hreplySimple
      _ ≤ 2 ^ (n / 16) := Nat.le_trans hreplyCoeff hpolyReply
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n 16)
      _ ≤ H := hHlo
  exact ⟨hfits, hreplyBound⟩

theorem singleton_scale_eventually (c : Nat) :
    ∃ N : Nat, ∀ n H U W m : Nat,
      N ≤ n →
      2 ^ n ≤ H → H < 2 ^ (n + 1) →
      U = 2 ^ (n / 16 + 1) → W ≤ 2 ^ (n / 2 + 1) →
      m ≤ c * U * (W + 1) → m ≤ H / 4 := by
  rcases Growth.polylog_absorbed c 0 16 (by decide) with ⟨Npoly, hpoly⟩
  refine ⟨max 16 Npoly, ?_⟩
  intro n H U W m hn hHlo hHhi hU hW hm
  have hn16 : 16 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnpoly : c ≤ 2 ^ (n / 16) := by
    simpa using hpoly n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hhalf : 2 * (n / 2) ≤ n := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self n 2
  have hWone : 1 ≤ 2 ^ (n / 2 + 1) := Nat.one_le_pow _ _ (by decide)
  have hWplus : W + 1 ≤ 2 ^ (n / 2 + 2) := by
    calc
      W + 1 ≤ 2 ^ (n / 2 + 1) + 2 ^ (n / 2 + 1) := Nat.add_le_add hW hWone
      _ = 2 ^ (n / 2 + 2) := by
        rw [show n / 2 + 2 = (n / 2 + 1) + 1 by omega, Nat.pow_succ]
        omega
  have hexp : n / 16 + (n / 16 + 1) + (n / 2 + 2) ≤ n - 2 := by omega
  have hmPow : m ≤ 2 ^ (n - 2) := by
    calc
      m ≤ c * U * (W + 1) := hm
      _ = c * 2 ^ (n / 16 + 1) * (W + 1) := by rw [hU]
      _ ≤ c * 2 ^ (n / 16 + 1) * 2 ^ (n / 2 + 2) :=
        Nat.mul_le_mul_left _ hWplus
      _ ≤ 2 ^ (n / 16) * 2 ^ (n / 16 + 1) * 2 ^ (n / 2 + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnpoly)
      _ = 2 ^ (n / 16 + (n / 16 + 1) + (n / 2 + 2)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) hexp
  exact Nat.le_trans hmPow (pow_sub_two_le_div_four (by omega) hHlo)

end SuperlinearMcsp.HeaderScale
