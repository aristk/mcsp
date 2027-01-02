/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleIndex
import SuperlinearMcsp.LaterScale
import SuperlinearMcsp.SpanWord
import SuperlinearMcsp.LoaderLoop
import SuperlinearMcsp.UpperMemory
import SuperlinearMcsp.ScaleTransfer
import SuperlinearMcsp.Growth

/-!
# Word packing primitives and asymptotic scale bounds for the Phase 3 compressed evaluator
-/

set_option autoImplicit false

noncomputable section

namespace SuperlinearMcsp.JPacking

open Router ShiftLeg LaterScale WordRead Packet Streams Growth

def splitCopy {p u j rem : ℕ} (h : p = (u + j) + rem) :
    Word p ≃ (Word u × Word rem) × Word j :=
  (BundleIndex.join h).symm.trans <|
    (Equiv.prodCongr (BundleIndex.join rfl).symm (Equiv.refl _)).trans <|
      { toFun := fun ((a, b), c) ↦ ((a, c), b)
        invFun := fun ((a, c), b) ↦ ((a, b), c)
        left_inv := fun ((_, _), _) ↦ rfl
        right_inv := fun ((_, _), _) ↦ rfl }

theorem splitCopy_xor {p u j rem : ℕ} (h : p = (u + j) + rem) (x y : Word p) :
    splitCopy h (ShiftLeg.xor x y) =
      ((ShiftLeg.xor (splitCopy h x).1.1 (splitCopy h y).1.1,
        ShiftLeg.xor (splitCopy h x).1.2 (splitCopy h y).1.2),
       ShiftLeg.xor (splitCopy h x).2 (splitCopy h y).2) := by
  simp only [splitCopy, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, BundleIndex.split_xor, ShiftLeg.change]
  rfl

def packWords (k b : ℕ) (f : Fin k → ℕ) : ℕ :=
  encode ((List.ofFn (fun i : Fin k ↦ digits b (f i))).flatten)

theorem packWords_lt (k b : ℕ) (f : Fin k → ℕ) : packWords k b f < 2 ^ (k * b) := by
  dsimp [packWords]
  have hlen : ((List.ofFn (fun i : Fin k ↦ digits b (f i))).flatten).length = k * b := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simp [digits_length]
  simpa [packWords, hlen] using
    Packet.encode_lt ((List.ofFn (fun i : Fin k ↦ digits b (f i))).flatten)

def unpackWord (b : ℕ) (w : ℕ) (i : ℕ) : ℕ := (w >>> (i * b)) &&& wordMask b

theorem unpackWord_packWords {k b : ℕ} (f : Fin k → ℕ) (hf : ∀ i, f i < 2 ^ b) (i : Fin k) :
    unpackWord b (packWords k b f) i.val = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rcases i with ⟨i, hi⟩
    dsimp [packWords, unpackWord]
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.zero_mul, Nat.shiftRight_zero]
      have hlo := low_append (digits b (f 0))
        ((List.ofFn (fun j : Fin k ↦ digits b (f j.succ))).flatten)
      rw [digits_length] at hlo
      rw [hlo]
      have h0 : (⟨0, hi⟩ : Fin (k + 1)) = 0 := Fin.ext (Nat.zero_mod _).symm
      rw [h0]
      exact encode_digits (hf 0)
    · have hi_pos : 0 < i := by omega
      have hi_sub : i - 1 < k := by omega
      have ih_res := ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ) ⟨i - 1, hi_sub⟩
      dsimp [unpackWord, packWords] at ih_res
      have h_mul : i * b = b + (i - 1) * b := by
        calc i * b
          _ = (1 + (i - 1)) * b := by rw [Nat.add_sub_of_le hi_pos]
          _ = b + (i - 1) * b := by rw [Nat.add_mul, Nat.one_mul]
      rw [h_mul, Nat.shiftRight_add]
      have hhi := high_append (digits b (f 0))
        ((List.ofFn (fun j : Fin k ↦ digits b (f j.succ))).flatten)
      rw [digits_length] at hhi
      rw [hhi]
      have h_idx : (⟨i - 1, hi_sub⟩ : Fin k).succ = ⟨i, hi⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← h_idx]
      exact ih_res

theorem packWords_injective {k b : ℕ} {f g : Fin k → ℕ} (hf : ∀ i, f i < 2 ^ b) (hg : ∀ i, g i < 2 ^ b)
    (heq : packWords k b f = packWords k b g) : f = g := by
  ext i
  have := congr_arg (unpackWord b · i.val) heq
  rw [unpackWord_packWords f hf i, unpackWord_packWords g hg i] at this
  exact this

def packBits (k : ℕ) (f : Fin k → Bool) : ℕ :=
  encode (List.ofFn f)

theorem packBits_lt (k : ℕ) (f : Fin k → Bool) : packBits k f < 2 ^ k := by
  dsimp [packBits]
  have hlen : (List.ofFn f).length = k := List.length_ofFn
  simpa [packBits, hlen] using Packet.encode_lt (List.ofFn f)

theorem packBits_eq_packWords (k : ℕ) (f : Fin k → Bool) :
    packBits k f = packWords k 1 (fun i ↦ (f i).toNat) := by
  dsimp [packBits, packWords]
  congr 1
  have h1 : (fun i : Fin k ↦ digits 1 (f i).toNat) = (fun i : Fin k ↦ [f i]) := by
    funext i
    cases f i <;> decide
  rw [h1]
  clear h1
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.singleton_append]
    exact congrArg (f 0 :: ·) (ih (fun i ↦ f i.succ))

theorem unpackBit_packBits (k : ℕ) (f : Fin k → Bool) (i : Fin k) :
    ((packBits k f >>> i.val) &&& 1) = (f i).toNat := by
  have h_bound : ∀ j : Fin k, (f j).toNat < 2 ^ 1 := by
    intro j
    cases f j <;> decide
  have h_unpack := unpackWord_packWords (fun j ↦ (f j).toNat) h_bound i
  dsimp [unpackWord] at h_unpack
  have h_mul : i.val * 1 = i.val := mul_one i.val
  rw [h_mul] at h_unpack
  rw [packBits_eq_packWords]
  exact h_unpack

theorem jpack_fits_eventually (C₁ C₂ C₃ : ℕ) :
    ∃ N : ℕ, ∀ H, N ≤ H → C₁ * J H * U H + C₂ * J H * (H.log2 + 3) + C₃ * (H.log2 + 1) < H / 2 := by
  let C := 2 * C₁ + 3 * C₂ + C₃ + 1
  obtain ⟨n₀, hn₀⟩ := Growth.polylog_absorbed (8 * C) 1 16 (by decide)
  obtain ⟨M, hM⟩ := ScaleTransfer.large_log (max n₀ 32)
  refine ⟨max M 2, ?_⟩
  intro H hH
  have hlog : max n₀ 32 ≤ H.log2 := hM H (by omega)
  set n := H.log2
  have hn₀' : n₀ ≤ n := by omega
  have hn32 : 32 ≤ n := by omega
  have h2n : 2 ^ n ≤ H := Nat.log2_self_le (by omega)
  have habs : 8 * C * (n + 1) ≤ 2 ^ (n / 16) := by
    simpa only [pow_one] using hn₀ n hn₀'
  have h_ju : J H * U H ≤ 2 * (n + 1) * 2 ^ (13 * n / 16) := by
    have hexp : 3 * n / 4 + (n / 16 + 1) ≤ 13 * n / 16 + 1 := by omega
    calc J H * U H
      _ = 2 ^ (3 * n / 4 + (n / 16 + 1)) := by unfold J j U; rw [← Nat.pow_add]
      _ ≤ 2 ^ (13 * n / 16 + 1) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 * 2 ^ (13 * n / 16) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * ((n + 1) * 2 ^ (13 * n / 16)) :=
        Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by omega))
      _ = 2 * (n + 1) * 2 ^ (13 * n / 16) := by ac_rfl
  have h_t1 : C₁ * J H * U H ≤ 2 * C₁ * (n + 1) * 2 ^ (13 * n / 16) := by
    calc C₁ * J H * U H
      _ = C₁ * (J H * U H) := Nat.mul_assoc _ _ _
      _ ≤ C₁ * (2 * (n + 1) * 2 ^ (13 * n / 16)) := Nat.mul_le_mul_left _ h_ju
      _ = 2 * C₁ * (n + 1) * 2 ^ (13 * n / 16) := by ac_rfl
  have h_j_le : J H ≤ 2 ^ (13 * n / 16) := by
    unfold J j
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h_t2 : C₂ * J H * (n + 3) ≤ 3 * C₂ * (n + 1) * 2 ^ (13 * n / 16) := by
    calc C₂ * J H * (n + 3)
      _ ≤ C₂ * 2 ^ (13 * n / 16) * (3 * (n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h_j_le) (by omega)
      _ = 3 * C₂ * (n + 1) * 2 ^ (13 * n / 16) := by ac_rfl
  have h_t3 : C₃ * (n + 1) ≤ C₃ * (n + 1) * 2 ^ (13 * n / 16) :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h_sum : C₁ * J H * U H + C₂ * J H * (n + 3) + C₃ * (n + 1) ≤ C * (n + 1) * 2 ^ (13 * n / 16) := by
    have hC : 2 * C₁ + 3 * C₂ + C₃ ≤ C := by dsimp [C]; omega
    calc C₁ * J H * U H + C₂ * J H * (n + 3) + C₃ * (n + 1)
      _ ≤ 2 * C₁ * (n + 1) * 2 ^ (13 * n / 16) + 3 * C₂ * (n + 1) * 2 ^ (13 * n / 16) +
          C₃ * (n + 1) * 2 ^ (13 * n / 16) := Nat.add_le_add (Nat.add_le_add h_t1 h_t2) h_t3
      _ = (2 * C₁ + 3 * C₂ + C₃) * ((n + 1) * 2 ^ (13 * n / 16)) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      _ ≤ C * ((n + 1) * 2 ^ (13 * n / 16)) := Nat.mul_le_mul_right _ hC
      _ = C * (n + 1) * 2 ^ (13 * n / 16) := (Nat.mul_assoc _ _ _).symm
  have h_32 : 32 * (C₁ * J H * U H + C₂ * J H * (n + 3) + C₃ * (n + 1)) ≤ H := by
    calc 32 * (C₁ * J H * U H + C₂ * J H * (n + 3) + C₃ * (n + 1))
      _ ≤ 32 * (C * (n + 1) * 2 ^ (13 * n / 16)) := Nat.mul_le_mul_left 32 h_sum
      _ = (4 * 8) * (C * (n + 1) * 2 ^ (13 * n / 16)) := rfl
      _ = 4 * ((8 * C * (n + 1)) * 2 ^ (13 * n / 16)) := by ac_rfl
      _ ≤ 4 * (2 ^ (n / 16) * 2 ^ (13 * n / 16)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ habs)
      _ = 2 ^ 2 * 2 ^ (n / 16 + 13 * n / 16) := by rw [← Nat.pow_add]; rfl
      _ = 2 ^ (2 + (n / 16 + 13 * n / 16)) := (Nat.pow_add 2 2 (n / 16 + 13 * n / 16)).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ H := h2n
  have hH4 : 4 ≤ H :=
    le_trans (by decide : 4 ≤ 2 ^ 32) (le_trans (Nat.pow_le_pow_right (by decide) hn32) h2n)
  omega

theorem groups_time_eventually {H₀ : ℕ} (f : FirstScale.Fixed H₀) (C exp : ℕ) :
    ∃ N : ℕ, ∀ H, N ≤ H → C * (H.log2 + 1) ^ exp * groups H₀ H ≤ Q H₀ H * 2 ^ H := by
  have hA : 101 ≤ Trigger.denominator H₀ := LaterScale.exponent f
  obtain ⟨n₀, hn₀⟩ := Growth.polylog_absorbed (4 * C) exp 8 (by decide)
  obtain ⟨M, hM⟩ := ScaleTransfer.large_log (max n₀ 64)
  refine ⟨max M 2, ?_⟩
  intro H hH
  have hlog : max n₀ 64 ≤ H.log2 := hM H (by omega)
  set n := H.log2
  have hn₀' : n₀ ≤ n := by omega
  have hH_lt : H < 2 ^ (n + 1) := Nat.lt_log2_self
  have habs : 4 * C * (n + 1) ^ exp ≤ 2 ^ (n / 8) := hn₀ n hn₀'
  have hm : m H₀ H ≤ 4 * 2 ^ H * 2 ^ (n + n / 404) := by
    have hdiv : n / (4 * Trigger.denominator H₀) ≤ n / 404 :=
      Nat.div_le_div_left (by omega) (by decide)
    calc m H₀ H
      _ = 2 ^ H * H * 2 ^ (n / (4 * Trigger.denominator H₀) + 1) := rfl
      _ ≤ 2 ^ H * 2 ^ (n + 1) * 2 ^ (n / 404 + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hH_lt.le)
          (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hdiv))
      _ = 2 ^ H * (2 * 2 ^ n) * (2 * 2 ^ (n / 404)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.pow_succ, Nat.mul_comm (2 ^ (n / 404)) 2]
      _ = (2 * 2) * 2 ^ H * (2 ^ n * 2 ^ (n / 404)) := by ac_rfl
      _ = 4 * 2 ^ H * (2 ^ n * 2 ^ (n / 404)) := rfl
      _ = 4 * 2 ^ H * 2 ^ (n + n / 404) := by rw [← Nat.pow_add]
  have hWJ_le : 2 ^ (n / 8 + (n + n / 404)) ≤ W H * J H := by
    have hexp : n / 8 + (n + n / 404) ≤ n / 2 + 1 + 3 * n / 4 := by omega
    calc 2 ^ (n / 8 + (n + n / 404))
      _ ≤ 2 ^ (n / 2 + 1 + 3 * n / 4) := Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ (n / 2 + 1) * 2 ^ (3 * n / 4) := Nat.pow_add 2 (n / 2 + 1) (3 * n / 4)
      _ = W H * J H := rfl
  have hWJ_pos : 0 < W H * J H := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  apply Nat.le_of_mul_le_mul_right _ hWJ_pos
  calc (C * (n + 1) ^ exp * groups H₀ H) * (W H * J H)
    _ = C * (n + 1) ^ exp * ((groups H₀ H * J H) * W H) := by ac_rfl
    _ = C * (n + 1) ^ exp * (m H₀ H * Q H₀ H) := by rw [grouped H₀ H, normalized H₀ H]
    _ ≤ C * (n + 1) ^ exp * (4 * 2 ^ H * 2 ^ (n + n / 404) * Q H₀ H) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm)
    _ = Q H₀ H * 2 ^ H * ((4 * C * (n + 1) ^ exp) * 2 ^ (n + n / 404)) := by ac_rfl
    _ ≤ Q H₀ H * 2 ^ H * (2 ^ (n / 8) * 2 ^ (n + n / 404)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ habs)
    _ = Q H₀ H * 2 ^ H * 2 ^ (n / 8 + (n + n / 404)) := by rw [← Nat.pow_add]
    _ ≤ Q H₀ H * 2 ^ H * (W H * J H) := Nat.mul_le_mul_left _ hWJ_le

theorem loader_fits_eventually {H₀ : ℕ} (f : FirstScale.Fixed H₀) :
    ∃ N : ℕ, ∀ H, N ≤ H →
      let a := VerifierSize.wordSize H
      let cap := Storage.capacity (Q H₀ H) H
      4 ≤ a ∧ cap + cap / a ≤ WordBlock.VM.half a ∧
      WordBlock.Loader.cost a (cap / a) < Q H₀ H * 2 ^ H / 16 := by
  obtain ⟨M₁, hM₁⟩ := LaterScale.eventual f (le_refl 8) (le_refl 1)
  refine ⟨max M₁ 256, ?_⟩
  intro H hH
  dsimp only
  have hr := hM₁ H (by omega)
  have hH256 : 256 ≤ H := by omega
  have h_idx : index H₀ H ≤ H / 2 := by
    have := hr.room
    omega
  have ha_bound : 8 * H ≤ VerifierSize.wordSize H :=
    (PrimeScale.rounded (by omega : 2 ≤ H)).2.1
  have ha4 : 4 ≤ VerifierSize.wordSize H := by omega
  have ha1 : 1 ≤ VerifierSize.wordSize H := by omega
  have hcap_le : Storage.capacity (Q H₀ H) H ≤ 2 ^ (index H₀ H + H) := by
    calc Storage.capacity (Q H₀ H) H
      _ = Q H₀ H * (2 ^ H / H) := rfl
      _ ≤ Q H₀ H * 2 ^ H := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = 2 ^ (index H₀ H + H) := by unfold Q; rw [← Nat.pow_add]
  have h_bank :
      Storage.capacity (Q H₀ H) H + Storage.capacity (Q H₀ H) H / VerifierSize.wordSize H ≤
        WordBlock.VM.half (VerifierSize.wordSize H) := by
    calc Storage.capacity (Q H₀ H) H + Storage.capacity (Q H₀ H) H / VerifierSize.wordSize H
      _ ≤ Storage.capacity (Q H₀ H) H + Storage.capacity (Q H₀ H) H :=
        Nat.add_le_add_left (Nat.div_le_self _ _) _
      _ = 2 * Storage.capacity (Q H₀ H) H := (Nat.two_mul _).symm
      _ ≤ 2 * 2 ^ (index H₀ H + H) := Nat.mul_le_mul_left 2 hcap_le
      _ = 2 ^ (index H₀ H + H + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ (VerifierSize.wordSize H - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = WordBlock.VM.half (VerifierSize.wordSize H) := rfl
  have hcost :
      WordBlock.Loader.cost (VerifierSize.wordSize H)
          (Storage.capacity (Q H₀ H) H / VerifierSize.wordSize H) ≤
        13 * Storage.capacity (Q H₀ H) H + 1 := by
    calc WordBlock.Loader.cost (VerifierSize.wordSize H)
          (Storage.capacity (Q H₀ H) H / VerifierSize.wordSize H)
      _ ≤ 13 * ((Storage.capacity (Q H₀ H) H / VerifierSize.wordSize H) *
            VerifierSize.wordSize H) + 1 :=
        WordBlock.Loader.load_cost ha1 _
      _ ≤ 13 * Storage.capacity (Q H₀ H) H + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 13 (Nat.div_mul_le_self _ _)) 1
  have hq_pos : 1 ≤ 2 ^ H / H :=
    Nat.div_pos (Nat.lt_two_pow_self (n := H)).le (by omega)
  have hcap_pos : 1 ≤ Storage.capacity (Q H₀ H) H :=
    Nat.mul_pos (Nat.two_pow_pos _) hq_pos
  have hq_mul : 256 * (2 ^ H / H) ≤ 2 ^ H :=
    le_trans (Nat.mul_le_mul_right _ hH256) (Nat.mul_div_le (2 ^ H) H)
  have h16 : 16 * (13 * Storage.capacity (Q H₀ H) H + 1) + 16 ≤ Q H₀ H * 2 ^ H := by
    calc 16 * (13 * Storage.capacity (Q H₀ H) H + 1) + 16
      _ ≤ 256 * Storage.capacity (Q H₀ H) H := by omega
      _ = Q H₀ H * (256 * (2 ^ H / H)) := by dsimp [Storage.capacity]; ac_rfl
      _ ≤ Q H₀ H * 2 ^ H := Nat.mul_le_mul_left _ hq_mul
  exact ⟨ha4, h_bank, by omega⟩

end SuperlinearMcsp.JPacking
