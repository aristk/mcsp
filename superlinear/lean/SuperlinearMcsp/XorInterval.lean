/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

/-!
# XOR geometry and variable-width stream intervals

An aligned dyadic interval of indices is sent by XOR to another aligned
interval of the same size.  The stream results below track the variable-width
fields attached to those indices, including fields of width zero.
-/

namespace SuperlinearMcsp
namespace XorInterval

def dyadicInterval (base k i : Nat) : Prop :=
  base ≤ i ∧ i < base + 2 ^ k

private theorem div_eq_on_aligned_interval {base k i : Nat}
    (hbase : base % 2 ^ k = 0) (hi : dyadicInterval base k i) :
    i / 2 ^ k = base / 2 ^ k := by
  unfold dyadicInterval at hi
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hremLt : i - base < 2 ^ k := by
    omega
  have hbaseMul : 2 ^ k * (base / 2 ^ k) = base := by
    simpa [hbase] using Nat.div_add_mod base (2 ^ k)
  have hiEq : i = 2 ^ k * (base / 2 ^ k) + (i - base) := by
    calc
      i = base + (i - base) := by omega
      _ = 2 ^ k * (base / 2 ^ k) + (i - base) := by rw [hbaseMul]
  have hdivMod := (Nat.div_mod_unique hp).2
    (show i - base + 2 ^ k * (base / 2 ^ k) = i ∧ i - base < 2 ^ k by omega)
  exact hdivMod.1

private theorem mem_div_bucket {p x q : Nat} (hp : 0 < p) (hdiv : x / p = q) :
    q * p ≤ x ∧ x < q * p + p := by
  have hmod := Nat.mod_lt x hp
  have hdecomp := Nat.div_add_mod x p
  rw [hdiv] at hdecomp
  rw [Nat.mul_comm p q] at hdecomp
  omega

theorem xor_dyadic_interval_forward {base k i mask : Nat}
    (hbase : base % 2 ^ k = 0) (hi : dyadicInterval base k i) :
    dyadicInterval (((base ^^^ mask) / 2 ^ k) * 2 ^ k) k (i ^^^ mask) := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hquot : (i ^^^ mask) / 2 ^ k = (base ^^^ mask) / 2 ^ k := by
    calc
      (i ^^^ mask) / 2 ^ k = i / 2 ^ k ^^^ mask / 2 ^ k := Nat.xor_div_two_pow
      _ = base / 2 ^ k ^^^ mask / 2 ^ k := by rw [div_eq_on_aligned_interval hbase hi]
      _ = (base ^^^ mask) / 2 ^ k := Nat.xor_div_two_pow.symm
  have hmem := mem_div_bucket hp hquot
  exact hmem

theorem xor_dyadic_interval_iff {base k i mask : Nat}
    (hbase : base % 2 ^ k = 0) :
    dyadicInterval base k i ↔
      dyadicInterval (((base ^^^ mask) / 2 ^ k) * 2 ^ k) k (i ^^^ mask) := by
  constructor
  · exact xor_dyadic_interval_forward hbase
  · intro hi
    let targetBase := ((base ^^^ mask) / 2 ^ k) * 2 ^ k
    have htargetBase : targetBase % 2 ^ k = 0 := by
      dsimp [targetBase]
      exact Nat.mul_mod_left _ _
    have htargetDiv : targetBase / 2 ^ k = (base ^^^ mask) / 2 ^ k := by
      dsimp [targetBase]
      rw [Nat.mul_comm, Nat.mul_div_right _ (Nat.two_pow_pos k)]
    have hbackDiv : (targetBase ^^^ mask) / 2 ^ k = base / 2 ^ k := by
      calc
        (targetBase ^^^ mask) / 2 ^ k = targetBase / 2 ^ k ^^^ mask / 2 ^ k :=
          Nat.xor_div_two_pow
        _ = (base ^^^ mask) / 2 ^ k ^^^ mask / 2 ^ k := by rw [htargetDiv]
        _ = (base / 2 ^ k ^^^ mask / 2 ^ k) ^^^ mask / 2 ^ k := by
          rw [Nat.xor_div_two_pow]
        _ = base / 2 ^ k := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hbaseMul : (base / 2 ^ k) * 2 ^ k = base := by
      have h := Nat.div_add_mod base (2 ^ k)
      rw [hbase, Nat.add_zero] at h
      simpa [Nat.mul_comm] using h
    have hback := xor_dyadic_interval_forward (base := targetBase) (k := k)
      (i := i ^^^ mask) (mask := mask) htargetBase hi
    change dyadicInterval (((targetBase ^^^ mask) / 2 ^ k) * 2 ^ k) k
      ((i ^^^ mask) ^^^ mask) at hback
    change dyadicInterval base k i
    simpa [targetBase, hbackDiv, hbaseMul, Nat.xor_assoc] using hback

private theorem div_mod_mul_add {p q r : Nat} (hp : 0 < p) (hr : r < p) :
    (p * q + r) / p = q ∧ (p * q + r) % p = r := by
  exact (Nat.div_mod_unique hp).2 (by omega)

theorem xor_group_index (j t i d e : Nat) (hi : i < 2 ^ j) (he : e < 2 ^ j) :
    (t * 2 ^ j + i) ^^^ (d * 2 ^ j + e) =
      (t ^^^ d) * 2 ^ j + (i ^^^ e) := by
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  have hleft := div_mod_mul_add (p := 2 ^ j) (q := t) (r := i) hp hi
  have hright := div_mod_mul_add (p := 2 ^ j) (q := d) (r := e) hp he
  rw [Nat.mul_comm (2 ^ j) t] at hleft
  rw [Nat.mul_comm (2 ^ j) d] at hright
  have hquot : ((t * 2 ^ j + i) ^^^ (d * 2 ^ j + e)) / 2 ^ j = t ^^^ d := by
    rw [Nat.xor_div_two_pow, hleft.1, hright.1]
  have hrem : ((t * 2 ^ j + i) ^^^ (d * 2 ^ j + e)) % 2 ^ j = i ^^^ e := by
    rw [Nat.xor_mod_two_pow, hleft.2, hright.2]
  have hrepr := (Nat.div_mod_unique hp).1 ⟨hquot, hrem⟩
  calc
    (t * 2 ^ j + i) ^^^ (d * 2 ^ j + e) =
        2 ^ j * (t ^^^ d) + (i ^^^ e) := by omega
    _ = (t ^^^ d) * 2 ^ j + (i ^^^ e) := by rw [Nat.mul_comm]

private theorem nodup_map_of_injective {α β : Type} (f : α → β) (hf : Function.Injective f) :
    ∀ values : List α, values.Nodup → (values.map f).Nodup
  | [], _ => by simp
  | value :: values, hvalues => by
      simp only [List.nodup_cons] at hvalues ⊢
      constructor
      · intro other hmem hEq
        apply hvalues.1
        obtain ⟨source, hsource, hsourceEq⟩ := List.mem_map.1 hmem
        have hsourceVal : source = value := hf (hsourceEq.trans hEq.symm)
        exact hsourceVal ▸ hsource
      · exact nodup_map_of_injective f hf values hvalues.2

theorem xor_dyadic_range_perm (base k mask : Nat) (hbase : base % 2 ^ k = 0) :
    List.Perm ((List.range' base (2 ^ k)).map (fun i ↦ i ^^^ mask))
      (List.range' (((base ^^^ mask) / 2 ^ k) * 2 ^ k) (2 ^ k)) := by
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_of_injective (fun i : Nat ↦ i ^^^ mask) (by
      intro a b hab
      have h := congrArg (fun x ↦ x ^^^ mask) hab
      simpa [Nat.xor_assoc] using h)
      (List.range' base (2 ^ k)) (List.nodup_range' (s := base) (n := 2 ^ k)))
    (List.nodup_range' (s := ((base ^^^ mask) / 2 ^ k) * 2 ^ k) (n := 2 ^ k))).2
  intro value
  constructor
  · intro hvalue
    obtain ⟨i, hi, hvalueEq⟩ := List.mem_map.1 hvalue
    have hiInterval : dyadicInterval base k i := by
      simpa [dyadicInterval] using (List.mem_range'_1.mp hi)
    have hvalueInterval : dyadicInterval (((base ^^^ mask) / 2 ^ k) * 2 ^ k) k value := by
      simpa [dyadicInterval, hvalueEq] using
        xor_dyadic_interval_forward (base := base) (k := k) (i := i) (mask := mask)
          hbase hiInterval
    simpa [dyadicInterval] using hvalueInterval
  · intro hvalue
    have hvalueInterval : dyadicInterval (((base ^^^ mask) / 2 ^ k) * 2 ^ k) k value := by
      simpa [dyadicInterval] using (List.mem_range'_1.mp hvalue)
    have hiInterval : dyadicInterval base k (value ^^^ mask) := by
      have hiff := xor_dyadic_interval_iff (base := base) (k := k) (i := value ^^^ mask)
        (mask := mask) hbase
      have htarget : dyadicInterval (((base ^^^ mask) / 2 ^ k) * 2 ^ k) k
          ((value ^^^ mask) ^^^ mask) := by
        simpa [Nat.xor_assoc] using hvalueInterval
      exact hiff.mpr htarget
    apply List.mem_map.2
    refine ⟨value ^^^ mask, ?_, ?_⟩
    · simpa [dyadicInterval] using hiInterval
    · simp [Nat.xor_assoc]

def streamFrom (fields : Nat → List Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | start, count + 1 => fields start ++ streamFrom fields (start + 1) count

def fieldStream (fields : Nat → List Bool) (count : Nat) : List Bool :=
  streamFrom fields 0 count

def intervalFragment (fields : Nat → List Bool) (base count : Nat) : List Bool :=
  streamFrom fields base count

def fieldWidth (fields : Nat → List Bool) (index : Nat) : Nat :=
  (fields index).length

def widthSum (width : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | start, count + 1 => width start + widthSum width (start + 1) count

theorem streamFrom_eq_range_flatMap (fields : Nat → List Bool) (start count : Nat) :
    streamFrom fields start count = (List.range' start count).flatMap fields := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp [streamFrom, List.range'_succ, ih]

theorem streamFrom_add (fields : Nat → List Bool) (start preCount suffix : Nat) :
    streamFrom fields start (preCount + suffix) =
      streamFrom fields start preCount ++ streamFrom fields (start + preCount) suffix := by
  induction preCount generalizing start with
  | zero => simp [streamFrom]
  | succ preCount ih =>
      simp only [Nat.succ_add, streamFrom, Nat.add_succ]
      rw [ih]
      simp only [Nat.add_zero, Nat.succ_add]
      rw [List.append_assoc]

theorem streamFrom_length (fields : Nat → List Bool) (start count : Nat) :
    (streamFrom fields start count).length = widthSum (fieldWidth fields) start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp [streamFrom, widthSum, fieldWidth, ih]

theorem intervalFragment_length (fields : Nat → List Bool) (base count : Nat) :
    (intervalFragment fields base count).length = widthSum (fieldWidth fields) base count := by
  simpa [intervalFragment] using streamFrom_length fields base count

private theorem take_drop_middle {α : Type} (pre middle suffix : List α) :
    List.take middle.length (List.drop pre.length (pre ++ middle ++ suffix)) = middle := by
  rw [List.append_assoc]
  rw [List.drop_append_of_le_length (by omega)]
  simp only [List.drop_length, List.nil_append]
  rw [List.take_append_of_le_length (by omega)]
  exact List.take_length

theorem fieldStream_interval_decomposition (fields : Nat → List Bool) (total base count : Nat)
    (hbound : base + count ≤ total) :
    fieldStream fields total =
      streamFrom fields 0 base ++ intervalFragment fields base count ++
        streamFrom fields (base + count) (total - (base + count)) := by
  have hrest := Nat.add_sub_of_le hbound
  calc
    fieldStream fields total = streamFrom fields 0 total := rfl
    _ = streamFrom fields 0 (base + count + (total - (base + count))) :=
      congrArg (streamFrom fields 0) hrest.symm
    _ = streamFrom fields 0 (base + count) ++
        streamFrom fields (0 + (base + count)) (total - (base + count)) :=
          streamFrom_add fields 0 (base + count) (total - (base + count))
    _ = (streamFrom fields 0 base ++ intervalFragment fields base count) ++
        streamFrom fields (base + count) (total - (base + count)) := by
          rw [streamFrom_add fields 0 base count]
          simp [intervalFragment]
    _ = streamFrom fields 0 base ++ intervalFragment fields base count ++
        streamFrom fields (base + count) (total - (base + count)) := rfl

theorem intervalFragment_is_contiguous_slice (fields : Nat → List Bool) (total base count : Nat)
    (hbound : base + count ≤ total) :
    List.take (intervalFragment fields base count).length
      ((fieldStream fields total).drop (streamFrom fields 0 base).length) =
        intervalFragment fields base count := by
  rw [fieldStream_interval_decomposition fields total base count hbound]
  exact take_drop_middle (streamFrom fields 0 base) (intervalFragment fields base count)
    (streamFrom fields (base + count) (total - (base + count)))

def readFieldFromInterval (fields : Nat → List Bool) (base count localIndex : Nat) : List Bool :=
  List.take (fields (base + localIndex)).length
    ((intervalFragment fields base count).drop (streamFrom fields base localIndex).length)

theorem readFieldFromInterval_eq (fields : Nat → List Bool) (base count localIndex : Nat)
    (hindex : localIndex < count) :
    readFieldFromInterval fields base count localIndex = fields (base + localIndex) := by
  have hcount : localIndex + (count - localIndex) = count := Nat.add_sub_of_le (Nat.le_of_lt hindex)
  have htailPositive : 0 < count - localIndex := Nat.sub_pos_of_lt hindex
  have htail : streamFrom fields (base + localIndex) (count - localIndex) =
      fields (base + localIndex) ++
        streamFrom fields (base + localIndex + 1) (count - localIndex - 1) := by
    cases hlen : count - localIndex with
    | zero => omega
    | succ rest => simp [streamFrom]
  have hdecomp : intervalFragment fields base count =
      streamFrom fields base localIndex ++ fields (base + localIndex) ++
        streamFrom fields (base + localIndex + 1) (count - localIndex - 1) := by
    calc
      intervalFragment fields base count =
          streamFrom fields base (localIndex + (count - localIndex)) := by
        exact congrArg (streamFrom fields base) hcount.symm
      _ = streamFrom fields base localIndex ++
          streamFrom fields (base + localIndex) (count - localIndex) :=
            streamFrom_add fields base localIndex (count - localIndex)
      _ = streamFrom fields base localIndex ++ fields (base + localIndex) ++
          streamFrom fields (base + localIndex + 1) (count - localIndex - 1) := by
        rw [htail, List.append_assoc]
  rw [readFieldFromInterval, hdecomp]
  exact take_drop_middle (streamFrom fields base localIndex) (fields (base + localIndex))
    (streamFrom fields (base + localIndex + 1) (count - localIndex - 1))

theorem xor_read_field_from_interval (fields : Nat → List Bool) {base k i mask : Nat}
    (hbase : base % 2 ^ k = 0) (hi : dyadicInterval base k i) :
    readFieldFromInterval fields (((base ^^^ mask) / 2 ^ k) * 2 ^ k) (2 ^ k)
      ((i ^^^ mask) - (((base ^^^ mask) / 2 ^ k) * 2 ^ k)) = fields (i ^^^ mask) := by
  let targetBase := ((base ^^^ mask) / 2 ^ k) * 2 ^ k
  have hmapped := xor_dyadic_interval_forward (base := base) (k := k) (i := i)
    (mask := mask) hbase hi
  have hlocal : (i ^^^ mask) - targetBase < 2 ^ k := by
    unfold dyadicInterval at hmapped
    dsimp [targetBase]
    omega
  calc
    readFieldFromInterval fields targetBase (2 ^ k) ((i ^^^ mask) - targetBase) =
        fields (targetBase + ((i ^^^ mask) - targetBase)) :=
          readFieldFromInterval_eq fields targetBase (2 ^ k)
            ((i ^^^ mask) - targetBase) hlocal
    _ = fields (i ^^^ mask) := by
      congr 1
      dsimp [targetBase]
      unfold dyadicInterval at hmapped
      omega
