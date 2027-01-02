/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMScore

/-!
# Folding the comparison bits into one table index
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Score

open Code Expr Fragment ProgramISA Slices
open scoped Classical

variable {a g k N U u : ℕ} {bits : WordRead.Bits} {ro s t : Data a}
    {code : Fin k → Bool → Fin N → Expr} {term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ}

def contribution (b : Fin k → Bool) (i : Fin k) := (if b i then 1 else 0 : ℕ) <<< i.val

theorem packed_contributions (b : Fin k → Bool) :
    ∑ i, contribution b i = encode b := by
  induction k with
  | zero => simp [encode, WordRead.encode]
  | succ k ih =>
    rw [Fin.sum_univ_succ,encode,List.ofFn_succ,WordRead.encode]
    have hhead : contribution b 0 = (b 0).toNat := by
      unfold contribution
      cases b 0 <;> simp
    rw [hhead]
    congr 1
    change _ = 2 * encode (fun i : Fin k ↦ b i.succ)
    rw [← ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [contribution,Fin.val_succ,Nat.shiftLeft_eq,pow_succ]
    ring

theorem serial_fold {ι : Type} (xs : List ι) (op : ι → Fragment a) (time delta : ι → ℕ)
    (step : ∀ i r m, Tape r u 16 bits → Countdown.Value r 10 m → m + delta i < 2 ^ a →
      ∃ t, Effect (op i) ro r (time i) t 1 ∧ Tape t u 16 bits ∧ Countdown.Value t 10 (m+delta i))
    (m : ℕ) (ht : Tape s u 16 bits) (hm : Countdown.Value s 10 m)
    (hfit : m + (xs.map delta).sum < 2^a) :
    ∃ t, Effect (serial (xs.map op)) ro s ((xs.map time).sum + 1) t 1 ∧
      Tape t u 16 bits ∧ Countdown.Value t 10 (m+(xs.map delta).sum) := by
  induction xs generalizing s m with
  | nil => exact ⟨_,idle_effect ro s,ht,hm⟩
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons] at hfit ⊢
    obtain ⟨s',hs',ht',hm'⟩ := step i s m ht hm (by omega)
    obtain ⟨t,he,ht'',hm''⟩ := ih _ ht' hm' (by omega)
    rw [Nat.add_assoc] at hm''
    rw [Nat.add_assoc]
    exact ⟨t,hs'.prepend he,ht'',hm''⟩

def ticks (g : ℕ) (code : Fin k → Bool → Fin N → Expr) (c : Fin k) :=
  2 ^ g * ((List.ofFn fun j : Fin N ↦ (code c false j).cost).sum +
    (List.ofFn fun j : Fin N ↦ (code c true j).cost).sum + 18 * N + 52) + 81

theorem program_of_steps (h : Hypotheses a g k N U u bits code term ro) (ht : Tape s u 16 bits)
    (b : Fin k → Bool)
    (step : ∀ i r m, Tape r u 16 bits → Countdown.Value r 10 m → m + contribution b i < 2 ^ a →
      ∃ t, Effect (comparison g code i) ro r (ticks g code i) t 1 ∧
        Tape t u 16 bits ∧ Countdown.Value t 10 (m+contribution b i)) :
    (program g code).Runs ro s (programTicks g code) (fun v ↦
      Tape v u 16 bits ∧ (v (slot 10)).val = encode b) := by
  have hl := h.slots
  have init := setConst_effect ro s 10 0 (by omega) h.headroom (Nat.two_pow_pos _)
  let xs := List.ofFn (fun i : Fin k ↦ i)
  have he {α : Type} (f : Fin k → α) : xs.map f = List.ofFn f := List.map_ofFn
  have he' : (xs.map (contribution b)).sum = encode b := by
    rw [he,List.sum_ofFn,packed_contributions]
  have hw : 0 + (xs.map (contribution b)).sum < 2^a := by
    rw [zero_add,he']
    exact (encode_lt b).trans (Nat.pow_lt_pow_right (by decide) h.code_width)
  obtain ⟨t,hscan,htape,hval⟩ := serial_fold xs _ _ _ step 0
    (tape_set_nat hl ht 10 (by decide) 0) (Countdown.self s 10 (Nat.two_pow_pos _)) hw
  rw [zero_add,he'] at hval
  rw [he,he,List.sum_ofFn] at hscan
  have run : Effect (program g code) ro s (programTicks g code) t 1 := by
    have e : 5 + ((∑ i, ticks g code i) + 1) = programTicks g code := by
      change _ = 6 + ∑ i, ticks g code i
      omega
    rw [← e]
    exact init.prepend hscan
  intro pc nxt n z hi hz
  have hh := run hi (AgreeBelow.refl _ s) (fun v hv ↦ hz v ⟨tape_agree htape hv,by
    rw [← hv (slot 10) (by rw [slot_val _ (by omega)];omega)]
    exact hval⟩)
  rwa [one_mul] at hh

end SuperlinearMcsp.WordBlock.VM.Score
