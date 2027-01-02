/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMScore

/-!
# Correctness of packed VM score scans
-/

set_option synthInstance.maxSize 512

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Score

open Code Expr Fragment ProgramISA Slices
open scoped Classical

variable {a g k N U : ℕ} {u : ℕ} {bits : WordRead.Bits}
  {ro : Data a} {s t : Data a}

private theorem updateTripleOverwrite {α : Type} [DecidableEq α] {β : Type}
    (f : α → β) (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (v₁ v₂ v₃ w₁ w₂ w₃ : β) :
    Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update f x v₁) y v₂) z v₃) x w₁) y w₂) z w₃ =
      Function.update (Function.update (Function.update f x w₁) y w₂) z w₃ := by
  funext q
  by_cases hqx : q = x
  · subst q
    simp_all
  · by_cases hqy : q = y
    · subst q
      simp_all
    · by_cases hqz : q = z
      · subst q
        simp_all
      · simp_all

private theorem updateTripleRotate {α : Type} [DecidableEq α] {β : Type}
    (f : α → β) (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (vx vy vz : β) :
    Function.update (Function.update (Function.update f x vx) y vy) z vz =
      Function.update (Function.update (Function.update f y vy) z vz) x vx := by
  funext q
  by_cases hqx : q = x
  · subst q
    simp_all
  · by_cases hqy : q = y
    · subst q
      simp_all
    · by_cases hqz : q = z
      · subst q
        simp_all
      · simp_all

theorem scanState_values (base : Data a) (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (remaining : ℕ) (hslots : 16 ≤ localSize a)
    (hg : g < a) (hremaining : remaining ≤ 2 ^ g)
    (hbound : prefixScore term c b (2 ^ g - remaining) < 2 ^ a) :
    Countdown.Value (scanState base term c b remaining) 9 remaining ∧
    Countdown.Value (scanState base term c b remaining) 8 (2 ^ g - remaining) ∧
    ((scanState base term c b remaining) (slot (a := a) 11)).val =
      prefixScore term c b (2 ^ g - remaining) := by
  have h8 : 8 < localSize a := by omega
  have h9 : 9 < localSize a := by omega
  have h11 : 11 < localSize a := by omega
  have hq : 2 ^ g - remaining < 2 ^ a := by
    have hp : 2 ^ g < 2 ^ a := Nat.pow_lt_pow_right (by decide) hg
    exact (Nat.sub_le _ _).trans_lt hp
  have hr : remaining < 2 ^ a := by
    have hp : 2 ^ g < 2 ^ a := Nat.pow_lt_pow_right (by decide) hg
    exact (hremaining.trans_lt hp)
  have hacc : Countdown.Value (Expr.set base 11
      (prefixScore term c b (2 ^ g - remaining))) 11
      (prefixScore term c b (2 ^ g - remaining)) :=
    Countdown.self base 11 hbound
  have hacc8 := Countdown.other (i := 11) (j := 8) hacc (2 ^ g - remaining)
    h11 h8 (by omega)
  have hidx : Countdown.Value (Expr.set (Expr.set base 11
      (prefixScore term c b (2 ^ g - remaining))) 8 (2 ^ g - remaining)) 8
      (2 ^ g - remaining) := Countdown.self _ 8 hq
  have hidx' := Countdown.other (i := 8) (j := 9) hidx remaining h8 h9 (by omega)
  have hrem : Countdown.Value (scanState base term c b remaining) 9 remaining := by
    change Countdown.Value (Expr.set (Expr.set (Expr.set base 11
      (prefixScore term c b (2 ^ g - remaining))) 8 (2 ^ g - remaining)) 9 remaining)
      9 remaining
    exact Countdown.self (Expr.set (Expr.set base 11
      (prefixScore term c b (2 ^ g - remaining))) 8 (2 ^ g - remaining)) 9 hr
  have h11' := Countdown.other (i := 11) (j := 8) hacc (2 ^ g - remaining)
    h11 h8 (by omega)
  have h11'' := Countdown.other (i := 11) (j := 9) h11' remaining h11 h9 (by omega)
  have hval : ((scanState base term c b remaining) (slot (a := a) 11)).val =
      prefixScore term c b (2 ^ g - remaining) := by
    simpa [scanState, Countdown.Value, slot, Expr.temp] using h11''
  exact ⟨hrem,
    by simpa [scanState] using hidx', hval⟩

theorem scanState_step (base : Data a) (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (j : ℕ) (_hj : j < 2 ^ g)
    (hslots : 16 ≤ localSize a) :
    Expr.set (Expr.set (Expr.set (scanState base term c b (j + 1)) 11
      (prefixScore term c b (2 ^ g - j))) 8 (2 ^ g - j)) 9 j =
      scanState base term c b j := by
  have h8 : 8 < localSize a := by omega
  have h9 : 9 < localSize a := by omega
  have h11 : 11 < localSize a := by omega
  have h811 := slot_ne 11 8 h11 h8 (by omega)
  have h911 := slot_ne 11 9 h11 h9 (by omega)
  have h891 := slot_ne 8 9 h8 h9 (by omega)
  unfold scanState Expr.set
  exact updateTripleOverwrite base (slot 11) (slot 8) (slot 9)
    h811 h911 h891 _ _ _ _ _ _

theorem scanState_initial (base : Data a) (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (hslots : 16 ≤ localSize a) :
    scanState base term c b (2 ^ g) = Expr.set (Expr.set (Expr.set base 8 0) 9 (2 ^ g)) 11 0 := by
  have h8 : 8 < localSize a := by omega
  have h9 : 9 < localSize a := by omega
  have h11 : 11 < localSize a := by omega
  have h811 := slot_ne 11 8 h11 h8 (by omega)
  have h911 := slot_ne 11 9 h11 h9 (by omega)
  have h891 := slot_ne 8 9 h8 h9 (by omega)
  have hrotate := updateTripleRotate base (slot 11) (slot 8) (slot 9)
    h811 h911 h891 (wordOfNat a 0) (wordOfNat a 0) (wordOfNat a (2 ^ g))
  simpa [scanState, Expr.set, Nat.sub_self, prefix_zero, slot, Expr.temp] using hrotate

def scanTicks (g : ℕ) (code : Fin k → Bool → Fin N → Expr) (c : Fin k) (b : Bool) : ℕ :=
  20 + 2 ^ g * ((List.ofFn fun j : Fin N => (code c b j).cost).sum + 9 * N + 26)

theorem prefix_lt_total (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (h : Hypotheses a g k N U u bits code term ro)
    (c : Fin k) (b : Bool) (n : ℕ) (hn : n ≤ 2 ^ g) :
    prefixScore term c b n < half a := by
  calc
    prefixScore term c b n ≤ prefixScore term c b (2 ^ g) :=
      prefix_mono term c b hn
    _ = ∑ j : Fin N, ∑ i : Fin (2 ^ g), term c b j i := prefix_total term c b
    _ < half a := h.total_lt c b

theorem rowBody_scan_effect (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (h : Hypotheses a g k N U u bits code term ro)
    (base : Data a) (c : Fin k) (b : Bool) (r : ℕ) (hr : r < 2 ^ g)
    (htape : Tape base u 16 bits) :
    Effect (rowBody code c b) ro (scanState base term c b (r + 1))
      ((List.ofFn fun j : Fin N => (code c b j).cost).sum + 9 * N + 21)
      (scanState base term c b r) 1 := by
  let q := 2 ^ g
  let i : Fin q := ⟨q - (r + 1), by omega⟩
  have hidx : i.val + 1 = q - r := by dsimp [i, q]; omega
  have hprefix : prefixScore term c b (q - r) =
      prefixScore term c b (q - (r + 1)) + rowValue term c b i := by
    calc
      prefixScore term c b (q - r) = prefixScore term c b (i.val + 1) := by rw [hidx]
      _ = prefixScore term c b i.val + rowAt term c b i.val := prefix_succ term c b _
      _ = prefixScore term c b (q - (r + 1)) + rowValue term c b i := by
        rw [show i.val = q - (r + 1) by rfl, rowAt_fin term c b i.val i.isLt]
  have hrowsum : (List.ofFn fun j : Fin N => term c b j i).sum = rowValue term c b i := by
    simp [rowValue, List.sum_ofFn]
  have htot := prefix_lt_total code term h c b (q - r) (by omega)
  have ha : 1 ≤ a := by have := h.group_width; omega
  have hhalf : half a < 2 ^ a := half_lt ha
  have hbound : prefixScore term c b (q - (r + 1)) +
      (List.ofFn fun j : Fin N => term c b j i).sum < 2 ^ a := by
    calc
      _ = prefixScore term c b (q - r) := by rw [hrowsum]; exact hprefix.symm
      _ < half a := htot
      _ < 2 ^ a := hhalf
  have hfacts := scanState_values base term c b (r + 1) h.slots h.group_width
    (by omega) (by
      have ht := prefix_lt_total code term h c b (q - (r + 1)) (by omega)
      exact ht.trans hhalf)
  have htape' := scanState_tape htape h.slots term c b (r + 1)
  have ih : i.val = q - (r + 1) := rfl
  have hraw := rowBody_effect (a := a) ro (scanState base term c b (r + 1)) (g := g)
    code term c b i r
    (prefixScore term c b (q - (r + 1))) h.slots h.group_width h.headroom htape'
    (by simpa [ih] using hfacts.2.1) (by simpa using hfacts.1)
    hfacts.2.2 (fun j => h.cost c b j) (by
      intro j t ht hc
      exact h.gives c b j t ht i (by simpa [ih] using hc)) hbound
  have hstep := scanState_step base term c b r hr h.slots
  rw [hrowsum, ← hprefix, hidx] at hraw
  rw [hstep] at hraw
  exact hraw

theorem tape_update (ht : Tape s u 16 bits) (i : Addr a) (hi : i.val < 16) (v : Word a) :
    Tape (Function.update s i v) u 16 bits := by
  refine ⟨ht.fits, ?_⟩
  intro j hj
  have hf := ht.fits
  have hj' : 16 + j < localSize a := by omega
  have haddr : (wordOfNat (a - 1) (16 + j)).val < localSize a := by
    rw [word_val (hj'.trans_le (localSize_le a))]
    exact hj'
  have hne : wordOfNat (a - 1) (16 + j) ≠ i := by
    intro he
    have hv := congrArg Fin.val he
    rw [word_val (hj'.trans_le (localSize_le a))] at hv
    omega
  rw [Function.update_of_ne hne]
  exact ht.data j hj

private theorem countdown_otherWord (s : Data a) (i j n : ℕ)
    (h : Countdown.Value s i n)
    (_hi : i < localSize a) (_hj : j < localSize a) (hne : slot (a := a) i ≠ slot j)
    (v : Word a) : Countdown.Value (Function.update s (slot j) v) i n := by
  change (Function.update s (slot j) v (slot i)).val = n
  rw [Function.update_of_ne hne]
  change (s (wordOfNat (a - 1) i)).val = n at h
  exact h

theorem scanState_preserves12 (base : Data a)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ) (c : Fin k) (b : Bool)
    (r value : ℕ) (hslots : 16 ≤ localSize a) (hbase : Countdown.Value base 12 value) :
    Countdown.Value (scanState base term c b r) 12 value := by
  have h8 : 8 < localSize a := by omega
  have h9 : 9 < localSize a := by omega
  have h11 : 11 < localSize a := by omega
  have h12 : 12 < localSize a := by omega
  have h₁ := Countdown.other (i := 12) (j := 11) hbase
    (prefixScore term c b (2 ^ g - r)) h12 h11 (by omega)
  have h₂ := Countdown.other (i := 12) (j := 8) h₁
    (2 ^ g - r) h12 h8 (by omega)
  exact Countdown.other (i := 12) (j := 9) h₂ r h12 h9 (by omega)

theorem scanState_preserves10 (base : Data a)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ) (c : Fin k) (b : Bool)
    (r value : ℕ) (hslots : 16 ≤ localSize a) (hbase : Countdown.Value base 10 value) :
    Countdown.Value (scanState base term c b r) 10 value := by
  have h8 : 8 < localSize a := by omega
  have h9 : 9 < localSize a := by omega
  have h10 : 10 < localSize a := by omega
  have h11 : 11 < localSize a := by omega
  have h₁ := Countdown.other (i := 10) (j := 11) hbase
    (prefixScore term c b (2 ^ g - r)) h10 h11 (by omega)
  have h₂ := Countdown.other (i := 10) (j := 8) h₁ (2 ^ g - r) h10 h8 (by omega)
  exact Countdown.other (i := 10) (j := 9) h₂ r h10 h9 (by omega)

theorem scan_effect (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (h : Hypotheses a g k N U u bits code term ro)
    (base : Data a) (c : Fin k) (b : Bool) (htape : Tape base u 16 bits) :
    Effect (scan g code c b) ro base (scanTicks g code c b)
      (scanState base term c b 0) 1 := by
  let q := 2 ^ g
  have hq : q < 2 ^ a := Nat.pow_lt_pow_right (by decide) h.group_width
  have hs := h.slots
  have h8 : 8 < localSize a := by omega
  have h9 : 9 < localSize a := by omega
  have h11 : 11 < localSize a := by omega
  have h1 := setConst_effect (U := U) ro base 8 0 h8 h.headroom (by positivity)
  let s1 := Expr.set base 8 0
  have h2 := setConst_effect (U := U) ro s1 9 q h9 h.headroom hq
  let s2 := Expr.set s1 9 q
  have h3 := setConst_effect (U := U) ro s2 11 0 h11 h.headroom (by positivity)
  let s3 := Expr.set s2 11 0
  have hsetup := h1.prepend h2
  have hsetup' := hsetup.prepend h3
  have hinit : scanState base term c b q = s3 := by
    simpa [s1, s2, s3, q] using scanState_initial base term c b h.slots
  let states : ℕ → Data a := fun r => scanState base term c b r
  have hc : ∀ r ≤ q, Countdown.Value (states r) 9 r := by
    intro r hr
    have hpref := prefix_lt_total code term h c b (q - r) (by omega)
    have ha : 1 ≤ a := by have := h.group_width; omega
    have hbound := hpref.trans (half_lt ha)
    exact (scanState_values base term c b r h.slots h.group_width hr hbound).1
  have hb : ∀ r < q, Effect (rowBody code c b) ro (states (r + 1))
      ((List.ofFn fun j : Fin N => (code c b j).cost).sum + 9 * N + 21)
      (states r) 1 := by
    intro r hr
    exact rowBody_scan_effect code term h base c b r hr htape
  have hhead := h.headroom
  have hf : localSize a + 2 ≤ half a := by omega
  have hloop := Countdown.constant (i := 9) (n := q) h9 hf states (fun _ => 1) hc hb
  dsimp only [states] at hloop
  rw [hinit] at hloop
  have hrun := hsetup'.prepend hloop
  have htime : scanTicks g code c b = 15 + (5 * (q + 1) + q *
      ((List.ofFn fun j : Fin N => (code c b j).cost).sum + 9 * N + 21)) := by
    dsimp [scanTicks, q]
    ring
  rw [htime]
  simpa [scan, q, Countdown.loop] using hrun

def bitVal (b : Bool) : ℕ := if b then 1 else 0

def score (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) : ℕ :=
  ∑ j : Fin N, ∑ i : Fin (2 ^ g), term c b j i

def scoreBit (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ) (c : Fin k) : Bool :=
  decide (score term c false ≤ score term c true)

theorem scanState_score (base : Data a) (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (hslots : 16 ≤ localSize a) (hg : g < a)
    (h : score term c b < 2 ^ a) :
    ((scanState base term c b 0) (slot (a := a) 11)).val = score term c b := by
  have hp : prefixScore term c b (2 ^ g) < 2 ^ a := by
    change (∑ j : Fin N, ∑ i : Fin (2 ^ g), term c b j i) < 2 ^ a at h
    rw [← prefix_total term c b] at h
    simpa using h
  have hp0 : prefixScore term c b (2 ^ g - 0) < 2 ^ a := by simpa using hp
  have hv := (scanState_values base term c b 0 hslots hg (Nat.zero_le _) hp0).2.2
  rw [Nat.sub_zero] at hv
  rw [prefix_total term c b] at hv
  simpa [score] using hv

theorem score_lt_half (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (h : Hypotheses a g k N U u bits code term ro)
    (c : Fin k) (b : Bool) : score term c b < half a := by
  simpa [score] using h.total_lt c b

theorem tape_lessState (ht : Tape s u 16 bits) (hslots : 16 ≤ localSize a) :
    Tape (ltState s (slot 13) (slot 11) (slot 12) (slot 14) (slot 15)) u 16 bits := by
  have hs := hslots
  have ht₁' : (slot (a := a) 14).val < 16 := by rw [slot_val 14 (by omega)]; omega
  have ht₂' : (slot (a := a) 15).val < 16 := by rw [slot_val 15 (by omega)]; omega
  have hd' : (slot (a := a) 13).val < 16 := by rw [slot_val 13 (by omega)]; omega
  have htape₁ := tape_update ht (slot 14) ht₁' (ltDiff (s (slot 11)) (s (slot 12)))
  have htape₂ := tape_update htape₁ (slot 15) ht₂' (wordOfNat a (a - 1))
  have htape₃ := tape_update htape₂ (slot 13) hd'
    (if (s (slot 11)).val < (s (slot 12)).val then wordOfNat a 1 else 0)
  simpa [ltState] using htape₃

theorem saveLeft_effect (ro s : Data a) (value : ℕ)
    (hslots : 16 ≤ localSize a)
    (hheadroom : localSize a + U + 128 ≤ half a)
    (hvalue : Countdown.Value s 11 value) :
    Effect (saveLeft (a := a)) ro s 8 (Expr.set s 12 value) 1 := by
  have hs := hslots
  have h11 : 11 < localSize a := by omega
  have h12 : 12 < localSize a := by omega
  have hg := Countdown.read ro h11 hvalue
  have hd : Expr.assignDepth (.const 12) (Expr.cell 11) ≤ U + 128 := by
    simp [Expr.assignDepth, Expr.depth, Expr.cell]
  have hf : localSize a + Expr.assignDepth (.const 12) (Expr.cell 11) ≤ half a := by
    calc
      _ ≤ localSize a + (U + 128) := Nat.add_le_add_left hd _
      _ = localSize a + U + 128 := by omega
      _ ≤ half a := hheadroom
  have hw := Expr.write (i := 12) h12 hg hf
  simpa [saveLeft, Expr.assign_size, Expr.cost, Expr.cell] using hw

theorem flip_effect (ro s : Data a) (b : Bool)
    (hslots : 16 ≤ localSize a)
    (hheadroom : localSize a + U + 128 ≤ half a)
    (hbit : Countdown.Value s 13 (bitVal b)) :
    Effect (flipBit (a := a)) ro s 10
      (Expr.set s 13 (bitVal (!b))) 1 := by
  have hs := hslots
  have h13 : 13 < localSize a := by omega
  have hg := Countdown.read ro h13 hbit
  have ha : 1 ≤ a := by
    by_contra hn
    have ha0 : a = 0 := by omega
    subst a
    norm_num [localSize] at hslots
  have hc : Expr.Gives ro s (.const 1) 1 := Expr.Gives.constant ro s
    (Nat.one_lt_two_pow (by omega))
  have hx := hg.exclusive hc
  have hx' : Expr.Gives ro s (Expr.bin .xor (Expr.cell 13) (.const 1)) (bitVal (!b)) := by
    cases b <;> simpa [bitVal, Nat.xor] using hx
  have hd : Expr.assignDepth (.const 13)
      (Expr.bin .xor (Expr.cell 13) (.const 1)) ≤ U + 128 := by
    simp [Expr.assignDepth, Expr.depth, Expr.cell]
  have hf : localSize a + Expr.assignDepth (.const 13)
      (Expr.bin .xor (Expr.cell 13) (.const 1)) ≤ half a := by
    calc
      _ ≤ localSize a + (U + 128) := Nat.add_le_add_left hd _
      _ = localSize a + U + 128 := by omega
      _ ≤ half a := hheadroom
  have hw := Expr.write (i := 13) h13 hx' hf
  simpa [flipBit, Expr.assign_size, Expr.cost, Expr.cell] using hw

theorem pack_effect (ro s : Data a) (c : Fin k) (hk : k < a) (b : Bool) (packed : ℕ)
    (hslots : 16 ≤ localSize a) (hheadroom : localSize a + U + 128 ≤ half a)
    (hpacked : Countdown.Value s 10 packed)
    (hbit : Countdown.Value s 13 (bitVal b))
    (hbound : packed + (bitVal b <<< c.val) < 2 ^ a) :
    Effect (packBit (a := a) c) ro s 15
      (Expr.set s 10 (packed + (bitVal b <<< c.val))) 1 := by
  have hslt := hslots
  have h10 : 10 < localSize a := by omega
  have h13 : 13 < localSize a := by omega
  have hp := Countdown.read ro h10 hpacked
  have hb := Countdown.read ro h13 hbit
  have hc : Expr.Gives ro s (.const c.val) c.val := by
    apply Expr.Gives.constant
    have hca : c.val < a := c.isLt.trans hk
    exact hca.trans Nat.lt_two_pow_self
  have hshiftBound : bitVal b <<< c.val < 2 ^ a := by
    cases b with
    | false => simp [bitVal, Nat.shiftLeft_eq]
    | true =>
      have hca : c.val < a := c.isLt.trans hk
      have hcPow : 2 ^ c.val < 2 ^ a := Nat.pow_lt_pow_right (by decide) hca
      simpa [bitVal, Nat.shiftLeft_eq] using hcPow
  have hs := hb.shl hc hshiftBound
  have hadd := hp.add hs hbound
  have hd : Expr.assignDepth (.const 10)
      (Expr.bin .plus (Expr.cell 10) (.bin .left (Expr.cell 13) (.const c.val))) ≤ U + 128 := by
    simp [Expr.assignDepth, Expr.depth, Expr.cell]
  have hf : localSize a + Expr.assignDepth (.const 10)
      (Expr.bin .plus (Expr.cell 10) (.bin .left (Expr.cell 13) (.const c.val))) ≤ half a := by
    calc
      _ ≤ localSize a + (U + 128) := Nat.add_le_add_left hd _
      _ = localSize a + U + 128 := by omega
      _ ≤ half a := hheadroom
  have hw := Expr.write (i := 10) h10 hadd hf
  simpa [packBit, Expr.assign_size, Expr.cost, Expr.cell] using hw

theorem comparison_run (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (h : Hypotheses a g k N U u bits code term ro)
    (base : Data a) (c : Fin k) (packed : ℕ)
    (htape : Tape base u 16 bits) (hpacked : Countdown.Value base 10 packed)
    (hbound : packed + (bitVal (scoreBit term c) <<< c.val) < 2 ^ a) :
    ∃ out, Effect (comparison g code c) ro base
      (2 ^ g * ((List.ofFn fun j : Fin N => (code c false j).cost).sum +
        (List.ofFn fun j : Fin N => (code c true j).cost).sum + 18 * N + 52) + 81) out 1 ∧
      Tape out u 16 bits ∧
      Countdown.Value out 10 (packed + (bitVal (scoreBit term c) <<< c.val) : ℕ) := by
  let falseScore := score term c false
  let trueScore := score term c true
  let sF := scanState base term c false 0
  let sL := Expr.set sF 12 falseScore
  let sT := scanState sL term c true 0
  let sLess := ltState sT (slot 13) (slot 11) (slot 12) (slot 14) (slot 15)
  let flag := decide (trueScore < falseScore)
  let win := scoreBit term c
  let sFlip := Expr.set sLess 13 (bitVal (!flag))
  let finalPacked := packed + (bitVal win <<< c.val)
  let out := Expr.set sFlip 10 finalPacked
  have ha : 1 ≤ a := by have := h.group_width; omega
  have hslots := h.slots
  have h4 : 4 ≤ a := by
    by_contra hn
    have hlt : a < 4 := by omega
    have hs := h.slots
    interval_cases a <;> norm_num [localSize] at hs
  have hfalse : falseScore < half a := score_lt_half code term h c false
  have htrue : trueScore < half a := score_lt_half code term h c true
  have hfalseWord : falseScore < 2 ^ a := hfalse.trans (half_lt ha)
  have htrueWord : trueScore < 2 ^ a := htrue.trans (half_lt ha)
  have hscanF := scan_effect code term h base c false htape
  have hscanF11 : Countdown.Value sF 11 falseScore := by
    change (sF (slot 11)).val = falseScore
    simpa [sF, falseScore] using scanState_score base term c false h.slots
      h.group_width hfalseWord
  have hscanF10 : Countdown.Value sF 10 packed := by
    exact scanState_preserves10 base term c false 0 packed h.slots hpacked
  have hscanFtape : Tape sF u 16 bits := scanState_tape htape h.slots term c false 0
  have hsave := saveLeft_effect (U := U) ro sF falseScore h.slots h.headroom hscanF11
  have hsave12 : Countdown.Value sL 12 falseScore := by
    simpa [sL] using Countdown.self sF 12 hfalseWord
  have hsave10 : Countdown.Value sL 10 packed := by
    exact Countdown.other (i := 10) (j := 12) hscanF10 falseScore
      (by omega) (by omega) (by omega)
  have hsaveTape : Tape sL u 16 bits := by
    simpa [sL] using tape_set_nat h.slots hscanFtape 12 (by omega) falseScore
  have hscanT := scan_effect code term h sL c true hsaveTape
  have hscanT11 : Countdown.Value sT 11 trueScore := by
    change (sT (slot 11)).val = trueScore
    simpa [sT, trueScore] using scanState_score sL term c true h.slots
      h.group_width htrueWord
  have hscanT12 : Countdown.Value sT 12 falseScore :=
    scanState_preserves12 sL term c true 0 falseScore h.slots hsave12
  have hscanT10 : Countdown.Value sT 10 packed :=
    scanState_preserves10 sL term c true 0 packed h.slots hsave10
  have hscanTtape : Tape sT u 16 bits := scanState_tape hsaveTape h.slots term c true 0
  have htrueVal : (sT (slot 11)).val < half a := by
    have hh : (sT (slot 11)).val = trueScore := by
      simpa [Countdown.Value, slot, Expr.temp] using hscanT11
    rw [hh]
    exact htrue
  have hfalseVal : (sT (slot 12)).val < half a := by
    have hh : (sT (slot 12)).val = falseScore := by
      simpa [Countdown.Value, slot, Expr.temp] using hscanT12
    rw [hh]
    exact hfalse
  have hless := less_effect (a := a) ro sT h4 h.slots htrueVal hfalseVal
  have hlessTape : Tape sLess u 16 bits := by
    simpa [sLess] using tape_lessState hscanTtape h.slots
  have hless10 : Countdown.Value sLess 10 packed := by
    have h10 : 10 < localSize a := by omega
    have h14 : 14 < localSize a := by omega
    have h15 : 15 < localSize a := by omega
    have h13 : 13 < localSize a := by omega
    have h₁ := countdown_otherWord sT 10 14 packed hscanT10 h10 h14
      (slot_ne 10 14 h10 h14 (by omega))
      (ltDiff (sT (slot 11)) (sT (slot 12)))
    have h₂ := countdown_otherWord _ 10 15 packed h₁ h10 h15
      (slot_ne 10 15 h10 h15 (by omega))
      (wordOfNat a (a - 1))
    have h₃ := countdown_otherWord _ 10 13 packed h₂ h10 h13
      (slot_ne 10 13 h10 h13 (by omega))
      (if (sT (slot 11)).val < (sT (slot 12)).val then wordOfNat a 1 else 0)
    simpa [sLess, ltState] using h₃
  have hflagVal : Countdown.Value sLess 13 (bitVal flag) := by
    change (ltState sT (slot 13) (slot 11) (slot 12) (slot 14) (slot 15)
      (slot 13)).val = bitVal flag
    rw [ltState_dst]
    have heq11 : (sT (slot 11)).val = trueScore := by
      simpa [Countdown.Value, slot, Expr.temp] using hscanT11
    have heq12 : (sT (slot 12)).val = falseScore := by
      simpa [Countdown.Value, slot, Expr.temp] using hscanT12
    rw [heq11, heq12]
    by_cases hlt : trueScore < falseScore
    · have hword : (wordOfNat a 1).val = 1 := word_val (by omega)
      simp [flag, bitVal, hlt, hword]
    · simp [flag, bitVal, hlt]
  have hnot : Bool.not flag = win := by
    change Bool.not (decide (score term c true < score term c false)) =
      decide (score term c false ≤ score term c true)
    by_cases hlt : score term c true < score term c false
    · have hle : ¬ score term c false ≤ score term c true := by omega
      simp [hlt, hle]
    · have hle : score term c false ≤ score term c true := by omega
      simp [hlt, hle]
  have hflip := flip_effect (U := U) ro sLess flag h.slots h.headroom hflagVal
  have hbitBound : bitVal (!flag) < 2 ^ a := by
    cases flag with
    | false => simpa [bitVal] using Nat.one_lt_two_pow (Nat.ne_of_gt ha)
    | true => simp [bitVal]
  have htmp : Countdown.Value sFlip 13 (bitVal (!flag)) := by
    simpa [sFlip] using Countdown.self sLess 13 hbitBound
  have hflip13 : Countdown.Value sFlip 13 (bitVal win) := by
    have heq : bitVal (!flag) = bitVal win := by simpa using congrArg bitVal hnot
    rw [heq] at htmp
    exact htmp
  have hflip10 : Countdown.Value sFlip 10 packed := by
    have hs := h.slots
    have h10 : 10 < localSize a := by omega
    have h13 : 13 < localSize a := by omega
    have htmp := Countdown.other (i := 10) (j := 13) hless10 (bitVal (!flag)) h10 h13 (by omega)
    simpa [sFlip] using htmp
  have hflipTape : Tape sFlip u 16 bits := by
    simpa [sFlip] using tape_set_nat h.slots hlessTape 13 (by omega) (bitVal (!flag))
  have hpack := pack_effect (U := U) ro sFlip c h.code_width win packed h.slots h.headroom
    hflip10 hflip13 (by simpa [win] using hbound)
  have hpackTape : Tape out u 16 bits := by
    simpa [out] using tape_set_nat h.slots hflipTape 10 (by omega) finalPacked
  have hpack10 : Countdown.Value out 10 finalPacked := by
    simpa [out] using Countdown.self sFlip 10 hbound
  have hidle := idle_effect (a := a) ro out
  have hpackIdle := hpack.append hidle
  have hflipPack := hflip.prepend hpackIdle
  have hlessRest := hless.prepend hflipPack
  have hscanTRest := hscanT.prepend hlessRest
  have hsaveRest := hsave.prepend hscanTRest
  have hwhole := hscanF.prepend hsaveRest
  have htime :
      scanTicks g code c false + (8 + (scanTicks g code c true + (7 + (10 + (15 + 1))))) =
      2 ^ g * ((List.ofFn fun j : Fin N => (code c false j).cost).sum +
        (List.ofFn fun j : Fin N => (code c true j).cost).sum + 18 * N + 52) + 81 := by
    simp [scanTicks]
    ring
  rw [htime] at hwhole
  refine ⟨out, ?_, hpackTape, hpack10⟩
  simpa [comparison, serial, idle] using hwhole

end SuperlinearMcsp.WordBlock.VM.Score

end
