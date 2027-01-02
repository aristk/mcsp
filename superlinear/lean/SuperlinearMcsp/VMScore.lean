/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMSlices
import SuperlinearMcsp.VMCounter

/-!
# Packed VM comparisons of row scores
-/

set_option synthInstance.maxSize 512

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Score

open Code Expr Fragment ProgramISA Slices
open scoped Classical

variable {a g k N U : ℕ} {u : ℕ} {bits : WordRead.Bits}
  {ro : Data a} {s t : Data a}

/-- Low-bit-first encoding, matching the VM's repeated shift-and-add packer. -/
def encode (b : Fin k → Bool) : ℕ := WordRead.encode (List.ofFn b)

theorem list_encode_lt (bits : WordRead.Bits) :
    WordRead.encode bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [WordRead.encode]
  | cons bit bits ih =>
    rw [WordRead.encode, List.length_cons, pow_succ]
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add] <;> omega

theorem encode_lt (b : Fin k → Bool) : encode b < 2 ^ k := by
  unfold encode
  simpa using list_encode_lt (List.ofFn b)

theorem ofFn_getD (b : Fin k → Bool) (i : Fin k) :
    (List.ofFn b).getD i.val false = b i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

theorem encode_injective : Function.Injective (encode (k := k)) := by
  intro b c h
  funext i
  have hbit := congrArg (fun n : ℕ => n.testBit i.val) h
  rw [encode, encode, WordRead.encode_testBit, ofFn_getD,
    WordRead.encode_testBit, ofFn_getD] at hbit
  exact hbit

def serial : List (Fragment a) → Fragment a
  | [] => Fragment.one ⟨.nop, 0, 0, 0, 0⟩
  | x :: xs => x ;;ᵥ serial xs

theorem serial_size (xs : List (Fragment a)) :
    (serial (a := a) xs).size = (xs.map Fragment.size).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.size + (serial xs).size = x.size + (xs.map Fragment.size).sum + 1
    rw [ih]
    omega

def addTerm (e : Expr) : Fragment a :=
  Expr.assignCode a (.const 11) (.bin .plus (cell 11) e)

theorem addTerm_size (e : Expr) : (addTerm (a := a) e).size = e.cost + 9 := by
  simp [addTerm, Expr.assign_size, Expr.cost, Expr.cell]
  omega

def nextIndex : Fragment a :=
  Expr.assignCode a (.const 8) (.bin .plus (cell 8) (.const 1))

def saveLeft : Fragment a :=
  Expr.assignCode a (.const 12) (cell 11)

def flipBit : Fragment a :=
  Expr.assignCode a (.const 13) (.bin .xor (cell 13) (.const 1))

def packBit (i : Fin k) : Fragment a :=
  Expr.assignCode a (.const 10)
    (.bin .plus (cell 10) (.bin .left (cell 13) (.const i.val)))

def slot (i : ℕ) : Addr a := Expr.temp a i

theorem slot_val (i : ℕ) (hi : i < localSize a) : (slot (a := a) i).val = i :=
  Expr.temp_val (hi.trans_le (localSize_le a))

theorem slot_ne (i j : ℕ) (hi : i < localSize a) (hj : j < localSize a)
    (hne : i ≠ j) : slot (a := a) i ≠ slot j := by
  intro h
  have hv := congrArg Fin.val h
  rw [slot_val i hi, slot_val j hj] at hv
  exact hne hv

theorem depth_le_cost (e : Expr) : e.depth ≤ e.cost := by
  induction e with
  | const _ => simp [Expr.depth, Expr.cost]
  | read p ih => simp only [Expr.depth, Expr.cost]; omega
  | peek p ih => simp only [Expr.depth, Expr.cost]; omega
  | bin op x y ih jh => simp only [Expr.depth, Expr.cost]; omega

theorem tape_agree (ht : Tape s u 16 bits)
    (h : AgreeBelow (localSize a) s t) : Tape t u 16 bits := by
  refine ⟨ht.fits, ?_⟩
  intro i hi
  have hi' : 16 + i < localSize a := by have hf := ht.fits; omega
  have haddr : (wordOfNat (a - 1) (16 + i)).val < localSize a := by
    rw [word_val (hi'.trans_le (localSize_le a))]
    exact hi'
  rw [← h (wordOfNat (a - 1) (16 + i)) haddr, ht.data i hi]

theorem tape_set (ht : Tape s u 16 bits) (m : ℕ) (hm : m < 16) (v : Word a) :
    Tape (Expr.set s m v.val) u 16 bits := by
  refine ⟨ht.fits, ?_⟩
  intro i hi
  have hf := ht.fits
  have hi' : 16 + i < localSize a := by omega
  have hmi : (slot (a := a) m).val = m := slot_val m (by omega)
  have hii : (slot (a := a) (16 + i)).val = 16 + i := slot_val _ hi'
  have hne : slot (a := a) (16 + i) ≠ slot m := by
    intro he
    have hv := congrArg Fin.val he
    rw [hii, hmi] at hv
    omega
  change (Function.update s (slot m) (wordOfNat a v.val)) (slot (16 + i)) = _
  rw [Function.update_of_ne hne]
  change s (wordOfNat (a - 1) (16 + i)) = _
  exact ht.data i hi

theorem tape_set_nat (_hslots : 16 ≤ localSize a) (ht : Tape s u 16 bits)
    (m : ℕ) (hm : m < 16) (n : ℕ) :
    Tape (Expr.set s m n) u 16 bits := by
  refine ⟨ht.fits, ?_⟩
  intro i hi
  have hf := ht.fits
  have hi' : 16 + i < localSize a := by omega
  have hmi : (slot (a := a) m).val = m := slot_val m (by omega)
  have hii : (slot (a := a) (16 + i)).val = 16 + i := slot_val _ hi'
  have hne : slot (a := a) (16 + i) ≠ slot m := by
    intro he
    have hv := congrArg Fin.val he
    rw [hii, hmi] at hv
    omega
  change (Function.update s (slot m) (wordOfNat a n)) (slot (16 + i)) = _
  rw [Function.update_of_ne hne]
  change s (wordOfNat (a - 1) (16 + i)) = _
  exact ht.data i hi

def idle : Fragment a := Fragment.one ⟨.nop, 0, 0, 0, 0⟩

theorem idle_effect (ro s : Data a) : Effect (idle (a := a)) ro s 1 s 1 := by
  intro pc nxt T z r hi hr hc
  have hat : At ro (wordOfNat a pc) (mkLine .nop 0 0 0 0 nxt) := by
    simpa [idle, Fragment.one] using installed_at hi (i := 0) (by simp [idle, Fragment.one])
  have hact : (mkLine .nop 0 0 0 0 nxt).toAction.update ro r = r := by
    simp [Action.update, mkLine]
  simpa [hact, one_mul] using sem_mkLine hat (by decide) (by decide) (hc r hr)

def addExprs : List Expr → Fragment a
  | [] => idle
  | e :: rest => addTerm e ;;ᵥ addExprs rest

def addPairs (xs : List (Expr × ℕ)) : Fragment a := addExprs (xs.map Prod.fst)

theorem addPairs_congr (xs ys : List (Expr × ℕ)) (h : xs.map Prod.fst = ys.map Prod.fst) :
    addPairs (a := a) xs = addPairs ys := congrArg (addExprs (a := a)) h

theorem addExprs_size (es : List Expr) :
    (addExprs (a := a) es).size = (es.map (fun e => e.cost + 9)).sum + 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (addTerm (a := a) e).size + (addExprs es).size = _
    rw [addTerm_size, ih]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem addPairs_size (xs : List (Expr × ℕ)) :
    (addPairs (a := a) xs).size = (xs.map (fun p => p.1.cost + 9)).sum + 1 := by
  rw [addPairs, addExprs_size]
  simp [List.map_map, Function.comp_def]

def pairSum (xs : List (Expr × ℕ)) : ℕ := (xs.map Prod.snd).sum

theorem addTerm_effect (ro s : Data a) (e : Expr) (acc value : ℕ)
    (hslots : 16 ≤ localSize a) (hheadroom : localSize a + U + 128 ≤ half a)
    (hcost : e.cost ≤ U) (hacc : (s (slot (a := a) 11)).val = acc)
    (hvalue : Expr.Gives ro s e value) (hbound : acc + value < 2 ^ a) :
    Effect (addTerm (a := a) e) ro s (e.cost + 9)
      (Expr.set s 11 (acc + value)) 1 := by
  have haccG : Expr.Gives ro s (Expr.cell 11) acc := by
    rw [← hacc]
    exact Expr.at_cell ro s (by omega)
  have hadd := haccG.add hvalue (by omega)
  have hdepth := depth_le_cost e
  have hdepthpos := Expr.depth_pos e
  have hassign : Expr.assignDepth (.const 11)
      (.bin .plus (Expr.cell 11) e) ≤ U + 128 := by
    simp only [Expr.assignDepth, Expr.depth, Expr.cell]
    omega
  have hf : localSize a + Expr.assignDepth (.const 11)
      (.bin .plus (Expr.cell 11) e) ≤ half a := by omega
  have hw := Expr.write (i := 11) (by omega) hadd hf
  have htime : 1 + (Expr.bin .plus (Expr.cell 11) e).cost + 3 = e.cost + 9 := by
    simp only [Expr.cost, Expr.cell]
    omega
  change Effect (Expr.assignCode a (.const 11) (Expr.bin .plus (Expr.cell 11) e))
    ro s (e.cost + 9) (Expr.set s 11 (acc + value)) 1
  rw [← htime]
  exact hw

theorem addPairs_effect (ro s : Data a) (xs : List (Expr × ℕ)) (index acc : ℕ)
    (hslots : 16 ≤ localSize a) (hheadroom : localSize a + U + 128 ≤ half a)
    (htape : Tape s u 16 bits) (hcounter : Countdown.Value s 8 index)
    (hacc : (s (slot (a := a) 11)).val = acc)
    (hcost : ∀ p, p ∈ xs → p.1.cost ≤ U)
    (hvalue : ∀ p, p ∈ xs → ∀ t, Tape t u 16 bits → Countdown.Value t 8 index →
      Expr.Gives ro t p.1 p.2)
    (hbound : acc + pairSum xs < 2 ^ a) :
    Effect (addPairs (a := a) xs) ro s
      ((xs.map (fun p => p.1.cost + 9)).sum + 1)
      (Expr.set s 11 (acc + pairSum xs)) 1 := by
  induction xs generalizing s acc with
  | nil =>
    have hrestore : Expr.set s 11 acc = s := by
      apply Countdown.restore
      simpa [Countdown.Value, slot, Expr.temp] using hacc
    simpa [addPairs, addExprs, pairSum, hrestore] using idle_effect (a := a) ro s
  | cons p xs ih =>
    cases p with
    | mk e value =>
      have hsum : acc + (value + pairSum xs) < 2 ^ a := by
        simpa [pairSum] using hbound
      have haccbound : acc + value < 2 ^ a := by omega
      have hv := hvalue (e, value) (by simp) s htape hcounter
      have hfirst := addTerm_effect (a := a) ro s e acc value hslots hheadroom
        (hcost (e, value) (by simp)) hacc hv haccbound
      let s₁ := Expr.set s 11 (acc + value)
      have htape₁ : Tape s₁ u 16 bits := by
        simpa [s₁, Expr.set, word_val haccbound] using
          tape_set (a := a) htape 11 (by omega) (wordOfNat a (acc + value))
      have hcounter₁ : Countdown.Value s₁ 8 index := by
        exact Countdown.other hcounter (acc + value) (by omega) (by omega) (by omega)
      have hacc₁ : (s₁ (slot 11)).val = acc + value := by
        simpa [s₁, slot, Expr.temp] using Expr.set_self s 11 haccbound
      have hcost₁ : ∀ q, q ∈ xs → q.1.cost ≤ U := by
        intro q hq
        exact hcost q (by simp [hq])
      have hvalue₁ : ∀ q, q ∈ xs → ∀ t, Tape t u 16 bits →
          Countdown.Value t 8 index → Expr.Gives ro t q.1 q.2 := by
        intro q hq t ht hc
        exact hvalue q (by simp [hq]) t ht hc
      have htail := ih s₁ (acc + value) htape₁ hcounter₁ hacc₁ hcost₁ hvalue₁ (by omega)
      have hseq := hfirst.prepend htail
      simpa [addPairs, addExprs, pairSum, s₁, List.map_cons, List.sum_cons,
        Nat.add_assoc, Countdown.overwrite] using hseq

def rowPairs (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (i : Fin (2 ^ g)) : List (Expr × ℕ) :=
  List.ofFn fun j : Fin N => (code c b j, term c b j i)

def rowValue (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (i : Fin (2 ^ g)) : ℕ :=
  ∑ j : Fin N, term c b j i

def rowAt (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (i : ℕ) : ℕ :=
  rowValue term c b ⟨i % (2 ^ g), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def prefixScore (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, rowAt term c b i

theorem prefix_zero (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) : prefixScore term c b 0 = 0 := by simp [prefixScore]

theorem prefix_succ (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (n : ℕ) :
    prefixScore term c b (n + 1) = prefixScore term c b n + rowAt term c b n := by
  simp [prefixScore, Finset.sum_range_succ]

theorem rowAt_fin (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (i : ℕ) (hi : i < 2 ^ g) :
    rowAt term c b i = rowValue term c b ⟨i, hi⟩ := by
  simp [rowAt, Nat.mod_eq_of_lt hi]

theorem prefix_mono (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) {n m : ℕ} (h : n ≤ m) :
    prefixScore term c b n ≤ prefixScore term c b m := by
  unfold prefixScore
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h)
  · intro i hi hnot
    exact Nat.zero_le _

theorem prefix_total (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) :
    prefixScore term c b (2 ^ g) = ∑ j : Fin N, ∑ i : Fin (2 ^ g), term c b j i := by
  unfold prefixScore rowAt rowValue
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm]
  simp [Nat.mod_eq_of_lt]

def scanState (base : Data a) (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (remaining : ℕ) : Data a :=
  Expr.set (Expr.set (Expr.set base 11 (prefixScore term c b (2 ^ g - remaining)))
    8 (2 ^ g - remaining)) 9 remaining

structure Hypotheses (a g k N U u : ℕ) (bits : WordRead.Bits)
    (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ) (ro : Data a) : Prop where
  slots : 16 ≤ localSize a
  group_width : g < a
  code_width : k < a
  headroom : localSize a + U + 128 ≤ half a
  cost : ∀ c b j, (code c b j).cost ≤ U
  gives : ∀ c b j s, Tape s u 16 bits → ∀ i : Fin (2 ^ g),
    Countdown.Value s 8 i.val → Expr.Gives ro s (code c b j) (term c b j i)
  total_lt : ∀ c b, (∑ j : Fin N, ∑ i : Fin (2 ^ g), term c b j i) < half a

theorem setConst_effect (ro s : Data a) (i value : ℕ)
    (hi : i < localSize a) (hheadroom : localSize a + U + 128 ≤ half a)
    (hvalue : value < 2 ^ a) :
    Effect (Expr.assignCode a (.const i) (.const value)) ro s 5
      (Expr.set s i value) 1 := by
  have hg : Expr.Gives ro s (.const value) value := Expr.Gives.constant ro s hvalue
  have hd : Expr.assignDepth (.const i) (.const value) ≤ U + 128 := by
    simp [Expr.assignDepth, Expr.depth]
  have hf : localSize a + Expr.assignDepth (.const i) (.const value) ≤ half a :=
    calc
      _ ≤ localSize a + (U + 128) := Nat.add_le_add_left hd _
      _ = localSize a + U + 128 := by omega
      _ ≤ half a := hheadroom
  have hw := Expr.write (i := i) hi hg hf
  simpa [Expr.cost] using hw

theorem scanState_tape (ht : Tape s u 16 bits)
    (hslots : 16 ≤ localSize a)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (r : ℕ) :
    Tape (scanState (a := a) s term c b r) u 16 bits := by
  unfold scanState
  exact tape_set_nat hslots (tape_set_nat hslots (tape_set_nat hslots ht 11 (by omega) _)
    8 (by omega) _) 9 (by omega) _


def rowBody (code : Fin k → Bool → Fin N → Expr) (c : Fin k) (b : Bool) : Fragment a :=
  (((addPairs (List.ofFn fun j : Fin N => (code c b j, 0))) ;;ᵥ nextIndex) ;;ᵥ
    Countdown.decrement a 9)

theorem rowBody_effect (ro s : Data a) (g : ℕ)
    (code : Fin k → Bool → Fin N → Expr)
    (term : Fin k → Bool → Fin N → Fin (2 ^ g) → ℕ)
    (c : Fin k) (b : Bool) (i : Fin (2 ^ g)) (remaining acc : ℕ)
    (hslots : 16 ≤ localSize a) (hg : g < a)
    (hheadroom : localSize a + U + 128 ≤ half a)
    (htape : Tape s u 16 bits)
    (hindex : Countdown.Value s 8 i.val)
    (hremaining : Countdown.Value s 9 (remaining + 1))
    (hacc : (s (slot (a := a) 11)).val = acc)
    (hcost : ∀ j, (code c b j).cost ≤ U)
    (hvalue : ∀ j t, Tape t u 16 bits → Countdown.Value t 8 i.val →
      Expr.Gives ro t (code c b j) (term c b j i))
    (hbound : acc + (List.ofFn fun j : Fin N => term c b j i).sum < 2 ^ a) :
    Effect (rowBody (a := a) code c b) ro s
      ((List.ofFn fun j : Fin N => (code c b j).cost).sum + 9 * N + 21)
      (Expr.set (Expr.set (Expr.set s 11
          (acc + (List.ofFn fun j : Fin N => term c b j i).sum)) 8 (i.val + 1))
        9 remaining) 1 := by
  let xs := rowPairs (g := g) code term c b i
  have hfst : (List.ofFn fun j : Fin N => (code c b j, 0)).map Prod.fst = xs.map Prod.fst := by
    simp [xs, rowPairs, List.map_ofFn, Function.comp_def]
  have hcode : addPairs (a := a) (List.ofFn fun j : Fin N => (code c b j, 0)) =
      addPairs xs := addPairs_congr _ _ hfst
  have hcost' : ∀ p, p ∈ xs → p.1.cost ≤ U := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (by simpa [xs, rowPairs] using hp)
    exact hcost j
  have hvalue' : ∀ p, p ∈ xs → ∀ t, Tape t u 16 bits →
      Countdown.Value t 8 i.val → Expr.Gives ro t p.1 p.2 := by
    intro p hp t ht hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (by simpa [xs, rowPairs] using hp)
    exact hvalue j t ht hc
  have hsum : pairSum xs = (List.ofFn fun j : Fin N => term c b j i).sum := by
    simp [xs, rowPairs, pairSum, List.map_ofFn, Function.comp_def]
  have hAdd := addPairs_effect (a := a) ro s xs i.val acc hslots hheadroom
    htape hindex hacc hcost' hvalue' (by simpa [hsum] using hbound)
  have hAdd0 : Effect (addPairs (a := a) (List.ofFn fun j : Fin N => (code c b j, 0)))
      ro s ((xs.map (fun p => p.1.cost + 9)).sum + 1)
      (Expr.set s 11 (acc + pairSum xs)) 1 := by
    rw [hcode]
    exact hAdd
  have hincAssign : Expr.assignDepth (.const 8)
      (Expr.bin .plus (Expr.cell 8) (.const 1)) ≤ 128 := by
    simp [Expr.assignDepth, Expr.depth, Expr.cell]
  have hfInc : localSize a + Expr.assignDepth (.const 8)
      (Expr.bin .plus (Expr.cell 8) (.const 1)) ≤ half a := by omega
  have hidx1 : Countdown.Value (Expr.set s 11 (acc + pairSum xs)) 8 i.val := by
    exact Countdown.other hindex (acc + pairSum xs) (by omega) (by omega) (by omega)
  have hidxG : Expr.Gives ro (Expr.set s 11 (acc + pairSum xs)) (Expr.cell 8) i.val :=
    Countdown.read ro (by omega) hidx1
  have hconst : Expr.Gives ro (Expr.set s 11 (acc + pairSum xs)) (.const 1) 1 :=
    Expr.Gives.constant ro _ (Nat.one_lt_two_pow (by
      by_contra hn
      have ha0 : a = 0 := by omega
      subst a
      norm_num [localSize] at hslots))
  have hincG : Expr.Gives ro (Expr.set s 11 (acc + pairSum xs))
      (Expr.bin .plus (Expr.cell 8) (.const 1)) (i.val + 1) := by
    apply hidxG.add hconst
    have := i.isLt
    have hpow : 2 ^ g < 2 ^ a := Nat.pow_lt_pow_right (by decide) hg
    omega
  let s₁ := Expr.set s 11 (acc + pairSum xs)
  have hInc := Expr.write (i := 8) (by omega) hincG hfInc
  let s₂ := Expr.set s₁ 8 (i.val + 1)
  have h9small : 9 < localSize a := by omega
  have h11small : 11 < localSize a := by omega
  have h8small : 8 < localSize a := by omega
  have hremaining₁ : Countdown.Value s₁ 9 (remaining + 1) := by
    exact Countdown.other (i := 9) (j := 11) hremaining (acc + pairSum xs)
      h9small h11small (by omega)
  have hremaining₂ : Countdown.Value s₂ 9 (remaining + 1) := by
    exact Countdown.other (i := 9) (j := 8) hremaining₁ (i.val + 1)
      h9small h8small (by omega)
  have hDec := Countdown.tick ro h9small hremaining₂ (by omega)
  have hseq := hAdd0.seq hInc
  have hseq' := hseq.seq hDec
  have hcostsum : (xs.map (fun p => p.1.cost)).sum =
      (List.ofFn fun j : Fin N => (code c b j).cost).sum := by
    simp [xs, rowPairs, List.map_ofFn, Function.comp_def]
  have hcost9 : (xs.map (fun p => p.1.cost + 9)).sum =
      (xs.map (fun p => p.1.cost)).sum + xs.length * 9 := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hlen : xs.length = N := by simp [xs, rowPairs, List.length_ofFn]
  rw [hcost9, hcostsum, hlen] at hseq'
  simpa [rowBody, hcode, s₁, s₂, hsum, nextIndex,
    Expr.assign_size, Expr.cost, Expr.cell, Nat.add_assoc, Nat.mul_comm] using hseq'

def less (dst x y t₁ t₂ : ℕ) : Fragment a where
  size := 7
  emit pc nxt := ltProg pc (slot (a := a) dst) (slot x) (slot y)
    (slot t₁) (slot t₂) nxt
  size_eq _ _ := rfl

theorem ltState_agree {s t : Data a} (h : AgreeBelow (localSize a) s t)
    {dst x y t₁ t₂ : Addr a}
    (hx : x.val < localSize a) (hy : y.val < localSize a) (h₁₂ : t₁ ≠ t₂) :
    AgreeBelow (localSize a) (ltState s dst x y t₁ t₂) (ltState t dst x y t₁ t₂) := by
  intro z hz
  by_cases hzd : z = dst
  · subst z
    simp only [ltState, Function.update_self]
    rw [h x hx, h y hy]
  · by_cases hz₁ : z = t₁
    · subst z
      simp only [ltState, Function.update_of_ne hzd, Function.update_of_ne h₁₂,
        Function.update_self]
      rw [h x hx, h y hy]
    · by_cases hz₂ : z = t₂
      · subst z
        simp only [ltState, Function.update_of_ne hzd, Function.update_self]
      · simp only [ltState, Function.update_of_ne hzd, Function.update_of_ne hz₁,
          Function.update_of_ne hz₂]
        exact h z hz

theorem less_effect (ro s : Data a) (ha : 4 ≤ a) (hslots : 16 ≤ localSize a)
    (hleft : (s (slot (a := a) 11)).val < half a)
    (hright : (s (slot (a := a) 12)).val < half a) :
    Effect (less (a := a) 13 11 12 14 15) ro s 7
      (ltState s (slot 13) (slot 11) (slot 12) (slot 14) (slot 15)) 1 := by
  intro pc nxt T z r hi hr hc
  have h13 : (slot (a := a) 13).val < localSize a := by rw [slot_val _ (by omega)]; omega
  have h11 : (slot (a := a) 11).val < localSize a := by rw [slot_val _ (by omega)]; omega
  have h12 : (slot (a := a) 12).val < localSize a := by rw [slot_val _ (by omega)]; omega
  have h14 : (slot (a := a) 14).val < localSize a := by rw [slot_val _ (by omega)]; omega
  have h15 : (slot (a := a) 15).val < localSize a := by rw [slot_val _ (by omega)]; omega
  have hr11 := hr (slot 11) h11
  have hr12 := hr (slot 12) h12
  have hleft' : (r (slot 11)).val < half a := by rw [← hr11]; exact hleft
  have hright' : (r (slot 12)).val < half a := by rw [← hr12]; exact hright
  have hne (i j : ℕ) (hi : i < localSize a) (hj : j < localSize a) (hij : i ≠ j) :
      slot (a := a) i ≠ slot j := slot_ne i j hi hj hij
  have hstate : AgreeBelow (localSize a)
      (ltState s (slot 13) (slot 11) (slot 12) (slot 14) (slot 15))
      (ltState r (slot 13) (slot 11) (slot 12) (slot 14) (slot 15)) := by
    apply ltState_agree (s := s) (t := r) (dst := slot 13) (x := slot 11)
      (y := slot 12) (t₁ := slot 14) (t₂ := slot 15) hr h11 h12
    exact hne 14 15 (by omega) (by omega) (by omega)
  have hinst' : Installed ro pc
      (ltProg pc (slot 13) (slot 11) (slot 12) (slot 14) (slot 15) nxt) := by
    simpa [less] using hi
  have hrun := sem_lt (a := a) ha hleft' hright'
    (hne 14 11 (by omega) (by omega) (by omega))
    (hne 14 12 (by omega) (by omega) (by omega))
    (hne 15 11 (by omega) (by omega) (by omega))
    (hne 15 12 (by omega) (by omega) (by omega))
    (hne 14 15 (by omega) (by omega) (by omega)) hinst'
    (hc (ltState r (slot 13) (slot 11) (slot 12) (slot 14) (slot 15)) hstate)
  simpa [less, one_mul] using hrun

def scan (g : ℕ) (code : Fin k → Bool → Fin N → Expr) (c : Fin k) (b : Bool) :
    Fragment a :=
  (((Expr.assignCode a (.const 8) (.const 0) ;;ᵥ
      Expr.assignCode a (.const 9) (.const (2 ^ g))) ;;ᵥ
      Expr.assignCode a (.const 11) (.const 0)) ;;ᵥ
    Countdown.loop 9 (rowBody code c b))

def comparison (g : ℕ) (code : Fin k → Bool → Fin N → Expr) (c : Fin k) : Fragment a :=
  serial [scan g code c false, saveLeft, scan g code c true,
    less 13 11 12 14 15, flipBit, packBit c]

def program (g : ℕ) (code : Fin k → Bool → Fin N → Expr) : Fragment a :=
  Expr.assignCode a (.const 10) (.const 0) ;;ᵥ
    serial (List.ofFn fun c : Fin k => comparison g code c)

/-- Runtime obtained by scanning both padded score rows for every comparison. -/
def programTicks (g : ℕ) (code : Fin k → Bool → Fin N → Expr) : ℕ :=
  6 + ∑ c : Fin k,
    (2 ^ g * ((List.ofFn fun j : Fin N => (code c false j).cost).sum +
      (List.ofFn fun j : Fin N => (code c true j).cost).sum + 18 * N + 52) + 81)


theorem rowBody_size (code : Fin k → Bool → Fin N → Expr)
    (c : Fin k) (b : Bool) :
    (rowBody (a := a) code c b).size =
      (List.ofFn fun j : Fin N => (code c b j).cost).sum + 9 * N + 21 := by
  change (addPairs (List.ofFn fun j : Fin N => (code c b j, 0))).size +
    nextIndex (a := a).size + (Countdown.decrement a 9).size = _
  have hmap : (List.ofFn fun j : Fin N => (code c b j, 0)).map
      (fun p => p.1.cost + 9) = List.ofFn (fun j : Fin N => (code c b j).cost + 9) := by
    rw [List.map_ofFn]
    congr 1
  rw [addPairs_size, hmap]
  simp only [List.sum_ofFn, Finset.sum_add_distrib]
  simp [nextIndex, Expr.assign_size, Expr.cost, Expr.cell, Countdown.dec_size]
  omega

theorem scan_size (g : ℕ) (code : Fin k → Bool → Fin N → Expr)
    (c : Fin k) (b : Bool) :
    (scan (a := a) g code c b).size =
      (List.ofFn fun j : Fin N => (code c b j).cost).sum + 9 * N + 41 := by
  change 5 + 5 + 5 + (Countdown.loop 9 (rowBody code c b)).size = _
  rw [Countdown.size, rowBody_size]
  omega

theorem comparison_size (g : ℕ) (code : Fin k → Bool → Fin N → Expr) (c : Fin k) :
    (comparison (a := a) g code c).size =
      (List.ofFn fun j : Fin N => (code c false j).cost).sum +
        (List.ofFn fun j : Fin N => (code c true j).cost).sum + 18 * N + 123 := by
  change (serial [scan g code c false, saveLeft, scan g code c true,
    less 13 11 12 14 15, flipBit, packBit c]).size = _
  rw [serial_size]
  simp only [List.map_cons, List.map_nil, List.sum_cons]
  rw [scan_size, scan_size]
  simp [saveLeft, flipBit, packBit, less, Expr.assign_size, Expr.cost, Expr.cell]
  omega

theorem program_size (g : ℕ) (code : Fin k → Bool → Fin N → Expr) :
    (program (a := a) g code).size =
      6 + (List.ofFn fun c : Fin k => (comparison (a := a) g code c).size).sum := by
  change (Expr.assignCode a (.const 10) (.const 0)).size +
    (serial (List.ofFn fun c : Fin k => comparison (a := a) g code c)).size = _
  rw [serial_size]
  have hmap : (List.ofFn fun c : Fin k => comparison (a := a) g code c).map
      (Fragment.size (a := a)) = List.ofFn (fun c : Fin k =>
        (comparison (a := a) g code c).size) := by
    rw [List.map_ofFn]
    congr 1
  rw [hmap]
  simp [Expr.assign_size, Expr.cost]
  omega

theorem program_size_congr (g : ℕ) (code code' : Fin k → Bool → Fin N → Expr)
    (hcost : ∀ c b j, (code c b j).cost = (code' c b j).cost) :
    (program (a := a) g code).size = (program (a := a) g code').size := by
  rw [program_size, program_size]
  congr 1
  simp only [List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro c hc
  rw [comparison_size, comparison_size]
  simp [hcost]

end SuperlinearMcsp.WordBlock.VM.Score
