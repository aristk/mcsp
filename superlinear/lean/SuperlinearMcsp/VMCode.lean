/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VMRun

/-!
# Composable bytecode assembler and Hoare-logic combinators over VM.Sem
-/

set_option autoImplicit false

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Code

open WordBlock WordBlock.VM ProgramISA Execution Memory
open scoped Classical

variable {a : ℕ}

abbrev Program (a : ℕ) := List (Line a)

def Installed (ro : Data a) (pc : ℕ) (P : Program a) : Prop :=
  0 < pc ∧ pc + 7 * P.length ≤ half a ∧
    ∀ (i : ℕ) (hi : i < P.length), At ro (wordOfNat a (pc + 7 * i)) (P[i]'hi)

theorem installed_at {ro : Data a} {pc : ℕ} {P : Program a}
    (h : Installed ro pc P) {i : ℕ} (hi : i < P.length) :
    At ro (wordOfNat a (pc + 7 * i)) (P[i]'hi) :=
  h.2.2 i hi

theorem installed_append_left {ro : Data a} {pc : ℕ} {P Q : Program a}
    (h : Installed ro pc (P ++ Q)) : Installed ro pc P := by
  refine ⟨h.1, ?_, ?_⟩
  · have hlen := h.2.1
    rw [List.length_append] at hlen
    omega
  · intro i hi
    have hi' : i < (P ++ Q).length := by
      rw [List.length_append]
      exact Nat.lt_add_right Q.length hi
    have hat := h.2.2 i hi'
    rwa [List.getElem_append_left hi] at hat

theorem installed_append_right {ro : Data a} {pc : ℕ} {P Q : Program a}
    (h : Installed ro pc (P ++ Q)) : Installed ro (pc + 7 * P.length) Q := by
  refine ⟨by have := h.1; omega, ?_, ?_⟩
  · have hlen := h.2.1
    rw [List.length_append, mul_add] at hlen
    omega
  · intro i hi
    have hi' : P.length + i < (P ++ Q).length := by
      rw [List.length_append]
      omega
    have hat := h.2.2 (P.length + i) hi'
    have hidx : pc + 7 * (P.length + i) = pc + 7 * P.length + 7 * i := by omega
    rw [hidx, List.getElem_append_right (Nat.le_add_right P.length i)] at hat
    simpa only [Nat.add_sub_cancel_left] using hat

theorem words_length (P : Program a) : (P.flatMap Line.words).length = 7 * P.length := by
  induction P with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.length_append, Line.length, List.length_cons, ih]
    omega

theorem words_lt (ha : 4 ≤ a) (P : Program a) : ∀ v ∈ P.flatMap Line.words, v < 2 ^ a := by
  intro v hv
  rcases List.mem_flatMap.mp hv with ⟨l, _, hvl⟩
  exact l.fits ha v hvl

private theorem flatMap_words_getElem? (P : Program a) (i : ℕ) (hi : i < P.length)
    (k : ℕ) (hk : k < 7) :
    (P.flatMap Line.words)[7 * i + k]? = (P[i]'hi).words[k]? := by
  induction P generalizing i with
  | nil => contradiction
  | cons l ls ih =>
    rcases i with _ | i'
    · simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [Line.length]; exact hk)]
    · simp only [List.length_cons] at hi
      have hi'' : i' < ls.length := by omega
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [Line.length]; omega), Line.length,
        show 7 * (i' + 1) + k - 7 = 7 * i' + k by omega]
      exact ih i' hi''

theorem installed_of_words (ha : 4 ≤ a) {ro : Data a} {pc : ℕ} {P : Program a}
    (hpc : 0 < pc) (hfit : pc + 7 * P.length ≤ half a)
    (hro : ∀ j (hj : j < (P.flatMap Line.words).length),
      ro (wordOfNat (a - 1) (pc + j)) = wordOfNat a ((P.flatMap Line.words)[j]'hj)) :
    Installed ro pc P := by
  refine ⟨hpc, hfit, ?_⟩
  intro i hi
  have h_half_lt : half a < 2 ^ a := half_lt (by omega)
  have h_pci_lt : pc + 7 * i < 2 ^ a := by omega
  have h_pci_val : (wordOfNat a (pc + 7 * i)).val = pc + 7 * i := word_val h_pci_lt
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have hv := congrArg Fin.val hzero
    rw [h_pci_val] at hv
    change pc + 7 * i = 0 at hv
    omega
  · rw [h_pci_val]
    omega
  · intro j v hj
    have hj_lt : j < 7 := by
      by_contra hge
      have hnone : (P[i]'hi).words[j]? = none :=
        List.getElem?_eq_none (by rw [Line.length]; omega)
      rw [hnone] at hj
      cases hj
    have h_len : (P.flatMap Line.words).length = 7 * P.length := words_length P
    have h_j_lt : 7 * i + j < (P.flatMap Line.words).length := by
      rw [h_len]
      omega
    have h_val := hro (7 * i + j) h_j_lt
    have h_get := flatMap_words_getElem? P i hi j hj_lt
    rw [List.getElem?_eq_getElem h_j_lt] at h_get
    have h_eq : (P.flatMap Line.words)[7 * i + j]'h_j_lt = v :=
      Option.some.inj (h_get.trans hj)
    rw [h_eq] at h_val
    rw [h_pci_val, add_assoc]
    exact h_val

def mkLine (op : Op) (dst x y : Addr a) (imm nxt : Word a) : Line a :=
  ⟨⟨op, dst, x, y, imm⟩, nxt, nxt⟩

def branchLine (cond : Addr a) (zAddr nzAddr : Word a) : Line a :=
  ⟨⟨.nop, 0, cond, 0, 0⟩, zAddr, nzAddr⟩

def rejectLine : Line a := ⟨⟨.reject, 0, 0, 0, 0⟩, 0, 0⟩

def drawLine (dst : Addr a) (nxt : Word a) : Line a :=
  ⟨⟨.draw, dst, 0, 0, 0⟩, nxt, nxt⟩

def immLine (dst : Addr a) (v nxt : Word a) : Line a :=
  mkLine .immediate dst 0 0 v nxt

def binLine (op : Op) (dst x y : Addr a) (nxt : Word a) : Line a :=
  mkLine op dst x y 0 nxt

def loadLine (dst ptr : Addr a) (nxt : Word a) : Line a :=
  mkLine .load dst ptr 0 0 nxt

def peekLine (dst ptr : Addr a) (nxt : Word a) : Line a :=
  mkLine .peek dst ptr 0 0 nxt

def storeLine (ptr val : Addr a) (nxt : Word a) : Line a :=
  mkLine .store 0 ptr val 0 nxt

theorem sem_mkLine {ro : Data a} {pc : Word a} {op : Op} {dst x y : Addr a} {imm nxt : Word a}
    {s : Data a} {T : ℕ} {v : ZMod 2}
    (hi : At ro pc (mkLine op dst x y imm nxt)) (hne1 : op ≠ .reject) (hne2 : op ≠ .draw)
    (hsem : Sem ro ((mkLine op dst x y imm nxt).toAction.update ro s) nxt T v) :
    Sem ro s pc (T + 1) v := by
  have hnext : (mkLine op dst x y imm nxt).next s = nxt := by
    dsimp [Line.next, mkLine]
    split_ifs <;> rfl
  rw [← hnext] at hsem
  exact Sem.det hi hne1 hne2 hsem

theorem sem_branch {ro : Data a} {pc : Word a} {cond : Addr a} {zAddr nzAddr : Word a}
    {s : Data a} {T : ℕ} {v : ZMod 2}
    (hi : At ro pc (branchLine cond zAddr nzAddr))
    (hbranch : if s cond = 0 then Sem ro s zAddr T v else Sem ro s nzAddr T v) :
    Sem ro s pc (T + 1) v := by
  have h1 : (branchLine cond zAddr nzAddr).op ≠ .reject := fun h ↦ by cases h
  have h2 : (branchLine cond zAddr nzAddr).op ≠ .draw := fun h ↦ by cases h
  have hact : (branchLine cond zAddr nzAddr).toAction.update ro s = s := by
    dsimp [branchLine, Action.update]
  refine Sem.det hi h1 h2 ?_
  rw [hact]
  dsimp [branchLine, Line.next]
  by_cases hc : s cond = 0 <;> simp [hc] at hbranch ⊢ <;> exact hbranch

theorem sem_reject {ro : Data a} {pc : Word a} {s : Data a} {T : ℕ} (hi : At ro pc rejectLine) :
    Sem ro s pc (T + 1) 0 :=
  Sem.rej hi rfl

theorem sem_draw {ro : Data a} {pc : Word a} {dst : Addr a} {nxt : Word a}
    {s : Data a} {T : ℕ} {f : Word a → ZMod 2}
    (hi : At ro pc (drawLine dst nxt))
    (hcont : ∀ w : Word a, Sem ro (Function.update s dst w) nxt T (f w)) :
    Sem ro s pc (T + 1) (∑ w : Word a, f w) := by
  have hdraw : (drawLine dst nxt).op = .draw := rfl
  have hnext : (drawLine dst nxt).next s = nxt := by
    dsimp [Line.next, drawLine]
    split_ifs <;> rfl
  have hsem : ∀ w, Sem ro (Function.update s dst w) ((drawLine dst nxt).next s) T (f w) := by
    intro w
    rw [hnext]
    exact hcont w
  exact Sem.draw hi hdraw hsem

def rejectIfZero (pc : ℕ) (cond : Addr a) (nxt : Word a) : Program a :=
  [branchLine cond (wordOfNat a (pc + 7)) nxt, rejectLine]

theorem sem_rejectIfZero {ro : Data a} {pc : ℕ} {cond : Addr a} {nxt : Word a}
    {s : Data a} {T : ℕ} {v : ZMod 2}
    (hinst : Installed ro pc (rejectIfZero pc cond nxt))
    (hzero : s cond = 0 → v = 0)
    (hnonzero : s cond ≠ 0 → Sem ro s nxt T v) :
    Sem ro s (wordOfNat a pc) (T + 2) v := by
  have h0 : At ro (wordOfNat a pc) (branchLine cond (wordOfNat a (pc + 7)) nxt) := by
    simpa [rejectIfZero] using
      installed_at hinst (by simp [rejectIfZero] : 0 < (rejectIfZero pc cond nxt).length)
  have h1 : At ro (wordOfNat a (pc + 7)) rejectLine := by
    simpa [rejectIfZero] using
      installed_at hinst (by simp [rejectIfZero] : 1 < (rejectIfZero pc cond nxt).length)
  refine sem_branch h0 ?_
  split_ifs with h_cond
  · have hv0 := hzero h_cond
    subst hv0
    exact sem_reject h1
  · exact Sem.mono (hnonzero h_cond) (by omega)

def rejectIfNonzero (pc : ℕ) (cond : Addr a) (nxt : Word a) : Program a :=
  [branchLine cond nxt (wordOfNat a (pc + 7)), rejectLine]

theorem sem_rejectIfNonzero {ro : Data a} {pc : ℕ} {cond : Addr a} {nxt : Word a}
    {s : Data a} {T : ℕ} {v : ZMod 2}
    (hinst : Installed ro pc (rejectIfNonzero pc cond nxt))
    (hnonzero : s cond ≠ 0 → v = 0)
    (hzero : s cond = 0 → Sem ro s nxt T v) :
    Sem ro s (wordOfNat a pc) (T + 2) v := by
  have h0 : At ro (wordOfNat a pc) (branchLine cond nxt (wordOfNat a (pc + 7))) := by
    simpa [rejectIfNonzero] using
      installed_at hinst (by simp [rejectIfNonzero] : 0 < (rejectIfNonzero pc cond nxt).length)
  have h1 : At ro (wordOfNat a (pc + 7)) rejectLine := by
    simpa [rejectIfNonzero] using
      installed_at hinst (by simp [rejectIfNonzero] : 1 < (rejectIfNonzero pc cond nxt).length)
  refine sem_branch h0 ?_
  split_ifs with h_cond
  · exact Sem.mono (hzero h_cond) (by omega)
  · have hv0 := hnonzero h_cond
    subst hv0
    exact sem_reject h1

private theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem shift_right_eq_zero_iff {a k : ℕ} (hk : k ≤ a) (w : Word a) :
    shift a .right w (wordOfNat a k) = 0 ↔ w.val < 2 ^ k := by
  have hk_lt : k < 2 ^ a := lt_of_le_of_lt hk (lt_two_pow_self a)
  have hkw : (wordOfNat a k).val = k := word_val hk_lt
  dsimp [shift]
  rw [hkw]
  constructor
  · intro hzero
    by_contra hge
    have hge' : 2 ^ k ≤ w.val := Nat.le_of_not_lt hge
    have hpos : 0 < w.val / 2 ^ k := Nat.div_pos hge' (Nat.two_pow_pos k)
    have hlt : w.val / 2 ^ k < 2 ^ a := lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt
    have hval : (wordOfNat a (w.val / 2 ^ k)).val = w.val / 2 ^ k := word_val hlt
    rw [hzero] at hval
    change 0 = w.val / 2 ^ k at hval
    omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt, word_zero]

private theorem update_overwrite {α β : Type*} [DecidableEq α] (f : α → β) (k : α) (v₁ v₂ : β) :
    Function.update (Function.update f k v₁) k v₂ = Function.update f k v₂ := by
  funext z
  by_cases h : z = k <;> simp [Function.update, h]

private theorem update_swap {α β : Type*} [DecidableEq α] (f : α → β) {k₁ k₂ : α} (hne : k₁ ≠ k₂)
    (v₁ v₂ : β) :
    Function.update (Function.update f k₁ v₁) k₂ v₂ =
      Function.update (Function.update f k₂ v₂) k₁ v₁ := by
  funext z
  by_cases h₁ : z = k₁
  · subst h₁
    simp [Function.update, hne]
  · by_cases h₂ : z = k₂
    · subst h₂
      simp [Function.update, hne.symm]
    · simp [Function.update, h₁, h₂]

def drawBitsProg (pc : ℕ) (dst tmp : Addr a) (k : ℕ) (nxt : Word a) : Program a :=
  [drawLine dst (wordOfNat a (pc + 7)),
   immLine tmp (wordOfNat a k) (wordOfNat a (pc + 14)),
   binLine .shiftR tmp dst tmp (wordOfNat a (pc + 21))] ++ rejectIfNonzero (pc + 21) tmp nxt

theorem sem_drawBits (_ha : 4 ≤ a) {ro : Data a} {pc : ℕ} {dst tmp : Addr a} {k : ℕ}
    {nxt : Word a} (hne : dst ≠ tmp) (hk : k ≤ a)
    (hinst : Installed ro pc (drawBitsProg pc dst tmp k nxt))
    {s : Data a} {f : Fin (2 ^ k) → ZMod 2} {T : ℕ}
    (hcont : ∀ x : Fin (2 ^ k),
      Sem ro (Function.update (Function.update s dst (wordOfNat a x.val)) tmp 0) nxt T (f x)) :
    Sem ro s (wordOfNat a pc) (T + 5) (∑ x : Fin (2 ^ k), f x) := by
  have h0 : At ro (wordOfNat a pc) (drawLine dst (wordOfNat a (pc + 7))) := by
    simpa [drawBitsProg] using
      installed_at hinst (by simp [drawBitsProg, rejectIfNonzero] :
        0 < (drawBitsProg pc dst tmp k nxt).length)
  have h1 : At ro (wordOfNat a (pc + 7))
      (immLine tmp (wordOfNat a k) (wordOfNat a (pc + 14))) := by
    simpa [drawBitsProg] using
      installed_at hinst (by simp [drawBitsProg, rejectIfNonzero] :
        1 < (drawBitsProg pc dst tmp k nxt).length)
  have h2 : At ro (wordOfNat a (pc + 14))
      (binLine .shiftR tmp dst tmp (wordOfNat a (pc + 21))) := by
    have h := installed_at hinst (by simp [drawBitsProg, rejectIfNonzero] :
      2 < (drawBitsProg pc dst tmp k nxt).length)
    rw [show pc + 7 * 2 = pc + 14 by omega] at h
    simpa [drawBitsProg] using h
  have hinst' : Installed ro pc
      ([drawLine dst (wordOfNat a (pc + 7)),
        immLine tmp (wordOfNat a k) (wordOfNat a (pc + 14)),
        binLine .shiftR tmp dst tmp (wordOfNat a (pc + 21))] ++
        rejectIfNonzero (pc + 21) tmp nxt) := hinst
  have hinst_rej : Installed ro (pc + 21) (rejectIfNonzero (pc + 21) tmp nxt) := by
    simpa using installed_append_right hinst'
  let g : Word a → ZMod 2 := fun w ↦
    if w.val < 2 ^ k then f ⟨w.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ else 0
  have h2k_le : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hk
  let ι : Fin (2 ^ k) → Word a := fun x ↦ wordOfNat a x.val
  have hι_inj : ∀ x ∈ (Finset.univ : Finset (Fin (2 ^ k))),
      ∀ y ∈ (Finset.univ : Finset (Fin (2 ^ k))), ι x = ι y → x = y := by
    intro x _ y _ hxy
    have hxv : (ι x).val = x.val := word_val (lt_of_lt_of_le x.isLt h2k_le)
    have hyv : (ι y).val = y.val := word_val (lt_of_lt_of_le y.isLt h2k_le)
    exact Fin.ext (by rw [← hxv, ← hyv, hxy])
  have himg : (Finset.univ : Finset (Fin (2 ^ k))).image ι =
      Finset.univ.filter (fun w : Word a ↦ w.val < 2 ^ k) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      rw [word_val (lt_of_lt_of_le x.isLt h2k_le)]
      exact x.isLt
    · intro hw
      exact ⟨⟨w.val, hw⟩, word_equal w⟩
  have hsum : (∑ w : Word a, g w) = ∑ x : Fin (2 ^ k), f x := by
    have h1_sum : (∑ w : Word a, g w) =
        ∑ w ∈ Finset.univ.filter (fun w : Word a ↦ w.val < 2 ^ k),
          f ⟨w.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ := by
      rw [← Finset.sum_filter]
    rw [h1_sum, ← himg, Finset.sum_image hι_inj]
    refine Finset.sum_congr rfl ?_
    intro x _
    congr 1
    exact Fin.ext (by
      change (wordOfNat a x.val).val % 2 ^ k = x.val
      rw [word_val (lt_of_lt_of_le x.isLt h2k_le), Nat.mod_eq_of_lt x.isLt])
  rw [← hsum, show T + 5 = (T + 4) + 1 by omega]
  refine sem_draw h0 ?_
  intro w
  rw [show T + 4 = (T + 3) + 1 by omega]
  refine sem_mkLine h1 (by decide) (by decide) ?_
  dsimp [immLine, mkLine, Action.update]
  rw [show T + 3 = (T + 2) + 1 by omega]
  refine sem_mkLine h2 (by decide) (by decide) ?_
  dsimp [binLine, mkLine, Action.update]
  simp only [Function.update_of_ne hne, Function.update_self, update_overwrite]
  refine sem_rejectIfNonzero hinst_rej ?_ ?_
  · intro hnz
    simp only [Function.update_self] at hnz
    have hnot : ¬ w.val < 2 ^ k := fun hlt ↦ hnz ((shift_right_eq_zero_iff hk w).mpr hlt)
    simp [g, hnot]
  · intro hz
    have hzw : shift a .right w (wordOfNat a k) = 0 := by
      simpa [Function.update_self] using hz
    have hlt : w.val < 2 ^ k := (shift_right_eq_zero_iff hk w).mp hzw
    let x : Fin (2 ^ k) := ⟨w.val, hlt⟩
    have hgx : g w = f x := by
      simp only [g, hlt, ↓reduceIte]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt hlt)
    have hwx : w = wordOfNat a x.val := (word_equal w).symm
    have hs' : Function.update (Function.update s dst w) tmp (shift a .right w (wordOfNat a k)) =
        Function.update (Function.update s dst (wordOfNat a x.val)) tmp 0 := by
      rw [hzw, ← hwx]
    rw [hgx, hs']
    exact hcont x

private theorem xor_allOnes_eq_sub (a n : ℕ) (hn : n < 2 ^ a) :
    n ^^^ (2 ^ a - 1) = 2 ^ a - 1 - n := by
  induction a generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ a ih =>
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hdiv_pow : (2 ^ (a + 1) - 1) / 2 = 2 ^ a - 1 := by
      rw [pow_succ]
      omega
    have hmod_pow : (2 ^ (a + 1) - 1) % 2 = 1 := by
      rw [pow_succ]
      omega
    have hstep : n ^^^ (2 ^ (a + 1) - 1) = 2 * ((n / 2) ^^^ (2 ^ a - 1)) + (1 - n % 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        have hm : (2 * ((n / 2) ^^^ (2 ^ a - 1)) + (1 - n % 2)) % 2 = 1 - n % 2 := by omega
        rw [Nat.testBit_xor]
        simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, hmod_pow, hm]
        rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h]
      | succ i =>
        have hd : (2 * ((n / 2) ^^^ (2 ^ a - 1)) + (1 - n % 2)) / 2 =
            (n / 2) ^^^ (2 ^ a - 1) := by
          omega
        rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, hdiv_pow, ← Nat.testBit_xor,
          Nat.testBit_succ, hd]
    have hdiv_lt : n / 2 < 2 ^ a := by
      rw [pow_succ] at hn
      omega
    rw [hstep, ih (n / 2) hdiv_lt, pow_succ]
    omega

def ltDiff {a : ℕ} (x y : Word a) : Word a :=
  add a x (add a (bitwise a .xor y (wordOfNat a (2 ^ a - 1))) (wordOfNat a 1))

def ltState {a : ℕ} (s : Data a) (dst x y t1 t2 : Addr a) : Data a :=
  Function.update
    (Function.update (Function.update s t1 (ltDiff (s x) (s y))) t2 (wordOfNat a (a - 1)))
    dst (if (s x).val < (s y).val then wordOfNat a 1 else 0)

@[simp] theorem ltState_dst (s : Data a) (dst x y t1 t2 : Addr a) :
    ltState s dst x y t1 t2 dst = if (s x).val < (s y).val then wordOfNat a 1 else 0 :=
  Function.update_self _ _ _

theorem ltState_ne {s : Data a} {dst x y t1 t2 z : Addr a}
    (hzd : z ≠ dst) (hz1 : z ≠ t1) (hz2 : z ≠ t2) :
    ltState s dst x y t1 t2 z = s z := by
  simp [ltState, Function.update_of_ne, hzd, hz1, hz2]

private theorem lt_shift_eq (ha : 4 ≤ a) {x y : Word a}
    (hx : x.val < half a) (hy : y.val < half a) :
    shift a .right (ltDiff x y) (wordOfNat a (a - 1)) =
      if x.val < y.val then wordOfNat a 1 else 0 := by
  have ha1 : 1 ≤ a := by omega
  have hhalf_eq : half a + half a = 2 ^ a := half_eq ha1
  have hhalf_def : half a = 2 ^ (a - 1) := rfl
  have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
  have h_allOnes_lt : 2 ^ a - 1 < 2 ^ a := by omega
  have h_xor : bitwise a .xor y (wordOfNat a (2 ^ a - 1)) =
      wordOfNat a (2 ^ a - 1 - y.val) := by
    dsimp [bitwise]
    rw [word_val h_allOnes_lt, xor_allOnes_eq_sub a y.val y.isLt]
  have h_neg : add a (bitwise a .xor y (wordOfNat a (2 ^ a - 1))) (wordOfNat a 1) =
      wordOfNat a (2 ^ a - y.val) := by
    rw [h_xor, word_add, show 2 ^ a - 1 - y.val + 1 = 2 ^ a - y.val by have := y.isLt; omega]
  have h_diff : ltDiff x y = wordOfNat a (x.val + (2 ^ a - y.val)) := by
    dsimp [ltDiff]
    rw [h_neg]
    conv_lhs => rw [← word_equal x, word_add]
  have h_amt : (wordOfNat a (a - 1)).val = a - 1 :=
    word_val (lt_of_le_of_lt (Nat.sub_le a 1) (lt_two_pow_self a))
  dsimp [shift]
  rw [h_diff, h_amt]
  split_ifs with hlt
  · have h_bound : half a < x.val + (2 ^ a - y.val) ∧ x.val + (2 ^ a - y.val) < 2 ^ a := by
      omega
    rw [word_val h_bound.2]
    have h1 : 1 ≤ (x.val + (2 ^ a - y.val)) / 2 ^ (a - 1) :=
      Nat.div_pos (by rw [← hhalf_def]; omega) (Nat.two_pow_pos _)
    have h2 : (x.val + (2 ^ a - y.val)) / 2 ^ (a - 1) < 2 := by
      by_contra hge
      have hge2 : 2 ≤ (x.val + (2 ^ a - y.val)) / 2 ^ (a - 1) := Nat.le_of_not_lt hge
      have hmul : 2 * 2 ^ (a - 1) ≤ (x.val + (2 ^ a - y.val)) / 2 ^ (a - 1) * 2 ^ (a - 1) :=
        Nat.mul_le_mul_right _ hge2
      have hle := Nat.div_mul_le_self (x.val + (2 ^ a - y.val)) (2 ^ (a - 1))
      rw [← hhalf_def] at hmul hle
      omega
    have hdiv : (x.val + (2 ^ a - y.val)) / 2 ^ (a - 1) = 1 := by omega
    rw [hdiv]
  · have h_eq : x.val + (2 ^ a - y.val) = (x.val - y.val) + 2 ^ a := by
      have := y.isLt
      omega
    have h_sub_lt : x.val - y.val < half a := by omega
    have h_sub_lt_2a : x.val - y.val < 2 ^ a := by omega
    have h_mod : (wordOfNat a (x.val + (2 ^ a - y.val))).val = x.val - y.val := by
      change (x.val + (2 ^ a - y.val)) % 2 ^ a = x.val - y.val
      rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt h_sub_lt_2a]
    rw [h_mod, Nat.div_eq_of_lt (by rw [← hhalf_def]; exact h_sub_lt), word_zero]

def ltProg (pc : ℕ) (dst x y t1 t2 : Addr a) (nxt : Word a) : Program a :=
  [immLine t1 (wordOfNat a (2 ^ a - 1)) (wordOfNat a (pc + 7)),
   binLine .xor t1 y t1 (wordOfNat a (pc + 14)),
   immLine t2 (wordOfNat a 1) (wordOfNat a (pc + 21)),
   binLine .plus t1 t1 t2 (wordOfNat a (pc + 28)),
   binLine .plus t1 x t1 (wordOfNat a (pc + 35)),
   immLine t2 (wordOfNat a (a - 1)) (wordOfNat a (pc + 42)),
   binLine .shiftR dst t1 t2 nxt]

theorem sem_lt (ha : 4 ≤ a) {ro : Data a} {pc : ℕ} {dst x y t1 t2 : Addr a} {nxt : Word a}
    {s : Data a} (hx : (s x).val < half a) (hy : (s y).val < half a)
    (ht1x : t1 ≠ x) (ht1y : t1 ≠ y) (ht2x : t2 ≠ x) (_ht2y : t2 ≠ y) (ht1t2 : t1 ≠ t2)
    (hinst : Installed ro pc (ltProg pc dst x y t1 t2 nxt)) {T : ℕ} {v : ZMod 2}
    (hcont : Sem ro (ltState s dst x y t1 t2) nxt T v) :
    Sem ro s (wordOfNat a pc) (T + 7) v := by
  have h0 : At ro (wordOfNat a pc)
      (immLine t1 (wordOfNat a (2 ^ a - 1)) (wordOfNat a (pc + 7))) := by
    simpa [ltProg] using installed_at hinst (by simp [ltProg] : 0 < (ltProg pc dst x y t1 t2 nxt).length)
  have h1 : At ro (wordOfNat a (pc + 7))
      (binLine .xor t1 y t1 (wordOfNat a (pc + 14))) := by
    simpa [ltProg] using installed_at hinst (by simp [ltProg] : 1 < (ltProg pc dst x y t1 t2 nxt).length)
  have h2 : At ro (wordOfNat a (pc + 14))
      (immLine t2 (wordOfNat a 1) (wordOfNat a (pc + 21))) := by
    have h := installed_at hinst (by simp [ltProg] : 2 < (ltProg pc dst x y t1 t2 nxt).length)
    rw [show pc + 7 * 2 = pc + 14 by omega] at h
    simpa [ltProg] using h
  have h3 : At ro (wordOfNat a (pc + 21))
      (binLine .plus t1 t1 t2 (wordOfNat a (pc + 28))) := by
    have h := installed_at hinst (by simp [ltProg] : 3 < (ltProg pc dst x y t1 t2 nxt).length)
    rw [show pc + 7 * 3 = pc + 21 by omega] at h
    simpa [ltProg] using h
  have h4 : At ro (wordOfNat a (pc + 28))
      (binLine .plus t1 x t1 (wordOfNat a (pc + 35))) := by
    have h := installed_at hinst (by simp [ltProg] : 4 < (ltProg pc dst x y t1 t2 nxt).length)
    rw [show pc + 7 * 4 = pc + 28 by omega] at h
    simpa [ltProg] using h
  have h5 : At ro (wordOfNat a (pc + 35))
      (immLine t2 (wordOfNat a (a - 1)) (wordOfNat a (pc + 42))) := by
    have h := installed_at hinst (by simp [ltProg] : 5 < (ltProg pc dst x y t1 t2 nxt).length)
    rw [show pc + 7 * 5 = pc + 35 by omega] at h
    simpa [ltProg] using h
  have h6 : At ro (wordOfNat a (pc + 42)) (binLine .shiftR dst t1 t2 nxt) := by
    have h := installed_at hinst (by simp [ltProg] : 6 < (ltProg pc dst x y t1 t2 nxt).length)
    rw [show pc + 7 * 6 = pc + 42 by omega] at h
    simpa [ltProg] using h
  rw [show T + 7 = ((((((T + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
  refine sem_mkLine h0 (by decide) (by decide) ?_
  refine sem_mkLine h1 (by decide) (by decide) ?_
  refine sem_mkLine h2 (by decide) (by decide) ?_
  refine sem_mkLine h3 (by decide) (by decide) ?_
  refine sem_mkLine h4 (by decide) (by decide) ?_
  refine sem_mkLine h5 (by decide) (by decide) ?_
  refine sem_mkLine h6 (by decide) (by decide) ?_
  dsimp [immLine, binLine, mkLine, Action.update]
  simp only [Function.update_self, Function.update_of_ne ht1y.symm,
    Function.update_of_ne ht1t2, Function.update_of_ne ht2x.symm,
    Function.update_of_ne ht1x.symm, update_overwrite]
  rw [update_swap _ ht1t2.symm, update_overwrite, update_overwrite]
  change Sem ro
    (Function.update
      (Function.update (Function.update s t1 (ltDiff (s x) (s y))) t2 (wordOfNat a (a - 1)))
      dst (shift a .right (ltDiff (s x) (s y)) (wordOfNat a (a - 1))))
    nxt T v
  rw [lt_shift_eq ha hx hy]
  exact hcont

theorem sem_countdown {a : ℕ} {ro : Data a} {pc : Word a}
    (Inv : ℕ → Data a → Prop) (stepT : ℕ) (val : ℕ → Data a → ZMod 2)
    (N : ℕ) (baseT : ℕ)
    (hbase : ∀ s, Inv 0 s → Sem ro s pc baseT (val 0 s))
    (hstep : ∀ k < N, ∀ s, Inv (k + 1) s →
      (∀ s', Inv k s' → Sem ro s' pc (k * stepT + baseT) (val k s')) →
      Sem ro s pc ((k + 1) * stepT + baseT) (val (k + 1) s))
    {s : Data a} (h0 : Inv N s) :
    Sem ro s pc (N * stepT + baseT) (val N s) := by
  have main : ∀ m,
      (∀ k < m, ∀ s, Inv (k + 1) s →
        (∀ s', Inv k s' → Sem ro s' pc (k * stepT + baseT) (val k s')) →
        Sem ro s pc ((k + 1) * stepT + baseT) (val (k + 1) s)) →
      ∀ s, Inv m s → Sem ro s pc (m * stepT + baseT) (val m s) := by
    intro m hm s hs
    induction m generalizing s with
    | zero =>
      simpa only [Nat.zero_mul, Nat.zero_add] using hbase s hs
    | succ k ih =>
      exact hm k (Nat.lt_succ_self k) s hs
        (fun s' hs' ↦ ih (fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)) s' hs')
  exact main N hstep s h0

end SuperlinearMcsp.WordBlock.VM.Code
