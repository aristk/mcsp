/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowLookupBatch

/-!
# Shallow formulas for arbitrary Boolean lookup tables
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open scoped Classical

def bitsJoin {m s t : ℕ} (h : m + s = t)
    (p : Fin m → Bool) (y : Fin s → Bool) : Fin t → Bool :=
  fun i => Fin.addCases p y (Fin.cast h.symm i)

def bitsPrefix {m s t : ℕ} (h : m + s = t) (v : Fin t → Bool) : Fin m → Bool :=
  fun i => v (Fin.cast h (Fin.castAdd s i))

def bitsSuffix {m s t : ℕ} (h : m + s = t) (v : Fin t → Bool) : Fin s → Bool :=
  fun i => v (Fin.cast h (Fin.natAdd m i))

theorem bitsJoin_split {m s t : ℕ} (h : m + s = t) (v : Fin t → Bool) :
    bitsJoin h (bitsPrefix h v) (bitsSuffix h v) = v := by
  funext i
  let w : Fin (m + s) → Bool := fun j => v (Fin.cast h j)
  change Fin.addCases (fun j => v (Fin.cast h (Fin.castAdd s j)))
      (fun j => v (Fin.cast h (Fin.natAdd m j))) (Fin.cast h.symm i) = v i
  calc
    Fin.addCases (fun j => v (Fin.cast h (Fin.castAdd s j)))
        (fun j => v (Fin.cast h (Fin.natAdd m j))) (Fin.cast h.symm i) =
      w (Fin.cast h.symm i) := Fin.addCases_castAdd_natAdd w _
    _ = v i := by
      dsimp [w]

theorem Ready.lookup {α : Type} {P : (α → Bool) → Prop} {t : ℕ}
    (f : Fin t → α → Bool) (b : (Fin t → Bool) → Bool)
    (ht : 32 ≤ t) (hf : ∀ i, P (f i)) :
    Ready P (fun x ↦ b (fun i ↦ f i x)) (t + 4) := by
  let r := Nat.log2 t
  let s := r - 1
  let n := t - s
  have hr : 5 ≤ r := by
    apply (Nat.le_log2 (by omega : t ≠ 0)).2
    omega
  have hpowLin : 4 * r ≤ 2 ^ r := by
    have haux : ∀ k, 5 ≤ k → 4 * k ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk
        by_cases hk' : 5 ≤ k
        · have hp := ih hk'
          have hfour : 4 ≤ 2 ^ k := by
            calc
              4 ≤ 4 * k := by omega
              _ ≤ 2 ^ k := hp
          rw [Nat.pow_succ]
          nlinarith
        · have hk4 : k = 4 := by omega
          subst k
          norm_num
    exact haux r hr
  have hpowT : 2 ^ r ≤ t := Nat.log2_self_le (by omega)
  have hfourR : 4 * r ≤ t := hpowLin.trans hpowT
  have hs : 1 ≤ s := by dsimp [s]; omega
  have h2s : 2 * s ≤ t / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    dsimp [s]
    omega
  have hsPow : s + 1 = r := by dsimp [s]; omega
  have hqT : 2 * 2 ^ s ≤ t := by
    calc
      2 * 2 ^ s = 2 ^ s * 2 := by omega
      _ = 2 ^ (s + 1) := by rw [Nat.pow_succ]
      _ = 2 ^ r := by rw [hsPow]
      _ ≤ t := hpowT
  have hqAndS : 2 ^ s + 2 * s ≤ t := by omega
  have hns : s ≤ n := by dsimp [n]; omega
  have htotal : n + s = t := by dsimp [n]; omega
  let hsplit : n + s = t := htotal
  let preDepth := r + 1
  let suffixDepth := Nat.log2 s + 1
  let batchDepth := t - 2 * s + 1
  have hpreCard : n ≤ 2 ^ preDepth := by
    have hlog := Nat.lt_log2_self (n := t)
    dsimp [n, preDepth, r, s]
    omega
  let preBit : Fin n → α → Bool := fun i x => f (Fin.cast hsplit (Fin.castAdd s i)) x
  let suffixBit : Fin s → α → Bool := fun i x => f (Fin.cast hsplit (Fin.natAdd n i)) x
  let preVec : α → Fin n → Bool := fun x i => preBit i x
  let rest : α → Fin s → Bool := fun x i => suffixBit i x
  let Code := (Fin s → Bool) → Bool
  let code : (Fin n → Bool) → Code := fun p y => b (bitsJoin hsplit p y)
  let test : (Fin n → Bool) → α → Bool := fun p x => decide (preVec x = p)
  let suffixFormula : Code → α → Bool := fun g x => g (rest x)
  have htest : ∀ p, Ready P (test p) preDepth := by
    intro p
    apply Ready.eq_bits preBit p
    · dsimp [preDepth, r, s]
      omega
    · exact hpreCard
    · exact fun i => hf (Fin.cast hsplit (Fin.castAdd s i))
  have hsuffix : ∀ g : Code, Ready P (suffixFormula g) (suffixDepth + s) := by
    intro g
    let Good := {y : Fin s → Bool // g y = true}
    let eqTest : Good → α → Bool := fun y x => decide (rest x = y.1)
    have hgood : Fintype.card Good ≤ 2 ^ s := by
      calc
        Fintype.card Good ≤ Fintype.card (Fin s → Bool) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        _ = 2 ^ s := by simp
    have heq : ∀ y : Good, Ready P (eqTest y) suffixDepth := by
      intro y
      dsimp [eqTest, suffixDepth]
      apply Ready.eq_bits suffixBit y.1
      · omega
      · have := Nat.lt_log2_self (n := s)
        dsimp [s] at this ⊢
        omega
      · exact fun i => hf (Fin.cast hsplit (Fin.natAdd n i))
    have htree := Ready.any_of_card eqTest hgood heq
    apply Ready.congr htree
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [eqTest, suffixFormula, decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy⟩
      have heq' : rest x = y.1 := by simpa using hy
      rw [heq']
      exact y.2
    · intro hg
      exact ⟨⟨rest x, hg⟩, by simp⟩
  have hbatchCard : Fintype.card (LookupBatches code (2 ^ s)) ≤ 2 ^ batchDepth := by
    have hdiv : 2 ^ n / 2 ^ s ≤ 2 ^ (n - s) := by
      apply (Nat.div_le_iff_le_mul (Nat.two_pow_pos s)).2
      have hmul : 2 ^ n = 2 ^ (n - s) * 2 ^ s := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hmul]
      have hq : 1 ≤ 2 ^ s := by have := Nat.two_pow_pos s; omega
      omega
    have hcode : Fintype.card Code = 2 ^ (2 ^ s) := by simp [Code]
    have hbase : n - s = t - 2 * s := by dsimp [n]; omega
    have hdiv' : 2 ^ n / 2 ^ s ≤ 2 ^ (t - 2 * s) := by
      calc
        2 ^ n / 2 ^ s ≤ 2 ^ (n - s) := hdiv
        _ = 2 ^ (t - 2 * s) := by rw [hbase]
    have hcodes : 2 ^ (2 ^ s) ≤ 2 ^ (t - 2 * s) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc
      Fintype.card (LookupBatches code (2 ^ s)) ≤
          Fintype.card (Fin n → Bool) / 2 ^ s + Fintype.card Code :=
            lookupBatch_card_le code (Nat.two_pow_pos s)
      _ = 2 ^ n / 2 ^ s + 2 ^ (2 ^ s) := by simp [Code]
      _ ≤ 2 ^ (t - 2 * s) + 2 ^ (t - 2 * s) := Nat.add_le_add hdiv' hcodes
      _ = 2 ^ batchDepth := by
            dsimp [batchDepth]
            rw [Nat.pow_succ]
            omega
  have hformula := Ready.batch_or test code suffixFormula hbatchCard htest hsuffix
  have hslogR : Nat.log2 s ≤ r := by
    have hlogS : Nat.log2 s ≤ s := Nat.log2_le_self s
    exact hlogS.trans (by omega)
  have hdepth : max (preDepth + s) (suffixDepth + s) + 1 + batchDepth = t + 4 := by
    have hleft : suffixDepth + s ≤ preDepth + s := by
      dsimp [suffixDepth, preDepth]
      omega
    rw [max_eq_left hleft]
    dsimp [preDepth, batchDepth, r, s]
    omega
  have hformula' : Ready P
      (fun x ↦ decide (∃ p, test p x = true ∧ suffixFormula (code p) x = true)) (t + 4) :=
    hdepth ▸ hformula
  apply Ready.congr hformula'
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [test, suffixFormula, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, hs⟩
    have hp' : bitsPrefix hsplit (fun i => f i x) = p := by
      have hpre : bitsPrefix hsplit (fun i => f i x) = preVec x := rfl
      exact hpre.trans hp
    have hjoin := bitsJoin_split hsplit (fun i => f i x)
    have hjoin' : bitsJoin hsplit p (rest x) = (fun i => f i x) := by
      have hsuf : bitsSuffix hsplit (fun i => f i x) = rest x := rfl
      rw [hsuf] at hjoin
      rw [← hp']
      exact hjoin
    have hs' : b (bitsJoin hsplit p (rest x)) = true := by
      simpa [suffixFormula, code] using hs
    rw [hjoin'] at hs'
    exact hs'
  · intro hb
    refine ⟨preVec x, ?_⟩
    constructor
    · rfl
    · have hjoin := bitsJoin_split hsplit (fun i => f i x)
      have hjoin' : bitsJoin hsplit (preVec x) (rest x) = (fun i => f i x) := by
        have hpre : bitsPrefix hsplit (fun i => f i x) = preVec x := rfl
        have hsuf : bitsSuffix hsplit (fun i => f i x) = rest x := rfl
        rw [hpre, hsuf] at hjoin
        exact hjoin
      have hval : b (bitsJoin hsplit (preVec x) (rest x)) = true := by
        rw [hjoin']
        exact hb
      simpa [suffixFormula, code] using hval

end SuperlinearMcsp.Shallow

end
