/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CodeSampling

/-! # The recursive sparse linear code -/

open scoped BigOperators Classical
open Finset

namespace SuperlinearMcsp.CodeEncoder

open SuperlinearMcsp.CodeRecursive
open SuperlinearMcsp.CodeSampling

def castBits {a b : Nat} (h : a = b) (x : Bits a) : Bits b :=
  fun i => x (Fin.cast h.symm i)

lemma castBits_linear {a b : Nat} (h : a = b) (x y : Bits a) :
    castBits h (x + y) = castBits h x + castBits h y := by
  funext i
  rfl

lemma weight_castBits {a b : Nat} (h : a = b) (x : Bits a) :
    weight (castBits h x) = weight x := by
  classical
  let e : Fin b ≃ Fin a := finCongr h.symm
  calc
    weight (castBits h x) =
        ∑ i : Fin b, if x (Fin.cast h.symm i) ≠ 0 then 1 else 0 := rfl
    _ = ∑ i : Fin b, if x (e i) ≠ 0 then 1 else 0 := rfl
    _ = ∑ i : Fin a, if x i ≠ 0 then 1 else 0 :=
      Equiv.sum_comp e (fun i => if x i ≠ 0 then 1 else 0)
    _ = weight x := by simp [weight]

def appendBits {a b : Nat} (x : Bits a) (y : Bits b) : Bits (a + b) :=
  Fin.append x y

lemma appendBits_linear {a b : Nat} (x x' : Bits a) (y y' : Bits b) :
    appendBits (x + x') (y + y') = appendBits x y + appendBits x' y' := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [appendBits, Fin.append]
  | right i => simp [appendBits, Fin.append]

lemma weight_appendBits_left {a b : Nat} (x : Bits a) (y : Bits b) :
    weight x ≤ weight (appendBits x y) := by
  classical
  let f : Fin a → Fin (a + b) := Fin.castAdd b
  have hf : Function.Injective f := Fin.castAdd_injective _ _
  have hsub : (support x).image f ⊆ support (appendBits x y) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hxi : x i ≠ 0 := by simpa [support] using hi
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    change appendBits x y (f i) ≠ 0
    simpa [appendBits, f] using hxi
  calc
    weight x = (support x).card := weight_eq_support_card x
    _ = ((support x).image f).card := (Finset.card_image_of_injective _ hf).symm
    _ ≤ (support (appendBits x y)).card := Finset.card_le_card hsub
    _ = weight (appendBits x y) := (weight_eq_support_card _).symm

lemma weight_appendBits_right {a b : Nat} (x : Bits a) (y : Bits b) :
    weight y ≤ weight (appendBits x y) := by
  classical
  let f : Fin b → Fin (a + b) := Fin.natAdd a
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have hv : a + i.val = a + j.val := by simpa [f] using congrArg Fin.val h
    omega
  have hsub : (support y).image f ⊆ support (appendBits x y) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hyi : y i ≠ 0 := by simpa [support] using hi
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    change appendBits x y (f i) ≠ 0
    simpa [appendBits, f] using hyi
  calc
    weight y = (support y).card := weight_eq_support_card y
    _ = ((support y).image f).card := (Finset.card_image_of_injective _ hf).symm
    _ ≤ (support (appendBits x y)).card := Finset.card_le_card hsub
    _ = weight (appendBits x y) := (weight_eq_support_card _).symm

def append3 {a b c : Nat} (x : Bits a) (y : Bits b) (z : Bits c) : Bits (a + b + c) :=
  appendBits (appendBits x y) z

lemma append3_linear {a b c : Nat} (x x' : Bits a) (y y' : Bits b) (z z' : Bits c) :
    append3 (x + x') (y + y') (z + z') = append3 x y z + append3 x' y' z' := by
  simp only [append3, appendBits_linear]

lemma weight_append3_left {a b c : Nat} (x : Bits a) (y : Bits b) (z : Bits c) :
    weight x ≤ weight (append3 x y z) := by
  exact (weight_appendBits_left x y).trans (weight_appendBits_left (appendBits x y) z)

lemma weight_append3_right {a b c : Nat} (x : Bits a) (y : Bits b) (z : Bits c) :
    weight z ≤ weight (append3 x y z) := by
  exact weight_appendBits_right (appendBits x y) z

lemma weight_pos_of_ne_zero {m : Nat} (x : Bits m) (hx : x ≠ 0) : 0 < weight x := by
  rw [weight_eq_support_card]
  by_contra hpos
  have hcard : (support x).card = 0 := by omega
  have hempty : support x = ∅ := Finset.card_eq_zero.mp hcard
  apply hx
  funext i
  have hi : i ∉ support x := by simp [hempty]
  by_contra hxi
  have hmem : i ∈ support x := by
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hxi
  exact hi hmem

lemma threshold_le_mul {m w : Nat} (h : m / 4096 < w) : m ≤ 4096 * w := by
  have hrem : m % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
  have hdecomp : m % 4096 + m / 4096 * 4096 = m := by
    simpa [Nat.mul_comm] using (Nat.mod_add_div m 4096)
  omega

lemma sc_constant {I O : Type} (v : O → ZMod 2) :
    DenseMcsp.SC (fun _ : I → ZMod 2 => v) 0 := by
  intro n t A k hs ht
  let out : O → Research.B2.Table n := fun o _ => if v o = 0 then false else true
  refine ⟨out, ?_, ?_⟩
  · intro x o
    rcases zmod_two_eq_zero_or_one (v o) with hzero | hone
    · simp [out, hzero, DenseMcsp.val]
    · simp [out, hone, DenseMcsp.val]
  · have hs0 := hs.constant false
    have hs1 := hs0.constant true
    have hsub : Set.range out ∪ A ⊆
        insert (fun _ : Fin n → Bool => true) (insert (fun _ => false) A) := by
      intro y hy
      rcases hy with ⟨o, rfl⟩ | hy
      · by_cases hzero : v o = 0 <;> simp [out, hzero]
      · exact Or.inr (Or.inr hy)
    exact hs1.keep hsub (le_refl _)

lemma sc_appendBits {I : Type} {a b c d : Nat} (h : a + c = b)
    {F : (I → ZMod 2) → Bits a}
    {G : (I → ZMod 2) → Bits c} (hf : DenseMcsp.SC F d)
    (hg : DenseMcsp.SC G 0) :
    DenseMcsp.SC (fun x => castBits h (appendBits (F x) (G x))) d := by
  let idx : Fin (a + c) → Fin a ⊕ Fin c := Fin.addCases Sum.inl Sum.inr
  let σ : Fin b → Fin a ⊕ Fin c := idx ∘ Fin.cast h.symm
  have happ : ∀ (x : I → ZMod 2) (i : Fin (a + c)),
      Sum.elim (F x) (G x) (idx i) = appendBits (F x) (G x) i := by
    intro x i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [idx, appendBits, Fin.append]
    · intro j
      simp [idx, appendBits, Fin.append]
  have heq : (fun x o => Sum.elim (F x) (G x) (σ o)) =
      (fun x => castBits h (appendBits (F x) (G x))) := by
    funext x o
    exact happ x (Fin.cast h.symm o)
  exact DenseMcsp.SC.congr ((hf.pair hg).reindex_out σ) heq

lemma sc_append {I : Type} {a b c d : Nat} {F : (I → ZMod 2) → Bits a}
    {G : (I → ZMod 2) → Bits b} (hf : DenseMcsp.SC F c) (hg : DenseMcsp.SC G d) :
    DenseMcsp.SC (fun x => appendBits (F x) (G x)) (c + d) := by
  let idx : Fin (a + b) → Fin a ⊕ Fin b := Fin.addCases Sum.inl Sum.inr
  have hp := hf.pair hg
  have h := hp.reindex_out idx
  have happ : ∀ (x : I → ZMod 2) (i : Fin (a + b)),
      Sum.elim (F x) (G x) (idx i) = appendBits (F x) (G x) i := by
    intro x i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [idx, appendBits, Fin.append]
    · intro j
      simp [idx, appendBits, Fin.append]
  have heq : (fun x o => Sum.elim (F x) (G x) (idx o)) =
      (fun x => appendBits (F x) (G x)) := by
    funext x o
    exact happ x o
  exact DenseMcsp.SC.congr h heq

def scatterStep {q : Nat} (target : Fin q)
    (x : (Fin q ⊕ PUnit) → ZMod 2) : Fin q → ZMod 2 := fun j =>
  if j = target then x (Sum.inl target) + x (Sum.inr PUnit.unit) else x (Sum.inl j)

lemma scatterStep_sc {q : Nat} (target : Fin q) :
    DenseMcsp.SC (scatterStep target) 1 := by
  classical
  let Other := {j : Fin q // j ≠ target}
  let hOther : DenseMcsp.SC
      (fun x : (Fin q ⊕ PUnit) → ZMod 2 => fun j : Other => x (Sum.inl j.1)) 0 :=
    DenseMcsp.SC.wire (fun j : Other => Sum.inl j.1)
  let scalarIndex : PUnit ⊕ PUnit → Fin q ⊕ PUnit :=
    Sum.elim (fun _ => Sum.inl target) (fun _ => Sum.inr PUnit.unit)
  have hScalar : DenseMcsp.SC
      (fun x : (Fin q ⊕ PUnit) → ZMod 2 => fun _ : PUnit =>
        x (Sum.inl target) + x (Sum.inr PUnit.unit)) 1 := by
    simpa [scalarIndex] using
      (DenseMcsp.SC.xor_layer (I := PUnit)).reindex_in scalarIndex
  have hp := hOther.pair hScalar
  let outIndex : Fin q → Other ⊕ PUnit := fun j =>
    if hj : j = target then Sum.inr PUnit.unit else Sum.inl ⟨j, hj⟩
  have h := hp.reindex_out outIndex
  apply DenseMcsp.SC.congr h
  funext x j
  by_cases hj : j = target
  · subst j
    simp [outIndex, scatterStep]
  · simp [outIndex, scatterStep, hj]

def scatterFin {q n : Nat} (dest : Fin n → Fin q) (x : Fin n → ZMod 2) :
    Fin q → ZMod 2 := fun j => ∑ i : Fin n, if dest i = j then x i else 0

lemma scatterFin_sc {q n : Nat} (dest : Fin n → Fin q) :
    DenseMcsp.SC (scatterFin dest) n := by
  induction n with
  | zero =>
      have hzero : DenseMcsp.SC
          (fun _ : Fin 0 → ZMod 2 => fun _ : Fin q => 0) 0 :=
        sc_constant (fun _ : Fin q => 0)
      apply DenseMcsp.SC.congr hzero
      funext x j
      simp [scatterFin]
  | succ n ih =>
      let destTail : Fin n → Fin q := fun i => dest i.castSucc
      let xTail : (Fin (n + 1) → ZMod 2) → (Fin n → ZMod 2) := fun x i => x i.castSucc
      have htail : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 => scatterFin destTail (xTail x)) n := by
        exact (ih destTail).reindex_in (fun i : Fin n => i.castSucc)
      have hlast : DenseMcsp.SC
          (fun x : Fin (n + 1) → ZMod 2 => fun _ : PUnit => x (Fin.last n)) 0 :=
        DenseMcsp.SC.wire (fun _ : PUnit => Fin.last n)
      have hp := htail.pair hlast
      have hstep := hp.comp (scatterStep_sc (dest (Fin.last n)))
      have heq :
          (fun x => scatterStep (dest (Fin.last n))
            (Sum.elim (scatterFin destTail (xTail x)) (fun _ => x (Fin.last n)))) =
          scatterFin dest := by
        funext x j
        by_cases hj : dest (Fin.last n) = j
        · subst j
          simp [scatterFin, scatterStep, Fin.sum_univ_castSucc, destTail, xTail]
        · have hji : j ≠ dest (Fin.last n) := Ne.symm hj
          simp [scatterFin, scatterStep, Fin.sum_univ_castSucc, destTail, xTail, hj, hji]
      simpa using DenseMcsp.SC.congr hstep heq

noncomputable def scatterBuckets {I J : Type} [Fintype I] (dest : I → J)
    (x : I → ZMod 2) : J → ZMod 2 := fun j =>
  ∑ i : I, if dest i = j then x i else 0

lemma scatterBuckets_sc {I J : Type} [Fintype I] [Fintype J] (dest : I → J) :
    DenseMcsp.SC (scatterBuckets dest) (Fintype.card I) := by
  classical
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let destFin : Fin (Fintype.card I) → Fin (Fintype.card J) :=
    fun i => eJ (dest (eI.symm i))
  have hFin : DenseMcsp.SC
      (fun x : I → ZMod 2 => scatterFin destFin (fun i => x (eI.symm i)))
      (Fintype.card I) := by
    simpa [destFin] using (scatterFin_sc destFin).reindex_in eI.symm
  have hOut := hFin.reindex_out eJ
  have heq :
      (fun x j => scatterFin destFin (fun i => x (eI.symm i)) (eJ j)) = scatterBuckets dest := by
    funext x j
    calc
      scatterFin destFin (fun i => x (eI.symm i)) (eJ j) =
          ∑ i : Fin (Fintype.card I),
            if dest (eI.symm i) = j then x (eI.symm i) else 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [destFin]
      _ = ∑ i : I, if dest i = j then x i else 0 :=
        Equiv.sum_comp eI.symm (fun i => if dest i = j then x i else 0)
      _ = scatterBuckets dest x j := rfl
  exact DenseMcsp.SC.congr hOut heq

lemma sparseMap_sc {m q : Nat}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph m q) :
    DenseMcsp.SC (fun x : Bits m => sparseMap E x) (8 * m) := by
  have h := (scatterBuckets_sc (fun p : Fin m × Fin 8 => E p.1 p.2)).reindex_in
    (fun p : Fin m × Fin 8 => p.1)
  have heq : (fun x : Bits m => scatterBuckets (fun p : Fin m × Fin 8 => E p.1 p.2)
      (fun p => x p.1)) = sparseMap E := by
    funext x j
    simp [scatterBuckets, sparseMap, Fintype.sum_prod_type]
  have h' := DenseMcsp.SC.congr h heq
  simpa [Fintype.card_prod, Nat.mul_comm] using h'

def sampleIndex {m n d : Nat} (s : MatrixSeeds m n d) (r : Fin d) (j : Fin m) :
    Fin n ⊕ PUnit :=
  if (s j r).1 then Sum.inl (s j r).2 else Sum.inr PUnit.unit

def extendSampleInput {n : Nat} (x : Bits n) : (Fin n ⊕ PUnit) → ZMod 2 :=
  Sum.elim x (fun _ => 0)

lemma extendSampleInput_sc {n : Nat} :
    DenseMcsp.SC (extendSampleInput (n := n)) 0 := by
  have hleft : DenseMcsp.SC (fun x : Bits n => fun i : Fin n => x i) 0 :=
    DenseMcsp.SC.wire id
  have hright : DenseMcsp.SC
      (fun _ : Bits n => fun _ : PUnit => (0 : ZMod 2)) 0 :=
    sc_constant (fun _ : PUnit => 0)
  exact hleft.pair hright

lemma sampledProjection_sc {m n d : Nat} (s : MatrixSeeds m n d) (hd : 0 < d) :
    DenseMcsp.SC (sampledProjection s) (d * m) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hterm : ∀ r : Fin d,
      DenseMcsp.SC
        (fun x : Bits n => fun j : Fin m =>
          extendSampleInput x (sampleIndex s r j)) 0 := by
    intro r
    exact (extendSampleInput_sc (n := n)).comp
      (DenseMcsp.SC.wire (sampleIndex s r))
  have hsum : DenseMcsp.SC
      (fun x : Bits n => fun j : Fin m =>
        ∑ r : Fin d, extendSampleInput x (sampleIndex s r j))
      ((Fintype.card (Fin d) - 1) * Fintype.card (Fin m)) := by
    simpa [Fintype.card_fin] using
      (DenseMcsp.SC.sumType (S := Fin d) (O := Fin m) (F := fun r =>
        fun x : Bits n => fun j : Fin m => extendSampleInput x (sampleIndex s r j))
        (c := 0) hterm)
  have heq :
      (fun x : Bits n => fun j : Fin m =>
        ∑ r : Fin d, extendSampleInput x (sampleIndex s r j)) = sampledProjection s := by
    funext x j
    simp only [sampledProjection, sampleRow, extendSampleInput, sampleIndex]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : (s j r).1 <;> simp [sampleTerm, h]
  have hbound : ((Fintype.card (Fin d) - 1) * Fintype.card (Fin m)) ≤ d * m := by
    simp only [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  exact (DenseMcsp.SC.congr hsum heq).mono hbound

lemma append3_sampled_sc {m q d : Nat}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph m q)
    (child : Bits q → Bits (4 * q)) (s : MatrixSeeds m (4 * q) d)
    (c : Nat) (hc : DenseMcsp.SC (fun x : Bits m => child (sparseMap E x)) c)
    (hs : DenseMcsp.SC (sampledProjection s) (d * m)) :
    DenseMcsp.SC
      (fun x : Bits m => append3 x (child (sparseMap E x))
        (sampledProjection s (child (sparseMap E x)))) (c + d * m) := by
  let idxIn : Fin m ⊕ Fin (4 * q) → Fin (m + 4 * q) :=
    Sum.elim (Fin.castAdd (4 * q)) (Fin.natAdd m)
  let splitIn : Fin (m + 4 * q) → Fin m ⊕ Fin (4 * q) :=
    Fin.addCases Sum.inl Sum.inr
  let idxOut : Fin ((m + 4 * q) + m) → (Fin m ⊕ Fin (4 * q)) ⊕ Fin m :=
    Fin.addCases (fun i => Sum.inl (splitIn i)) Sum.inr
  have hs' : DenseMcsp.SC
      (fun x : (Fin m ⊕ Fin (4 * q)) → ZMod 2 =>
        sampledProjection s (fun i => x (Sum.inr i))) (d * m) :=
    hs.reindex_in Sum.inr
  have hp := (DenseMcsp.SC.wire id).pair hs'
  let baseFn : Bits (m + 4 * q) → Bits ((m + 4 * q) + m) :=
    fun z k =>
        Sum.elim (fun i : Fin m ⊕ Fin (4 * q) => z (idxIn i))
          (fun i : Fin m => sampledProjection s (fun j => z (idxIn (Sum.inr j))) i)
          (idxOut k)
  have hbase : DenseMcsp.SC baseFn (d * m) :=
    by simpa [baseFn] using (hp.reindex_in idxIn).reindex_out idxOut
  have hjoin : DenseMcsp.SC
      (fun x : Bits m => appendBits x (child (sparseMap E x))) c :=
    by simpa using sc_append (DenseMcsp.SC.wire id) hc
  have hcomp := hjoin.comp hbase
  have heq :
      (fun x : Bits m => baseFn (appendBits x (child (sparseMap E x)))) =
        (fun x => append3 x (child (sparseMap E x))
          (sampledProjection s (child (sparseMap E x)))) := by
    funext x k
    refine Fin.addCases ?_ ?_ k
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [baseFn, idxOut, splitIn, idxIn, append3, appendBits, Fin.append]
      · intro j
        simp [baseFn, idxOut, splitIn, idxIn, append3, appendBits, Fin.append]
    · intro i
      simp [baseFn, idxOut, splitIn, idxIn, append3, appendBits, Fin.append]
  exact DenseMcsp.SC.congr hcomp heq

theorem exists_power_encoder (t : Nat) :
    ∃ code : Bits (2 ^ t) → Bits (4 * 2 ^ t),
      (∀ x y, code (x + y) = code x + code y) ∧
      (∀ x, x ≠ 0 → 2 ^ t ≤ 4096 * weight (code x)) ∧
      DenseMcsp.SC (fun x : Bits (2 ^ t) => code x) (32784 * 2 ^ t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      by_cases ht : t ≤ 12
      · let m := 2 ^ t
        have hm : m ≤ 4096 := by
          dsimp [m]
          calc
            2 ^ t ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) ht
            _ = 4096 := by norm_num
        have hlen : m + 3 * m = 4 * m := by omega
        let zero : Bits (3 * m) := fun _ => 0
        let code : Bits m → Bits (4 * m) := fun x =>
          castBits hlen (appendBits x zero)
        have hsc : DenseMcsp.SC (fun x : Bits m => code x) 0 := by
          have h := (sc_append (DenseMcsp.SC.wire id)
            (sc_constant (fun _ : Fin (3 * m) => (0 : ZMod 2)))).reindex_out
              (Fin.cast hlen.symm)
          apply DenseMcsp.SC.congr h
          funext x i
          rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [m] using code
        · intro x y
          dsimp [code]
          have happ := appendBits_linear x y zero zero
          have hzero : zero + zero = zero := by
            funext i
            simp [zero]
          have happ' : appendBits (x + y) (fun _ => 0) =
              appendBits x zero + appendBits y zero := by
            calc
              appendBits (x + y) (fun _ => 0) = appendBits (x + y) (zero + zero) := by
                rw [hzero]
              _ = appendBits x zero + appendBits y zero := happ
          rw [happ', castBits_linear]
        · intro x hx
          have hleft : weight x ≤ weight (code x) := by
            dsimp [code]
            rw [weight_castBits]
            exact weight_appendBits_left x zero
          have hxpos : 0 < weight x := weight_pos_of_ne_zero x hx
          have houtpos : 1 ≤ weight (code x) := by omega
          calc
            m ≤ 4096 := hm
            _ = 4096 * 1 := by omega
            _ ≤ 4096 * weight (code x) := Nat.mul_le_mul_left _ houtpos
        · simpa [m] using hsc.mono (show 0 ≤ 32784 * m by omega)
      · have htlarge : 13 ≤ t := by omega
        let m := 2 ^ t
        let q := 2 ^ (t - 1)
        have hq : 2 * q = m := by
          dsimp [m, q]
          cases t with
          | zero => omega
          | succ t => simp [Nat.pow_succ, Nat.mul_comm]
        have hmpos : 0 < m := by dsimp [m]; positivity
        have hmbig : 4096 < m := by
          dsimp [m]
          have hp : 2 ^ 13 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) htlarge
          norm_num at hp ⊢
          omega
        have hb : 4096 * (m / 4096) ≤ m := by
          calc
            4096 * (m / 4096) = (m / 4096) * 4096 := by omega
            _ ≤ m := Nat.div_mul_le_self _ _
        obtain ⟨E, hE⟩ :=
          SuperlinearMcsp.Compaction.encoder_graph_exists m q (m / 4096) hq hb hmpos
        have hchild := ih (t - 1) (by omega)
        obtain ⟨child, hchildLin, hchildMin, hchildSC⟩ := hchild
        have hsmallKernel : ∀ x : Bits m, x ≠ 0 → weight x ≤ m / 4096 →
            sparseMap E x ≠ 0 := by
          intro x hx hs
          exact sparseMap_ne_zero_of_small_support E hE hx hs
        let C : LowInputs m → Bits (4 * q) := fun x => child (sparseMap E x.1)
        have hC : ∀ x : LowInputs m, 4 * q ≤ 16384 * weight (C x) := by
          intro x
          have hAx : sparseMap E x.1 ≠ 0 := hsmallKernel x.1 x.2.1 x.2.2
          have hchildWeight := hchildMin (sparseMap E x.1) hAx
          calc
            4 * q ≤ 4 * (4096 * weight (C x)) := Nat.mul_le_mul_left _ hchildWeight
            _ = 16384 * weight (C x) := by ring
        have hlen : m + 4 * q + m = 4 * m := by omega
        obtain ⟨s, hs⟩ := exists_good_projection hmbig (by omega) (by norm_num)
          C hC
        let code : Bits m → Bits (4 * m) := fun x =>
          castBits hlen (append3 x (child (sparseMap E x))
            (sampledProjection s (child (sparseMap E x))))
        have hchildMap : DenseMcsp.SC
            (fun x : Bits m => child (sparseMap E x)) (8 * m + 32784 * q) :=
          (sparseMap_sc E).comp hchildSC
        have hsample : DenseMcsp.SC (sampledProjection s) (16384 * m) := by
          simpa using sampledProjection_sc s (by norm_num)
        have hrawSC : DenseMcsp.SC
            (fun x : Bits m => append3 x (child (sparseMap E x))
              (sampledProjection s (child (sparseMap E x))))
            (8 * m + 32784 * q + 16384 * m) := by
          simpa using append3_sampled_sc E child s (8 * m + 32784 * q) hchildMap hsample
        have hcodeSC : DenseMcsp.SC (fun x : Bits m => code x) (32784 * m) := by
          have hcast := hrawSC.reindex_out (Fin.cast hlen.symm)
          have hcost : 8 * m + 32784 * q + 16384 * m ≤ 32784 * m := by
            nlinarith [hq]
          have hcast' := hcast.mono hcost
          apply DenseMcsp.SC.congr hcast'
          funext x i
          rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [m] using code
        · intro x y
          dsimp [code]
          rw [sparseMap_linear E x y, hchildLin,
            sampledProjection_linear s (child (sparseMap E x))
              (child (sparseMap E y)), append3_linear, castBits_linear]
        · intro x hx
          by_cases hsmall : weight x ≤ m / 4096
          · let xlow : LowInputs m := ⟨x, ⟨hx, hsmall⟩⟩
            have hgood := hs xlow
            have hright : weight (sampledProjection s (child (sparseMap E x))) ≤
                weight (code x) := by
              dsimp [code]
              rw [weight_castBits]
              exact weight_append3_right x (child (sparseMap E x)) _
            exact (threshold_le_mul hgood).trans (Nat.mul_le_mul_left _ hright)
          · have hhigh : m / 4096 < weight x := Nat.lt_of_not_ge hsmall
            have hleft : weight x ≤ weight (code x) := by
              dsimp [code]
              rw [weight_castBits]
              exact weight_append3_left x (child (sparseMap E x)) _
            exact (threshold_le_mul hhigh).trans (Nat.mul_le_mul_left _ hleft)
        · simpa [m] using hcodeSC

theorem exists_power_code (t : Nat) :
    ∃ code : Bits (2 ^ t) → Bits (4 * 2 ^ t),
      (∀ x y, code (x + y) = code x + code y) ∧
      (∀ x, x ≠ 0 → 2 ^ t ≤ 4096 * weight (code x)) := by
  obtain ⟨code, hlin, hmin, hsc⟩ := exists_power_encoder t
  exact ⟨code, hlin, hmin⟩

theorem exists_linear_encoder (w : Nat) :
    ∃ code : Bits w → Bits (8 * w),
      (∀ x y, code (x + y) = code x + code y) ∧
      (∀ x, x ≠ 0 → w ≤ 4096 * weight (code x)) ∧
      DenseMcsp.SC (fun x : Bits w => code x) (65568 * w) := by
  by_cases hw : w ≤ 1
  · have hlen : w + (8 * w - w) = 8 * w := by omega
    let zero : Bits (8 * w - w) := fun _ => 0
    let code : Bits w → Bits (8 * w) := fun x => castBits hlen (appendBits x zero)
    have hsc : DenseMcsp.SC (fun x : Bits w => code x) 0 := by
      have h := (sc_append (DenseMcsp.SC.wire id)
        (sc_constant (fun _ : Fin (8 * w - w) => (0 : ZMod 2)))).reindex_out
          (Fin.cast hlen.symm)
      apply DenseMcsp.SC.congr h
      funext x i
      rfl
    refine ⟨code, ?_, ?_, ?_⟩
    · intro x y
      dsimp [code]
      have happ := appendBits_linear x y zero zero
      have hzero : zero + zero = zero := by funext i; simp [zero]
      have happ' : appendBits (x + y) zero = appendBits x zero + appendBits y zero := by
        calc
          appendBits (x + y) zero = appendBits (x + y) (zero + zero) := by rw [hzero]
          _ = appendBits x zero + appendBits y zero := happ
      rw [happ', castBits_linear]
    · intro x hx
      have hleft : weight x ≤ weight (code x) := by
        dsimp [code]
        rw [weight_castBits]
        exact weight_appendBits_left x zero
      have hxpos : 0 < weight x := weight_pos_of_ne_zero x hx
      have houtpos : 1 ≤ weight (code x) := by omega
      calc
        w ≤ 1 := hw
        _ ≤ 4096 := by norm_num
        _ = 4096 * 1 := by omega
        _ ≤ 4096 * weight (code x) := Nat.mul_le_mul_left _ houtpos
    · simpa using hsc.mono (show 0 ≤ 65568 * w by omega)
  · have hwpos : 1 < w := by omega
    let t := Nat.clog 2 w
    let m := 2 ^ t
    have htpos : 0 < t := by
      dsimp [t]
      exact Nat.clog_pos (by norm_num) (by omega)
    have hwm : w ≤ m := by
      dsimp [m, t]
      exact Nat.le_pow_clog (by norm_num) w
    have hprev : 2 ^ (t - 1) < w := by
      have hlt : t - 1 < Nat.clog 2 w := by
        dsimp [t]
        exact Nat.sub_lt htpos (by norm_num)
      exact (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).mp hlt
    have hmEq : m = 2 * 2 ^ (t - 1) := by
      dsimp [m]
      calc
        2 ^ t = 2 ^ ((t - 1) + 1) := by
          congr 1
          omega
        _ = 2 ^ (t - 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (t - 1) := by omega
    have hmLt : m < 2 * w := by
      rw [hmEq]
      exact (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).2 hprev
    have hmLe : m ≤ 2 * w := hmLt.le
    have h4m : 4 * m ≤ 8 * w := by
      calc
        4 * m ≤ 4 * (2 * w) := Nat.mul_le_mul_left _ hmLe
        _ = 8 * w := by omega
    have hinputLen : w + (m - w) = m := by omega
    have houtputLen : 4 * m + (8 * w - 4 * m) = 8 * w := by omega
    let inputZero : Bits (m - w) := fun _ => 0
    let inputPad : Bits w → Bits m := fun x =>
      castBits hinputLen (appendBits x inputZero)
    obtain ⟨powerCode, hpowerLin, hpowerMin, hpowerSC⟩ := exists_power_encoder t
    let outputZero : Bits (8 * w - 4 * m) := fun _ => 0
    let code : Bits w → Bits (8 * w) := fun x =>
      castBits houtputLen (appendBits (powerCode (inputPad x)) outputZero)
    have hinputSC : DenseMcsp.SC (fun x : Bits w => inputPad x) 0 := by
      have h := (sc_append (DenseMcsp.SC.wire id)
        (sc_constant (fun _ : Fin (m - w) => (0 : ZMod 2)))).reindex_out
          (Fin.cast hinputLen.symm)
      apply DenseMcsp.SC.congr h
      funext x i
      rfl
    have hpowerSC' : DenseMcsp.SC (fun x : Bits m => powerCode x) (32784 * m) := by
      simpa [m, t] using hpowerSC
    have hpowerPadSC : DenseMcsp.SC
        (fun x : Bits w => powerCode (inputPad x)) (32784 * m) := by
      have hcomp := hinputSC.comp hpowerSC'
      have hcomp' := hcomp.mono (show 0 + 32784 * m ≤ 32784 * m by omega)
      exact DenseMcsp.SC.congr hcomp' rfl
    have hrawSC : DenseMcsp.SC
        (fun x : Bits w => appendBits (powerCode (inputPad x)) outputZero) (32784 * m) := by
      simpa using sc_append hpowerPadSC
        (sc_constant (fun _ : Fin (8 * w - 4 * m) => (0 : ZMod 2)))
    have hcodeSC : DenseMcsp.SC (fun x : Bits w => code x) (65568 * w) := by
      have hcast := hrawSC.reindex_out (Fin.cast houtputLen.symm)
      have hcost : 32784 * m ≤ 65568 * w := by nlinarith [hmLe]
      have hcast' := hcast.mono hcost
      apply DenseMcsp.SC.congr hcast'
      funext x i
      rfl
    refine ⟨code, ?_, ?_, ?_⟩
    · intro x y
      dsimp [code]
      have hzero : inputZero + inputZero = inputZero := by
        funext i
        simp [inputZero]
      have hin : inputPad (x + y) = inputPad x + inputPad y := by
        dsimp [inputPad]
        have happ := appendBits_linear x y inputZero inputZero
        have happ' : appendBits (x + y) inputZero =
            appendBits x inputZero + appendBits y inputZero := by
          calc
            appendBits (x + y) inputZero =
                appendBits (x + y) (inputZero + inputZero) := by rw [hzero]
            _ = appendBits x inputZero + appendBits y inputZero := happ
        rw [happ', castBits_linear]
      have houtzero : outputZero + outputZero = outputZero := by
        funext i
        simp [outputZero]
      have happ := appendBits_linear (powerCode (inputPad x))
        (powerCode (inputPad y)) outputZero outputZero
      have happ' : appendBits (powerCode (inputPad x) + powerCode (inputPad y)) outputZero =
          appendBits (powerCode (inputPad x)) outputZero +
            appendBits (powerCode (inputPad y)) outputZero := by
        calc
          appendBits (powerCode (inputPad x) + powerCode (inputPad y)) outputZero =
              appendBits (powerCode (inputPad x) + powerCode (inputPad y))
                (outputZero + outputZero) := by rw [houtzero]
          _ = appendBits (powerCode (inputPad x)) outputZero +
              appendBits (powerCode (inputPad y)) outputZero := happ
      rw [hin, hpowerLin, happ', castBits_linear]
    · intro x hx
      have hpad : weight x ≤ weight (inputPad x) := by
        dsimp [inputPad]
        rw [weight_castBits]
        exact weight_appendBits_left x inputZero
      have hxpad : inputPad x ≠ 0 := by
        intro hz
        have hxpos : 0 < weight x := weight_pos_of_ne_zero x hx
        have hpzero : weight (inputPad x) = 0 := by rw [hz]; simp [weight]
        omega
      have hpow := hpowerMin (inputPad x) hxpad
      have hcodeWeight : weight (powerCode (inputPad x)) ≤ weight (code x) := by
        dsimp [code]
        rw [weight_castBits]
        exact weight_appendBits_left _ outputZero
      calc
        w ≤ m := hwm
        _ ≤ 4096 * weight (powerCode (inputPad x)) := hpow
        _ ≤ 4096 * weight (code x) := Nat.mul_le_mul_left _ hcodeWeight
    · simpa using hcodeSC

theorem exists_linear_code (w : Nat) :
    ∃ code : Bits w → Bits (8 * w),
      (∀ x y, code (x + y) = code x + code y) ∧
      (∀ x, x ≠ 0 → w ≤ 4096 * weight (code x)) := by
  obtain ⟨code, hlin, hmin, hsc⟩ := exists_linear_encoder w
  exact ⟨code, hlin, hmin⟩

end SuperlinearMcsp.CodeEncoder
