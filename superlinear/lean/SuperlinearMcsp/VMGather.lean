/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMSlices
import SuperlinearMcsp.RankedForest

/-!
# A bounded VM expression assembling the payload in port order
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Slices

open ProgramISA WordRead SharedStreams Expr Streams Bisection Control XorInterval Packet
open scoped Classical

variable {a k p i n d C : ℕ} {ro s : Data a} {x : Input} {xs : List Input}
  {f : Format} {I : Interval}

theorem contained (hi : Within f I) (hp : (shape x).Valid f) :
    (locate I (shape x)).offset + (locate I (shape x)).len ≤ (stream f x).length := by
  have hm : moved I x.mask + 2 ^ I.logSize ≤ f.positions := moved_range hi hp.low
  unfold stream
  rw [fieldStream_interval_decomposition _ _ _ _ hm,List.length_append,List.length_append]
  change _ ≤ (streamFrom (field x) 0 (moved I x.mask)).length +
    (fragment I x).length + _
  rw [fragment_length,streamFrom_length]
  simp only [locate,shape_width]
  apply Nat.le_add_right

def gather (src : ℕ → Expr) (q : ℕ → Param → Expr) : ℕ → ℕ → Expr
  | 0, _ => .const 0
  | d+1, i => bin .join (bin .left (gather src q d (i+1)) (q i .len)) (get (src i) (q i))

theorem get_cost {x : Expr} {q : Param → Expr} (hx : x.cost ≤ C)
    (hq : ∀ j, (q j).cost ≤ C) : (get x q).cost ≤ 8*C + 15 := by
  have := hq .address
  have := hq .off
  have := hq .low
  have := hq .high
  have := hq .gap
  simp only [get,lword,hword,cost]
  omega

theorem gather_cost {src : ℕ → Expr} {q : ℕ → Param → Expr}
    (hs : ∀ i, (src i).cost ≤ C) (hq : ∀ i j, (q i j).cost ≤ C) (d i : ℕ) :
    (gather src q d i).cost ≤ 1 + d*(9*C+17) := by
  induction d generalizing i with
  | zero => simp [gather,cost]
  | succ d ih =>
    rw [Nat.succ_mul d]
    simp only [gather,cost]
    have := ih (i+1)
    have := get_cost (hs i) (hq i)
    have := hq i .len
    omega

theorem depth_le_cost (e : Expr) : e.depth ≤ e.cost := by
  induction e with
  | const => exact le_rfl
  | read => rw [depth,cost];omega
  | peek => rw [depth,cost];omega
  | bin => rw [depth,cost];omega

def Sources (ro s : Data a) (f : Format) (k : ℕ) (src : ℕ → Expr)
    (xs : List Input) (i : ℕ) :=
  ∀ j (hj : j < xs.length), ∃ p, Gives ro s (src (i+j)) p ∧ Tape s k p (stream f xs[j])

def Parameters (ro s : Data a) (k : ℕ) (q : ℕ → Param → Expr)
    (I : Interval) (xs : List Input) (i : ℕ) :=
  ∀ j (hj : j < xs.length) t, Gives ro s (q (i+j) t) (part k (locate I (shape xs[j])) t)

theorem gather_exact (hk : wordWidth k = a) (hi : Within f I)
    (hp : ∀ p ∈ xs.map shape, p.Valid f) (hf : (xs.map (fragment I)).flatten.length ≤ a)
    {src : ℕ → Expr} {q : ℕ → Param → Expr}
    (hs : Sources ro s f k src xs i) (hq : Parameters ro s k q I xs i) :
    Gives ro s (gather src q xs.length i) (encode (xs.map (fragment I)).flatten) := by
  induction xs generalizing i with
  | nil => exact Gives.constant ro s (Nat.two_pow_pos a)
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append] at hf
    have hu : (shape x).Valid f := hp _ (by simp)
    have hn : (locate I (shape x)).len ≤ a := by rw [← fragment_length]; omega
    obtain ⟨p,hb,ht⟩ := hs 0 (by simp)
    have hl := extract ht hk (contained hi hu) hn hb (hq 0 (by simp))
    simp only [List.getElem_cons_zero,Nat.add_zero] at hl
    rw [read_one hi hu (hn.trans_eq hk.symm)] at hl
    have ht' : ∀ p ∈ xs.map shape, p.Valid f := fun p h ↦ hp p (List.mem_cons_of_mem _ h)
    have hs' : Sources ro s f k src xs (i+1) := by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact hs (j+1) (by simp [hj])
    have hq' : Parameters ro s k q I xs (i+1) := by
      intro j hj t
      rw [show i+1+j = i+(j+1) by omega]
      exact hq (j+1) (by simp [hj]) t
    have htail := ih ht' (by omega) hs' hq'
    have hlen : Gives ro s (q i .len) (fragment I x).length := by
      rw [fragment_length]
      exact hq 0 (by simp) .len
    have hfit : encode (xs.map (fragment I)).flatten <<< (fragment I x).length < 2 ^ a := by
      rw [Nat.shiftLeft_eq]
      apply (Nat.mul_lt_mul_of_pos_right (encode_lt _) (Nat.two_pow_pos _)).trans_le
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [List.length_cons,gather,List.map_cons,List.flatten_cons,encode_append]
    exact (htail.shl hlen hfit).join hl

theorem gather_result (hk : wordWidth k = a) (hi : Within f I)
    (hp : ∀ p ∈ xs.map shape, p.Valid f) (hf : (xs.map (fragment I)).flatten.length ≤ a)
    {src : ℕ → Expr} {q : ℕ → Param → Expr}
    (hs : Sources ro s f k src xs i) (hq : Parameters ro s k q I xs i) :
    Gives ro s (gather src q xs.length i)
      (assemble k ((xs.map shape).map (locate I)) (xs.map (stream f))) := by
  rw [assemble_correct hi hp (hf.trans_eq hk.symm)]
  exact gather_exact hk hi hp hf hs hq

end SuperlinearMcsp.WordBlock.VM.Slices
