/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMStreamStage
import SuperlinearMcsp.VMSlices
import SuperlinearMcsp.BinaryPlan

/-!
# One packed draw of all pair decisions before computing the deterministic records
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Choices

open Code ProgramISA WordRead SharedStreams Expr StreamStage
open scoped Classical

variable {a k pc base M T : ℕ} {ro : Data a} {nxt : Word a} {bs : Bits}

/-- Three immediate operands followed by the single-stream loop. -/
def init (a pc base M : ℕ) : Code.Program a :=
  [immLine (reg a 0) (wordOfNat a base) (wordOfNat a (pc + 7)),
   immLine (reg a 1) (wordOfNat a (M / a)) (wordOfNat a (pc + 14)),
   immLine (reg a 2) (wordOfNat a (M % a)) (wordOfNat a (pc + 21))]

def start (a base M : ℕ) : Data a :=
  Expr.set (Expr.set (Expr.set (fun _ ↦ 0) 0 base) 1 (M / a)) 2 (M % a)

def program (pc base M : ℕ) (nxt : Word a) :=
  init a pc base M ++ guessOneStreamProg (pc + 21) (reg a 0) (reg a 1) (reg a 2)
    (reg a 3) (reg a 4) nxt

theorem length : (program pc base M nxt).length = 18 := rfl

theorem setup (hi : Installed ro pc (init a pc base M)) {v : ZMod 2}
    (hc : Sem ro (start a base M) (wordOfNat a (pc+21)) T v) :
    Sem ro (fun _ ↦ 0) (wordOfNat a pc) (T+3) v := by
  have h₀ := installed_at hi (by simp [init] : 0 < (init a pc base M).length)
  have h₁ := installed_at hi (by simp [init] : 1 < (init a pc base M).length)
  have h₂ := installed_at hi (by simp [init] : 2 < (init a pc base M).length)
  simp only [init, List.getElem_cons_zero,List.getElem_cons_succ, Nat.mul_zero,
    Nat.add_zero, Nat.mul_one, show 7 * 2 = 14 by decide, immLine] at h₀ h₁ h₂
  apply sem_mkLine h₀ (by decide) (by decide)
  apply sem_mkLine h₁ (by decide) (by decide)
  apply sem_mkLine h₂ (by decide) (by decide)
  exact hc

def regs (a : ℕ) := [reg a 0, reg a 1, reg a 2, reg a 3, reg a 4]

theorem low (ha : 4 ≤ a) (j : Addr a) (h : j ∈ regs a) : j.val < 8 :=
  small ha j (by simp only [regs,List.mem_cons,List.mem_nil_iff,or_false] at h
                 simp only [work,List.mem_cons,List.mem_nil_iff,or_false]; tauto)

theorem nodup (ha : 4 ≤ a) : (regs a).Nodup := by
  change ((work a).take 5).Nodup
  exact (distinct ha).take

theorem tape {s : Data a} (ha : 4 ≤ a) (hb : 8 ≤ base)
    (hf : base + Timeout.blocks k bs.length ≤ localSize a)
    (h : ∀ j, j ∉ regs a → s j = writeStream (start a base M) base (streamWords k bs) j) :
    Slices.Tape s k base bs := by
  refine ⟨hf,fun i hi ↦ ?_⟩
  have hi' : i < (streamWords k bs).length := by rwa [streamWords_length]
  have fit : base + (streamWords k bs).length ≤ half a := by
    rw [streamWords_length]
    exact hf.trans (localSize_le _)
  have hx : wordOfNat (a-1) (base+i) ∉ regs a := by
    intro he
    have hu := low ha _ he
    rw [word_val (by change base+i < half a; omega)] at hu
    omega
  rw [h _ hx,writeStream_inside _ _ _ fit hi']
  simp [streamWords]

theorem draw (ha : 4 ≤ a) (hk : wordWidth k = a) (hb : 8 ≤ base)
    (hf : base + Timeout.blocks k M ≤ localSize a)
    (hi : Installed ro pc (program pc base M nxt)) (F : Bits → ZMod 2)
    (hc : ∀ b : Bits, b.length = M → ∀ s, Slices.Tape s k base b → Sem ro s nxt T (F b)) :
    Sem ro (fun _ ↦ 0) (wordOfNat a pc) (T + 10 * Timeout.blocks k M + 18)
      (Weighted.sumPrivate M F) := by
  have hl := installed_append_left hi
  have hr := installed_append_right hi
  have hn := nodup ha
  have hp := hn
  simp only [regs,List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hp
  rcases hp with ⟨⟨h01,h02,_⟩,⟨h12,_⟩,_⟩
  unfold reg at h01 h02 h12
  apply setup hl
  apply sem_sumOneStream ha hk hn hr (ptr := base)
  · simp only [start,Expr.set,reg, Function.update_of_ne h02,Function.update_of_ne h01,
      Function.update_self]
  · simp only [start,Expr.set,reg, Function.update_of_ne h12,Function.update_self]
  · exact Function.update_self ..
  · exact hf.trans (localSize_le _)
  · exact fun r h ↦ Or.inl (lt_of_lt_of_le (low ha r h) hb)
  · intro b h s hs _
    exact hc b h s (tape ha hb (by rwa [h]) hs)

theorem binary (ha : 4 ≤ a) (hk : wordWidth k = a) (hb : 8 ≤ base)
    (hf : base + Timeout.blocks k M ≤ localSize a)
    (hi : Installed ro pc (program pc base M nxt)) (F : (Fin M → Bool) → ZMod 2)
    (hc : ∀ z s, Slices.Tape s k base (List.ofFn z) → Sem ro s nxt T (F z)) :
    Sem ro (fun _ ↦ 0) (wordOfNat a pc) (T + 10 * Timeout.blocks k M + 18)
      (∑ z, F z) := by
  let f (b : Bits) := (((ListCode.bits M).read b).map F).getD 0
  rw [← ListCode.weight (ListCode.bits M) F]
  apply draw ha hk hb hf hi f
  intro b h s hs
  obtain ⟨z,rfl⟩ := Weighted.to_fn _ h
  change Sem ro s nxt T ((((ListCode.bits M).read ((ListCode.bits M).put z)).map F).getD 0)
  rw [ListCode.read_put]
  exact hc z s hs

end SuperlinearMcsp.WordBlock.VM.Choices
