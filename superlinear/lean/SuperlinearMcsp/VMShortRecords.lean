/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMFrontend
import SuperlinearMcsp.VMChoiceScale
import SuperlinearMcsp.BinaryGraph

/-!
# Deterministic short-record construction between the two packed sums
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Records

open Expr ProgramISA WordRead Fragment Code LaterScale PrimeScale VerifierSize
open PreparedInput IndexLanguage LayoutFit Accounting
open scoped Classical

variable {H₀ H M a d c C : ℕ} {G : Repeated H₀ H}

/-- One fixed position in the code for the deterministic fragment, followed by
the stream draw. The absolute entry addresses do not depend on the pair bits. -/
def code (H₀ H M : ℕ) (x : Fragment (wordSize H)) : Code.Program (wordSize H) :=
  let p := inputSize H₀ H
  let t := p + 7 * 18
  Choices.program p Choices.origin M (wordOfNat (wordSize H) t) ++
    x.emit t (wordOfNat (wordSize H) (p + 7 * (18 + x.size)))

theorem length (H₀ H M : ℕ) (x : Fragment (wordSize H)) :
    (code H₀ H M x).length = 18 + x.size := by
  simp only [code,List.length_append,Choices.length,x.size_eq]

def Prepared (H₀ H d frames : ℕ) (w : Wiring) (s : Data (wordSize H)) : Prop :=
  ∃ base, 8 ≤ base ∧ base ≤ Q H₀ H * 2^H ∧
    Frontend.ready H d frames w base s ∧ StreamStage.Before s base w (format H d)

/-- The fragment gets only the original input, its own read-only constants
and the already packed choices. The two remaining stages do all other draws. -/
def Writes (B : IndexLanguage.Binary d c M G) (C : ℕ) : Prop :=
  ∃ (frames : ℕ) (x : Fragment (wordSize H)) (xs : List ℕ),
    7*x.size + xs.length ≤ Rank.allowance H₀ H C ∧
    (∀ v ∈ xs, v < 2 ^ wordSize H) ∧
    ∀ D : Bits, D.length = inputSize H₀ H → ∀ ro,
      Image.Bank ro (Frontend.start H₀ H d (18 + x.size)) xs → Image.Input ro D →
      ∀ z s, Slices.Tape s (wordIndex H) Choices.origin (List.ofFn z) →
        x.Runs ro s (instructionLimit H₀ H / 8) (Prepared H₀ H d frames (B.wiring D z))

theorem producer {B : IndexLanguage.Binary d c M G}
    (scale : Choices.Scale H₀ H) (hh : 2 ≤ H) (h : Writes B C) :
    Frontend.Producer H₀ H d c (C + 126) B.entry := by
  obtain ⟨frames,x,xs,hc,hv,hx⟩ := h
  refine ⟨frames, code H₀ H M x,xs,?_,hv,?_⟩
  · rw [length]
    have hpos : 1 ≤ m H₀ H * Y H₀ H * U H + 2^(H/2) :=
      le_trans (Nat.two_pow_pos _) (Nat.le_add_left _ _)
    unfold Rank.allowance at hc ⊢
    rw [Nat.add_mul]
    omega
  intro D ro hD hi hb hr F T cont
  have hi₀ := installed_append_left hi
  have hi₁ := installed_append_right hi
  rw [Choices.length] at hi₁
  rw [length] at hb
  have hm := Choices.packed hh B.bound
  have ht := scale.time
  have hf := (Nat.add_le_add_left hm Choices.origin).trans scale.memory
  rw [B.sum]
  apply Sem.mono (T := T + instructionLimit H₀ H / 8 + 10 * Timeout.blocks (wordIndex H) M + 18) _
    (by omega)
  apply Choices.binary scale.large (k := wordIndex H) rfl (by decide : 8 ≤ Choices.origin) hf hi₀
    (fun z ↦ F (B.wiring D z))
  intro z s hs
  apply hx D hD ro hb hr z s hs hi₁
  rintro t ⟨base,hl,hu,hr',ht'⟩
  have he := cont _ (B.size D z) base hl hu t hr' ht'
  rwa [Staged.mid,length] at he

def Compiler : Prop :=
  ∀ H₀, FirstScale.Fixed H₀ → ∃ d c C N, ∀ H, N ≤ H →
    ∀ G : Repeated H₀ H, ∃ M, ∃ B : IndexLanguage.Binary d c M G, Writes B C

theorem frontend (h : Compiler) : Frontend.ShortCompiler := by
  intro H₀ f
  obtain ⟨d,c,C,N,hN⟩ := h H₀ f
  obtain ⟨L,hL⟩ := Choices.eventual f
  refine ⟨d,c,C+126,N+L+2,?_⟩
  intro H hH G
  obtain ⟨M,B,hB⟩ := hN H (by omega) G
  exact ⟨B.entry,B.encodes,producer (hL H (by omega)) (by omega) hB⟩

theorem compile (h : Compiler) : VM.Compiler := Frontend.compile (frontend h)

theorem main (h : Compiler) : Claims.Uniform ∧ Claims.Fixed := VM.main (compile h)

end SuperlinearMcsp.WordBlock.VM.Records
