/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMImage
import SuperlinearMcsp.JPacking
import SuperlinearMcsp.ProgramRealization

/-!
# A timed image with a graph-dependent plan suffices for both MCSP bounds
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM

open ProgramISA WordRead PreparedInput LaterScale VerifierSize
open scoped Classical

variable {H₀ H : ℕ}

def inputSize (H₀ H : ℕ) := Storage.capacity (Q H₀ H) H

def instructionLimit (H₀ H : ℕ) := Q H₀ H * 2^H / 1024

/-- Only the image depends on the network. The decoder, entry address, and
number of loaded words are all fixed before the choice of network. -/
def Compiled (G : Repeated H₀ H) : Prop :=
  ∃ (P : Code.Program (wordSize H)) (xs : List ℕ) (T : ℕ),
    7 * P.length + xs.length ≤ inputSize H₀ H / wordSize H ∧
    (∀ v ∈ xs, v < 2 ^ wordSize H) ∧ T ≤ instructionLimit H₀ H ∧
    ∀ (D : Bits) (ro : Data (wordSize H)), D.length = inputSize H₀ H →
      Code.Installed ro (inputSize H₀ H) P →
      Image.Bank ro (inputSize H₀ H + 7 * P.length) xs → Image.Input ro D →
      Sem ro (fun _ ↦ 0) (wordOfNat (wordSize H) (inputSize H₀ H)) T (G.eval D)

def Compiler : Prop :=
  ∀ H₀, FirstScale.Fixed H₀ → ∃ N, ∀ H, N ≤ H →
    ∀ G : Repeated H₀ H, Compiled G

theorem ticks {l T : ℕ} (hh : 8 ≤ H)
    (hl : l < Q H₀ H * 2^H / 16) (ht : T ≤ instructionLimit H₀ H) :
    l + (stepTicks+1)*T + 2 < Q H₀ H * 2^H / 8 := by
  have hp : 256 ≤ Q H₀ H * 2^H := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  unfold instructionLimit at ht
  unfold stepTicks
  omega

theorem inputSize_pos (hh : 0 < H) : 0 < inputSize H₀ H :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.div_pos (Nat.le_of_lt Nat.lt_two_pow_self) hh)

def boot (H₀ H : ℕ) :=
  initialRegs (wordSize H) (inputSize H₀ H) (inputSize H₀ H / wordSize H)
    (wordOfNat (wordSize H) (inputSize H₀ H))

theorem evaluates (hh : 8 ≤ H) (ha : 4 ≤ wordSize H)
    (hcap : inputSize H₀ H + inputSize H₀ H / wordSize H ≤ half (wordSize H))
    (hl : Loader.cost (wordSize H) (inputSize H₀ H / wordSize H) < Q H₀ H * 2^H / 16)
    (compiler : ∀ G : Repeated H₀ H, Compiled G) :
    Evaluates H₀ H machine (boot H₀ H) := by
  intro G
  obtain ⟨P,xs,T,hsize,hp,ht,exec⟩ := compiler G
  obtain ⟨D,hD,ys,hy,hv⟩ :=
    Image.launch (k := PrimeScale.wordIndex H) P xs ha (inputSize_pos (H₀ := H₀) (by omega))
      hcap hsize hp G.eval T exec
  exact ⟨D,hD,_,ys,ticks hh hl ht,hy,hv⟩

theorem evaluator (hc : Compiler) : WordBlock.Evaluator := by
  intro H₀ f
  obtain ⟨N,hN⟩ := hc H₀ f
  obtain ⟨M,hM⟩ := JPacking.loader_fits_eventually f
  refine ⟨32,machine,N+M+8,?_⟩
  intro H hh
  obtain ⟨ha,hcap,hl⟩ := hM H (by omega)
  exact ⟨boot H₀ H, evaluates (by omega) ha hcap hl (hN H (by omega))⟩

theorem reduction (hc : Compiler) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → Selection.sigmaDenominator j = d) ∧
      ParityProbe.Conclusions d :=
  WordBlock.diagonal ProgramRealization.realization (evaluator hc)

theorem sparse (hc : Compiler) : Claims.Sparse := by
  obtain ⟨d,_,hd,_,hs,_,_⟩ := reduction hc
  exact hs.ordinary_sparse (by positivity)

theorem main (hc : Compiler) : Claims.Uniform ∧ Claims.Fixed := by
  obtain ⟨d,_,hd,_,_,hu,hf⟩ := reduction hc
  have h : 0 < (d : ℝ)⁻¹ := by positivity
  exact ⟨⟨_,h,hu⟩,⟨_,h,hf⟩⟩

end SuperlinearMcsp.WordBlock.VM
