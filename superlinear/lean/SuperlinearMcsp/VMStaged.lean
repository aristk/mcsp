/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMStreamScale
import SuperlinearMcsp.IndexLanguage

/-!
# Composition of the VM verifier, stream draws and group products
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Staged

open Code ProgramISA WordRead Accounting Weighted WeightedForest
open LaterScale PrimeScale VerifierSize LayoutFit PreparedInput IndexLanguage
open SuperlinearMcsp.WordBlock.VM.StreamStage (Budget Before After)
open scoped Classical

variable {H₀ H c d : ℕ} {G : Repeated H₀ H}

/-- The address at which the stream stage starts, followed by the evaluator. -/
def mid (H₀ H : ℕ) (pre : Code.Program (wordSize H)) :=
  inputSize H₀ H + 7 * pre.length

def tailPC (H₀ H : ℕ) (pre : Code.Program (wordSize H)) :=
  mid H₀ H pre + 7 * 27

def code (H₀ H : ℕ) (pre post : Code.Program (wordSize H)) :=
  pre ++ (StreamStage.program (mid H₀ H pre) (wordIndex H)
    (wordOfNat (wordSize H) (tailPC H₀ H pre)) ++ post)

theorem code_length (H₀ H : ℕ) (pre post : Code.Program (wordSize H)) :
    (code H₀ H pre post).length = pre.length + 27 + post.length := by
  simp only [code,List.length_append,StreamStage.length,Nat.add_assoc]

/-- On each valid branch, the first stage places the wiring in scratch memory.
The continuation receives the actual counts and the location of the first
stream length. All other layout information is carried by the predicate R. -/
def Prepares (H₀ H d c : ℕ) (u : Entry) (R : Wiring → ℕ → Data (wordSize H) → Prop)
    (pre : Code.Program (wordSize H)) (bank : ℕ) (xs : List ℕ) : Prop :=
  ∀ (D : Bits) (ro : Data (wordSize H)), D.length = inputSize H₀ H →
    Installed ro (inputSize H₀ H) pre → Image.Bank ro bank xs → Image.Input ro D →
    ∀ (F : Wiring → ZMod 2) (T : ℕ),
    (∀ w, Size H₀ H d c w → ∀ base, 8 ≤ base → base ≤ Q H₀ H * 2^H →
      ∀ s, R w base s → Before s base w (format H d) →
        Sem ro s (wordOfNat (wordSize H) (mid H₀ H pre)) T (F w)) →
    Sem ro (fun _ ↦ 0) (wordOfNat (wordSize H) (inputSize H₀ H))
      (T + instructionLimit H₀ H / 4)
      (sumPrivate (P H₀ H) (fun z ↦ ((u.parse D z).map F).getD 0))

/-- The suffix reads assigned streams and evaluates a product. It requires
neither the semantics of the original graph nor its private choice tape. -/
def Products (H₀ H d c : ℕ) (K : Kernel 2) (R : Wiring → ℕ → Data (wordSize H) → Prop)
    (pc : ℕ) (post : Code.Program (wordSize H)) (bank : ℕ) (xs : List ℕ) : Prop :=
  ∀ ro, Installed ro pc post → Image.Bank ro bank xs →
    ∀ w, Size H₀ H d c w → Budget H₀ H d w →
    ∀ base, 8 ≤ base → base ≤ Q H₀ H * 2^H →
    ∀ s, R w base s → Before s base w (format H d) →
    ∀ z, z.length = w.sharedBits (format H d) →
    ∀ t, After s t base (wordIndex H) w (format H d) z →
      Sem ro t (wordOfNat (wordSize H) pc) (instructionLimit H₀ H / 4)
        (w.groups.map (leafProduct K (SharedTape.assign w z) (format H d))).prod

def Modules (H₀ H d c : ℕ) (u : Entry) : Prop :=
  ∃ (R : Wiring → ℕ → Data (wordSize H) → Prop)
    (pre post : Code.Program (wordSize H)) (xs : List ℕ),
    let bank := inputSize H₀ H + 7 * (pre.length + 27 + post.length)
    7 * (pre.length + 27 + post.length) + xs.length ≤ inputSize H₀ H / wordSize H ∧
    (∀ v ∈ xs, v < 2 ^ wordSize H) ∧
    Prepares H₀ H d c u R pre bank xs ∧
    Products H₀ H d c u.kernel R (tailPC H₀ H pre) post bank xs

theorem compile {u : Entry} (h : Encodes d c u G)
    (hb : ∀ w, Size H₀ H d c w → Budget H₀ H d w)
    (m : Modules H₀ H d c u) : Compiled G := by
  obtain ⟨R,pre,post,xs,hs,hv,hp,he⟩ := m
  refine ⟨code H₀ H pre post,xs,instructionLimit H₀ H,?_,hv,le_rfl,?_⟩
  · rw [code_length]
    exact hs
  intro D ro hd hi hx hr
  rw [code_length] at hx
  have hp' := installed_append_left hi
  have hi' := installed_append_right hi
  have hm := installed_append_left hi'
  have ht := installed_append_right hi'
  rw [StreamStage.length] at ht
  rw [h.value]
  apply Sem.mono (T := instructionLimit H₀ H / 2 + instructionLimit H₀ H / 4) _ (by omega)
  apply hp D ro hd hp' hx hr (direct u.kernel (format H d))
  intro w hw base h8 hq s hs' hs
  have b := hb w hw
  have ep := he ro ht hx w hw b base h8 hq s hs' hs
  exact Sem.mono (StreamStage.sem u.kernel b.large (k := wordIndex H) rfl hm h8
    hw.shape (b.memory _ hq) b.wordLength hs ep) (by have := b.time; omega)

def CompilerStages : Prop :=
  ∀ H₀, FirstScale.Fixed H₀ → ∃ d c N, ∀ H, N ≤ H →
    ∀ G : Repeated H₀ H, ∃ u, Encodes d c u G ∧ Modules H₀ H d c u

theorem compiler (h : CompilerStages) : Compiler := by
  intro H₀ f
  obtain ⟨d,c,N,hN⟩ := h H₀ f
  obtain ⟨M,hM⟩ := StreamStage.eventual f c d
  refine ⟨max N M,?_⟩
  intro H hh G
  obtain ⟨u,he,hm⟩ := hN H (by omega) G
  exact compile he (hM H (by omega)) hm

theorem main (h : CompilerStages) : Claims.Uniform ∧ Claims.Fixed := VM.main (compiler h)

end SuperlinearMcsp.WordBlock.VM.Staged
