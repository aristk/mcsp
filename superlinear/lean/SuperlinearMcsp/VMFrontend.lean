/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRebind
import SuperlinearMcsp.VMRankScale

/-!
# Linking a short-record producer with the two verified VM passes
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Frontend

open Expr ProgramISA WordRead Packet Streams Evaluator Fragment Code
open PreparedInput IndexLanguage LaterScale LayoutFit VerifierSize PrimeScale
open Control (Format)
open scoped Classical

variable {a k i H₀ H n base bank d pc frames c C : ℕ} {f : Format} {ro : Data a}
  {w : Accounting.Wiring} {K : Weighted.Kernel 2}

def space (d : ℕ) := Rank.leafCost d 14 + 50

def suffix (f : Format) (a H bank frames pc : ℕ) : Code.Program a :=
  let b := Rank.all f a H bank frames
  b.emit pc 0 ++ List.replicate (space f.d - b.size) Code.rejectLine

theorem suffix_size (f : Format) (a H bank frames pc : ℕ) :
    (suffix f a H bank frames pc).length = space f.d := by
  simp only [suffix,List.length_append,Fragment.size_eq,List.length_replicate]
  exact Nat.add_sub_of_le (Rank.code_size f a H bank frames)

def start (H₀ H d n : ℕ) := inputSize H₀ H + 7 * (n + 27 + space d)

def words (H d : ℕ) (K : Weighted.Kernel 2) :=
  Tables.payload (wordSize H) (2^(H/2)) (Rank.tables K (format H d) H (wordIndex H))

theorem words_size (H d : ℕ) (K : Weighted.Kernel 2) :
    (words H d K).length = 2^(H/2) * Fintype.card (Rank.Field d) :=
  Tables.length ..

def extra (d : ℕ) := 7 * (27 + space d) + Fintype.card (Rank.Field d)

theorem charge (K : Weighted.Kernel 2) (d : ℕ)
    (h : 7*n + i ≤ Rank.allowance H₀ H C) :
    7*(n+27+space d) + (i + (words H d K).length) ≤ Rank.allowance H₀ H (C + extra d) := by
  rw [words_size]
  have hpos : 1 ≤ m H₀ H * Y H₀ H * U H + 2^(H/2) :=
    le_trans (Nat.two_pow_pos _) (Nat.le_add_left _ _)
  let t := m H₀ H * Y H₀ H * U H + 2^(H/2)
  have he : 7 * (27 + space d) ≤ 7 * (27 + space d) * t :=
    Nat.le_mul_of_pos_right _ hpos
  have hh : 2^(H/2) * Fintype.card (Rank.Field d) ≤ Fintype.card (Rank.Field d) * t := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  change 7*n+i ≤ C*t at h
  change _ ≤ (C+extra d)*t
  rw [Nat.add_mul,extra,Nat.add_mul]
  omega

def ready (H d frames : ℕ) (w : Accounting.Wiring) (base : ℕ) (s : Data (wordSize H)) :=
  Rank.Plan s (format H d) (wordIndex H) base frames w

def Producer (H₀ H d c C : ℕ) (u : Entry) : Prop :=
  ∃ (frames : ℕ) (pre : Code.Program (wordSize H)) (xs : List ℕ),
    7 * pre.length + xs.length ≤ Rank.allowance H₀ H C ∧
    (∀ v ∈ xs, v < 2 ^ wordSize H) ∧
    Staged.Prepares H₀ H d c u (ready H d frames) pre (start H₀ H d pre.length) xs

theorem products (sc : Rank.Scale H₀ H d c) (pc frames bank : ℕ) (xs : List ℕ)
    (hfits : bank + xs.length + (words H d K).length ≤ half (wordSize H)) :
    Staged.Products H₀ H d c K (ready H d frames) pc
      (suffix (format H d) (wordSize H) H (bank + xs.length) frames pc) bank
      (xs ++ words H d K) := by
  intro ro hi hx w hw hb base _ _ s hs _ z hz t ht
  have htable : Rank.Loaded ro (bank + xs.length) K (format H d) H (wordIndex H) :=
    ⟨by rw [words_size] at hfits; exact hfits,hx.append.2⟩
  have hst := Rank.Plan.after hs hw.shape hz ht
  have hread := SharedTape.ready hb.ready hz
  have hpost := Rank.run sc.fits htable sc.work hread hst (installed_append_left hi)
  rw [Rank.same_time hw.shape hz] at hpost
  exact hpost.mono (sc.time w hw)

theorem link {u : Entry} (sc : Rank.Scale H₀ H d c)
    (hb : inputSize H₀ H + inputSize H₀ H / wordSize H ≤ half (wordSize H))
    (ha : Rank.allowance H₀ H (C+extra d) ≤ inputSize H₀ H / wordSize H)
    (hp : Producer H₀ H d c C u) :
    Staged.Modules H₀ H d c u := by
  obtain ⟨frames,pre,xs,hx,hv,hp⟩ := hp
  let bank := start H₀ H d pre.length
  let post := suffix (format H d) (wordSize H) H (bank+xs.length) frames (Staged.tailPC H₀ H pre)
  have he : post.length = space d := suffix_size ..
  have hc := (charge u.kernel d hx).trans ha
  have hf : bank + xs.length + (words H d u.kernel).length ≤ half (wordSize H) := by
    unfold bank start
    omega
  refine ⟨ready H d frames,pre,post,xs ++ words H d u.kernel,?_⟩
  dsimp only
  rw [he,List.length_append]
  refine ⟨hc,?_,?_,products sc _ _ _ _ hf⟩
  · intro v hmem
    rcases List.mem_append.mp hmem with he | he
    · exact hv _ he
    · exact Tables.bound _ _ _ _ he
  · intro D ro hD hi hbank hr
    exact hp _ _ hD hi hbank.append.1 hr

/-- Only the preparation of short records remains here. The estimated cost
includes invalid branches, and only the plan and initial code are charged
against the producer's allowance. -/
def ShortCompiler : Prop :=
  ∀ H₀, FirstScale.Fixed H₀ → ∃ d c C N, ∀ H, N ≤ H →
    ∀ G : Repeated H₀ H, ∃ u, Encodes d c u G ∧ Producer H₀ H d c C u

theorem stages (h : ShortCompiler) : Staged.CompilerStages := by
  intro H₀ fixed
  obtain ⟨d,c,C,N,hN⟩ := h H₀ fixed
  obtain ⟨M,hM⟩ := Rank.eventual fixed c d
  obtain ⟨L,hL⟩ := Rank.storage fixed (C+extra d)
  obtain ⟨P,hP⟩ := JPacking.loader_fits_eventually fixed
  refine ⟨d,c,N+M+L+P,?_⟩
  intro H hh G
  obtain ⟨u,he,hp⟩ := hN H (by omega) G
  exact ⟨u,he,link (hM H (by omega)) (hP H (by omega)).2.1 (hL H (by omega)) hp⟩

theorem compile (h : ShortCompiler) : VM.Compiler := Staged.compiler (stages h)

theorem main (h : ShortCompiler) : Claims.Uniform ∧ Claims.Fixed := VM.main (compile h)

end SuperlinearMcsp.WordBlock.VM.Frontend
