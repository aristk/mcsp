/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortConnect
import SuperlinearMcsp.TripleChecks

/-!
# The cost of the six local scans in the long routing test
-/

noncomputable section

namespace SuperlinearMcsp.SortPins

open ParityCost ThreeStage Router Padding
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {U : Type} {ℓ s H h t c : ℕ} {hn : Length ℓ s = 2^H} {P : Ports U}

def Orders (hn : Length ℓ s = 2^H) (h c : ℕ) :=
  ParityCost.Checks (((padded hn).family (Fin (s+s))).pair (maps (s+s) h))
    (fun u ↦ Blanks u.1 u.2.p) c

theorem ordered (hb : Orders hn h c) (f : U → SortGate.WordRows ℓ s)
    (g : U → SortGate.WireMaps ℓ s)
    (hu : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      (rows hn).live A (f ∘ x) ∧ (allMaps ℓ s h).live A (g ∘ x)) :
    ParityCost.Checks P (fun z ↦ ∀ i, Blanks (f z i) (g z i).p) (2^ℓ*(c+1)) := by
  have he (i : Word ℓ) : ParityCost.Checks P (fun z ↦ Blanks (f z i) (g z i).p) c := by
    have hf : Prepares P (((padded hn).family (Fin (s+s))).pair (maps (s+s) h))
        (fun z ↦ (f z i,g z i)) 0 :=
      Prepares.fixed (fun hc hx ↦ ⟨(hu hc hx).1 i,(hu hc hx).2 i⟩)
    exact ParityCost.Checks.free hb hf
  have ht := ParityCost.Checks.all he
  rw [Fintype.card_fin] at ht
  exact ht

abbrev Queries (ℓ s t : ℕ) := Long ℓ s × Evidence ℓ s t

theorem local_order (t h : ℕ) (hn : Length ℓ s = 2^H) :
    ParityCost.Checks (inputs t h hn)
      (fun z ↦ ∀ i, ThreeStage.increasing (fun j ↦ z.2.localRows (i,j)))
      (2^ℓ*(s*(12*H+1)+1)) := by
  have he (i : Word ℓ) : ParityCost.Checks (inputs t h hn)
      (fun z ↦ ThreeStage.increasing (fun j ↦ z.2.localRows (i,j))) (s*(12*H+1)) := by
    have hf : Prepares (inputs t h hn) ((triples _ H).family (Fin s))
        (fun z j ↦ z.2.localRows (i,j)) 0 :=
      Prepares.free (fun hx j ↦ hx.2.1 (i,j))
    exact (increasing hn s).free hf
  have ht := ParityCost.Checks.all he
  rw [Fintype.card_fin] at ht
  exact ht

theorem run_order (t h : ℕ) (hn : Length ℓ s = 2^H) :
    ParityCost.Checks (inputs t h hn)
      (fun z ↦ ∀ i d, ThreeStage.nondecreasing (z.2.log.rows i d))
      (2^ℓ*(2^ℓ*(t*(12*H+2+1)+1)+1)) := by
  have he (i d : Word ℓ) : ParityCost.Checks (inputs t h hn)
      (fun z ↦ ThreeStage.nondecreasing (z.2.log.rows i d)) (t*(12*H+2+1)) := by
    have hf : Prepares (inputs t h hn) ((padded hn).family (Fin t))
        (fun z ↦ z.2.log.rows i d) 0 :=
      Prepares.free (fun hx ↦ hx.2.2.2.1 i d)
    exact (nondecreasing hn t).free hf
  have ht := ParityCost.Checks.all (fun i ↦ ParityCost.Checks.all (he i))
  rw [Fintype.card_fin] at ht
  exact ht

theorem final_order (t h : ℕ) (hn : Length ℓ s = 2^H) :
    ParityCost.Checks (inputs t h hn) (fun z ↦ ThreeStage.increasing (after z.1))
      (Length ℓ s*(12*H+1)) := by
  have hf : Prepares (inputs t h hn) ((triples _ H).family (Fin (Length ℓ s)))
      (fun z ↦ after z.1) 0 := Prepares.free (fun hx i ↦ (hx.1 i).2)
  exact (increasing hn _).free hf

def scanCost (b s t H c : ℕ) :=
  let d := b*(c+1)
  let a := b*(s*(12*H+1)+1)
  let r := b*(b*(t*(12*H+2+1)+1)+1)
  let f := b*s*(12*H+1)
  d+(a+(d+(r+(d+f+1)+1)+1)+1)+1

theorem scan (e : Slots ℓ s t) (hb : Orders hn h c) :
    ParityCost.Checks (inputs t h hn) (fun z ↦ scans e z.1 z.2)
      (scanCost (2^ℓ) s t H c) := by
  have h₁ := ordered (P := inputs t h hn) hb
    (fun z ↦ block z.2.localRows) (fun z ↦ z.2.firstMaps)
    (fun hc hx ↦ ⟨block_rows hc hx.2.1,hx.2.2.1⟩)
  have h₂ := ordered (P := inputs t h hn) hb
    (fun z ↦ flat e z.2.log.rows) (fun z ↦ z.2.log.mid)
    (fun _ hx ↦ ⟨flat_rows e hx.2.2.2.1,hx.2.2.2.2.1⟩)
  have h₃ := ordered (P := inputs t h hn) hb
    (fun z ↦ block (after z.1 ∘ finProdFinEquiv)) (fun z ↦ z.2.log.last)
    (by
      intro n A x hc hx
      exact ⟨block_rows (x := fun b ↦ after (x b).1 ∘ finProdFinEquiv) hc
        (fun i ↦ (hx.1 (finProdFinEquiv i)).2),hx.2.2.2.2.2⟩)
  exact h₁.and ((local_order t h hn).and (h₂.and
    ((run_order t h hn).and (h₃.and (final_order t h hn)))))

end SuperlinearMcsp.SortPins
