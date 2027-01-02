/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityFolds
import SuperlinearMcsp.SortValue

/-!
# Lifting the cost of a batch to the long test

All nine child families see the same guesses for the sorting record.
Only their internal private inputs are distinct.
-/

noncomputable section

namespace SuperlinearMcsp.SortGate

open ThreeStage Subcalls Router Padding ParityCost
open Research.LookupBank
open scoped Classical

variable {U V : Type} {ℓ s t a b k c : ℕ}

abbrev Family (ℓ s : ℕ) (V : Type) := Word ℓ → Call (Fin (s+s)) V
abbrev WordRows (ℓ s : ℕ) := Word ℓ → Row (s+s) (Triple (Length ℓ s))
abbrev WireMaps (ℓ s : ℕ) := Word ℓ → Maps (s+s)

def Connected (P : Ports U) (Q : Ports (Family ℓ s V)) (f : Fin (Length ℓ s+1) ↪ V)
    (x y : U → WordRows ℓ s) (m : U → WireMaps ℓ s) (a : ℕ) :=
  ∀ j, Prepares P Q (fun u ↦ field f (x u) (y u) (m u) j) a

variable {P : Ports U} {Q : Ports (Family ℓ s V)} {T : Batches ℓ s V (ZMod 2)}
  {f : Fin (Length ℓ s+1) ↪ V}

theorem layer {x y : U → WordRows ℓ s} {m : U → WireMaps ℓ s}
    (h : Connected P Q f x y m a) (ht : Computes Q T b) :
    Computes P (fun u ↦ evaluate f T (x u) (y u) (m u)) (3*(a+b+1)) := by
  have hc := Computes.all (F := fun j u ↦ T (field f (x u) (y u) (m u) j))
    (fun j ↦ ht.pre (h j))
  rw [Fintype.card_fin] at hc
  exact hc

def Local (P : Ports U) (Q : Ports (Family ℓ s V)) (e : Slots ℓ s t)
    (f : Fin (Length ℓ s+1) ↪ V) (x : U → Long ℓ s) (c : ℕ) :=
  ∃ (k a g : ℕ) (z : Guess (Evidence ℓ s t) k), k + 9*a + g + 12 ≤ c ∧
    Connected (P.privateBits k) Q f
      (fun u ↦ block (before (x u.1) ∘ finProdFinEquiv))
      (fun u ↦ block (z.decode u.2).localRows) (fun u ↦ (z.decode u.2).firstMaps) a ∧
    Connected (P.privateBits k) Q f
      (fun u ↦ block ((z.decode u.2).localRows ∘ (middle ℓ s).symm))
      (fun u ↦ flat e (z.decode u.2).log.rows) (fun u ↦ (z.decode u.2).log.mid) a ∧
    Connected (P.privateBits k) Q f
      (fun u ↦ flat e (jump (z.decode u.2).log.rows))
      (fun u ↦ block (after (x u.1) ∘ finProdFinEquiv)) (fun u ↦ (z.decode u.2).log.last) a ∧
    Computes (P.privateBits k) (z.guarded (fun u w ↦ if scans e (x u) w then 1 else 0)) g

theorem build {x : U → Long ℓ s} {e : Slots ℓ s t}
    (h : Local P Q e f x c) (ht : Computes Q T b) :
    Computes P (longTest e f T ∘ x) (9*b+c) := by
  obtain ⟨k,a,g,z,hc,h₁,h₂,h₃,hg⟩ := h
  have he := (((layer h₁ ht).mul (layer h₂ ht)).mul (layer h₃ ht)).mul hg
  have hh : Computes (P.privateBits k) (z.guarded (fun u ↦ term e f T (x u)))
      ((3*(a+b+1) + 3*(a+b+1) + 1 + 3*(a+b+1) + 1) + g + 1) := by
    refine he.congr ?_
    intro u
    simp only [Guess.guarded,term]
    split <;> simp
  exact hh.guess.mono (by omega)

end SuperlinearMcsp.SortGate
