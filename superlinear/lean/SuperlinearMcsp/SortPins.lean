/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CompactGuess
import SuperlinearMcsp.SortGate

/-!
# An encoding of the three-stage certificate

Each local row is a triple of H-bit words. Each run slot also carries
a blank flag. The six address maps are arrays of h-bit indices.
-/

noncomputable section

namespace SuperlinearMcsp.SortPins

open ParityCost ThreeStage Router Padding
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {N H m h ℓ s t : ℕ}

def triples (N H : ℕ) : Ports (Triple N) :=
  (integer N H).pair ((integer N H).pair (integer N H))

theorem compact_triples (hn : N = 2^H) : Compact (triples N H) (3*H+2) := by
  have hh := Compact.integer hn
  exact (hh.pair (hh.pair hh)).mono (by omega)

def zero (hn : N = 2^H) : Fin N := ⟨0,hn.symm ▸ Nat.two_pow_pos H⟩

def nilRow (hn : N = 2^H) := triple (zero hn) (zero hn) (zero hn)

abbrev padded (hn : N = 2^H) := (triples N H).marked (nilRow hn)

def maps (m h : ℕ) : Ports (Maps m) where
  live A x := ∀ i, (integer m h).live A (fun b ↦ (x b).a i) ∧
    (integer m h).live A (fun b ↦ (x b).p i)
  more hx hs := fun i ↦ ⟨(integer m h).more (hx i).1 hs,(integer m h).more (hx i).2 hs⟩

def pairMaps (m : ℕ) : ((Fin m → Fin m) × (Fin m → Fin m)) ≃ Maps m where
  toFun x := ⟨x.1,x.2⟩
  invFun x := (x.a,x.p)
  left_inv _ := rfl
  right_inv _ := rfl

theorem compact_maps (hm : m = 2^h) :
    Compact (maps m h) (m*(h+1)+m*(h+1)+1) := by
  have hh := (Compact.integer hm).array m
  exact (hh.pair hh).rewire (pairMaps m) (fun hx i ↦ ⟨hx.1 i,hx.2 i⟩)

abbrev allRows (t : ℕ) (hn : Length ℓ s = 2^H) :=
  (((padded hn).family (Fin t)).family (Word ℓ)).family (Word ℓ)
abbrev allMaps (ℓ s h : ℕ) := (maps (s+s) h).family (Word ℓ)
abbrev allLocal (ℓ s H : ℕ) := (triples (Length ℓ s) H).family (Word ℓ × Fin s)

def logs (t h : ℕ) (hn : Length ℓ s = 2^H) : Ports (Log ℓ s t (Triple (Length ℓ s))) where
  live A x := (allRows t hn).live A (Log.rows ∘ x) ∧
    (allMaps ℓ s h).live A (Log.mid ∘ x) ∧ (allMaps ℓ s h).live A (Log.last ∘ x)
  more hx hs := ⟨(allRows t hn).more hx.1 hs,(allMaps ℓ s h).more hx.2.1 hs,
    (allMaps ℓ s h).more hx.2.2 hs⟩

def witness (t h : ℕ) (hn : Length ℓ s = 2^H) : Ports (Evidence ℓ s t) where
  live A x := (allLocal ℓ s H).live A (Witness.localRows ∘ x) ∧
    (allMaps ℓ s h).live A (Witness.firstMaps ∘ x) ∧ (logs t h hn).live A (Witness.log ∘ x)
  more hx hs := ⟨(allLocal ℓ s H).more hx.1 hs,(allMaps ℓ s h).more hx.2.1 hs,
    (logs t h hn).more hx.2.2 hs⟩

def packLog (ℓ s t N : ℕ) :
    (Runs ℓ t (Triple N) × SortGate.WireMaps ℓ s × SortGate.WireMaps ℓ s) ≃
      Log ℓ s t (Triple N) where
  toFun x := ⟨x.1,x.2.1,x.2.2⟩
  invFun x := (x.rows,x.mid,x.last)
  left_inv _ := rfl
  right_inv _ := rfl

def packWitness (ℓ s t N : ℕ) : (Data ℓ s (Triple N) × SortGate.WireMaps ℓ s ×
    Log ℓ s t (Triple N)) ≃ Witness ℓ s t (Triple N) where
  toFun x := ⟨x.1,x.2.1,x.2.2⟩
  invFun x := (x.localRows,x.firstMaps,x.log)
  left_inv _ := rfl
  right_inv _ := rfl

def mapCost (b m h : ℕ) := b * (m*(h+1)+m*(h+1)+1+1)
def runCost (b t H : ℕ) := b*(b*(t*(3*(3*H+2)+1+1)+1)+1)
def total (b s t H h : ℕ) :=
  let c := mapCost b (s+s) h
  b*s*(3*H+2+1) + (c + (runCost b t H + (c+c+1)+1)+1)+1

theorem compact_witness (t : ℕ) (hn : Length ℓ s = 2^H) (hm : s+s = 2^h) :
    Compact (witness t h hn) (total (2^ℓ) s t H h) := by
  have h₁ := compact_triples hn
  have h₂ := (compact_maps hm).array (2^ℓ)
  have h₃ := (((h₁.marked (nilRow hn)).array t).array (2^ℓ)).array (2^ℓ)
  have h₄ : Compact (logs t h hn)
      (runCost (2^ℓ) t H + (mapCost (2^ℓ) (s+s) h + mapCost (2^ℓ) (s+s) h + 1)+1) :=
    (h₃.pair (h₂.pair h₂)).rewire (packLog _ _ _ _) (fun hx ↦ hx)
  have h₅ := h₁.table (finProdFinEquiv (m := 2^ℓ) (n := s))
  exact (h₅.pair (h₂.pair h₄)).rewire (packWitness _ _ _ _) (fun hx ↦ hx)

theorem total_le {b w : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) (hbs : b ≤ s+s) (ht : b*t = s+s)
    (hH : H+1 ≤ w) (hh : h+1 ≤ w) : total b s t H h ≤ 32 * (b*(s+s)*w) := by
  let Z := b*(s+s)*w
  have hw : 1 ≤ w := by omega
  have hbm : b ≤ b*(s+s) := Nat.le_mul_of_pos_right _ (by omega)
  have hz : b*(s+s) ≤ Z := Nat.le_mul_of_pos_right _ hw
  have hbb : b*b ≤ Z := (Nat.mul_le_mul_left b hbs).trans hz
  have hm : mapCost b (s+s) h ≤ 4*Z := by
    have hu : b*(s+s)*(h+1) ≤ Z := Nat.mul_le_mul_left _ hh
    have he : mapCost b (s+s) h = 2*(b*(s+s)*(h+1))+2*b := by unfold mapCost; ring
    omega
  have hr : runCost b t H ≤ 11*Z := by
    let a := 3*(3*H+2)+1+1
    have hu : b*(s+s)*a ≤ 9*Z := calc
      _ ≤ b*(s+s)*(9*w) := Nat.mul_le_mul_left _ (by unfold a; omega)
      _ = _ := by unfold Z; ac_rfl
    have he : runCost b t H = b*(s+s)*a+b*b+b := by
      calc
        _ = b*(b*t)*a+b*b+b := by unfold runCost a; ring
        _ = _ := by rw [ht]
    omega
  have hl : b*s*(3*H+2+1) ≤ 3*Z := calc
    _ ≤ b*(s+s)*(3*w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by unfold Z; ac_rfl
  change total b s t H h ≤ 32*Z
  unfold total
  dsimp only
  omega

end SuperlinearMcsp.SortPins
