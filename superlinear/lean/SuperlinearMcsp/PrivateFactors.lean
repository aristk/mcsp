/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlockAssembly

/-!
# Guarding a parity factor and summing its private inputs
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Subcalls
open scoped Classical

variable {U V K J A : Type} {a b c d t k : ℕ}

theorem Encodes.guard_factor {P : Ports U} {Q : Ports V}
    (h : Encodes Q k a) {f : U → V → ZMod 2}
    (hp : Computes (P.pair Q) (fun x ↦ f x.1 x.2) b) :
    ∃ g : Guess V k, Prepares (P.privateBits k) (P.pair Q) (fun u ↦ (u.1,g.decode u.2)) a ∧
      Computes (P.privateBits k) (g.guarded f) (a+(a+b)+1) := by
  obtain ⟨g,hd,hl⟩ := h
  have hf : Prepares (P.privateBits k) (wires k) Prod.snd 0 :=
    Prepares.free (fun hx ↦ hx.2)
  have he : Prepares (P.privateBits k) (P.pair Q) (fun u ↦ (u.1,g.decode u.2)) a :=
    hd.lift P
  refine ⟨g,he,((hl.free hf).computes.mul (hp.pre he)).congr ?_⟩
  intro u
  by_cases hv : g.Legal u.2 <;> simp [hv,Guess.guarded]

theorem BlockCost.parity {P : Ports (Call K V)} {Q : Ports (Calls J V)}
    {W : Ports A} {p : Scheme K V J A} (hw : Compact W a)
    (ht : Computes (P.pair W) (fun x ↦ p.factor x.1 x.2) t)
    (hf : Prepares (P.pair W) Q (fun x ↦ p.front x.1 x.2) b)
    (hr : Prepares (P.pair W) Q (fun x ↦ p.rear x.1 x.2) c)
    (hd : 5*a+t+b+c+4 ≤ d) :
    BlockCost P Q p d := by
  obtain ⟨k,hk,hg⟩ := hw
  obtain ⟨z,hz,hcheck⟩ := hg.guard_factor (f := p.factor) ht
  exact ⟨k,a+(a+t)+1,a+b,a+c,z,by omega,hcheck,hz.then_do hf,hz.then_do hr⟩

theorem Computes.sum_compact [Fintype V] {P : Ports U} {Q : Ports V}
    {f : U → V → ZMod 2} (hw : Compact Q a)
    (h : Computes (P.pair Q) (fun x ↦ f x.1 x.2) b) :
    Computes P (fun u ↦ ∑ z, f u z) (3*a+b+1) := by
  obtain ⟨k,hk,hg⟩ := hw
  obtain ⟨z,_,hc⟩ := hg.guard_factor (f := f) h
  exact hc.guess.mono (by omega)

end SuperlinearMcsp.ParityCost
