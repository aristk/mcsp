/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CompactGuess
import SuperlinearMcsp.ParityNode

/-!
# Assembling a block from its deterministic checks and two bundles
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Subcalls
open scoped Classical

variable {K V J A : Type} {a b c d t : ℕ}

theorem BlockCost.assemble {P : Ports (Call K V)} {Q : Ports (Calls J V)}
    {W : Ports A} {p : Scheme K V J A} {test : Call K V × A → Prop}
    (hw : Compact W a)
    (ht : Checks (P.pair W) test t)
    (he : ∀ x, p.factor x.1 x.2 = if test x then 1 else 0)
    (hf : Prepares (P.pair W) Q (fun x ↦ p.front x.1 x.2) b)
    (hr : Prepares (P.pair W) Q (fun x ↦ p.rear x.1 x.2) c)
    (hd : 5*a+t+b+c+4 ≤ d) :
    BlockCost P Q p d := by
  obtain ⟨k,hk,hg⟩ := hw
  obtain ⟨z,hz,hcheck⟩ := hg.guarded (P := P) (p := fun u w ↦ test (u,w)) ht
  refine ⟨k,a+(a+t)+1,a+b,a+c,z,by omega,?_,hz.then_do hf,hz.then_do hr⟩
  apply hcheck.congr
  intro u
  simp only [Guess.guarded,he (u.1,z.decode u.2)]

end SuperlinearMcsp.ParityCost
