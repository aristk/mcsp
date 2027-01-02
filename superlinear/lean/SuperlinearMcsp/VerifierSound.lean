/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VerifierPanel

/-!
# The product over blocks counts precisely the two initial branches

The equality is pointwise in the input. All private sorting data,
unused branch selectors and unneeded state copies are accounted for.
-/

noncomputable section

namespace SuperlinearMcsp.VerifierPanel

open Execution ChoiceTape BoundedRam Router XorNetwork
open LocalVerifier ScheduledRam VerifierTotal
open scoped Classical

variable {σ : Type} {ℓ H a k : ℕ}

variable (p : Code σ) (q : State σ) (x : Fin (2^ℓ * given H) → Bool)
  (z : Guesses H (2^ℓ) a) (hH : 4 ≤ H) (hℓ : 2*ℓ+1 ≤ H)

def one (r : Check ℓ H a) (n : Word ℓ → Assignment σ ℓ H a) :=
  ∏ i : Word ℓ, factor p q hH hℓ r (input x i) (n i)
    (MemoryLink.exchange (fun j ↦ send p hH (input x j) (n j)) i)

theorem product {r : Check ℓ H a} (he : Exact r (nonzero hH))
    (f : Word ℓ → Bool) (u : Values σ ℓ) (v : Observations ℓ H a)
    (w : Certificate ℓ H a) :
    one p q x hH hℓ r (partition σ ℓ H a (z,f,u,v,w)) =
      (bit (predicate p q x z hH hℓ f u v w) : ZMod 2) := by
  let n := partition σ ℓ H a (z,f,u,v,w)
  let N := fun i ↦ compute p hH (input x i) (n i)
  have hc : (∀ i, good q (allocation hℓ) r (N i)
      (MemoryLink.exchange (publish (nonzero hH) ∘ N) i)) ↔
      predicate p q x z hH hℓ f u v w := by
    have hu : N = _ := computed p x z hH f u v w
    rw [hu]
    exact LocalVerifier.distributed q (allocation hℓ) r (nonzero hH) he f u (exits p z u)
      (observations p x z hH u) v w
  simp only [one, factor, Subcalls.prod_filter, Finset.prod_const_one,bit,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one]
  exact if_congr hc rfl rfl

set_option synthInstance.maxSize 2048

variable [Fintype σ]

theorem evaluate (ha : 2*H ≤ WordRead.wordWidth k)
    {r : Check ℓ H (WordRead.wordWidth k)} (he : Exact r (nonzero hH)) :
    aggregate (send p hH) (factor p q hH hℓ r) MemoryLink.exchange (input x) =
      (SelfApplication.checked p q H k (2^ℓ) (List.ofFn x) : ZMod 2) := by
  change (∑ n, one p q x hH hℓ r n) = _
  rw [← value_sum p q x hH hℓ ha,← (partition σ ℓ H (WordRead.wordWidth k)).sum_comp
    (one p q x hH hℓ r)]
  simp only [Fintype.sum_prod_type,product p q x _ hH hℓ he,Nat.cast_sum]

end SuperlinearMcsp.VerifierPanel
