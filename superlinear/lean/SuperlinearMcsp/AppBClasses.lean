/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Verifier
import SuperlinearMcsp.Spectrum
import SuperlinearMcsp.Weighted

/-!
# Appendix B: Uniform classification across positive and negative truth tables

Once an interpolating formula `t` represents the sample counts, the weighted
verifier evaluates to `1` on every positive truth table and `0` on every
negative truth table, with uniform slot length `(r + 2) * s.size`.
-/

namespace SuperlinearMcsp.AppB

theorem class_values {p : ℕ} [Fact p.Prime] {s : Spectrum.Samples} {t : Spectrum.Formula (ZMod p)}
    (ht : Spectrum.Represents s t) (r : ℕ) {X : Type*} (pos neg : Set X)
    (f : X → WordRead.Bits → Bool)
    (hpos : ∀ x ∈ pos, Verifier.count r (f x) ∈ s.yes)
    (hneg : ∀ x ∈ neg, Verifier.count r (f x) ∈ s.no) :
    (∀ x ∈ pos, Weighted.sumPrivate (Verifier.length r t) (Verifier.test r (f x) t true) = 1) ∧
    (∀ x ∈ neg, Weighted.sumPrivate (Verifier.length r t) (Verifier.test r (f x) t true) = 0) :=
  ⟨fun x hx => (Verifier.classify ht r (f x)).2.1 (hpos x hx),
   fun x hx => (Verifier.classify ht r (f x)).2.2 (hneg x hx)⟩

theorem class_length {p : ℕ} [Fact p.Prime] {s : Spectrum.Samples} {t : Spectrum.Formula (ZMod p)}
    (ht : Spectrum.Represents s t) (r : ℕ) : Verifier.length r t = (r + 2) * s.size :=
  (Verifier.classify ht r (fun _ => false)).1

end SuperlinearMcsp.AppB
