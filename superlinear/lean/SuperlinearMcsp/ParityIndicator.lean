/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessWires

/-! # Exact parity tests under free rewiring and conjunction. -/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open scoped Classical

variable {U V : Type} {P : Ports U} {Q : Ports V} {a b : ℕ} {p q : U → Prop} {r : V → Prop}

def Tests (P : Ports U) (p : U → Prop) (a : ℕ) :=
  Computes P (fun z ↦ if p z then 1 else 0) a

theorem Checks.test (h : Checks P p a) : Tests P p a := h.computes

theorem Tests.congr (h : Tests P p a) (he : ∀ u, p u ↔ q u) :
    Tests P q a := (funext fun u ↦ propext (he u) : p = q) ▸ h

theorem Tests.mono (h : Tests P p a) (he : a ≤ b) : Tests P p b :=
  Computes.mono h he

theorem Tests.pre {f : U → V} (h : Tests Q r b) (hf : Prepares P Q f a) :
    Tests P (r ∘ f) (a+b) := Computes.pre h hf

theorem Tests.free {f : U → V} (h : Tests Q r b) (hf : Prepares P Q f 0) :
    Tests P (r ∘ f) b := (h.pre hf).mono (by omega)

theorem Tests.and (hp : Tests P p a) (hq : Tests P q b) :
    Tests P (fun u ↦ p u ∧ q u) (a+b+1) := by
  apply (Computes.mul hp hq).congr
  intro u
  by_cases h : p u <;> simp [h]

open AccessKeys AccessSlices Router Padding

variable {n H m cap : ℕ}

theorem Tests.route (t : TwoScales.Test H cap) (hm : m = 2^H) (hp : 0 < H) (hw : n ≤ 16*H) :
    Tests (signals m H n) (fun u ↦ Stable.Transfer u.1.a u.1.p u.2.1 u.2.2) (65*(cap+1)) := by
  apply (block_cost (b := n) t hm).congr
  intro u
  have he (i : Lane 16) : (∑ z, TestField.trace t.circuit (request hm u.2.1 u.2.2 u.1 i) z) =
      if Routes (request hm u.2.1 u.2.2 u.1 i) then 1 else 0 :=
    (t.exact _).trans (if_congr (check_pack _) rfl rfl)
  simp only [he,Subcalls.prod_filter,Finset.prod_const_one,routes hp hw]

end SuperlinearMcsp.ParityCost
