/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityNode
import SuperlinearMcsp.LeafCost
import SuperlinearMcsp.BatchRouting

/-!
# Cost of the batched parity test from a single local implementation

The leaf and induction are costed separately. The input layout uses
the four supplied wire banks for each transfer.
-/

noncomputable section

namespace SuperlinearMcsp.BatchCost

open ParityCost BatchRows Subcalls Splice Disagreements
open Research.LookupBank Research.B2
open scoped Classical

variable {h w d a m q : ℕ}

def input (h w : ℕ) : Ports (Leaf.Call h w) where
  live := Leaf.Supplied
  more := Leaf.Supplied.more

abbrev rows (h w d : ℕ) := (input h w).family (Count d)
abbrev CallsAt (q w : ℕ) := Calls (Fin (q+q)) (Binary (W w))
abbrev WirePlan (h q : ℕ) := Prefixes (Fin (q+q)) (K h)

def Wired (P : Ports (CallsAt q w)) (e : WirePlan h q) : Prop :=
  ∀ d : ℕ, Prepares (P.family (Count (d+1))) (rows h w d) (child (group d) e) 0

def budget (h w a : ℕ) : ℕ → ℕ
  | 0 => 27 * 2^h * w * h^2
  | d+1 => 4^(d+1) * a + 2 * budget h w a d

theorem leaf (hh : 1 ≤ h) (hw : h ≤ w) :
    Computes (rows h w 0)
      (fun c ↦ if BatchRows.sorted (c 0) then 1 else 0) (27 * 2^h * w * h^2) := by
  let f : Family 0 (2^h) (W w) → Bool := fun c ↦ decide (BatchRows.sorted (c 0))
  have hc : Computes (rows h w 0) (TestField.value ∘ f) (27 * 2^h * w * h^2) := by
    apply Computes.deterministic
    intro n A x hx
    exact Leaf.build hh hw _ (hx 0)
  exact hc.congr (by intro u; simp only [Function.comp_apply,f,TestField.value,decide_eq_true_eq])

variable {P : Ports (CallsAt q w)} {e : WirePlan h q} {F : Pair (X h w) → ZMod 2}

set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

private theorem combine {X W : Type} [Fintype W] [Fintype X] [DecidableEq X]
    {k b : ℕ} {P : Ports (Instance (Fin k) W)}
    {Q : Ports (Calls (Fin (q+q)) (Binary W))}
    {e : Prefixes (Fin (q+q)) (Fin k)} {F : Pair X → ZMod 2}
    (s : Fin (d+1) → Stage X W k m q)
    (hs : BlockCost P Q ((s 0).plan F) a)
    (hw : Prepares (Q.family (Count (d+1))) (P.family (Count d)) (child (group d) e) 0)
    (ht : Computes (P.family (Count d))
      (BatchRows.run F e d (fun i ↦ s i.succ)) b) :
    Computes (P.family (Count (d+1))) (BatchRows.run F e (d+1) s) (4^(d+1)*a+2*b) := by
  have hn : 1 ≤ 4^(d+1) := Nat.one_le_pow _ _ (by decide)
  have hc := node_cost hn hs hw ht
  exact hc.congr (by intro x; rw [BatchRows.run])

theorem build (hh : 1 ≤ h) (hw : h ≤ w) (he : Wired P e) (d : ℕ)
    (s : Fin d → Layer h w m q)
    (hs : ∀ i, BlockCost (input h w) P ((s i).plan F) a) :
    Computes (rows h w d) (BatchRows.run F e d s) (budget h w a d) := by
  induction d with
  | zero =>
    rw [budget]
    exact leaf hh hw
  | succ d ih =>
    rw [budget]
    have ht := ih (fun i ↦ s i.succ) (fun i ↦ hs i.succ)
    exact combine s (hs 0) (he d) ht

theorem estimate (h w C S : ℕ) (hc : 27 ≤ C) :
    budget h w (C * (S + 2^h*w)) (Transfer.levels h) ≤
      3 * C * Transfer.batch h * (S + 2^h*w) := by
  apply Transfer.batch_cost
  · rw [budget]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
  · intro j _
    rw [budget]
    exact le_of_eq (by ac_rfl)

end SuperlinearMcsp.BatchCost
