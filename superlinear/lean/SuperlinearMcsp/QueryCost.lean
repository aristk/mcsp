/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Switch

/-!
# Gate costs for all the inputs to the sparse-relation calls

The data words, address bits and the auxiliary lists are live wires. A
bound for each side of a query suffices, even if all repeated selectors
and all repeated queries are built independently.
-/

noncomputable section

namespace SuperlinearMcsp.Wires

open Research.B2 Splice Records Disagreements
open scoped Classical

variable {X K W : Type} {n a : ℕ} {A : Set (Table n)}

abbrev Env (n : ℕ) := Fin n → Bool

structure Both (A : Set (Table n)) (v : Env n → Pair X) : Prop where
  l : Ready A (fun x ↦ (v x).1)
  r : Ready A (fun x ↦ (v x).2)

structure PairCost (A : Set (Table n)) (v : Env n → Pair X) (c : ℕ) : Prop where
  l : Cost A (fun x ↦ (v x).1) c
  r : Cost A (fun x ↦ (v x).2) c

structure Available (A : Set (Table n)) (addr : K ↪ Binary W) (u : Env n → Base X K) : Prop where
  fixed : Constants A
  ha : ∀ i, Ready A (fun x ↦ addr ((u x).a i))
  hp : ∀ i, Ready A (fun x ↦ addr ((u x).p i))
  hd : Both A (fun x ↦ (u x).data)
  hs : Both A (fun x ↦ (u x).seed)

structure Supplied (A : Set (Table n)) (t : Env n → Lists X) : Prop where
  one : Both A (fun x ↦ (t x).z₁)
  two : Both A (fun x ↦ (t x).z₂)
  three : Both A (fun x ↦ (t x).z₃)
  four : Both A (fun x ↦ (t x).z₄)

variable {e : X ≃ K × W} {addr : K ↪ Binary W} {τ : Fin 48 → Equiv.Perm W}
  {code : Code (Binary W) W} {u : Env n → Base X K} {t : Env n → Lists X}
  {z U V : Env n → Pair X}

theorem Both.free (h : Both A z) (c : ℕ) : PairCost A z c :=
  ⟨h.l.free.mono (Nat.zero_le _), h.r.free.mono (Nat.zero_le _)⟩

theorem Available.live_left (h : Available A addr u) (hz : Both A z)
    (e : X ≃ K × W) (l : Fin 5) (k : K) :
    Ready A (fun x ↦ Records.left e addr (u x) (z x) l k) := by
  fin_cases l
  · exact h.fixed.fixed (addr k)
  · exact h.ha k
  · exact h.hd.l.rewire (fun i ↦ e.symm (k,i))
  · exact h.hs.l.rewire (fun i ↦ e.symm (k,i))
  · exact hz.l.rewire (fun i ↦ e.symm (k,i))

theorem Available.live_right (h : Available A addr u) (hz : Both A z)
    (e : X ≃ K × W) (l : Fin 5) (k : K) :
    Ready A (fun x ↦ Records.right e addr (u x) (z x) l k) := by
  fin_cases l
  · exact h.hp k
  · exact h.fixed.fixed (addr k)
  · exact h.hd.r.rewire (fun i ↦ e.symm (k,i))
  · exact h.hs.r.rewire (fun i ↦ e.symm (k,i))
  · exact hz.r.rewire (fun i ↦ e.symm (k,i))

variable [Fintype K]

theorem Available.mask (h : Available A addr u) (hz : Both A z) (hc : Encoder code a)
    (i : Tag) : PairCost A (fun x ↦ maskAt e addr τ code (u x) (z x) i)
      (Fintype.card K * a) := by
  rcases i with _ | i | ⟨l,r⟩
  · exact hz.free _
  · exact Both.free ⟨hz.l.rewire (inner e (τ i)), hz.r.rewire (inner e (τ i))⟩ _
  · exact ⟨hc.make e _ (h.live_left hz e l) r, hc.make e _ (h.live_right hz e l) r⟩

variable [Fintype X] [DecidableEq X]

omit [Fintype K] [DecidableEq X] in
theorem Both.add (h : Both A U) (hv : Both A V) {b : ℕ} (hcost : Fintype.card X ≤ b) :
    PairCost A (fun x ↦ U x + V x) b :=
  ⟨(h.l.plus hv.l).mono hcost, (h.r.plus hv.r).mono hcost⟩

omit [Fintype K] in
theorem PairCost.splice (h : PairCost A z a) (hu : Both A U) (hv : Both A V) :
    PairCost A (fun x ↦ Splice.splice (support (z x).1) (support (z x).2) (U x) (V x))
      (a + Fintype.card X * 3) :=
  ⟨h.l.mix hu.l hv.l, h.r.mix hu.r hv.r⟩

theorem Available.probe (h : Available A addr u) (hz : Both A z) (hu : Both A U)
    (hv : Both A V) (hc : Encoder code a) (i : Probe) :
    PairCost A (fun x ↦ Records.probe e addr τ code (u x) (z x) (U x) (V x) i)
      (Fintype.card K * a + Fintype.card X * 3) := by
  rcases i with i | ⟨i,b⟩
  · fin_cases i
    · exact hz.free _
    · exact hu.free _
    · exact hv.free _
    · exact hu.add hv (by omega)
  · have hm := h.mask (e := e) (τ := τ) hz hc i
    cases b
    · exact hm.splice hv hu
    · exact hm.splice hu hv

theorem Available.query (h : Available A addr u) (ht : Supplied A t) (hc : Encoder code a)
    (i : Visit) : PairCost A (fun x ↦ visits e addr τ code (u x) (t x) i)
      (Fintype.card K * a + Fintype.card X * 3) := by
  rcases i with b | ⟨j,i⟩
  · cases b
    · exact h.hs.add h.hd (by omega)
    · exact h.hs.free _
  · fin_cases j
    · exact h.probe ht.one ht.two ht.three hc i
    · exact h.probe ht.two ht.one ht.three hc i
    · exact h.probe ht.three ht.four ht.one hc i
    · exact h.probe ht.four ht.three ht.one hc i

end SuperlinearMcsp.Wires
