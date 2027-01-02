/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

/-!
# Certifying RAM histories by adjacent comparisons (§8)

A history is in program order. Different addresses can have the same timestamp,
as for initialization writes. The certificate is a permutation sorted by address
and then time. Each check of a memory value in the certificate looks back only
one record. Dummies do not belong to the list of real accesses.
-/

namespace SuperlinearMcsp.Memory

abbrev Mem := Nat → Nat

structure Access where
  addr : Nat
  time : Nat
  before : Nat
  after : Nat
  deriving Repr, DecidableEq

def write (m : Mem) (e : Access) : Mem :=
  fun i ↦ if i = e.addr then e.after else m i

def consistent (m : Mem) : List Access → Prop
  | [] => True
  | e :: es => e.before = m e.addr ∧ consistent (write m e) es

def Chronological (xs : List Access) :=
  xs.Pairwise (fun e f ↦ e.addr = f.addr → e.time < f.time)

def precedes (e f : Access) :=
  e.addr < f.addr ∨ (e.addr = f.addr ∧ e.time < f.time)

def Sorted (xs : List Access) := xs.Pairwise precedes

def byKey (e f : Access) :=
  decide (e.addr < f.addr ∨ (e.addr = f.addr ∧ e.time ≤ f.time))

def sortedLog (xs : List Access) := xs.mergeSort byKey

theorem sortedLog_perm (xs : List Access) : (sortedLog xs).Perm xs :=
  List.mergeSort_perm xs byKey

theorem sortedLog_sorted {xs : List Access} (ht : Chronological xs) :
    Sorted (sortedLog xs) := by
  have ht' : xs.Pairwise (fun e f ↦ e.addr ≠ f.addr ∨ e.time ≠ f.time) :=
    ht.imp (by intro a b h; omega)
  have hn := ((sortedLog_perm xs).pairwise_iff
    (R := fun e f ↦ e.addr ≠ f.addr ∨ e.time ≠ f.time)
    (by intro a b h; omega)).mpr ht'
  have he : (sortedLog xs).Pairwise (fun e f ↦ byKey e f = true) :=
    List.pairwise_mergeSort
      (by intro a b c; simp only [byKey, decide_eq_true_eq]; omega)
      (by intro a b; simp only [byKey, Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  apply (hn.and he).imp
  intro a b h
  simp only [byKey, decide_eq_true_eq] at h
  unfold precedes
  omega

theorem sorted_unique {xs ys : List Access} (hx : Sorted xs) (hy : Sorted ys)
    (hp : xs.Perm ys) : xs = ys := by
  apply List.Perm.eq_of_pairwise _ hx hy hp
  intro a b _ _ h1 h2
  unfold precedes at h1 h2
  omega

theorem Sorted.chrono {xs : List Access} (h : Sorted xs) : Chronological xs := by
  apply h.imp
  intro a b hab he
  unfold precedes at hab
  omega

def history (i : Nat) (xs : List Access) : List Access :=
  xs.filter (fun e ↦ e.addr == i)

def chain (v : Nat) : List Access → Prop
  | [] => True
  | e :: es => e.before = v ∧ chain e.after es

theorem history_ordered {xs : List Access} (ht : Chronological xs) (i : Nat) :
    (history i xs).Pairwise (fun e f ↦ e.time < f.time) := by
  apply List.pairwise_filter.mpr
  apply ht.imp
  intro a b hab ha hb
  exact hab ((beq_iff_eq.mp ha).trans (beq_iff_eq.mp hb).symm)

theorem history_eq {xs ys : List Access} (ht : Chronological xs)
    (hu : Chronological ys) (hp : xs.Perm ys) (i : Nat) :
    history i xs = history i ys :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ False.elim (Nat.lt_asymm hab hba))
    (history_ordered ht i) (history_ordered hu i) (hp.filter _)

theorem consistent_iff_histories (xs : List Access) (m : Mem) :
    consistent m xs ↔ ∀ i, chain (m i) (history i xs) := by
  induction xs generalizing m with
  | nil => simp [consistent, history, chain]
  | cons e es ih =>
    rw [consistent, ih]
    constructor
    · rintro ⟨hb, ht⟩ i
      specialize ht i
      by_cases he : i = e.addr
      · subst i
        simpa [history, chain, hb, write] using ht
      · simpa [history, write, he, Ne.symm he] using ht
    · intro h
      have hh := h e.addr
      simp only [history, List.filter_cons, beq_self_eq_true, ite_true, chain] at hh
      refine ⟨hh.1, fun i ↦ ?_⟩
      by_cases he : i = e.addr
      · subst i
        simpa [history, write] using hh.2
      · simpa [history, write, he, Ne.symm he] using h i

theorem consistent_perm {xs ys : List Access} (ht : Chronological xs)
    (hu : Chronological ys) (hp : xs.Perm ys) (m : Mem) :
    consistent m xs ↔ consistent m ys := by
  rw [consistent_iff_histories, consistent_iff_histories]
  simp only [history_eq ht hu hp]

/-- At each step `previous` retains just the immediately preceding write. -/
def adjacent (initial previous : Mem) : List Access → Prop
  | [] => True
  | e :: es => e.before = previous e.addr ∧ adjacent initial (write initial e) es

theorem consistent_iff_adjacent_aux {m init prev : Mem} {ys : List Access}
    (hs : Sorted ys) (hp : ∀ e ∈ ys, m e.addr = prev e.addr)
    (hf : ∀ e ∈ ys, ∀ i, e.addr < i → m i = init i) :
    consistent m ys ↔ adjacent init prev ys := by
  induction ys generalizing m prev with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    rw [consistent, adjacent, hp e List.mem_cons_self]
    apply and_congr_right
    intro _
    apply ih htail
    · intro f hmem
      have he := hhead f hmem
      unfold precedes at he
      simp only [write]
      split
      · rfl
      · exact hf e List.mem_cons_self _ (by omega)
    · intro f hmem i hi
      have he := hhead f hmem
      unfold precedes at he
      rw [write, ite_eq_right (by omega)]
      exact hf e List.mem_cons_self i (by omega)

/-- Sorted adjacent checks are equivalent to replay from the original memory. -/
theorem certificate_iff {xs ys : List Access} (ht : Chronological xs) (hs : Sorted ys)
    (hp : xs.Perm ys) (m : Mem) : adjacent m m ys ↔ consistent m xs := by
  rw [consistent_perm ht hs.chrono hp]
  exact (consistent_iff_adjacent_aux hs (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)).symm

def Certificate (m : Mem) (xs ys : List Access) :=
  xs.Perm ys ∧ Sorted ys ∧ adjacent m m ys

theorem certificate_unique {xs : List Access} (ht : Chronological xs) (m : Mem) :
    (∃ ys, Certificate m xs ys ∧ ∀ ws, Certificate m xs ws → ws = ys) ↔ consistent m xs := by
  constructor
  · rintro ⟨ys, ⟨hp, hs, ha⟩, _⟩
    exact (certificate_iff ht hs hp m).mp ha
  · intro hm
    have hs := sortedLog_sorted ht
    have hp := (sortedLog_perm xs).symm
    refine ⟨sortedLog xs, ⟨hp, hs, (certificate_iff ht hs hp m).mpr hm⟩, ?_⟩
    rintro ys ⟨hpy, hsy, _⟩
    exact sorted_unique hsy hs (hpy.symm.trans hp)

end SuperlinearMcsp.Memory
