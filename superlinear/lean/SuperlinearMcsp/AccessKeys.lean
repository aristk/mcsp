/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ScheduledLog
import SuperlinearMcsp.SortLog

/-!
# Lexicographic keys for records in the fixed-size log

Chronological histories have distinct address and time pairs. Thus the
last two fields, although covered by every transfer, cannot break a tie
between the first two fields on a correct sorting certificate.
-/

noncomputable section

namespace SuperlinearMcsp.AccessKeys

open Memory LogBuffer Router
open scoped Classical

variable {b n : ℕ}

abbrev Key (b : ℕ) := Word b ×ₗ (Word b ×ₗ (Word b ×ₗ Word b))

def field (b x : ℕ) : Word b := ⟨x % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def pack (b : ℕ) (e : Access) : Key b :=
  toLex (field b e.addr,toLex (field b e.time,toLex (field b e.before,field b e.after)))

def read (r : Key b) : Access := ⟨r.1.val,r.2.1.val,r.2.2.1.val,r.2.2.2.val⟩

theorem read_pack {e : Access} (hf : Fits b e) : read (pack b e) = e := by
  simp only [read,pack,field,Nat.mod_eq_of_lt hf.1,Nat.mod_eq_of_lt hf.2.1,
    Nat.mod_eq_of_lt hf.2.2.1,Nat.mod_eq_of_lt hf.2.2.2]
  rfl

theorem pack_read (r : Key b) : pack b (read r) = r := by
  have he (x : Word b) : field b x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [read,pack,he]
  rfl

theorem fits (r : Key b) : Fits b (read r) :=
  ⟨r.1.isLt,r.2.1.isLt,r.2.2.1.isLt,r.2.2.2.isLt⟩

def rows (x : Fin n → Key b) := List.ofFn (read ∘ x)

theorem exists_rows (xs : List Access) (hn : xs.length = n)
    (hf : ∀ e ∈ xs, Fits b e) : ∃ x : Fin n → Key b, rows x = xs := by
  subst n
  refine ⟨pack b ∘ xs.get,?_⟩
  refine Eq.trans ?_ (List.ofFn_get xs)
  exact congrArg List.ofFn (funext fun i ↦ read_pack (hf _ (List.get_mem xs i)))

def Different (e f : Access) := e.addr ≠ f.addr ∨ e.time ≠ f.time

theorem unique_keys {xs : List Access} (ht : Chronological xs) :
    xs.Pairwise Different := by
  apply ht.imp
  intro e f h
  unfold Different
  omega

variable {u : Fin n → Key b} {xs : List Access}

theorem distinct (ht : Chronological xs) (hp : (rows u).Perm xs) :
    (rows u).Pairwise Different := by
  refine (hp.pairwise_iff ?_).mpr (unique_keys ht)
  intro x y h
  unfold Different at *
  omega

theorem inj (ht : Chronological xs) (hp : (rows u).Perm xs) : Function.Injective u := by
  have hh := List.pairwise_ofFn.mp (distinct ht hp)
  have he : ∀ i j, i < j → u i ≠ u j := by
    intro i j h e
    have hu := hh h
    simp [Different,e] at hu
  intro i j hij
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (he i j h hij)
  · exact h
  · exact False.elim (he j i h hij.symm)

theorem monotone_key {x y : Key b} (hm : x ≤ y) (hn : Different (read x) (read y)) :
    precedes (read x) (read y) := by
  rcases x with ⟨a,t,c,d⟩
  rcases y with ⟨a',t',c',d'⟩
  change toLex (a,toLex (t,toLex (c,d))) ≤ toLex (a',toLex (t',toLex (c',d'))) at hm
  change a.val ≠ a'.val ∨ t.val ≠ t'.val at hn
  change a.val < a'.val ∨ a.val = a'.val ∧ t.val < t'.val
  rcases Prod.Lex.toLex_le_toLex.mp hm with ha|⟨ha,h⟩
  · exact Or.inl ha
  have he : a = a' := ha
  change toLex (t,toLex (c,d)) ≤ toLex (t',toLex (c',d')) at h
  rcases Prod.Lex.toLex_le_toLex.mp h with ht|⟨ht,_⟩
  · exact Or.inr ⟨congrArg Fin.val he,ht⟩
  · have et : t = t' := ht
    exact (hn.elim (fun h ↦ h (congrArg Fin.val he)) (fun h ↦ h (congrArg Fin.val et))).elim

theorem sort_eq (ht : Chronological xs) (hp : (rows u).Perm xs) :
    rows (u ∘ Tuple.sort u) = sortedLog xs := by
  have hr : (rows (u ∘ Tuple.sort u)).Perm xs :=
    ((Tuple.sort u).ofFn_comp_perm (read ∘ u)).trans hp
  refine sorted_unique ?_ (sortedLog_sorted ht) (hr.trans (sortedLog_perm _).symm)
  apply List.pairwise_ofFn.mpr
  intro i j hij
  exact monotone_key (Tuple.monotone_sort u hij.le) (List.pairwise_ofFn.mp (distinct ht hr) hij)

end SuperlinearMcsp.AccessKeys
