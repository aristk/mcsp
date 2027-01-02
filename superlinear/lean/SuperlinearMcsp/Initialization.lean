/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Execution
import SuperlinearMcsp.WordRead

/-!
# Initialization and forced padding in the memory log

Input bits occupy addresses starting at zero. At time zero each receives one
write. Dummy records have distinct addresses in a reserved region above every
real address. Sorting them as ordinary records puts them after the real ones.
-/

namespace SuperlinearMcsp.Initialization

open Memory Execution WordRead

def zeros : Mem := fun _ ↦ 0

def startMem (input : Bits) : Mem := fun i ↦ (input.getD i false).toNat

def init : Nat → Bits → List Access
  | _, [] => []
  | i, b :: bs => ⟨i, 0, 0, b.toNat⟩ :: init (i + 1) bs

def suffix (m : Mem) (i : Nat) (bs : Bits) : Mem :=
  fun a ↦ if i ≤ a then (bs.getD (a - i) false).toNat else m a

def Blank (m : Mem) (i : Nat) := ∀ a, i ≤ a → m a = 0

theorem suffix_cons (m : Mem) (i : Nat) (b : Bool) (bs : Bits) :
    suffix (write m ⟨i, 0, 0, b.toNat⟩) (i + 1) bs = suffix m i (b :: bs) := by
  funext a
  by_cases h : a = i
  · subst a
    simp [suffix, write, show ¬i + 1 ≤ i by omega]
  by_cases h' : i ≤ a
  · have he : a - i = (a - (i + 1)) + 1 := by omega
    simp only [suffix, h', ite_eq_left (show i + 1 ≤ a by omega), ite_true, he, List.getD_cons_succ]
  · simp [suffix, write, h, h', show ¬i + 1 ≤ a by omega]

theorem prepend {m : Mem} {i : Nat} (hb : Blank m i) (bs : Bits) (xs : List Access) :
    consistent m (init i bs ++ xs) ↔ consistent (suffix m i bs) xs := by
  induction bs generalizing i m with
  | nil =>
    have he : suffix m i [] = m := by
      funext a
      unfold suffix
      split
      · rename_i h
        simp [hb a h]
      · rfl
    rw [he, init, List.nil_append]
  | cons b bs ih =>
    have he : Blank (write m ⟨i, 0, 0, b.toNat⟩) (i + 1) := by
      intro a ha
      simp [write, show a ≠ i by omega, hb a (by omega)]
    rw [init, List.cons_append, consistent, ih he, suffix_cons]
    simp [hb i (Nat.le_refl i)]

theorem prepended (input : Bits) (xs : List Access) :
    consistent zeros (init 0 input ++ xs) ↔ consistent (startMem input) xs := by
  have he : suffix zeros 0 input = startMem input := by
    funext a
    simp [startMem, suffix]
  rw [prepend (m := zeros) (i := 0) (fun _ _ ↦ rfl), he]

theorem init_length (i : Nat) (input : Bits) : (init i input).length = input.length := by
  induction input generalizing i <;> simp [init, *]

theorem init_entry {i : Nat} {bs : Bits} {e : Access} (h : e ∈ init i bs) :
    i ≤ e.addr ∧ e.addr < i + bs.length ∧ e.time = 0 := by
  induction bs generalizing i with
  | nil => simp [init] at h
  | cons b bs ih =>
    rw [init, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih h
      rw [List.length_cons]
      omega

theorem init_sorted (i : Nat) (bs : Bits) : Sorted (init i bs) := by
  induction bs generalizing i with
  | nil => simp [Sorted, init]
  | cons b bs ih =>
    rw [init, Sorted, List.pairwise_cons]
    exact ⟨fun _ h ↦ Or.inl (init_entry h).1, ih _⟩

def real (input : Bits) (xs : List Access) := init 0 input ++ xs

def dummy (base d : Nat) := init base (List.replicate d false)

def records (input : Bits) (xs : List Access) (base d : Nat) :=
  real input xs ++ dummy base d

theorem length (input : Bits) (xs : List Access) (base d : Nat) :
    (records input xs base d).length = input.length + xs.length + d := by
  simp [records, real, dummy, init_length, Nat.add_assoc]

variable {base n : Nat} {input : Bits} {xs : List Access}

theorem real_timed (input : Bits) (ht : Timed 1 n xs) : Chronological (real input xs) := by
  refine List.pairwise_append.mpr ⟨(init_sorted ..).chrono, ht.chrono, ?_⟩
  intro e he r hr _
  rw [(init_entry he).2.2]
  exact ht.lower r hr

def Bounded (base : Nat) (xs : List Access) := ∀ e ∈ xs, e.addr < base

theorem bounded (hi : input.length ≤ base) (hl : Bounded base xs) :
    Bounded base (real input xs) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · have := init_entry he
    omega
  · exact hl _ he

theorem padded_timed (ht : Timed 1 n xs) (hi : input.length ≤ base)
    (hl : Bounded base xs) (d : Nat) : Chronological (records input xs base d) := by
  refine List.pairwise_append.mpr ⟨real_timed input ht, (init_sorted ..).chrono, ?_⟩
  intro e he r hr heq
  have := bounded hi hl e he
  have := (init_entry hr).1
  omega

theorem dummy_ok {m : Mem} (hb : Blank m base) (d : Nat) :
    consistent m (dummy base d) := by
  simpa only [dummy, List.append_nil] using
    (prepend hb (List.replicate d false) []).mpr (by trivial)

theorem padded_iff {m : Mem} (hb : Blank m base) (hl : Bounded base xs) (d : Nat) :
    consistent m (xs ++ dummy base d) ↔ consistent m xs := by
  induction xs generalizing m with
  | nil => exact iff_true_intro (dummy_ok hb d)
  | cons e xs ih =>
    have he := hl e (List.mem_cons_self ..)
    have hw : Blank (write m e) base := by
      intro a ha
      simp [write, show a ≠ e.addr by omega, hb a ha]
    rw [List.cons_append, consistent, consistent,
      ih hw (fun _ h ↦ hl _ (List.mem_cons_of_mem _ h))]

theorem sorted_records (ht : Timed 1 n xs) (hi : input.length ≤ base)
    (hl : Bounded base xs) (d : Nat) :
    sortedLog (records input xs base d) = sortedLog (real input xs) ++ dummy base d := by
  have hp := sortedLog_perm (real input xs)
  refine sorted_unique (sortedLog_sorted (padded_timed ht hi hl d)) ?_
    ((sortedLog_perm _).trans (hp.symm.append_right _))
  refine List.pairwise_append.mpr ⟨sortedLog_sorted (real_timed input ht), init_sorted .., ?_⟩
  intro e he r hr
  exact Or.inl (Nat.lt_of_lt_of_le (bounded hi hl e (hp.mem_iff.mp he)) (init_entry hr).1)

/-- The only guessed certificate is the sorted list of the forced records. -/
theorem verified {σ : Type} (p : Program σ) (s : State σ) (answer : Bool)
    (hi : input.length ≤ base) (hl : Bounded base xs) (d : Nat) (ys : List Access) :
    localCheck p n 1 s xs answer ∧ Certificate zeros (records input xs base d) ys ↔
      Result.mk xs answer = execute p n 1 s (startMem input) ∧
        ys = sortedLog (real input xs) ++ dummy base d := by
  have hc : consistent zeros (records input xs base d) ↔ consistent (startMem input) xs :=
    (padded_iff (m := zeros) (fun _ _ ↦ rfl) (bounded hi hl) d).trans (prepended input xs)
  constructor
  · rintro ⟨hm, hp, hs, ha⟩
    have ht := local_timed hm
    have hh := padded_timed ht hi hl d
    have he := (certificate_iff hh hs hp zeros).mp ha
    rw [← sorted_records ht hi hl d]
    exact ⟨(replay_iff ..).mp ⟨hm, hc.mp he⟩,
      sorted_unique hs (sortedLog_sorted hh) (hp.symm.trans (sortedLog_perm _).symm)⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨hm, he⟩ := (replay_iff ..).mpr hx
    have ht := local_timed hm
    have hh := padded_timed ht hi hl d
    have hp := (sortedLog_perm (records input xs base d)).symm
    have hs := sortedLog_sorted hh
    rw [← sorted_records ht hi hl d]
    exact ⟨hm, hp, hs, (certificate_iff hh hs hp zeros).mpr (hc.mpr he)⟩

end SuperlinearMcsp.Initialization
