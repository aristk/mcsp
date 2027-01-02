/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Research.Foundations.B2
import SuperlinearMcsp.Parity
import SuperlinearMcsp.Packet

/-!
# Finite decision procedure for the first routing length

The procedure is deliberately exhaustive. It enumerates primary addresses,
all sixteen binary gates, primary and private assignments and all straight-line
circuits under a given total budget. No restriction is imposed on the order
or number of times a previously created signal can be used.
-/

namespace SuperlinearMcsp.Enumeration

open Research.B2 WordRead Packet Parity

def wires (n : Nat) : List (Wire n) :=
  (List.finRange n).map Wire.input ++ [.const false, .const true]

theorem has_wire {n : Nat} (w : Wire n) : w ∈ wires n := by
  cases w with
  | input i => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  | const b => cases b <;> simp [wires]

def truth (a b c d : Bool) : Gate := fun x y ↦
  if x then (if y then d else c) else (if y then b else a)

def gates : List Gate :=
  [false, true].flatMap fun a ↦
  [false, true].flatMap fun b ↦
  [false, true].flatMap fun c ↦
  [false, true].map (truth a b c)

theorem has_gate (g : Gate) : g ∈ gates := by
  have both (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  unfold gates
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨g false false, both _, g false true, both _, g true false, both _,
    g true true, both _, ?_⟩
  funext x y
  cases x <;> cases y <;> rfl

/-- All circuits on n inputs with exactly k gates. -/
def circuits (n : Nat) : Nat → List (Circuit n)
  | 0 => (wires n).map Circuit.output
  | k + 1 =>
    gates.flatMap fun g ↦ (wires n).flatMap fun a ↦ (wires n).flatMap fun b ↦
      (circuits (n + 1) k).map (Circuit.gate g a b)

theorem has_circuit {n : Nat} (c : Circuit n) : c ∈ circuits n c.cost := by
  induction c with
  | output w =>
    rw [Circuit.cost, circuits]
    exact List.mem_map_of_mem (has_wire w)
  | gate g a b rest ih =>
    rw [Circuit.cost, circuits]
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨g, has_gate _, a, has_wire _, b, has_wire _, rest, ih, rfl⟩

theorem cost_eq {k n : Nat} {c : Circuit n} (h : c ∈ circuits n k) : c.cost = k := by
  induction k generalizing n with
  | zero =>
    rw [circuits, List.mem_map] at h
    obtain ⟨w, _, rfl⟩ := h
    rfl
  | succ k ih =>
    rw [circuits] at h
    simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨g, _, a, _, b, _, t, ht, rfl⟩ := h
    rw [Circuit.cost, ih ht]

def run (n r : Nat) (c : Circuit (n + r)) (x : Bits) : Bool :=
  sumBits r (fun z ↦ c.eval (fun i ↦ (x ++ z).getD i.val false))

def Exact (n r : Nat) (c : Circuit (n + r)) (f : Bits → Bool) :=
  ∀ x : Bits, x.length = n → run n r c x = f x

def verify (n r : Nat) (c : Circuit (n + r)) (f : Bits → Bool) :=
  (List.range (2 ^ n)).all fun i ↦ run n r c (digits n i) == f (digits n i)

theorem verify_iff {n r : Nat} {c : Circuit (n + r)} {f : Bits → Bool} :
    verify n r c f = true ↔ Exact n r c f := by
  rw [verify, List.all_eq_true]
  constructor
  · intro h x hlen
    subst n
    have := h (encode x) (List.mem_range.mpr (encode_lt x))
    rwa [digits_encode, beq_iff_eq] at this
  · intro h i _
    exact beq_iff_eq.mpr (h _ (digits_length ..))

/-- The budget charges every primary input, every private bit and every gate. -/
def Feasible (n cap : Nat) (f : Bits → Bool) :=
  ∃ (r : Nat) (c : Circuit (n + r)), n + r + c.cost ≤ cap ∧ Exact n r c f

def search (n cap : Nat) (f : Bits → Bool) : Bool :=
  (List.range (cap + 1)).any fun r ↦
    (List.range (cap + 1)).any fun k ↦ decide (n + r + k ≤ cap) &&
      (circuits (n + r) k).any fun c ↦ verify n r c f

theorem search_iff {n cap : Nat} {f : Bits → Bool} :
    search n cap f = true ↔ Feasible n cap f := by
  simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    verify_iff]
  constructor
  · rintro ⟨r, _, k, _, hb, c, hc, he⟩
    exact ⟨r, c, by rw [cost_eq hc]; exact hb, he⟩
  · rintro ⟨r, c, hb, he⟩
    exact ⟨r, by omega, c.cost, by omega, hb, c, has_circuit c, he⟩

end SuperlinearMcsp.Enumeration
