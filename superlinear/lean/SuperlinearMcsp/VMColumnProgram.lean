/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDispatchBounds
import SuperlinearMcsp.VMRowSpec

/-!
# One bank and one deterministic program for a compressed graph
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns.Producer

open Expr WordRead Router RegularNetwork Column LaterScale PrimeScale VerifierSize
open Family FinalLayer LayoutFit PreparedInput
open scoped Classical

variable {H₀ H c n : ℕ} {G : Repeated H₀ H} (B : Packed G c n)

def decision (i : B.out.sums.Layout) :
    Decision B.z n (budget H₀ H).columns ((budget H₀ H).width ^ 2)
      (fun t ↦ B.out.sums.which t = i) :=
  decideLayout (B.profile.layout i)

def plan (i : B.out.sums.Layout) :
    Design B.out.V B.out.E B.S (copies H) (baseDegree H₀) (j H) n (index H₀ H) H :=
  (Design.of_profile (f := format H (ports H₀)) (row_bits H₀ H) B.profile i).choose

def bank : TableIndex B.out.sums.Layout n → ℕ → ℕ
  | (i,.inl u) => (plan B i).tables (j H+(H.log2+1)) u
  | (i,.inr v) => (decision B i).tables (row_bits H₀ H) v

def data := Tables.payload (wordSize H) (2^(H/2)) (bank B)

variable (off : ℕ) (i : B.out.sums.Layout)

def left (s : Slot) := Tables.slot off (2^(H/2))
  (show TableIndex B.out.sums.Layout n from (i,.inl s))

def right (s : TestSlot n) := Tables.slot off (2^(H/2))
  (show TableIndex B.out.sums.Layout n from (i,.inr s))

def code := make (row_bits H₀ H) (plan B i) (wordIndex H) Choices.origin
  (j H+(H.log2+1)) (base H₀ H (ports H₀)) (left B off i)

def check := (decision B i).run (row_bits H₀ H) (right B off i) (wordIndex H) (wordSize H)

def emit := Write.run (ports H₀) (Fintype.card B.out.V) (Fintype.card B.out.E) (upper H)
  (wordIndex H) (base H₀ H (ports H₀)) (frames H₀ H) (capacity H₀ H) (wordSize H) (code B off i)

def program := Cases.all (check B off) (emit B off)

/-- The graph and the expressions are fixed before resolving the absolute bank addresses. -/
def start := Frontend.start H₀ H (ports H₀) (18+(program B 0).size)

theorem vertices : Fintype.card B.out.V ≤ columns H₀ H := by
  have hp := (Nat.le_add_left _ _).trans B.credit
  change Fintype.card (Fin (2^LaterScale.copies H) × B.out.V) ≤ _ at hp
  rw [Fintype.card_prod,Fintype.card_fin] at hp
  change Z H * _ ≤ columns H₀ H * Z H at hp
  rw [mul_comm] at hp
  exact Nat.le_of_mul_le_mul_right hp (Nat.two_pow_pos _)

theorem edges (hn : Small H₀ H n) : Fintype.card B.out.E ≤ columns H₀ H * n := by
  let t := B.cube.symm (fun _ ↦ false)
  have he := Fintype.card_congr (B.out.sums.shape t).port
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  exact le_trans (by omega : Fintype.card B.out.E ≤ Fintype.card B.out.V * baseDegree H₀)
    (Nat.mul_le_mul (vertices B) ((Nat.le_succ _).trans hn.degree))

theorem rows (hn : Small H₀ H n) :
    Write.ExprCostBound (n^4) (code B off i) :=
  made_cost _ hn.large ((Nat.le_succ _).trans hn.degree) hn.low

theorem check_size (b : Room H₀ H) (hn : Small H₀ H n) :
    (check B off i).size ≤ columns H₀ H * n^12 := by
  apply le_trans _ (scaled_restrict hn.large _ (show 8 ≤ 12 by decide))
  exact (decision B i).size _ _ hn.large ((Nat.two_pow_pos _).trans_le (col_count b.large))
    (Nat.mul_le_mul_left _ hn.dimension)

theorem match_bits (z : Fin B.length → Bool) :
    Columns.packed (B.z (B.cube.symm z)) = List.ofFn z :=
  congrArg List.ofFn (B.cube.apply_symm_apply z)

theorem exact_plan (D : Bits) (z : Fin B.length → Bool)
    (hi : B.out.sums.which (B.cube.symm z) = i) :
    (plan B i).Exact (row_bits H₀ H) (format H (ports H₀)) (B.z (B.cube.symm z)) D
      (B.binary.wiring D z) :=
  (Design.of_profile (f := format H (ports H₀)) (row_bits H₀ H) B.profile i).choose_spec
    _ hi D

end SuperlinearMcsp.WordBlock.VM.Columns.Producer
