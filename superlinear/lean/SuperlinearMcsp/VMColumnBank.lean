/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMColumnProgram

/-!
# Addressing the shared bank and bounding the external streams
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns.Producer

open Expr WordRead Router RegularNetwork Column LaterScale PrimeScale VerifierSize
open Family FinalLayer LayoutFit PreparedInput
open scoped Classical

variable {H₀ H c n : ℕ} {G : Repeated H₀ H} (B : Packed G c n)

variable {off : ℕ} (i : B.out.sums.Layout) {ro : Data (wordSize H)}
    {D : Bits} {z : Fin B.length → Bool}

theorem left_loaded (hr : Tables.Loaded ro off (2^(H/2)) (bank B)) (s : Slot) :
    Loaded ro (left B off i s) (H/2) ((plan B i).tables (j H+(H.log2+1)) s) :=
  load hr (i,.inl s)

theorem right_loaded (hr : Tables.Loaded ro off (2^(H/2)) (bank B)) (s : TestSlot n) :
    Loaded ro (right B off i s) (H/2) ((decision B i).tables (row_bits H₀ H) s) :=
  load hr (i,.inr s)

theorem access (b : Settings H₀ H (ports H₀) (c+ports H₀) 8) (hn : Small H₀ H n)
    (hi : B.out.sums.which (B.cube.symm z) = i)
    (hr : Tables.Loaded ro off (2^(H/2)) (bank B)) (hD : Image.Input ro D)
    (he : D.length = inputSize H₀ H) :
    Access (f := format H (ports H₀)) (row_bits H₀ H) (plan B i)
      (B.z (B.cube.symm z)) D (B.binary.wiring D z) (wordSize H) (wordIndex H)
      Choices.origin (left B off i) ro :=
  b.access (exact_plan B i D z hi) (b.size.safe B hn) hn.header hn.aux
    (B.binary.size D z) (left_loaded B i hr) hD he

theorem writer_spec (b : Settings H₀ H (ports H₀) (c+ports H₀) 8) (hn : Small H₀ H n)
    (hi : B.out.sums.which (B.cube.symm z) = i)
    (hr : Tables.Loaded ro off (2^(H/2)) (bank B)) (hD : Image.Input ro D)
    (he : D.length = inputSize H₀ H) :
    Nonempty (Write.Spec (ports H₀) (Fintype.card B.out.V) (Fintype.card B.out.E)
      (upper H) (wordIndex H) (base H₀ H (ports H₀)) (frames H₀ H) (capacity H₀ H)
      (wordSize H) (format H (ports H₀)) (B.binary.wiring D z) (code B off i) ro
      (fun s ↦ Slices.Tape s (wordIndex H) Choices.origin (Columns.packed (B.z (B.cube.symm z))))) :=
  spec (hn.degree.trans hn.single) b (B.binary.size D z)
    (access B i b hn hi hr hD he) B.bound

variable (D : Bits) (z : Fin B.length → Bool)

theorem copied_bits (b : Room H₀ H) :
    Write.externalBitTotal (Fintype.card B.out.V) (upper H) (format H (ports H₀))
      (B.binary.wiring D z) ≤ 2*groups H₀ H := by
  have hh := exact_plan B _ D z rfl
  rw [external_eq (Design.Exact.external hh)]
  exact (B.binary.size D z).external.trans b.copy

theorem writer_time (b : Room H₀ H) (hn : Small H₀ H n) :
    Write.timeBound (ports H₀) (Fintype.card B.out.V) (Fintype.card B.out.E)
      (upper H) (n^4) (Write.externalBitTotal (Fintype.card B.out.V) (upper H)
        (format H (ports H₀)) (B.binary.wiring D z)) ≤ groups H₀ H * n^12 := by
  have hc := copied_bits B D z b
  rw [← rows_exact] at hc ⊢
  exact (write_time hn.large ((Nat.two_pow_pos _).trans_le (col_count b.large))
    hn.degree (vertices B) (edges B hn) hc).trans
    (scaled_restrict hn.large _ (by decide))

theorem external_room (b : Room H₀ H) :
    Write.externalBitTotal (Fintype.card B.out.V) (upper H) (format H (ports H₀))
      (B.binary.wiring D z) + wordSize H ≤ 2^wordSize H := by
  have h₁ := copied_bits B D z b
  have h₂ := b.groups_le.trans_lt b.memory
  have h₃ : wordSize H ≤ half (wordSize H) := by
    have ha := b.large
    have hw := b.word
    have ht := Nat.lt_two_pow_self (n := wordSize H - 1)
    unfold half
    omega
  have h₄ : 2*localSize (wordSize H) = half (wordSize H) := by
    unfold localSize half
    rw [show wordSize H - 1 = wordSize H - 2 + 1 by have := b.word;have := b.large;omega,
      pow_succ']
  have h₅ : 2*half (wordSize H) = 2^wordSize H := by
    unfold half
    rw [← pow_succ',Nat.sub_add_cancel (by have := b.large;have := b.word;omega)]
  omega

end SuperlinearMcsp.WordBlock.VM.Columns.Producer
