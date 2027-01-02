/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBalanced

/-!
# Finite batches for shallow lookup formulas
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

private abbrev LookupFiber (code : α → β) (b : β) := {a : α // code a = b}

/-- Each code class is divided into blocks of at most `q` ranked elements. -/
abbrev LookupBatches (code : α → β) (q : ℕ) :=
  Σ b : β, Fin (Fintype.card (LookupFiber code b) / q + 1)

abbrev LookupBatchMembers (code : α → β) (q : ℕ) (z : LookupBatches code q) :=
  {a : LookupFiber code z.1 // (Fintype.equivFin (LookupFiber code z.1) a).val / q = z.2.val}

theorem lookupBatch_card_le (code : α → β) {q : ℕ} (hq : 0 < q) :
    Fintype.card (LookupBatches code q) ≤ Fintype.card α / q + Fintype.card β := by
  let fiber (b : β) := LookupFiber code b
  let d := fun b : β => Fintype.card (fiber b) / q
  have hfibers : (∑ b : β, Fintype.card (fiber b)) = Fintype.card α := by
    let e : (Σ b : β, fiber b) ≃ α :=
      { toFun := fun p => p.2.1
        invFun := fun a => ⟨code a, ⟨a, rfl⟩⟩
        left_inv := by
          rintro ⟨b, a, ha⟩
          subst b
          rfl
        right_inv := by intro a; rfl }
    rw [← Fintype.card_congr e, Fintype.card_sigma]
  have hdecomp : (∑ b : β, d b) * q + ∑ b : β, Fintype.card (fiber b) % q =
      Fintype.card α := by
    calc
      (∑ b : β, d b) * q + ∑ b : β, Fintype.card (fiber b) % q =
          ∑ b : β, (d b * q + Fintype.card (fiber b) % q) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = ∑ b : β, Fintype.card (fiber b) := by
            apply Finset.sum_congr rfl
            intro b _
            simpa [d, Nat.mul_comm] using Nat.div_add_mod (Fintype.card (fiber b)) q
      _ = Fintype.card α := hfibers
  have hd : (∑ b : β, d b) ≤ Fintype.card α / q := by
    apply (Nat.le_div_iff_mul_le hq).2
    omega
  calc
    Fintype.card (LookupBatches code q) = ∑ b : β, (d b + 1) := by
      simp [LookupBatches, d, fiber, LookupFiber]
    _ = (∑ b : β, d b) + Fintype.card β := by simp [Finset.sum_add_distrib]
    _ ≤ Fintype.card α / q + Fintype.card β := Nat.add_le_add_right hd _

omit [Fintype β] in
theorem lookupBatch_members_card_le (code : α → β) {q : ℕ} (hq : 0 < q)
    (z : LookupBatches code q) : Fintype.card (LookupBatchMembers code q z) ≤ q := by
  let e := Fintype.equivFin (LookupFiber code z.1)
  refine (Fintype.card_le_of_injective
    (fun a : LookupBatchMembers code q z =>
      (⟨(e a.1).val % q, Nat.mod_lt _ hq⟩ : Fin q)) ?_).trans_eq ?_
  · intro a a' h
    apply Subtype.ext
    apply e.injective
    apply Fin.ext
    have hrem : (e a.1).val % q = (e a'.1).val % q := congrArg Fin.val h
    have ha := Nat.div_add_mod (e a.1).val q
    have ha' := Nat.div_add_mod (e a'.1).val q
    have hqa : (e a.1).val / q = z.2.val := a.2
    have hqa' : (e a'.1).val / q = z.2.val := a'.2
    rw [hqa] at ha
    rw [hqa'] at ha'
    omega
  · simp

omit [Fintype β] in
theorem lookupBatch_cover (code : α → β) {q : ℕ} (a : α) :
    ∃ z : LookupBatches code q, ∃ p : LookupBatchMembers code q z, p.1.1 = a := by
  let b := code a
  let p : LookupFiber code b := ⟨a, rfl⟩
  let e := Fintype.equivFin (LookupFiber code b)
  let k : Fin (Fintype.card (LookupFiber code b) / q + 1) :=
    ⟨(e p).val / q, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (e p).isLt))⟩
  refine ⟨⟨b, k⟩, ⟨p, ?_⟩, rfl⟩
  change (e p).val / q = k.val
  rfl

theorem Ready.batch_or {γ : Type} {P : (γ → Bool) → Prop}
    {d e s l : ℕ} (test : α → γ → Bool) (code : α → β)
    (suffix : β → γ → Bool) (hc : Fintype.card (LookupBatches code (2 ^ s)) ≤ 2 ^ l)
    (htest : ∀ a, Ready P (test a) d) (hsuffix : ∀ b, Ready P (suffix b) e) :
    Ready P
      (fun x ↦ decide (∃ a, test a x = true ∧ suffix (code a) x = true))
      (max (d + s) e + 1 + l) := by
  let batchFormula : LookupBatches code (2 ^ s) → γ → Bool := fun z x =>
    decide (∃ p : LookupBatchMembers code (2 ^ s) z, test p.1.1 x = true) && suffix z.1 x
  have hbatch : ∀ z, Ready P (batchFormula z) (max (d + s) e + 1) := by
    intro z
    have htest' : Ready P
        (fun x ↦ decide (∃ p : LookupBatchMembers code (2 ^ s) z, test p.1.1 x = true))
        (d + s) := by
      apply Ready.any_of_card
        (f := fun p : LookupBatchMembers code (2 ^ s) z => test p.1.1)
      · simpa using lookupBatch_members_card_le code (Nat.two_pow_pos s) z
      · exact fun p => htest p.1.1
    have htest'' : Ready P
        (fun x ↦ decide (∃ p : LookupBatchMembers code (2 ^ s) z, test p.1.1 x = true))
        (max (d + s) e) := htest'.mono (Nat.le_max_left (d + s) e)
    have hsuffix' : Ready P (suffix z.1) (max (d + s) e) :=
      (hsuffix z.1).mono (Nat.le_max_right (d + s) e)
    simpa [batchFormula] using htest''.boolAnd hsuffix'
  have hall := Ready.any_of_card batchFormula hc hbatch
  apply Ready.congr hall
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [batchFormula, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨z, ⟨p, hp⟩, hs⟩
    have hcode : code p.1.1 = z.1 := p.1.2
    exact ⟨p.1.1, hp, by simpa [hcode] using hs⟩
  · rintro ⟨a, ha, hs⟩
    obtain ⟨z, p, hpa⟩ := lookupBatch_cover code a
    have hcode : code a = z.1 := by rw [← hpa]; exact p.1.2
    exact ⟨z, ⟨⟨p, by simpa [hpa] using ha⟩, by simpa [hcode] using hs⟩⟩

end SuperlinearMcsp.Shallow

end
