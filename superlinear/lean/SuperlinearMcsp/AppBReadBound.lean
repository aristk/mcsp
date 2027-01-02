/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Dense
import Mathlib.Algebra.Polynomial.Roots

/-!
# Appendix B (§B.1 & §B.2) Read Bound and Interpolant Degree Lower Bound
-/

namespace SuperlinearMcsp.AppB

open Research.B2

theorem mcsp_const_false (n a : ℕ) : Research.B2.MCSP (fun _ : Fin n → Bool => false) a := by
  use .output (.const false)
  constructor
  · ext x
    rfl
  · exact Nat.zero_le a

theorem mcsp_mono {n a b : ℕ} {f : Research.B2.Table n} (hab : a ≤ b) (h : Research.B2.MCSP f a) : Research.B2.MCSP f b := by
  rcases h with ⟨c, ⟨h1, h2⟩⟩
  use c
  exact ⟨h1, h2.trans hab⟩

theorem unread_tables_card {n : ℕ} (Q : Finset (Fin n → Bool)) :
    (Finset.univ.filter (fun x : Research.B2.Table n => ∀ i ∈ Q, x i = false)).card = 2 ^ (2 ^ n - Q.card) := by
  let S := {x : Table n // ∀ i ∈ Q, x i = false}
  let Target := ({i : Fin n → Bool // i ∉ Q} → Bool)
  have e : S ≃ Target := {
    toFun := fun x i => x.1 i.1
    invFun := fun g => ⟨fun i => if h : i ∈ Q then false else g ⟨i, h⟩, by
      intro i hi
      simp [hi]⟩
    left_inv := by
      rintro ⟨x, hx⟩
      ext y
      by_cases hy : y ∈ Q
      · simp [hy, hx y hy]
      · simp [hy]
    right_inv := by
      intro g
      ext ⟨i, hi⟩
      simp [hi]
  }
  have h_card_eq : (Finset.univ.filter (fun x : Research.B2.Table n => ∀ i ∈ Q, x i = false)).card = Fintype.card S := (Fintype.card_subtype _).symm
  rw [h_card_eq, Fintype.card_congr e]
  simp only [Target, Fintype.card_fun, Fintype.card_bool]
  have hsub : Fintype.card {i : Fin n → Bool // i ∉ Q} = (Qᶜ : Finset (Fin n → Bool)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp
  rw [hsub, Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem read_bits_pow_bound {n a b : ℕ} {α : Type*} (A : Research.B2.Table n → α) (Q : Finset (Fin n → Bool))
    (hsep : ∀ x y, Research.B2.MCSP x a → ¬ Research.B2.MCSP y b → A x ≠ A y)
    (hdep : ∀ x y, (∀ i ∈ Q, x i = y i) → A x = A y) :
    2 ^ (2 ^ n - Q.card) ≤ (SuperlinearMcsp.Tables.smallTables n b).card := by
  have h_const : MCSP (fun _ : Fin n → Bool => false) a := mcsp_const_false n a
  let filtered := Finset.univ.filter (fun x : Research.B2.Table n => ∀ i ∈ Q, x i = false)
  have h_sub : filtered ⊆ SuperlinearMcsp.Tables.smallTables n b := by
    intro x hx
    simp only [filtered, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [SuperlinearMcsp.Tables.smallTables, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h_not
    have h_eval : A x = A (fun _ => false) := hdep x (fun _ => false) (fun i hi => hx i hi)
    have h_sep := hsep (fun _ => false) x h_const h_not
    exact h_sep h_eval.symm
  have h_card_le := Finset.card_le_card h_sub
  rw [unread_tables_card Q] at h_card_le
  exact h_card_le

theorem read_bits_lower_bound {n a b : ℕ} {α : Type*} (A : Research.B2.Table n → α) (Q : Finset (Fin n → Bool))
    (hn : 0 < n) (hl : n + 2 ≤ b) (h₀ : 7 ≤ b) (hcap : b * n ≤ 2 ^ n)
    (hsep : ∀ x y, Research.B2.MCSP x a → ¬ Research.B2.MCSP y b → A x ≠ A y)
    (hdep : ∀ x y, (∀ i ∈ Q, x i = y i) → A x = A y) :
    2 ^ n - (b * n + 8 * b) ≤ Q.card := by
  have h_pow := read_bits_pow_bound A Q hsep hdep
  have h_count := SuperlinearMcsp.Tables.count_le n b hn hl h₀ hcap
  have h_le := h_pow.trans h_count
  have h_exp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h_le
  omega

theorem gate_read_lower_bound {n a b G : ℕ} {α : Type*} (A : Research.B2.Table n → α) (Q : Finset (Fin n → Bool))
    (hn : 0 < n) (hl : n + 2 ≤ b) (h₀ : 7 ≤ b) (hcap : b * n ≤ 2 ^ n) (hQ : Q.card ≤ 2 * G + 1)
    (hsep : ∀ x y, Research.B2.MCSP x a → ¬ Research.B2.MCSP y b → A x ≠ A y)
    (hdep : ∀ x y, (∀ i ∈ Q, x i = y i) → A x = A y) :
    2 ^ n - (b * n + 8 * b) ≤ 2 * G + 1 := by
  have h_lb := read_bits_lower_bound A Q hn hl h₀ hcap hsep hdep
  exact h_lb.trans hQ

theorem interpolant_degree_lower_bound {K : Type*} [Field K] [DecidableEq K] (P : Polynomial K) (S₁ S₂ : Finset K)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (h0 : ∀ x ∈ S₁, P.eval x = 0) (h1 : ∀ x ∈ S₂, P.eval x = 1) :
    max S₁.card S₂.card ≤ P.natDegree := by
  have hP_nonzero : P ≠ 0 := by
    intro h
    rcases h₂ with ⟨x, hx⟩
    have := h1 x hx
    rw [h, Polynomial.eval_zero] at this
    norm_num at this
  have hP1_nonzero : P - 1 ≠ 0 := by
    intro h
    rcases h₁ with ⟨x, hx⟩
    have := h0 x hx
    have h_eval : (P - 1).eval x = P.eval x - 1 := by
      rw [Polynomial.eval_sub, Polynomial.eval_one]
    rw [h, Polynomial.eval_zero] at h_eval
    rw [this] at h_eval
    norm_num at h_eval
  have hle1 : S₁.val ≤ P.roots := (Multiset.le_iff_subset S₁.nodup).mpr (fun x hx => (Polynomial.mem_roots hP_nonzero).mpr (h0 x hx))
  have h_roots1 : S₁.card ≤ P.roots.card := Multiset.card_le_card hle1
  have hle2 : S₂.val ≤ (P - 1).roots := (Multiset.le_iff_subset S₂.nodup).mpr (fun x hx => by
    rw [Polynomial.mem_roots hP1_nonzero]
    show (P - 1).eval x = 0
    rw [Polynomial.eval_sub, Polynomial.eval_one, h1 x hx, sub_self])
  have h_roots2 : S₂.card ≤ (P - 1).roots.card := Multiset.card_le_card hle2
  have h_deg1 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have h_deg2 : (P - 1).roots.card ≤ (P - 1).natDegree := Polynomial.card_roots' (P - 1)
  have h_deg_sub : (P - 1).natDegree ≤ max P.natDegree (1 : Polynomial K).natDegree := Polynomial.natDegree_sub_le P 1
  have h_deg_one : (1 : Polynomial K).natDegree = 0 := Polynomial.natDegree_one
  rw [h_deg_one] at h_deg_sub
  have h_max_le : max P.natDegree 0 ≤ P.natDegree := by
    rcases h₂ with ⟨x2, hx2⟩
    rcases h₁ with ⟨x1, hx1⟩
    by_cases hdeg0 : P.natDegree = 0
    · have h_const := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [h_const] at h0 h1
      have := h0 x1 hx1
      rw [Polynomial.eval_C] at this
      have := h1 x2 hx2
      rw [Polynomial.eval_C] at this
      omega
    · have : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hdeg0
      rw [max_eq_left (Nat.zero_le _)]
  have h1_le : S₁.card ≤ P.natDegree := h_roots1.trans h_deg1
  have h2_le : S₂.card ≤ P.natDegree := by
    calc S₂.card ≤ (P - 1).roots.card := h_roots2
    _ ≤ (P - 1).natDegree := h_deg2
    _ ≤ max P.natDegree 0 := h_deg_sub
    _ ≤ P.natDegree := h_max_le
  exact max_le h1_le h2_le

end SuperlinearMcsp.AppB
