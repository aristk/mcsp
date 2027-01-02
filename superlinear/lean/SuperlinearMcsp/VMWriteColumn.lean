/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteReset

/-!
# Executing one group column under a row invariant
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} {S : Spec D N M g k base frames W a f w c ro Inv}

/-- Construct the entire finite execution history, with zero iterations allowed. -/
theorem history {X : Type} (P : ℕ → X → Prop) (R : ℕ → X → X → Prop) {x : X}
    (h : P 0 x) (next : ∀ i < n, ∀ s, P i s → ∃ t, R i s t ∧ P (i+1) t) :
    ∃ states : ℕ → X, states 0 = x ∧ (∀ i ≤ n, P i (states i)) ∧
      ∀ i < n, R i (states i) (states (i+1)) := by
  let succ (i : ℕ) (s : X) :=
    if e : ∃ t, R i s t ∧ P (i+1) t then e.choose else s
  let states : ℕ → X := Nat.rec x (fun i s ↦ succ i s)
  have he (i : ℕ) (hi : i < n) (hp : P i (states i)) :
      R i (states i) (states (i+1)) ∧ P (i+1) (states (i+1)) := by
    have hh := next i hi _ hp
    rw [show states (i+1) = succ i (states i) from rfl]
    simp only [succ,dite_eq_left hh]
    exact hh.choose_spec
  have hc : ∀ i ≤ n, P i (states i) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ h
    | succ i ih => exact fun h' ↦ (he i h' (ih (by omega))).2
  exact ⟨states,rfl,hc,fun i hi ↦ (he i hi (hc _ hi.le)).1⟩

def rowCharge (D g U : ℕ) (f : Control.Format) (w : Wiring) (b i : ℕ) :=
  rowTime D U (externalBits w f (i+2^g*b)).length

def columnCharge (D g U : ℕ) (f : Control.Format) (w : Wiring) (b : ℕ) :=
  5*(2^g+1) + 10 + ((List.range (2^g)).map
    fun j ↦ rowCharge D g U f w b (2^g-j-1)).sum

def During (S : Spec D N M g k base frames W a f w c ro Inv)
    (b i : ℕ) (s : Data a) : Prop :=
  Prefix S (i+2^g*b) s ∧ Countdown.Value s 8 i ∧ Countdown.Value s 9 (2^g-i)

theorem one_column (step : RowStep S U)
    (hstack : localSize a + 3 ≤ half a) (hg : 2^g < 2^a)
    (b : Fin N) (hs : Prefix S (2^g*b.val) s) :
    ∃ t, Effect (groupColumn D N g k base frames W c b) ro s (columnCharge D g U f w b.val) t 1 ∧
      Prefix S (2^g*(b.val+1)) t ∧ Countdown.Value t 9 0 := by
  have hl := (Setup.bounds S).1
  have hm : 2^g*b.val ≤ N*2^g := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ b.isLt.le
  let start := Expr.set (Expr.set s 8 0) 9 (2^g)
  have hb : During S b.val 0 start := by
    rw [During,zero_add,Nat.sub_zero]
    exact ⟨(hs.reset hm (by decide : 4 ≤ 8) (by decide) 0).reset hm (by decide) (by decide) _,
      Countdown.other (Countdown.self _ 8 (Nat.two_pow_pos a)) _ (by omega) (by omega) (by decide),
      Countdown.self _ _ hg⟩
  let R (i : ℕ) (u v : Data a) :=
    Effect (groupBody D N g k base frames W c b) ro u (rowCharge D g U f w b.val i) v 1
  have hstep : ∀ i < 2^g, ∀ u, During S b.val i u →
      ∃ v, R i u v ∧ During S b.val (i+1) v := by
    intro i hi u h
    have h₉ : Countdown.Value u 9 (2^g-(i+1)+1) := by
      rw [show 2^g-(i+1)+1=2^g-i by omega]
      exact h.2.2
    obtain ⟨v,hv,hp,h₈,h₉'⟩ := step b ⟨i,hi⟩ _ u h.1 h.2.1 h₉
    refine ⟨v,hv,?_,h₈,h₉'⟩
    rw [Nat.add_right_comm i 1]
    exact hp
  obtain ⟨states,h₀,hr,he⟩ := history (During S b.val) R hb hstep
  have hcol := groupColumn_effect_of_rows D N g k base frames W c b ro s states
    (rowCharge D g U f w b.val) (by omega) hstack hg h₀.symm (fun i hi ↦ (hr i hi).2.2) he
  obtain ⟨hp,_,hz⟩ := hr _ le_rfl
  rw [Nat.sub_self] at hz
  rw [Nat.mul_succ, Nat.add_comm] -- the next column starts just after the last group
  exact ⟨_,hcol,hp,hz⟩

end SuperlinearMcsp.WordBlock.VM.Write
