/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBank

/-!
# A depth bound on the number of Boolean tables
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler
open scoped Classical

variable {n : ℕ}

/-- A formula records the tree obtained by unfolding all shared wires. -/
inductive Formula (n : ℕ) where
  | input : Fin n → Formula n
  | const : Bool → Formula n
  | gate : Gate → Formula n → Formula n → Formula n

namespace Formula

def eval : Formula n → Table n
  | .input i => fun x ↦ x i
  | .const b => fun _ ↦ b
  | .gate g a b => fun x ↦ g (a.eval x) (b.eval x)

def depth : Formula n → ℕ
  | .input _ | .const _ => 0
  | .gate _ a b => max a.depth b.depth + 1

end Formula

def wireFormula {m : ℕ} (ρ : Fin m → Formula n) : Wire m → Formula n
  | .input i => ρ i
  | .const b => .const b

def circuitFormula {m : ℕ} : Circuit m → (Fin m → Formula n) → Formula n
  | .output w, ρ => wireFormula ρ w
  | .gate g a b tail, ρ =>
      circuitFormula tail (Fin.cases (.gate g (wireFormula ρ a) (wireFormula ρ b)) ρ)

private theorem wire_formula_depth_le {m : ℕ} (τ : Fin m → ℕ) (ρ : Fin m → Formula n)
    (hρ : ∀ i, (ρ i).depth ≤ τ i) (w : Wire m) :
    (wireFormula ρ w).depth ≤ arrival τ w := by
  cases w with
  | input i => exact hρ i
  | const b => simp [wireFormula, Formula.depth, arrival]

private theorem circuit_formula_depth_le {m : ℕ} (C : Circuit m)
    (τ : Fin m → ℕ) (ρ : Fin m → Formula n)
    (hρ : ∀ i, (ρ i).depth ≤ τ i) :
    (circuitFormula C ρ).depth ≤ depthFrom C τ := by
  induction C with
  | output w => exact wire_formula_depth_le τ ρ hρ w
  | @gate m g a b tail ih =>
      let u := wireFormula ρ a
      let v := wireFormula ρ b
      let τ' : Fin (m + 1) → ℕ := Fin.cases (max (arrival τ a) (arrival τ b) + 1) τ
      let ρ' : Fin (m + 1) → Formula n := Fin.cases (.gate g u v) ρ
      have hu : u.depth ≤ arrival τ a := wire_formula_depth_le τ ρ hρ a
      have hv : v.depth ≤ arrival τ b := wire_formula_depth_le τ ρ hρ b
      have hρ' : ∀ i, (ρ' i).depth ≤ τ' i := by
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [ρ', τ', Fin.cases_zero]
          simp only [Formula.depth]
          exact Nat.succ_le_succ (max_le_max hu hv)
        · simp only [ρ', τ', Fin.cases_succ]
          exact hρ j
      simpa only [circuitFormula, depthFrom, u, v, τ', ρ'] using ih τ' ρ' hρ'

private theorem wire_formula_eval {m : ℕ} (ρ : Fin m → Formula n) (x : Fin n → Bool)
    (w : Wire m) :
    (wireFormula ρ w).eval x = w.eval (fun i ↦ (ρ i).eval x) := by
  cases w <;> rfl

private theorem circuit_formula_eval {m : ℕ} (C : Circuit m)
    (ρ : Fin m → Formula n) (x : Fin n → Bool) :
    (circuitFormula C ρ).eval x = C.eval (fun i ↦ (ρ i).eval x) := by
  induction C with
  | output w => exact wire_formula_eval ρ x w
  | @gate m g a b tail ih =>
      simp only [circuitFormula, Circuit.eval]
      rw [ih]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j ↦ rfl) i
      simp only [Fin.cases_zero, Formula.eval]
      rw [wire_formula_eval, wire_formula_eval]

/-- A complete binary formula tree with exactly `d` levels of gates. -/
def FullTree (n : ℕ) : ℕ → Type
  | 0 => Fin (n + 2)
  | d + 1 => Gate × FullTree n d × FullTree n d

noncomputable instance fullTreeFintype (d : ℕ) : Fintype (FullTree n d) := by
  induction d with
  | zero =>
      dsimp [FullTree]
      infer_instance
  | succ d ih =>
      dsimp [FullTree]
      letI : Fintype (FullTree n d) := ih
      infer_instance

def FullTree.eval : ∀ {d : ℕ}, FullTree n d → Table n
  | 0, t => fun x ↦ if h : t.val < n then x ⟨t.val, h⟩ else decide (t.val = n + 1)
  | _d + 1, t => fun x ↦ t.1 (FullTree.eval t.2.1 x) (FullTree.eval t.2.2 x)

private def leafInput (i : Fin n) : Fin (n + 2) := ⟨i.val, by omega⟩

private def leafConst (b : Bool) : Fin (n + 2) :=
  if b then ⟨n + 1, by omega⟩ else ⟨n, by omega⟩

private def projection : Gate := fun x _ ↦ x

def Formula.pad : ∀ (d : ℕ) (f : Formula n), f.depth ≤ d → FullTree n d
  | 0, .input i, _ => leafInput i
  | 0, .const b, _ => leafConst b
  | 0, .gate _ a b, h => by
      have : False := by simp [Formula.depth] at h
      exact this.elim
  | d + 1, .input i, _ => (projection, Formula.pad d (.input i) (by simp [Formula.depth]),
      Formula.pad d (.input i) (by simp [Formula.depth]))
  | d + 1, .const b, _ => (projection, Formula.pad d (.const b) (by simp [Formula.depth]),
      Formula.pad d (.const b) (by simp [Formula.depth]))
  | d + 1, .gate g a b, h =>
      (g, Formula.pad d a (by simp only [Formula.depth] at h; omega),
        Formula.pad d b (by simp only [Formula.depth] at h; omega))

private theorem pad_eval (d : ℕ) (f : Formula n) (h : f.depth ≤ d) :
    (Formula.pad d f h).eval = f.eval := by
  induction d generalizing f with
  | zero =>
      cases f with
      | input i => simp [Formula.pad, FullTree.eval, Formula.eval, leafInput]
      | const b =>
          cases b <;> simp [Formula.pad, FullTree.eval, Formula.eval, leafConst]
      | gate g a b => simp [Formula.depth] at h
  | succ d ih =>
      cases f with
      | input i =>
          simp only [Formula.pad, FullTree.eval, Formula.eval, projection]
          rw [ih (.input i) (by simp [Formula.depth])]
          rfl
      | const b =>
          simp only [Formula.pad, FullTree.eval, Formula.eval, projection]
          rw [ih (.const b) (by simp [Formula.depth])]
          rfl
      | gate g a b =>
          simp only [Formula.pad, FullTree.eval, Formula.eval]
          rw [ih a (by simp only [Formula.depth] at h; omega),
            ih b (by simp only [Formula.depth] at h; omega)]

private theorem fullTree_card (d : ℕ) :
    16 * Fintype.card (FullTree n d) ≤ (16 * (n + 2)) ^ (2 ^ d) := by
  induction d with
  | zero =>
      change 16 * Fintype.card (Fin (n + 2)) ≤ (16 * (n + 2)) ^ 1
      simp
  | succ d ih =>
      have hgate : Fintype.card Gate = 16 := by simp [Gate]
      change 16 * Fintype.card (Gate × FullTree n d × FullTree n d) ≤ _
      simp only [Fintype.card_prod, hgate]
      let B := 16 * (n + 2)
      calc
        16 * (16 * (Fintype.card (FullTree n d) * Fintype.card (FullTree n d)))
            = (16 * Fintype.card (FullTree n d)) *
                (16 * Fintype.card (FullTree n d)) := by ring
        _ ≤ B ^ (2 ^ d) * B ^ (2 ^ d) := Nat.mul_le_mul ih ih
        _ = B ^ (2 ^ (d + 1)) := by
              rw [← pow_add, ← Nat.mul_two, pow_succ]

theorem depth_count {n D : ℕ} {ι : Type} [Fintype ι]
    (f : ι → Table n) (hi : Function.Injective f)
    (hf : ∀ i, ∃ C : Circuit n, C.eval = f i ∧ depth C ≤ D) :
    Fintype.card ι ≤ (16 * (n + 2)) ^ (2 ^ D) := by
  let chosen (i : ι) : Circuit n := Classical.choose (hf i)
  have hchosen (i : ι) : (chosen i).eval = f i ∧ depth (chosen i) ≤ D :=
    Classical.choose_spec (hf i)
  let code (i : ι) : FullTree n D :=
    Formula.pad D (circuitFormula (chosen i) (fun j ↦ Formula.input j))
      (circuit_formula_depth_le (chosen i) (fun _ ↦ 0) (fun j ↦ Formula.input j)
        (by intro j; rfl) |>.trans (hchosen i).2)
  have hcodeEval (i : ι) : (code i).eval = f i := by
    dsimp [code]
    rw [pad_eval]
    · funext x
      simpa only [Formula.eval] using
        (circuit_formula_eval (chosen i) (fun j ↦ Formula.input j) x).trans
          (congrFun (hchosen i).1 x)
  have hcode : Function.Injective code := by
    intro i j he
    apply hi
    calc
      f i = (code i).eval := (hcodeEval i).symm
      _ = (code j).eval := congrArg (fun t : FullTree n D ↦ t.eval) he
      _ = f j := hcodeEval j
  have hcard := fullTree_card (n := n) D
  calc
    Fintype.card ι ≤ Fintype.card (FullTree n D) := Fintype.card_le_of_injective code hcode
    _ ≤ (16 * (n + 2)) ^ (2 ^ D) := by omega

end SuperlinearMcsp.Shallow
