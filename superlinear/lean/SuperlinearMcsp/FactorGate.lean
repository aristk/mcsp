/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FactorNet
import Research.Foundations.B2

/-!
# Gates, constant pins and copies in a binary factor network

The input convention is that of Research.B2. An output is prepended to
the environment. Both operands can name the same wire, including a wire
that is still read by gates further down the circuit.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet

open Research.B2 Sum
open scoped Classical

variable {X R : Type} {n : ℕ}

def unary (i : X) (v : Bool → R) : Cell X R :=
  ⟨1, by decide, fun _ ↦ i, fun x ↦ v (x 0)⟩

def ternary (i j k : X) (v : Bool → Bool → Bool → R) : Cell X R :=
  ⟨3, by decide, Fin.cases i (Fin.cases j fun _ ↦ k), fun x ↦ v (x 0) (x 1) (x 2)⟩

@[simp] theorem mass_unary (i : X) (v : Bool → R) (u : X → ℕ) :
    (unary i v).mass u = u i := by
  change (∑ _ : Fin 1, u i) = _
  simp

@[simp] theorem mass_ternary (i j k : X) (v : Bool → Bool → Bool → R) (u : X → ℕ) :
    (ternary i j k v).mass u = u i + (u j + u k) := by
  change (∑ l : Fin (2+1), u (Fin.cases i (Fin.cases j fun _ ↦ k) l)) = _
  simp [Fin.sum_univ_succ]

@[simp] theorem eval_unary (i : X) (v : Bool → R) (u : X → Bool) :
    (unary i v).eval u = v (u i) := rfl

@[simp] theorem eval_ternary (i j k : X) (v : Bool → Bool → Bool → R) (u : X → Bool) :
    (ternary i j k v).eval u = v (u i) (u j) (u k) := rfl

theorem env_eq {B : Type} {x : Fin (n+1) → B} {b : B} {y : Fin n → B}
    (h : x 0 = b) (t : ∀ i, x i.succ = y i) : x = Fin.cases b y := by
  funext i
  exact Fin.cases h t i

namespace Net

variable [CommSemiring R] (D : Net (Fin (n+1)) R)

def pin (b : Bool) : Net (Fin n) R :=
  D.attach (F := Unit) (Fin.cases (inr ()) inl)
    (fun _ : Unit ↦ unary (inr ()) fun z ↦ if z = b then 1 else 0) (by
      intro g h
      rw [Fin.sum_univ_succ]
      simp
      have he : h PUnit.unit = h () := rfl
      omega)

theorem pin_eval (b : Bool) (x : Fin n → Bool) :
    (D.pin b).eval x = D.eval (Fin.cases b x) := by
  unfold pin
  rw [attach_fixed _ _ _ _ _ (fun _ ↦ b)]
  · congr 1
    exact env_eq rfl (fun _ ↦ rfl)
  · intro u
    have hu : u = (fun _ ↦ b) ↔ u () = b := by
      exact ⟨fun h ↦ congrFun h (), fun h ↦ funext fun _ ↦ h⟩
    by_cases h : u () = b <;> simp [hu, h]

theorem replace_mass (g : Fin n → ℕ) (i : Fin n) (b : ℕ) :
    (∑ j, if j = i then b else g j) + g i = (∑ j, g j) + b := by
  have he : ∀ j, (if j = i then b else g j) + (if j = i then g j else 0) =
      g j + (if j = i then b else 0) := by
    intro j
    by_cases h : j = i <;> simp [h, add_comm]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ he j)
  simpa only [Finset.sum_add_distrib, Fintype.sum_ite_eq'] using h

/-- Feed the first external port from a second port. A fresh copy cell
separates the two sinks, so the shared input still occurs exactly once. -/
def duplicate (i : Fin n) : Net (Fin n) R :=
  D.attach (F := Bool)
    (Fin.cases (inr false) (fun j ↦ if j = i then inr true else inl j))
    (fun _ : Unit ↦ ternary (inl i) (inr false) (inr true)
      fun x y z ↦ if y = x ∧ z = x then 1 else 0) (by
        intro g h
        rw [Fin.sum_univ_succ]
        simp [apply_ite]
        have := replace_mass g i (h true)
        omega)

theorem duplicate_eval (i : Fin n) (x : Fin n → Bool) :
    (D.duplicate i).eval x = D.eval (Fin.cases (x i) x) := by
  unfold duplicate
  rw [attach_fixed _ _ _ _ _ (fun _ ↦ x i)]
  · congr 1
    apply env_eq rfl
    intro j
    by_cases h : j = i <;> simp [h]
  · intro u
    have hu : u = (fun _ ↦ x i) ↔ u false = x i ∧ u true = x i := by
      rw [funext_iff, Bool.forall_bool]
    by_cases h : u false = x i ∧ u true = x i <;> simp [hu, h]

def feed : Wire n → Net (Fin n) R
  | .const b => D.pin b
  | .input i => D.duplicate i

theorem feed_eval (w : Wire n) (x : Fin n → Bool) :
    (D.feed w).eval x = D.eval (Fin.cases (w.eval x) x) := by
  cases w with
  | const b => exact pin_eval D b x
  | input i => exact duplicate_eval D i x

theorem feed_order (w : Wire n) : (D.feed w).order = 1 + D.order := by
  cases w <;> simp only [feed, pin, duplicate, attach_order, Fintype.card_unit]

theorem feed_width (w : Wire n) : (D.feed w).width ≤ 2 + D.width := by
  cases w <;> simp only [feed, pin, duplicate, attach_width, Fintype.card_unit,
    Fintype.card_bool] <;> omega

/-- Replace a gate output with two external operands and one internal bit. -/
def expose (g : Gate) : Net (Fin (n+2)) R :=
  D.attach (F := Unit)
    (Fin.cases (inr ()) (fun j ↦ inl j.succ.succ))
    (fun _ : Unit ↦ ternary (inl 0) (inl (Fin.succ 0)) (inr ())
      fun x y z ↦ if z = g x y then 1 else 0) (by
        intro t h
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ t]
        simp only [Fin.cases_zero, Fin.cases_succ, elim_inl, elim_inr,
          Fintype.sum_unique, mass_ternary]
        rw [Fin.sum_univ_succ (fun i ↦ t i.succ)]
        have he : h default = h () := rfl
        omega)

theorem expose_eval (g : Gate) (x : Fin n → Bool) (u v : Bool) :
    (D.expose g).eval (Fin.cases u (Fin.cases v x)) = D.eval (Fin.cases (g u v) x) := by
  unfold expose
  rw [attach_fixed _ _ _ _ _ (fun _ ↦ g u v)]
  · congr 1
    exact env_eq rfl (fun _ ↦ rfl)
  · intro f
    have hf : f = (fun _ ↦ g u v) ↔ f () = g u v := by
      exact ⟨fun h ↦ congrFun h (), fun h ↦ funext fun _ ↦ h⟩
    have hv : (Fin.cases u (Fin.cases v x) : Fin (n+2) → Bool) 1 = v := rfl
    by_cases h : f () = g u v <;> simp [hf, h, hv]

def gate (g : Gate) (a b : Wire n) : Net (Fin n) R :=
  ((D.expose g).feed a.lift).feed b

theorem gate_eval (g : Gate) (a b : Wire n) (x : Fin n → Bool) :
    (D.gate g a b).eval x = D.eval (Fin.cases (g (a.eval x) (b.eval x)) x) := by
  rw [gate, feed_eval, feed_eval, Wire.eval_lift, expose_eval]

theorem gate_order (g : Gate) (a b : Wire n) : (D.gate g a b).order = 3 + D.order := by
  rw [gate, feed_order, feed_order, expose, attach_order, Fintype.card_unit]
  omega

theorem gate_width (g : Gate) (a b : Wire n) : (D.gate g a b).width ≤ 5 + D.width := by
  refine (feed_width _ _).trans ((Nat.add_le_add_left (feed_width _ _) _).trans ?_)
  rw [expose, attach_width, Fintype.card_unit]
  omega

end Net

end SuperlinearMcsp.FactorNet
