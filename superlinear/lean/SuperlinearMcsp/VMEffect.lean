/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMAssign

/-!
# Multiplicative verification, sequential composition and tests in the VM
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM

open Code ProgramISA Expr Fragment
open scoped Classical

variable {a T U i pc : ℕ} {ro s t u : Data a} {x y : Fragment a} {v w : ZMod 2}

/-- A successful branch continues in the indicated low memory. A zero
weight permits early rejection. Neither the precondition nor the continuation
observes the scratch words used by the expression stack. -/
def Effect (x : Fragment a) (ro s : Data a) (T : ℕ) (t : Data a) (v : ZMod 2) : Prop :=
  ∀ ⦃pc nxt n z r⦄, Installed ro pc (x.emit pc nxt) → AgreeBelow (localSize a) s r →
    (∀ r', AgreeBelow (localSize a) t r' → Sem ro r' nxt n z) →
    Sem ro r (wordOfNat a pc) (n+T) (v*z)

namespace Effect

theorem finish (h : Effect x ro s T t v) (hi : Installed ro pc (x.emit pc 0)) :
    Sem ro s (wordOfNat a pc) T v := by
  simpa only [zero_add,mul_one] using h (n := 0) (z := 1) hi (AgreeBelow.refl _ s)
    (fun r _ ↦ Sem.halt r)

theorem mono (h : Effect x ro s T t v) (hu : T ≤ U) : Effect x ro s U t v := by
  intro pc nxt n z r hi hr hc
  exact Sem.mono (h hi hr hc) (by omega)

theorem congr (h : Effect x ro s T t v) (ht : AgreeBelow (localSize a) u t) :
    Effect x ro s T u v := by
  intro pc nxt n z r hi hr hc
  exact h hi hr fun r' ht' ↦ hc r' (ht.trans ht')

theorem seq (h : Effect x ro s T t v) (g : Effect y ro t U u w) :
    Effect (x ;;ᵥ y) ro s (T+U) u (v*w) := by
  intro pc nxt n z r hi hr hc
  obtain ⟨hl,hy⟩ := installed_seq hi
  rw [mul_assoc, show n + (T+U) = n + U + T by omega]
  exact h hl hr fun _ h' ↦ g hy h' hc

theorem prepend (h : Effect x ro s T t 1) (g : Effect y ro t U u w) :
    Effect (x ;;ᵥ y) ro s (T+U) u w := by simpa only [one_mul] using h.seq g

theorem append (h : Effect x ro s T t v) (g : Effect y ro t U u 1) :
    Effect (x ;;ᵥ y) ro s (T+U) u v := by simpa only [mul_one] using h.seq g

theorem write (p e : Expr) (ro s : Data a) (hf : localSize a + assignDepth p e ≤ half a) :
    Effect (assignCode a p e) ro s (p.cost + e.cost + 3) (assign ro s p e) 1 := by
  intro pc nxt n z r hi hr hc
  rw [one_mul]
  exact assign_run p e ro hr hf hi hc

def test (a : ℕ) (e : Expr) := user a e ;;ᵥ Fragment.check (first a)

theorem test_size (e : Expr) : (test a e).size = e.cost + 2 :=
  congrArg (· + 2) (user_size a e)

theorem check (e : Expr) (ro s : Data a) (hf : localSize a + e.depth ≤ half a)
    (hv : (e.eval ro s = 0 → v = 0) ∧ (e.eval ro s ≠ 0 → v = 1)) :
    Effect (test a e) ro s (e.cost+2) s v := by
  intro pc nxt n z r hi hr hc
  obtain ⟨hl,hy⟩ := installed_seq hi
  rw [show n+(e.cost+2) = n+2+e.cost by omega]
  apply user_run e ro hr hf hl
  intro r' h'
  apply sem_rejectIfZero (cond := first a) hy
  · intro h
    rw [hv.1 (h'.2.symm.trans h),zero_mul]
  · intro h
    rw [hv.2 (fun he ↦ h (h'.2.trans he)),one_mul]
    exact hc _ h'.1

def whileNZ (e : Expr) (x : Fragment a) := Fragment.loop (user a e) (first a) x

theorem while_size (e : Expr) (x : Fragment a) :
    (whileNZ e x).size = e.cost + 1 + x.size := by
  change (user a e).size + _ + _ = _
  rw [user_size]

theorem done (e : Expr) (x : Fragment a) (ro s : Data a)
    (hf : localSize a + e.depth ≤ half a) (he : e.eval ro s = 0) :
    Effect (whileNZ e x) ro s (e.cost+1) s 1 := by
  intro pc nxt n z r hi hr hc
  obtain ⟨hl,hb,_⟩ := installed_loop hi
  rw [one_mul,show n + (e.cost + 1) = n + 1 + e.cost by omega]
  apply user_run e ro hr hf hl
  intro r' h'
  apply sem_branch hb
  rw [ite_eq_left (show r' (first a) = 0 from h'.2.trans he)]
  exact hc _ h'.1

theorem more {e : Expr} (hf : localSize a + e.depth ≤ half a) (he : e.eval ro s ≠ 0)
    (h : Effect x ro s T t v) (g : Effect (whileNZ e x) ro t U u w) :
    Effect (whileNZ e x) ro s (e.cost+1+T+U) u (v*w) := by
  intro pc nxt n z r hi hr hc
  obtain ⟨hl,hb,hy⟩ := installed_loop hi
  rw [mul_assoc, show n + (e.cost+1+T+U) = n+U+T+1+e.cost by omega]
  apply user_run e ro hr hf hl
  intro r' h'
  apply sem_branch hb
  rw [ite_eq_right (show r' (first a) ≠ 0 from fun eq ↦ he (h'.2.symm.trans eq))]
  exact h hy h'.1 fun _ h'' ↦ g hi h'' hc

end Effect

end SuperlinearMcsp.WordBlock.VM
