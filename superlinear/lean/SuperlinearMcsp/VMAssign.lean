/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMExpr

/-!
# Indirect word assignment with temporary storage above the user data
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM

open Code ProgramISA Fragment Expr
open scoped Classical

variable {a i n m : ℕ} {ro s t u : Data a}

theorem AgreeBelow.write (h : AgreeBelow n s t) (j : Addr a) (v : Word a) :
    AgreeBelow n (Function.update s j v) (Function.update t j v) := by
  intro l hl
  by_cases he : l = j
  · rw [he,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne he,Function.update_of_ne he,h l hl]

theorem AgreeBelow.update_right {j : Addr a} (hj : n ≤ j.val) (v : Word a) :
    AgreeBelow n s (Function.update s j v) := (AgreeBelow.refl n s).update hj v

def storeAt (p v : Addr a) : Fragment a := one ⟨.store,0,p,v,0⟩

theorem store_runs (ro s : Data a) (p v : Addr a) :
    (storeAt p v).Runs ro s 1 (fun t ↦ t = Function.update s (lower (s p)) (s v)) :=
  Fragment.step _ (by intro h; cases h) (by intro h; cases h) rfl

namespace Expr

def user (a : ℕ) (e : Expr) := code a e (localSize a)
def first (a : ℕ) := temp a (localSize a)
def second (a : ℕ) := temp a (localSize a + 1)

theorem user_size (a : ℕ) (e : Expr) : (user a e).size = cost e := size _ _ _

theorem user_run (e : Expr) (ro : Data a) (h : AgreeBelow (localSize a) s t)
    (hf : localSize a + e.depth ≤ half a) :
    (user a e).Runs ro t e.cost (Result (localSize a) s (e.eval ro s)) :=
  (e.run ro t le_rfl hf).map (fun _ g ↦ ⟨h.trans g.1,g.2.trans (congr ro h.symm _)⟩)

def assignCode (a : ℕ) (p x : Expr) :=
  ((user a p ;;ᵥ code a x (localSize a + 1)) ;;ᵥ put (temp a (localSize a + 2)) (maskLocal a))
    ;;ᵥ combine .mask (first a) (temp a (localSize a + 2)) ;;ᵥ storeAt (first a) (second a)

def assign (ro s : Data a) (p x : Expr) :=
  Function.update s (localAddr a (eval ro s p).val) (eval ro s x)

def assignDepth (p x : Expr) := max (max p.depth (x.depth+1)) 3

theorem assign_size (a : ℕ) (p x : Expr) :
    (assignCode a p x).size = p.cost + x.cost + 3 := by
  change (user a p).size + (code a x (localSize a+1)).size + 1 + (1 + 1) = _
  rw [user_size,size]

theorem assign_run (p x : Expr) (ro : Data a) (h : AgreeBelow (localSize a) s t)
    (hf : localSize a + assignDepth p x ≤ half a) :
    (assignCode a p x).Runs ro t (p.cost + x.cost + 3)
      (AgreeBelow (localSize a) (assign ro s p x)) := by
  unfold assignDepth at hf
  let n := localSize a
  let r := temp a (n+2)
  have hr : r.val = n+2 := temp_val (by unfold n;omega)
  have h1 : (first a).val = n := temp_val (by omega)
  have h2 : (second a).val = n+1 := temp_val (by omega)
  have h1' : first a ≠ r := fun e ↦ by rw [e,hr] at h1; omega
  have h2' : second a ≠ r := fun e ↦ by rw [e,hr] at h2; omega
  have h21 : second a ≠ first a := fun e ↦ by rw [e,h1] at h2; omega
  let P := fun u : Data a ↦ AgreeBelow n s u ∧
    u (first a) = p.eval ro s ∧ u (second a) = x.eval ro s
  have hpx : (user a p ;;ᵥ code a x (n+1)).Runs ro t (p.cost + x.cost) P := by
    apply (p.user_run ro h (by omega)).then_run
    intro u hu
    apply (x.run ro u (show localSize a ≤ n+1 by omega) (by omega)).map
    intro y hy
    refine ⟨hu.1.trans (hy.1.mono (by omega)),?_,hy.2.trans (congr ro hu.1.symm _)⟩
    exact (hy.1 (first a) (by omega)).symm.trans hu.2
  rw [show p.cost + x.cost + 3 = p.cost + x.cost + 1 + (1+1) by omega]
  apply Runs.then_run (Q := fun v ↦ ∃ u, P u ∧ v = Function.update u r (maskLocal a))
  · apply hpx.then_run
    intro u hu
    exact (put_runs ro u r (maskLocal a)).map (fun _ g ↦ ⟨u,hu,g⟩)
  · rintro _ ⟨u,hu,rfl⟩
    apply (combine_runs ro _ .mask (first a) r).then_run
    rintro _ rfl
    apply (store_runs ro _ (first a) (second a)).map
    rintro _ rfl
    simp only [Function.update_self,Function.update_of_ne h21,Function.update_of_ne h2',
      Function.update_of_ne h1',hu.2.1,hu.2.2,Binary.eval,masked]
    exact ((hu.1.update (j := r) (by omega) _).update (j := first a) (by omega) _).write _ _

end Expr

end SuperlinearMcsp.WordBlock.VM
