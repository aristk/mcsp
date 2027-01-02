/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMCode

/-!
# Relocatable fragments of the seven-word VM instruction set
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM

open Code ProgramISA
open scoped Classical

variable {a : ℕ}

structure Fragment (a : ℕ) where
  size : ℕ
  emit : ℕ → Word a → Code.Program a
  size_eq : ∀ pc nxt, (emit pc nxt).length = size

namespace Fragment

variable {x y : Fragment a} {ro s : Data a} {pc T U : ℕ} {nxt : Word a} {v : ZMod 2}

def seq (x y : Fragment a) : Fragment a where
  size := x.size + y.size
  emit pc nxt := x.emit pc (wordOfNat a (pc + 7 * x.size)) ++ y.emit (pc + 7 * x.size) nxt
  size_eq pc nxt := by rw [List.length_append, x.size_eq, y.size_eq]

scoped infixr:60 " ;;ᵥ " => seq

theorem installed_seq (hi : Installed ro pc ((x ;;ᵥ y).emit pc nxt)) :
    Installed ro pc (x.emit pc (wordOfNat a (pc + 7 * x.size))) ∧
    Installed ro (pc + 7 * x.size) (y.emit (pc + 7 * x.size) nxt) := by
  refine ⟨installed_append_left hi,?_⟩
  have ht := installed_append_right hi
  rwa [x.size_eq] at ht

def one (o : Action a) : Fragment a where
  size := 1
  emit _ nxt := [mkLine o.op o.dst o.x o.y o.imm nxt]
  size_eq _ _ := rfl

def check (r : Addr a) : Fragment a where
  size := 2
  emit pc nxt := rejectIfZero pc r nxt
  size_eq _ _ := rfl

def guard0 (r : Addr a) : Fragment a where
  size := 2
  emit pc nxt := rejectIfNonzero pc r nxt
  size_eq _ _ := rfl

def choose (r : Addr a) (yes no : Fragment a) : Fragment a where
  size := 1 + yes.size + no.size
  emit pc nxt := [branchLine r (wordOfNat a (pc + 7 + 7 * yes.size)) (wordOfNat a (pc + 7))] ++
    (yes.emit (pc+7) nxt ++ no.emit (pc+7+7*yes.size) nxt)
  size_eq pc nxt := by
    simp only [List.length_append, List.length_cons, List.length_nil, yes.size_eq, no.size_eq]
    omega

/-- A loop whose test is recalculated on every entry, including the first. -/
def loop (cond : Fragment a) (r : Addr a) (body : Fragment a) : Fragment a where
  size := cond.size + 1 + body.size
  emit pc nxt :=
    cond.emit pc (wordOfNat a (pc + 7*cond.size)) ++
      ([branchLine r nxt (wordOfNat a (pc + 7*cond.size + 7))] ++
        body.emit (pc + 7*cond.size + 7) (wordOfNat a pc))
  size_eq pc nxt := by
    simp only [List.length_append, List.length_cons, List.length_nil, cond.size_eq, body.size_eq]
    omega

theorem installed_loop {r : Addr a} (hi : Installed ro pc ((loop x r y).emit pc nxt)) :
    Installed ro pc (x.emit pc (wordOfNat a (pc + 7*x.size))) ∧
    At ro (wordOfNat a (pc + 7*x.size)) (branchLine r nxt (wordOfNat a (pc + 7*x.size + 7))) ∧
    Installed ro (pc + 7*x.size + 7) (y.emit (pc + 7*x.size + 7) (wordOfNat a pc)) := by
  have hh := installed_append_right hi
  rw [x.size_eq] at hh
  exact ⟨installed_append_left hi, installed_at hh (i := 0) (by simp), installed_append_right hh⟩

/-- A deterministic fragment specification. It may inspect data in both banks.
The upper bound is uniform over continuations. -/
def Runs (x : Fragment a) (ro s : Data a) (t : ℕ) (Q : Data a → Prop) : Prop :=
  ∀ ⦃pc nxt T v⦄, Installed ro pc (x.emit pc nxt) →
    (∀ s', Q s' → Sem ro s' nxt T v) → Sem ro s (wordOfNat a pc) (T+t) v

variable {Q R : Data a → Prop}

theorem Runs.weaken (h : x.Runs ro s T Q) (hT : T ≤ U)
    (hQ : ∀ t, Q t → R t) : x.Runs ro s U R := by
  intro pc nxt t v hi c
  exact Sem.mono (h hi (fun u hu ↦ c u (hQ u hu))) (by omega)

theorem Runs.map (h : x.Runs ro s T Q)
    (hQ : ∀ t, Q t → R t) : x.Runs ro s T R :=
  h.weaken le_rfl hQ

theorem Runs.then_run (h : x.Runs ro s T Q) (g : ∀ u, Q u → y.Runs ro u U R) :
    (x ;;ᵥ y).Runs ro s (T + U) R := by
  intro pc nxt t v hi c
  obtain ⟨hl,hr⟩ := installed_seq hi
  rw [show t+(T+U) = t+U+T by omega]
  exact h hl fun u hu ↦ g u hu hr c

theorem step (o : Action a) (hne : o.op ≠ .reject) (hnd : o.op ≠ .draw)
    (h : Q (o.update ro s)) : (one o).Runs ro s 1 Q := by
  intro pc nxt t v hi c
  have hh := installed_at hi (i := 0) (by simp [one])
  exact sem_mkLine hh hne hnd (c _ h)

theorem sem_choose {r : Addr a} (hi : Installed ro pc ((choose r x y).emit pc nxt))
    (hf : s r = 0 →
      Installed ro (pc+7+7*x.size) (y.emit (pc+7+7*x.size) nxt) →
      Sem ro s (wordOfNat a (pc+7+7*x.size)) T v)
    (ht : s r ≠ 0 → Installed ro (pc+7) (x.emit (pc+7) nxt) →
      Sem ro s (wordOfNat a (pc+7)) T v) :
    Sem ro s (wordOfNat a pc) (T + 1) v := by
  have hh := installed_append_right hi
  have hl := installed_append_left hh
  have hr := installed_append_right hh
  rw [x.size_eq] at hr
  have h := installed_at hi (i := 0) (by simp [choose])
  apply sem_branch (cond := r) (zAddr := wordOfNat _ (pc+7+7*x.size))
    (nzAddr := wordOfNat _ (pc+7)) h
  split
  · exact hf (by assumption) hr
  · exact ht (by assumption) hl

theorem Runs.choose {r : Addr a} (hf : s r = 0 → y.Runs ro s T Q)
    (ht : s r ≠ 0 → x.Runs ro s T Q) : (Fragment.choose r x y).Runs ro s (T+1) Q := by
  intro pc nxt t v hi c
  rw [← Nat.add_assoc]
  exact sem_choose hi (fun h hr ↦ hf h hr c) (fun h hl ↦ ht h hl c)

theorem Runs.loop_done {r : Addr a} (h : x.Runs ro s T Q)
    (hg : ∀ t, Q t → t r = 0 ∧ R t) : (loop x r y).Runs ro s (T+1) R := by
  intro pc nxt t v hi c
  obtain ⟨hl,hb,_⟩ := installed_loop hi
  rw [show t+(T+1) = t+1+T by omega]
  apply h hl
  intro u hu
  apply sem_branch hb
  rw [ite_eq_left (hg u hu).1]
  exact c _ (hg u hu).2

theorem Runs.loop_more {r : Addr a} {P : Data a → Prop} {V : ℕ}
    (h : x.Runs ro s T Q) (hg : ∀ t, Q t → t r ≠ 0 ∧ y.Runs ro t U P)
    (hr : ∀ t, P t → (loop x r y).Runs ro t V R) :
    (loop x r y).Runs ro s (T+1+U+V) R := by
  intro pc nxt t v hi c
  obtain ⟨hl,hb,hy⟩ := installed_loop hi
  rw [show t+(T+1+U+V) = t+V+U+1+T by omega]
  apply h hl
  intro u hu
  apply sem_branch hb
  rw [ite_eq_right (hg u hu).1]
  exact (hg u hu).2 hy fun z hz ↦ hr _ hz hi c

end Fragment

end SuperlinearMcsp.WordBlock.VM
