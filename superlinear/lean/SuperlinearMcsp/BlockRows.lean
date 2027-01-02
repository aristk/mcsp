/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlockStates

/-!
# Placing a RAM history in the three-stage sorter

The checked layout assigns 2^H/8 consecutive ticks to each block. It
keeps one input-bit record per external data bit and fills the remaining
slots of that block by fixed indices.
-/

noncomputable section

namespace SuperlinearMcsp.ScheduledRam

open Memory AccessKeys LogBuffer Initialization Execution ChoiceTape BoundedRam
open ThreeStage Router
open scoped Classical

variable {α σ : Type} {q w H Q a b s ℓ : ℕ}

def asRow (s b : ℕ) (u : List Access) (h : u.length = s) (j : Fin s) :=
  AccessKeys.pack b (u.get (j.cast h.symm))

theorem asRow_eq (u : List Access) (h : u.length = s) (hf : ∀ e ∈ u, Fits b e) :
    rows (asRow s b u h) = u := by
  subst s
  refine Eq.trans ?_ (List.ofFn_get u)
  exact congrArg List.ofFn (funext fun i ↦ read_pack (hf _ (List.get_mem u i)))

def asKeys (s b : ℕ) (v : Fin q → List Access) (h : ∀ i, (v i).length = s)
    (j : Fin (q*s)) :=
  let ij := finProdFinEquiv.symm j
  asRow s b (v ij.1) (h ij.1) ij.2

theorem asKeys_at (v : Fin q → List Access) (h : ∀ i, (v i).length = s)
    (i : Fin q) (j : Fin s) :
    asKeys s b v h (finProdFinEquiv (i,j)) = asRow s b (v i) (h i) j := by
  simp only [asKeys,Equiv.symm_apply_apply]

theorem asKeys_eq (v : Fin q → List Access) (h : ∀ i, (v i).length = s)
    (hf : ∀ e ∈ concatenate v, Fits b e) :
    rows (asKeys s b v h) = concatenate v := by
  rw [rows, ← rows_flat (q := q) (k := s)]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  change List.ofFn (fun j : Fin s ↦ read (asKeys s b v h (finProdFinEquiv (i,j)))) = v i
  simp only [asKeys_at]
  refine asRow_eq _ _ fun e he ↦ hf _ (List.mem_flatten.mpr ⟨v i,?_,he⟩)
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

def ticks (H : ℕ) := 2^H / 8
def given (H : ℕ) := 2^H / H
def extra (H : ℕ) := blockSize H - (given H + ticks H)

theorem sizes (hH : 4 ≤ H) : given H + ticks H + extra H = blockSize H := by
  have := RamScale.per_block hH
  have := Nat.div_le_div_left (a := 2^H) (show 4 ≤ 8 by decide) (by decide)
  unfold extra ticks given blockSize
  omega

theorem clock (Q : ℕ) (hH : 4 ≤ H) : Q * 2^H / 8 = Q * ticks H := by
  exact Nat.mul_div_assoc Q (pow_dvd_pow 2 (show 3 ≤ H by omega))

abbrev Guesses (H Q a : ℕ) := Tape (2^a) (2^(a+1)) (Q * ticks H)
abbrev Starts (Q : ℕ) (σ : Type) := Fin (Q+1) → State σ

variable (p : Code σ) (x : Fin (Q * given H) → Bool) (z : Guesses H Q a)

def path (s : State σ) :=
  walk (2^a) (clip a (a+1) p) (Q*ticks H) 1 s z

def bundle (r : Starts Q σ) :=
  groupLog (2^a) (extra H) (clip a (a+1) p) x z r

theorem bundle_size (hH : 4 ≤ H) (r : Starts Q σ) (i : Fin Q) :
    (bundle p x z r i).length = blockSize H :=
  (group_length ..).trans (sizes hH)

def keys (hH : 4 ≤ H) (r : Starts Q σ) :=
  asKeys (blockSize H) (a+1) (bundle p x z r) (bundle_size p x z hH r)

variable {s : State σ} {r : Starts Q σ}

theorem bundle_perm (hH : 4 ≤ H)
    (hr : Aligned (2^a) (clip a (a+1) p) 1 s (rowOf z) r) :
    (concatenate (bundle p x z r)).Perm
      (full (format H Q a) (List.ofFn x) (path p z s)) := by
  have hs : spare (format H Q a) (List.ofFn x) (path p z s).rows = Q * extra H := by
    have hc := congrArg (Q * ·) (sizes hH)
    rw [Nat.mul_add,Nat.mul_add] at hc
    rw [spare, List.length_ofFn,path,walk_length]
    change Q * blockSize H - _ = _
    omega
  rw [full,hs]
  exact grouped x (extra H) hr

theorem path_fields (hH : 4 ≤ H) (hQ : Q ≤ 2^H) (ha : 2*H ≤ a) (s : State σ) :
    let l := full (format H Q a) (List.ofFn x) (path p z s)
    Chronological l ∧ ∀ e ∈ l, Fits (a+1) e := by
  have hf := room (input := List.ofFn x) hH hQ ha List.length_ofFn
  have hh (n : ℕ) (hn : n = (format H Q a).n)
      (u : Tape (2^a) (2^(a+1)) n) :
      let l := full (format H Q a) (List.ofFn x)
        (walk (2^a) (clip a (a+1) p) n 1 s u)
      Chronological l ∧ ∀ e ∈ l, Fits (a+1) e := by
    subst n
    exact (checked_fields p s u hf).2
  exact hh _ (clock Q hH).symm z

theorem keys_perm (hH : 4 ≤ H) (hQ : Q ≤ 2^H) (ha : 2*H ≤ a)
    (hr : Aligned (2^a) (clip a (a+1) p) 1 s (rowOf z) r) :
    (rows (keys p x z hH r)).Perm (full (format H Q a) (List.ofFn x) (path p z s)) := by
  have he := bundle_perm p x z hH hr
  have hf := (path_fields p x z hH hQ ha s).2
  unfold keys
  rw [asKeys_eq _ _ (fun e h ↦ hf e (he.mem_iff.mp h))]
  exact he

end SuperlinearMcsp.ScheduledRam
