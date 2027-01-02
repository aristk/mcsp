/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.InitCost

/-!
# One repeated block's unsorted slots and outgoing state

The same circuit handles all indices. The only address inputs that
depend on the block are the origins of the initial, execution and
padding intervals. Padding is an initialization with a zero payload.
-/

noncomputable section

namespace SuperlinearMcsp.TickCost

open Execution ChoiceTape BoundedRam AccessKeys AccessPins ParityCost
open ScheduledRam Initialization Memory Router
open Research.B2 Research.LookupBank Wires

variable {I σ : Type} {a s k n q c ℓ u v : ℕ}

theorem concat_three {A : Set (Table k)} {x y z : Bits k → List Access}
    (hx : ∀ i, (x i).length = n) (hy : ∀ i, (y i).length = q)
    (hz : ∀ i, (z i).length = c) (h : n+q+c = s)
    (hu : (entries a n).live A (fun i ↦ asRow n (a+1) (x i) (hx i)))
    (hv : (entries a q).live A (fun i ↦ asRow q (a+1) (y i) (hy i)))
    (hw : (entries a c).live A (fun i ↦ asRow c (a+1) (z i) (hz i))) :
    (entries a s).live A (fun i ↦ asRow s (a+1) (x i ++ y i ++ z i)
      (by simp only [List.length_append,hx,hy,hz,h])) := by
  subst s
  exact concat_live (u := fun i ↦ x i ++ y i) (by simp [hx,hy]) hz
    (concat_live hx hy hu hv) hw

def filler (a n start : ℕ) :=
  asRow n (a+1) (dummy start n) (by simp [dummy,init_length])

theorem fill_cost {R : Ports I} {base : I → ℕ} (h : Addresses R a n c base) :
    Prepares R (entries a n) (fun u ↦ filler a n (base u)) c := by
  have he : Prepares R (R.pair (wires n)) (fun u ↦ (u, fun _ ↦ false)) 0 :=
    Prepares.fixed fun hc hx ↦ ⟨hx,fun _ ↦ hc false⟩
  have hf : (fun i ↦ filler a n (base i)) =
      (fun z : I × Bits n ↦ fresh a (base z.1) z.2) ∘ (fun u ↦ (u,fun _ ↦ false)) := by
    funext u
    have hz : List.replicate n false = List.ofFn (fun _ : Fin n ↦ false) :=
      (List.ofFn_const _ _).symm
    have same {u v : List Access} (hu : u.length = n) (hv : v.length = n) (he : u = v) :
        asRow n (a+1) u hu = asRow n (a+1) v hv := by subst v; rfl
    exact same (by simp [dummy,init_length]) (by simp [init_length]) (congrArg (init (base u)) hz)
  rw [hf]
  exact (initial_cost h).prior he

abbrev Line (σ : Type) (a n q : ℕ) := Bits n × State σ × Choices a q

abbrev line (P : Ports (State σ)) (a n q : ℕ) := (wires n).pair (P.pair (draws a q))

def segment (p : Code σ) (i : Word ℓ) (x : Line σ a n q) :=
  walk (2^a) (clip a (a+1) p) q (1+i.val*q) x.2.1 x.2.2

def unsorted (p : Code σ) (v : ℕ) (i : Word ℓ) (x : Line σ a n q) :=
  init (i.val*n) (List.ofFn x.1) ++ (segment p i x).rows ++ dummy (2^a+1+i.val*v) v

theorem slot_count (p : Code σ) (i : Word ℓ) (x : Line σ a n q) (h : n+q+v = s) :
    (unsorted p v i x).length = s := by
  simp only [unsorted,segment,List.length_append,init_length,List.length_ofFn,
    dummy,List.length_replicate,walk_length,h]

def service (p : Code σ) (i : Word ℓ) (x : Line σ a n q) (h : n+q+v = s) :=
  ((segment p i x).final,asRow s (a+1) (unsorted p v i x) (slot_count p i x h))

theorem service_cost {P : Ports (State σ)} {R : Ports (Word ℓ)} {p : Code σ}
    (ht : ∀ j, j < q → One R P p (fun i ↦ 1+i.val*q+j) a c)
    (hi : Addresses R a n u (fun i ↦ i.val*n))
    (hf : Addresses R a v k (fun i ↦ 2^a+1+i.val*v)) (h : n+q+v = s) :
    Prepares (R.pair (line P a n q)) (P.pair (entries a s))
      (fun z ↦ service p z.1 z.2 h) (u+q*c+k) := by
  let T := R.pair (line P a n q)
  have he : Prepares T (R.pair (wires n)) (fun x ↦ (x.1,x.2.1)) 0 :=
    Prepares.free (fun hx ↦ ⟨hx.1,hx.2.1⟩)
  have hs : Prepares T (R.pair (P.pair (draws a q))) (fun x ↦ (x.1,x.2.2)) 0 :=
    Prepares.free (fun hx ↦ ⟨hx.1,hx.2.2⟩)
  have hd : Prepares T R Prod.fst 0 := Prepares.free (fun hx ↦ hx.1)
  have hu := (initial_cost hi).prior he
  have hw := (unroll R P p (fun i ↦ 1+i.val*q) q ht).prior hs
  have hv := (fill_cost hf).prior hd
  intro N A j x hx hA
  obtain ⟨B,hAB,hB,hr⟩ := ((hu.both hw).both hv) x hx hA
  refine ⟨B,hAB,hB,hr.1.2.1,?_⟩
  exact concat_three (x := fun l ↦ init ((x l).1.val*n) (List.ofFn (x l).2.1))
    (y := fun l ↦ (segment p (x l).1 (x l).2).rows)
    (z := fun l ↦ dummy (2^a+1+(x l).1.val*v) v)
    (n := n) (q := q) (c := v) (by simp [init_length]) (by simp [segment,walk_length])
    (by simp [dummy,init_length]) h hr.1.1 hr.1.2.2 hr.2

end SuperlinearMcsp.TickCost
