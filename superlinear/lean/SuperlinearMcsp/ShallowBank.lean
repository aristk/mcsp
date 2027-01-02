/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowFormula

/-!
# Depth and shared subcircuits in the binary gate model
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler
open scoped Classical

variable {m n : ℕ}

def arrival (τ : Fin m → ℕ) : Wire m → ℕ
  | .input i => τ i
  | .const _ => 0

def depthFrom : {m : ℕ} → Circuit m → (Fin m → ℕ) → ℕ
  | _, .output w, τ => arrival τ w
  | _, .gate _ u v tail, τ =>
    depthFrom tail (Fin.cases (max (arrival τ u) (arrival τ v) + 1) τ)

/-- Depth of the output. Inputs and constants start at level zero. -/
def depth (C : Circuit n) := depthFrom C (fun _ ↦ 0)

def small (f : Table n) (d c : ℕ) :=
  ∃ C : Circuit n, C.eval = f ∧ depth C ≤ d ∧ C.cost ≤ c

abbrev Wires (n : ℕ) := Set (Table n × ℕ)

def pins (n : ℕ) : Wires n :=
  Set.range fun i : Fin n ↦ ((fun x ↦ x i), 0)

def family {ι : Type} (f : ι → Table n) (d : ℕ) : Wires n :=
  Set.range fun i ↦ (f i, d)

/-- An environment of shared wires, with enough information to plug in
any continuation. The two budgets are the arrival level of each wire and
the total number of gates spent so far. -/
def Bank (A : Wires n) (c : ℕ) :=
  ∃ (m : ℕ) (ρ : Bits n → Bits m) (τ : Fin m → ℕ),
    (∀ ⦃f d⦄, (f,d) ∈ A → ∃ w : Wire m, (∀ x, w.eval (ρ x) = f x) ∧ arrival τ w ≤ d) ∧
    ∀ T : Circuit m, ∃ C : Circuit n, (∀ x, C.eval x = T.eval (ρ x)) ∧
      depth C = depthFrom T τ ∧ C.cost ≤ c + T.cost

variable {A B : Wires n} {f g : Table n} {c d e a b : ℕ}

namespace Bank

theorem start (n : ℕ) : Bank (pins n) 0 := by
  refine ⟨n, id, fun _ ↦ 0, ?_, fun C ↦ ⟨C, fun _ ↦ rfl, rfl, by simp⟩⟩
  rintro _ _ ⟨i, he⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨.input i, fun _ ↦ rfl, le_rfl⟩

theorem weaken (h : Bank A c) (hab : B ⊆ A) (hle : c ≤ a) : Bank B a := by
  obtain ⟨m,ρ,τ,hf,hr⟩ := h
  refine ⟨m,ρ,τ,fun _ _ hp ↦ hf (hab hp),?_⟩
  intro T
  obtain ⟨C,he,hτ,hc⟩ := hr T
  exact ⟨C,he,hτ,by omega⟩

theorem reuse (h : Bank A c) (hf : (f,d) ∈ A) (hle : d ≤ e) :
    Bank (insert (f,e) A) c := by
  obtain ⟨m,ρ,τ,hw,hr⟩ := h
  refine ⟨m,ρ,τ,?_,hr⟩
  rintro _ _ (he|ho)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨w,hw',hd⟩ := hw hf
    exact ⟨w,hw',hd.trans hle⟩
  · exact hw ho

theorem constant (h : Bank A c) (v : Bool) : Bank (insert ((fun _ ↦ v),0) A) c := by
  obtain ⟨m,ρ,τ,hw,hr⟩ := h
  refine ⟨m,ρ,τ,?_,hr⟩
  rintro _ _ (he|ho)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨.const v,fun _ ↦ rfl,le_rfl⟩
  · exact hw ho

theorem gate (h : Bank A c) (op : Gate) (hf : (f,d) ∈ A) (hg : (g,d) ∈ A) :
    Bank (insert ((fun x ↦ op (f x) (g x)),d+1) A) (c+1) := by
  obtain ⟨m,ρ,τ,hw,hr⟩ := h
  obtain ⟨u,hu,tu⟩ := hw hf
  obtain ⟨v,hv,tv⟩ := hw hg
  refine ⟨m+1, fun x ↦ Fin.cases (op (u.eval (ρ x)) (v.eval (ρ x))) (ρ x),
    Fin.cases (max (arrival τ u) (arrival τ v)+1) τ, ?_, ?_⟩
  · rintro _ _ (he|ho)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      refine ⟨.input 0, fun x ↦ ?_, Nat.succ_le_succ (max_le tu tv)⟩
      exact congrArg₂ op (hu x) (hv x)
    · obtain ⟨w,he,ht⟩ := hw ho
      refine ⟨w.lift,fun x ↦ (Wire.eval_lift _ _ _).trans (he x),?_⟩
      cases w <;> exact ht
  · intro T
    obtain ⟨C,hC,hD,hc⟩ := hr (.gate op u v T)
    exact ⟨C,hC,hD,by rw [Circuit.cost] at hc; omega⟩

theorem finish (h : Bank A c) (hf : (f,d) ∈ A) : small f d c := by
  obtain ⟨m,ρ,τ,hw,hr⟩ := h
  obtain ⟨w,he,ht⟩ := hw hf
  obtain ⟨C,hC,hD,hc⟩ := hr (.output w)
  exact ⟨C,funext fun x ↦ (hC x).trans (he x),hD.trans_le ht,hc⟩

end Bank

/-- An operation can be appended in the presence of any extra wires. -/
def Make (A : Wires n) (f : Table n) (d a : ℕ) :=
  ∀ ⦃B c⦄, A ⊆ B → Bank B c → Bank (insert (f,d) B) (c+a)

namespace Make

theorem input (h : (f,d) ∈ A) : Make A f d 0 :=
  fun _ _ hab hb ↦ hb.reuse (hab h) le_rfl

theorem const (v : Bool) : Make A (fun _ ↦ v) 0 0 :=
  fun _ _ _ hb ↦ hb.constant v

theorem mono (h : Make A f d a) (hd : d ≤ e) (ha : a ≤ b) : Make A f e b := by
  intro B c hab hb
  have hh := (h hab hb).reuse (Set.mem_insert _ _) hd
  refine hh.weaken ?_ (by omega)
  exact Set.insert_subset (Set.mem_insert _ _)
    ((Set.subset_insert _ _).trans (Set.subset_insert _ _))

theorem congr (h : Make A f d a) (he : ∀ x, f x = g x) : Make A g d a :=
  funext he ▸ h

theorem gate (op : Gate) (hf : Make A f d a) (hg : Make A g d b) :
    Make A (fun x ↦ op (f x) (g x)) (d+1) (a+b+1) := by
  intro B c hab hb
  have h₁ := hf hab hb
  have h₂ := hg (hab.trans (Set.subset_insert _ _)) h₁
  have h₃ := h₂.gate op (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  refine h₃.weaken ?_ (by omega)
  exact Set.insert_subset (Set.mem_insert _ _)
    ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))

end Make

end SuperlinearMcsp.Shallow
