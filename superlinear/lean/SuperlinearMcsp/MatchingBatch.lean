/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RoutedFields
import SuperlinearMcsp.ParityTransfer

/-!
# One recursive call for sixteen rows, including the cost of all guesses
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open Finset Subcalls ParityCost
open scoped Classical

variable {K V J A R U I : Type}

structure Row (K V J A R : Type) where
  factor : Call K V → A → R
  fields : Call K V → A → Fin 4 → Call J V

abbrev Group (U I : Type) := U × Fin 16 ≃ I
abbrev Prefix (J K : Type) := SingleBatch.Block × J ≃ K

def child (g : Group U I) (e : Prefix J K) (f : I → Fin 4 → Call J V) :=
  bundle e (fun i a ↦ f (g (i,a.1)) a.2)

variable {g : Group U I} {e : Prefix J K} {f : I → Fin 4 → Call J V}

theorem child_ok : BundleOK (child g e f) ↔ ∀ i, BundleOK (f i) := by
  rw [child, bundle_iff]
  constructor
  · intro h i j
    obtain ⟨⟨k,a⟩,rfl⟩ := g.surjective i
    exact h k (a,j)
  · exact fun h k i ↦ h (g (k,i.1)) i.2

section Value

variable [Fintype A] [CommRing R]

def Row.term (p : Row K V J A R) (c : Call K V) (w : A) :=
  if BundleOK (p.fields c w) then p.factor c w else 0

structure Valid (p : Row K V J A R) (L L' : Finset V) : Prop where
  sound : ∀ c, Admissible L c → (∑ w, p.term c w) = if Good c then 1 else 0
  next : ∀ c, Admissible L c → ∀ w, Within L' (p.fields c w)

variable [Fintype I]

def step (p : Row K V J A R) (g : Group U I) (e : Prefix J K)
    (F : (U → Call K V) → R) (c : I → Call K V) :=
  ∑ w : I → A, (∏ i, p.factor (c i) (w i)) *
    F (child g e (fun i ↦ p.fields (c i) (w i)))

theorem Valid.step {p : Row K V J A R} {L L' : Finset V} (hp : Valid p L L')
    (g : Group U I) (e : Prefix J K) {F : (U → Call K V) → R} (hf : Exact L' F) :
    Exact L (MatchingBatch.step p g e F) := by
  intro c hc
  calc
    _ = ∑ w : I → A, ∏ i, p.term (c i) (w i) := by
      apply sum_congr rfl
      intro w _
      have hw : Within L' (child g e (fun i ↦ p.fields (c i) (w i))) :=
        bundle_within e (fun i a ↦ hp.next _ (hc (g (i,a.1))) _ a.2)
      rw [hf _ hw]
      unfold Row.term
      rw [Subcalls.prod_filter]
      simp only [child_ok]
      split <;> simp
    _ = ∏ i, ∑ w, p.term (c i) w := (Fintype.prod_sum (fun i ↦ p.term (c i))).symm
    _ = _ := by
      simp_rw [fun i ↦ hp.sound _ (hc i)]
      rw [Subcalls.prod_filter, prod_const_one]
      exact if_congr Iff.rfl rfl rfl

end Value

section Cost

variable {n a b c d t : ℕ} {P : Ports (Call K V)} {Q : Ports (Fin 4 → Call J V)}
  {p : Row K V J A (ZMod 2)}

def Cost (P : Ports (Call K V)) (Q : Ports (Fin 4 → Call J V))
    (p : Row K V J A (ZMod 2)) (a : ℕ) :=
  ∃ (k g u : ℕ) (z : ParityCost.Guess A k), k + (g+1) + u + 1 ≤ a ∧
    Computes (P.privateBits k) (z.guarded p.factor) g ∧
    Prepares (P.privateBits k) Q (fun x ↦ p.fields x.1 (z.decode x.2)) u

theorem assemble {W : Ports A} (hw : Compact W a)
    (ht : Computes (P.pair W) (fun x ↦ p.factor x.1 x.2) t)
    (hf : Prepares (P.pair W) Q (fun x ↦ p.fields x.1 x.2) b)
    (hd : 4*a+t+b+3 ≤ d) : Cost P Q p d := by
  obtain ⟨k,hk,hg⟩ := hw
  obtain ⟨z,hz,hcheck⟩ := hg.guard_factor (f := p.factor) ht
  exact ⟨k,a+(a+t)+1,a+b,z,by omega,hcheck,hz.then_do hf⟩

theorem cost_step [Fintype A] (hn : 1 ≤ n) (hp : Cost P Q p a)
    {g : Group U (Fin n)} {e : Prefix J K}
    (hw : Prepares (Q.family (Fin n)) (P.family U) (child g e) 0)
    {T : (U → Call K V) → ZMod 2} (ht : Computes (P.family U) T b) :
    Computes (P.family (Fin n)) (step p g e T) (n*a + b) := by
  obtain ⟨k,c,u,z,hbound,hscore,hf⟩ := hp
  have ha := Prepares.then_do (Prepares.array (f := p.fields) z hf n) hw
  have h := (hscore.factor n).mul (ht.pre ha)
  let F (c : Fin n → Call K V) (w : Fin n → A) :=
    (∏ i, p.factor (c i) (w i)) * T (child g e (fun i ↦ p.fields (c i) (w i)))
  have he : Computes ((P.family (Fin n)).privateBits (n*k))
      ((z.array n).guarded F) (n*(c+1) + (n*u+0+b) + 1) := by
    refine h.congr ?_
    intro x
    simp only [ParityCost.Guess.guarded,Function.comp_apply,F]
    split <;> simp
  have hc := Nat.mul_le_mul_left n hbound
  simp only [Nat.mul_add,Nat.mul_one] at hc
  refine (he.guess.mono (d := n*a+b) ?_).congr (by intro x; unfold step; congr 1; ext i; simp [F])
  simp only [Nat.mul_add, Nat.mul_one]
  omega

end Cost

abbrev Count (d : ℕ) := Fin (16^d)
def group (d : ℕ) : Group (Count d) (Count (d+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 16 d).symm)

end SuperlinearMcsp.MatchingBatch
