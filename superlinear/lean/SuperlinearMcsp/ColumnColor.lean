/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnIndex
import SuperlinearMcsp.RecordCode

/-!
# Short descriptions of the two endpoint colorings
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates IndexedColor Energy
open scoped Classical

variable {V E I X K T S : Type} {L p q g t n d m r : ℕ}
  {z : T → Tape S L} {ok : T → Prop}

theorem Local.byCode (c : ListCode K n) (key : I → K) {f : I → Word L → T → X}
    (h : ∀ i j, key i = key j → ∀ x u v, f i x u = f j x v) :
    Local z ok n f := by
  choose v hv using fun k ↦ Weighted.to_fn _ (c.width k)
  let e := Fin.castLEEmb (show Fintype.card (Fin n → Bool) ≤ 2^n by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,le_refl])
  refine Local.static (fun i ↦ e (Fintype.equivFin _ (v (key i)))) ?_
  intro i j he
  exact h i j (c.unique (((hv _).symm.trans
    (congrArg List.ofFn ((Fintype.equivFin _).injective (e.injective he)))).trans (hv _)))

theorem Local.coded (c : ListCode K n) (key : I → K) :
    Local z ok n (fun i _ _ ↦ key i) :=
  byCode c key fun _ _ he _ _ _ ↦ he

theorem Local.word (w : I → Word n) : Local z ok n (fun i _ _ ↦ w i) :=
  static w fun _ _ he _ _ _ ↦ he

theorem Local.fin (w : I → Fin n) : Local z ok n (fun i _ _ ↦ w i) :=
  small (by rw [Fintype.card_fin];exact Nat.lt_two_pow_self.le) w

theorem Local.fan {F : I → Word L → T → Fin m → X}
    (h : ∀ k, Local z ok n (fun i x t ↦ F i x t k)) :
    Local z ok (m*n) F := by
  simpa only [Fintype.card_fin] using Local.vector h

theorem Local.select [Fintype K] {F : I → Word L → T → K → X}
    (h : ∀ k, Local z ok n (fun i x t ↦ F i x t k)) {b : I → Word L → T → K}
    (hb : Local z ok m b) :
    Local z ok (Fintype.card K * n + m) (fun i x t ↦ F i x t (b i x t)) :=
  ((Local.vector h).pair hb).map (fun p ↦ p.1 p.2)

/-- A list of basis images determines the entire linear map. -/
def unitVector (j : Fin q) : Vec q := fun i ↦ if i = j then 1 else 0

def images (A : LinearVec q n) (j : Fin q) := A (unitVector j)

theorem images_injective : Function.Injective (images (q := q) (n := n)) := by
  intro A B he
  have sum (x : Vec q) : ∑ j : Fin q, (if x j = 1 then unitVector j else (0 : Vec q)) = x := by
    funext i
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rcases eq_zero_or_one (x i) with h|h <;> simp [h,unitVector]
    · intro j _ hj
      split <;> simp [unitVector,Ne.symm hj]
    · simp
  let hom (U : LinearVec q n) : Vec q →+ Vec n := ⟨⟨U.toFun,U.map_zero⟩,U.map_add⟩
  have same : A.toFun = B.toFun := by
    funext x
    change hom A x = hom B x
    rw [← sum x,map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split
    · exact congrFun he j
    · rw [map_zero,map_zero]
  cases A
  cases B
  simp only at same
  cases same
  rfl

def vecCode (n : ℕ) : ListCode (Vec n) n :=
  (ListCode.word n).pre (vec n).symm (vec n).symm.injective

def matrixCode (q n : ℕ) : ListCode (LinearVec q n) (q*n) :=
  ((vecCode n).vector q).pre images images_injective

def omegaCode (n : ℕ) : ListCode (Omega n) (samples n) :=
  (ListCode.word _).pre (ColorCoordinates.sample n).symm (ColorCoordinates.sample n).symm.injective

def paintCost (q n : ℕ) := n + (q+1)*n + q
def pairCost (p q n : ℕ) := paintCost q n + paintCost q n + p

variable {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h) (a : Omega n)

theorem shade_local (v : I → Group q V) :
    Local z ok (paintCost q n) (fun i (x : Word L) _ ↦ C.shade a (step x (v i))) := by
  have hs : Local z ok (paintCost q n) (fun i _ _ ↦
      ((C.c (v i).2,C.T (v i).2),(v i).1)) :=
    Local.coded (((vecCode n).pair (matrixCode (q+1) n)).pair (ListCode.word q)) _
  apply hs.determines
  intro i j x u w _ _ he
  have h₁ : C.c (v i).2 = C.c (v j).2 := congrArg (fun l ↦ l.1.1) he
  have h₂ : C.T (v i).2 = C.T (v j).2 := congrArg (fun l ↦ l.1.2) he
  have h₃ : (v i).1 = (v j).1 := congrArg Prod.snd he
  funext y
  simp only [Paint.shade,step,translate,h₁,h₂,h₃]

theorem index_local (v : I → Group q V) :
    Local z ok (paintCost q n) (fun i (x : Word L) _ ↦
      singleIndex _ (C.shade_count a (step x (v i)))) := by
  apply (shade_local (z := z) (ok := ok) C a v).determines
  intro i j x _ _ _ _ he
  have eq {A : Type} [Fintype A] {f g : A → Bool} {k : ℕ} (e : f = g)
      (hf : ∀ b, fiberCard f b = k) (hg : ∀ b, fiberCard g b = k) :
      singleIndex f hf = singleIndex g hg := by subst g; rfl
  exact eq he _ _

theorem lr_local (b : I → Group q E) :
    Local z ok (pairCost p q n) (fun i x _ ↦
      (C.left a (step x (b i)).1 (b i).2,C.right a (step x (b i)).1 (b i).2)) := by
  let v (i : I) := ((b i).1,G.endpoint (b i).2 0)
  let w (i : I) := (ShiftLeg.xor (b i).1 ((G.upper h).shift (b i).2),G.endpoint (b i).2 1)
  have hc := (((shade_local (z := z) (ok := ok) C a v).pair
    (shade_local C a w)).pair (Local.word (fun i ↦ G.shift (b i).2)))
  apply hc.determines
  intro i j x _ _ _ _ he
  refine Prod.ext (congrArg (fun r ↦ r.1.1) he) ?_
  have hw : C.shade a (step x (w i)) = C.shade a (step x (w j)) := congrArg (fun r ↦ r.1.2) he
  have hs : G.shift (b i).2 = G.shift (b j).2 := congrArg Prod.snd he
  have av (i : I) (y : Omega n) : C.right a (step x (b i)).1 (b i).2 y =
      C.shade a (step x (w i)) (Color.shift (ColorCoordinates.mask h (G.shift (b i).2)) y) := by
    simp only [right,step,translate,Paint.shade,w,Shape.xor_assoc,shift_add]
  funext y
  dsimp only
  rw [av,av,hw,hs]

theorem number_local (b : I → Group q E) :
    Local z ok (pairCost p q n) (fun i x _ ↦ C.number a (step x (b i)).1 (b i).2) := by
  apply (lr_local (z := z) (ok := ok) C a b).determines
  intro i j x _ _ _ _ he
  have eq {A : Type} [Fintype A] {f f' g g' : A → Bool} {k : ℕ}
      (e : (f,g) = (f',g')) (hf : ∀ c l, pairCard f g c l = k)
      (hg : ∀ c l, pairCard f' g' c l = k) : pairIndex _ _ hf = pairIndex _ _ hg := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  unfold Paint.number
  rw [eq he _ (C.exact_count a _ _)]

theorem grid_step (h : p = q + samples n) (hl : L ≤ q) (x : Word L) (i : Word p) :
    grid h (ShiftLeg.xor (pad p x) i) =
      (ShiftLeg.xor (pad q x) (grid h i).1,(grid h i).2) := by
  simp only [grid,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,split_step h hl,Equiv.refl_apply]

theorem grid_symm_step (h : p = q + samples n) (hl : L ≤ q)
    (x : Word L) (i : Group q X) (w : Omega n) :
    (edgeGrid X h).symm (step x i,w) = step x ((edgeGrid X h).symm (i,w)) := by
  apply (edgeGrid X h).injective
  simp only [edgeGrid,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,step,translate,grid_step h hl,
    Equiv.apply_symm_apply]

theorem mix_local (hl : L ≤ q) (b : I → Group p E) :
    Local z ok (pairCost p q n + samples n) (fun i x _ ↦ C.mixed a (step x (b i))) := by
  let w (i : I) := ((grid h (b i).1).1,(b i).2)
  have hc := (lr_local (z := z) (ok := ok) C a w).pair
    (Local.coded (omegaCode n) (fun i ↦ (grid h (b i).1).2))
  refine (hc.map (fun v ↦ Bool.xor (v.1.1 v.2) (v.1.2 v.2))).congr ?_
  intro i x u _
  rw [mixed_at]
  simp only [step,translate,w,grid_step h hl]

end SuperlinearMcsp.Column
