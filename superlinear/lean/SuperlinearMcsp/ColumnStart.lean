/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnInvariant

/-!
# The static input directory of the initial bundled graph
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Family InitialBundles PreparedInput WordRead
open LaterScale FinalLayer
open scoped Classical

variable {H₀ H : ℕ} {G : Repeated H₀ H}

def budget (H₀ H : ℕ) : Budget :=
  ⟨LaterScale.copies H, index H₀ H, H, m H₀ H*Y H₀ H*D H₀, 2^field H⟩

theorem capacity_eq (H₀ H : ℕ) :
    (budget H₀ H).columns * 2^(budget H₀ H).high = P H₀ H * D H₀ := by
  simp only [budget,P,Z]
  ac_rfl

def initialRef (G : Repeated H₀ H) (v : G.block.V) (k : Fin 3) : Ref (index H₀ H) H :=
  if hk : k.val < (G.block.cell v).size then
    match BundleEnds.index G.block ⟨v,⟨k.val,hk⟩⟩ with
    | .inl a => some a
    | .inr _ => none
  else none

def initialList (H₀ H : ℕ) (i : Word (high H₀ H)) (u : Bool) :
    List (Source (index H₀ H) 1) :=
  if u then List.ofFn (fun j : Word (low H) ↦ (0,BundleIndex.join (digits H₀ H) (i,j)))
  else []

theorem initial_read (u : Word (high H₀ H)) (v : G.block.V) (k : Fin 3) (D : Bits) :
    BundleRules.parts (digits H₀ H) (Start.bits H₀ H D) u G.block v k =
      (initialList H₀ H u (initialRef G v k).isSome).map
        (read (fun _ ↦ initialRef G v k) D) := by
  by_cases hk : k.val < (G.block.cell v).size
  · simp only [BundleRules.parts,initialRef,dite_eq_left hk]
    cases BundleEnds.index G.block ⟨v,⟨k.val,hk⟩⟩ with
    | inl a =>
      simp only [BundleRules.block,initialList,Option.isSome_some,ite_true,List.map_ofFn]
      rfl
    | inr e => rfl
  · simp [BundleRules.parts,initialRef,hk,initialList]

def startCost (H₀ H : ℕ) :=
  1 + BundleRules.length (low H) + 3*(high H₀ H+1)

variable (B : Start G)

theorem initial_trace {L : ℕ} {S T : Type} (z : T → Tape S L) (ok : T → Prop) (G : Repeated H₀ H) :
    Trace (index H₀ H) H z ok (3*(high H₀ H+1))
      (fun i x _ D ↦ BundleRules.payload (digits H₀ H) (Start.bits H₀ H D) G.block (step x i)) := by
  let F (i : Group (high H₀ H) G.block.V) (x : Word L) (_ : T) (k : Fin 3) (D : Bits) :=
    BundleRules.parts (digits H₀ H) (Start.bits H₀ H D) (step x i).1 G.block i.2 k
  apply Trace.concat (F := F)
  intro k
  let key (i : Group (high H₀ H) G.block.V) := (i.1,(initialRef G i.2 k).isSome)
  have hc := Local.coded (z := z) (ok := ok)
    ((ListCode.word (high H₀ H)).pair LocalChart.flag) key
  let l (i : Group (high H₀ H) G.block.V) (x : Word L) (_ : T) :=
    initialList H₀ H (step x i).1 (initialRef G i.2 k).isSome
  have hh : Local z ok (high H₀ H+1) l := by
    apply hc.determines
    intro i j x t u _ _ h
    obtain ⟨hi,hj⟩ := Prod.mk.inj h
    simp only [l,step,translate,hi,hj]
  have h₁ : 1 ≤ high H₀ H+1 := Nat.succ_pos _
  let e (x : Source (index H₀ H) 1) := (x.1.castLE h₁,x.2)
  refine ⟨fun i _ ↦ initialRef G i.2 k,_,hh.map (List.map e),?_⟩
  intro i x t _ D
  rw [List.map_map]
  exact initial_read (step x i).1 i.2 k D

def emptyTape (L : ℕ) : Unit ≃ Tape Empty L where
  toFun _ i := Empty.elim i
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext (fun i ↦ Empty.elim i)

theorem before_supported :
    Supported (budget H₀ H) B.before (startCost H₀ H) (BundleRules.length (low H))
      (3*W H) (outside H₀ H) := by
  let z : B.before.Term ≃ Tape Empty (LaterScale.copies H) := emptyTape _
  refine ⟨Empty,inferInstance,z,_,B.early,?_,fun l ↦ Decides.trivial ?_,?_,?_,?_⟩
  · refine ⟨?_,B.start_local,fun i x ↦ (B.start_total i x).le⟩
    intro i x a
    obtain ⟨j,v⟩ := a
    change (BundleRules.payload (digits H₀ H) (Start.bits H₀ H x) G.block (j,v)).length =
      (BundleRules.payload (digits H₀ H) (Start.bits H₀ H []) G.block (j,v)).length
    rw [BundleRules.payload_length,BundleRules.payload_length]
    exact Fintype.sum_congr _ _ fun k ↦
      (BundleRules.block_length (digits H₀ H) G.shift _ _ _).trans
        (BundleRules.block_length (digits H₀ H) G.shift _ _ _).symm
  · exact fun _ _ ↦ @Subsingleton.elim Unit _ _ _
  · intro l
    let r (i : Group (high H₀ H) B.Edge) := i.2.isLeft
    refine Local.mono (n := 1) ?_ (by unfold startCost;omega)
    refine (Local.coded LocalChart.flag r).determines ?_
    rintro ⟨x,e|e⟩ ⟨y,e'|e'⟩ i u v _ _ he <;> first | rfl | contradiction
  · intro l
    exact (Local.coded B.early.code (fun i : Group (high H₀ H) G.block.V ↦
      BundleRules.label (digits H₀ H) G.shift G.block i.2)).mono (by unfold startCost;omega)
  · intro l
    exact (initial_trace z (fun t ↦ B.before.which t = l) G).mono (by unfold startCost;omega)

theorem start_supported :
    Supported (budget H₀ H) B.start (loopCost (degree H₀) (startCost H₀ H)) (initialSize H₀ H)
      (3*W H) (outside H₀ H) :=
  (before_supported B).absorb (toggle H₀ H) B.early_width

end SuperlinearMcsp.Column
