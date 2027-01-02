/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnTrace

/-!
# One support invariant for labels, widths, layout tests and external addresses
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Family WordRead
open GraphPackets (Rules)
open scoped Classical

variable {V E F I X K T S : Type} {L p q g t n d m r b N B D k ℓ H s a M : ℕ}

structure Budget where
  high : ℕ
  index : ℕ
  size : ℕ
  columns : ℕ
  width : ℕ

variable {R : Budget} {A : Family (Inputs 2) V E p d}

structure Profile (R : Budget) (A : Family (Inputs 2) V E p d) (c : Rules A X s)
    (z : A.Term ≃ Tape S R.high) (n : ℕ) : Prop where
  layout : ∀ l, Decides z (fun _ ↦ True) n R.columns (R.width^2) (fun u ↦ A.which u = l)
  width : ∀ l, Layer z (fun u ↦ A.which u = l) n A.width
  label : ∀ l, Layer z (fun u ↦ A.which u = l) n c.label
  external : ∀ l, Trace R.index R.size z (fun u ↦ A.which u = l) n
    (fun i x t D ↦ c.external t D (step x i))

def Supported (R : Budget) (A : Family (Inputs 2) V E p d) [Fintype V] (n s a M : ℕ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (z : A.Term ≃ Tape S R.high) (X : Type) (c : Rules A X s),
    Sizes A c a M ∧ Profile R A c z n

theorem Supported.labels [Fintype V] (h : Supported R A n s a M) : A.Labels s a M := by
  obtain ⟨_,_,_,_,c,hc,_⟩ := h
  exact ⟨_,c,hc⟩

theorem Supported.mono [Fintype V] {s' a' M' : ℕ} (h : Supported R A n s a M)
    (hn : n ≤ m) (hs : s ≤ s') (ha : a ≤ a') (hM : M ≤ M') : Supported R A m s' a' M' := by
  obtain ⟨S,si,z,X,c,hc,h⟩ := h
  let c' : Rules A X s' := ⟨c.code.resize hs,c.table,c.label,c.external,c.agrees⟩
  exact ⟨S,si,z,X,c',⟨hc.fixed,fun u t i ↦ (hc.each u t i).trans ha,
    fun u t ↦ (hc.total u t).trans hM⟩,
    fun l ↦ (h.layout l).mono hn,fun l ↦ (h.width l).mono hn,
    fun l ↦ (h.label l).mono hn,fun l ↦ (h.external l).mono hn⟩

namespace Loops

open LoopRules

variable (G : Shape V E p d) [Fintype E]

def socket (v : V) (j : Fin d) : E :=
  if h : j.val < Fintype.card (G.localEdges v) then ((index G v).symm ⟨j.val,h⟩).val
  else G.socket v j

def sketch (v : V) : Record d 0 := record G (fun _ ↦ 0) (fun _ ↦ Nat.two_pow_pos _) 0 v

def fill (b : ℕ) (u : Record d 0) (w : Fin d → ℕ) : Record d b :=
  ⟨u.1,fun j ↦ ⟨w (j.castLE (Nat.le_of_lt_succ u.1.isLt)) % 2^b,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    u.2.2⟩

theorem fill_eq (w : Width p E) (hw : ∀ i, w i < 2^b) (i : Word p) (v : V) :
    fill b (sketch G v) (fun j ↦ w (i,socket G v j)) = record G w hw i v := by
  unfold fill sketch record
  congr 2
  funext j
  apply Fin.ext
  change w (i,socket G v _) % 2^b = _
  rw [Nat.mod_eq_of_lt (hw _)]
  simp only [socket,Fin.val_castLE,dite_eq_left j.isLt,Fin.eta]

variable {ok : T → Prop} {z : T → Tape S L} {w : T → Width p E}

theorem rec_local (hw : Layer z ok n w) (hb : ∀ u i, w u i < 2^b) :
    Layer z ok (length d 0 + d*n) (fun u i ↦ record G (w u) (hb u) i.1 i.2) := by
  have hh : Local z ok (d*n) (fun i : Group p V ↦ fun x u j ↦
      w u ((step x i).1,socket G i.2 j)) :=
    Local.fan fun j ↦ hw.pre (fun i : Group p V ↦ (i.1,socket G i.2 j))
  obtain ⟨c⟩ := encoded d 0
  have hr := (Local.coded c (fun i : Group p V ↦ sketch G i.2)).pair hh
  exact (hr.map (fun v ↦ fill b v.1 v.2)).congr fun i x u _ ↦
    fill_eq G (w u) (hb u) (step x i).1 i.2

omit [Fintype E] in
theorem remain_local (G : Shape V E p d) (hw : Layer z ok n w) :
    Layer z ok (n+1) (fun u ↦ G.remain (w u)) := by
  have hc := (hw.pre id).pair (Local.coded LocalChart.flag (fun i ↦ decide (G.closed i.2)))
  exact (hc.map (fun v ↦ if v.2 then 0 else v.1)).congr fun _ _ _ _ ↦ by
    simp [remain,step,translate]
    rfl

end Loops

def loopCost (d n : ℕ) := n + (LoopRules.length d 0 + d*n) + 1

variable [Fintype V] [Fintype E]

theorem Supported.absorb (h : Supported R A n s a M) (y : Word p)
    (hw : ∀ i j, A.width i j < 2^b) :
    Supported R (A.absorb y) (loopCost d n) (s+LoopRules.length d b) a M := by
  obtain ⟨S,si,z,X,c,hc,h⟩ := h
  have hn : n ≤ loopCost d n := by unfold loopCost;omega
  refine ⟨S,si,z,_,LoopRules.absorb A c y hw,⟨hc.fixed,hc.each,hc.total⟩,
    fun l ↦ (h.layout l).mono hn,?_,?_,fun l ↦ (h.external l).mono hn⟩
  · intro l
    refine ((Loops.remain_local (A.graph l) (h.width l)).mono
      (show n+1 ≤ loopCost d n by unfold loopCost;omega)).congr ?_
    intro u hu
    change (A.graph l).remain (A.width u) = (A.graph (A.which u)).remain (A.width u)
    rw [hu]
  · intro l
    have hh := Loops.rec_local (A.graph l) (h.width l) hw
    refine (Local.mono (Local.pair (h.label l) hh) (Nat.le_succ _)).congr ?_
    intro i x u hu
    change (_,LoopRules.record (A.graph l) _ _ _ _) =
      (_,LoopRules.record (A.graph (A.which u)) _ _ _ _)
    rw [hu]

omit [Fintype E] in
theorem Supported.parallel (h : Supported R A n s a M) (hk : D = d*k) (hp : 0 < k) :
    Supported R (ParallelRules.expand A hk hp) (n+k) s a M := by
  obtain ⟨S,si,z,X,c,hc,h⟩ := h
  have hn := Nat.le_add_right n k
  refine ⟨S,si,z,X,ParallelRules.rules A c hk hp,⟨hc.fixed,hc.each,hc.total⟩,
    fun l ↦ (h.layout l).mono hn,?_,fun l ↦ (h.label l).mono hn,
    fun l ↦ (h.external l).mono hn⟩
  intro l
  let f (i : Group p (E × Fin k)) := (i.1,i.2.1)
  exact (((h.width l).pre f).pair (Local.fin fun i ↦ i.2.2)).map
    (fun x ↦ SlotPrice.balancedWidth x.1 k x.2)

end SuperlinearMcsp.Column
