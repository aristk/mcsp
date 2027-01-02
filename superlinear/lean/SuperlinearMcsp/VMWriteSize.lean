/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWrite

/-!
# Uniform code-size bounds for the deterministic writer
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr Fragment ProgramISA
open scoped Classical

variable {D N M g k base frames W a U : ℕ}

private theorem ofFn_sum_le {n : ℕ} (f : Fin n → ℕ) (B : ℕ)
    (h : ∀ i, f i ≤ B) : (List.ofFn f).sum ≤ n*B := by
  rw [List.sum_ofFn]
  calc
    ∑ i, f i ≤ ∑ _i : Fin n, B := Finset.sum_le_sum (fun i _ ↦ h i)
    _ = n*B := by simp

theorem lengthBody_size_le (g base U : ℕ) (c : CodeRows D N M) (b : Fin M)
    (hcost : ExprCostBound U c) :
    (lengthBody (a := a) g base c b).size ≤ U+29 := by
  have hlen := hcost.len b
  change (Expr.assignCode a (bin .plus (.const (base + 2^g*b.val)) (cell 8)) (c.len b)).size +
    incrementRow.size + decrementRows.size ≤ U+29
  simp [incrementRow, decrementRows, Countdown.decrement,
    Expr.assign_size, Expr.cost, Expr.cell, Expr.dec]
  omega

theorem lengthColumn_size_le (g base U : ℕ) (c : CodeRows D N M) (b : Fin M)
    (hcost : ExprCostBound U c) :
    (lengthColumn (a := a) g base c b).size ≤ U+44 := by
  have hb := lengthBody_size_le (a := a) g base U c b hcost
  change (startColumn (2^g)).size +
    (Countdown.loop 9 (lengthBody g base c b)).size ≤ U+44
  have hs : (startColumn (a := a) (2^g)).size = 10 := by
    simp [startColumn, setRemaining, Fragment.seq, Expr.assign_size, Expr.cost]
  rw [hs, Countdown.size]
  omega

theorem sharedStores_size_le (g U : ℕ) (c : CodeRows D N M) (b : Fin N)
    (hcost : ExprCostBound U c) :
    (serial (List.ofFn fun j : Fin (D-1) =>
      Expr.assignCode a (fieldExpr D frames (2^g*b.val) (j.val+2)) (c.ptr b j))).size
        ≤ (D-1)*(U+11) := by
  rw [serial_size, List.map_ofFn, List.sum_ofFn]
  calc
    ∑ j : Fin (D-1), (Fragment.size ∘ fun j =>
        Expr.assignCode a (fieldExpr D frames (2^g*b.val) (j.val+2)) (c.ptr b j)) j
      ≤ ∑ _j : Fin (D-1), (U+11) := by
        change (∑ j ∈ Finset.univ,
          (Fragment.size ∘ fun j => Expr.assignCode a
            (fieldExpr D frames (2^g*b.val) (j.val+2)) (c.ptr b j)) j) ≤
          ∑ j ∈ Finset.univ, (U+11)
        apply Finset.sum_le_sum
        intro j hj
        change (Expr.assignCode a (fieldExpr D frames (2^g*b.val) (j.val+2)) (c.ptr b j)).size
          ≤ U+11
        have h := hcost.ptr b j
        rw [Expr.assign_size]
        simp [fieldExpr, Expr.cost, Expr.cell]
        omega
    _ = (D-1)*(U+11) := by simp

private theorem assemble_le {A B C E F G H I J K : ℕ} (hD : 1 ≤ D)
    (ha : A ≤ U+11) (hb : B=17) (hc : C ≤ (D-1)*(U+11)) (he : E=13)
    (hf : F=8) (hg : G ≤ U+4) (hh : H ≤ U+85) (hi : I=17) (hj : J=10) (hk : K=10) :
    A+B+C+E+F+G+H+I+J+K ≤ (D+2)*U+11*D+164 := by
  have hm : (D-1)*U+U=D*U := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hD]
  rw [Nat.mul_add] at hc
  rw [Nat.add_mul]
  omega

private theorem sizeSeq (x y : Fragment a) : (x ;;ᵥ y).size = x.size+y.size := rfl

theorem groupBody_size_le (D N g k base frames W U : ℕ)
    (c : CodeRows D N M) (b : Fin N) (hD : 1 ≤ D) (hcost : ExprCostBound U c) :
    (groupBody (a := a) D N g k base frames W c b).size ≤
      (D+2)*U + 11*D + 164 := by
  let rowOffset := 2^g*b.val
  let l := bin .plus (.const (indirectBase W N g base + rowOffset)) (cell 8)
  have hcache : (Expr.assignCode a (fieldExpr D frames rowOffset 0) (c.cache b)).size ≤ U+11 := by
    rw [Expr.assign_size]
    have h := hcost.cache b
    simp [fieldExpr, Expr.cost, Expr.cell]
    omega
  have hextPort : (Expr.assignCode a (fieldExpr D frames rowOffset 1) l).size = 17 := by
    rw [Expr.assign_size]
    simp [l, fieldExpr, Expr.cost, Expr.cell]
  have hshared := sharedStores_size_le (a := a) (frames := frames) g U c b hcost
  have hsharedRow : (serial (List.ofFn fun j : Fin (D-1) =>
      Expr.assignCode a (fieldExpr D frames rowOffset (j.val+2)) (c.ptr b j))).size
        ≤ (D-1)*(U+11) := by simpa [rowOffset] using hshared
  have hindirect : (Expr.assignCode a l (cell 11)).size = 13 := by
    rw [Expr.assign_size]
    simp [l, Expr.cost, Expr.cell]
  have hsetP : (Expr.assignCode a (.const 13) (cell 11)).size = 8 := by
    rw [Expr.assign_size]
    simp [Expr.cost, Expr.cell]
  have hsetLen : (Expr.assignCode a (.const 14) (c.ext b)).size ≤ U+4 := by
    rw [Expr.assign_size]
    have h := hcost.ext b
    simp [Expr.cost]
    omega
  have hpack : (External.pack (a := a) k 13 14 (c.bit b)).size ≤ U+85 := by
    rw [External.pack_size]
    exact Nat.add_le_add_right (hcost.bit b) 85
  have hadvance : (Expr.assignCode a (.const 11)
      (bin .plus (cell 11) (bin .right
        (bin .plus (cell 14) (.const (a-1))) (.const k)))).size = 17 := by
    rw [Expr.assign_size]
    simp [Expr.cost, Expr.cell]
  have hinc : (incrementRow (a := a)).size = 10 := by
    simp [incrementRow, Expr.assign_size, Expr.cost, Expr.cell]
  have hdec : (decrementRows (a := a)).size = 10 := by
    simp [decrementRows, Countdown.decrement, Expr.assign_size, Expr.cost, Expr.cell, Expr.dec]
  simp only [groupBody, sizeSeq, ← Nat.add_assoc]
  exact assemble_le hD hcache hextPort hsharedRow hindirect hsetP hsetLen hpack hadvance hinc hdec

theorem groupColumn_size_le (D N g k base frames W U : ℕ)
    (c : CodeRows D N M) (b : Fin N) (hD : 1 ≤ D) (hcost : ExprCostBound U c) :
    (groupColumn (a := a) D N g k base frames W c b).size ≤
      (D+2)*U + 11*D + 179 := by
  have hb := groupBody_size_le (a := a) D N g k base frames W U c b hD hcost
  change (startColumn (2^g)).size +
    (Countdown.loop 9 (groupBody D N g k base frames W c b)).size ≤ _
  have hs : (startColumn (a := a) (2^g)).size = 10 := by
    simp [startColumn, setRemaining, Fragment.seq, Expr.assign_size, Expr.cost]
  rw [hs, Countdown.size]
  omega

theorem run_size_bound (D N M g k base frames W a U : ℕ)
    (c : CodeRows D N M) (hD : 1 ≤ D) (hcost : ExprCostBound U c) :
    (run D N M g k base frames W a c).size ≤ sizeBound D N M U := by
  have hlen : (List.ofFn fun b : Fin M =>
      (Fragment.size ∘ fun b => lengthColumn (a := a) g base c b) b).sum ≤ M*(U+44) := by
    apply ofFn_sum_le
    intro b
    exact lengthColumn_size_le (a := a) g base U c b hcost
  have hgroup : (List.ofFn fun b : Fin N =>
      (Fragment.size ∘ fun b => groupColumn (a := a) D N g k base frames W c b) b).sum ≤
        N*((D+2)*U+11*D+179) := by
    apply ofFn_sum_le
    intro b
    exact groupColumn_size_le (a := a) D N g k base frames W U c b hD hcost
  exact run_size_le D N M g k base frames W a _ _ c hlen hgroup

theorem run_size_congr (D N M g k base frames W a : ℕ)
    (c c' : CodeRows D N M)
    (hcache : ∀ b, (c.cache b).cost = (c'.cache b).cost)
    (hptr : ∀ b j, (c.ptr b j).cost = (c'.ptr b j).cost)
    (hlen : ∀ b, (c.len b).cost = (c'.len b).cost)
    (hext : ∀ b, (c.ext b).cost = (c'.ext b).cost)
    (hbit : ∀ b, (c.bit b).cost = (c'.bit b).cost) :
    (run D N M g k base frames W a c).size =
      (run D N M g k base frames W a c').size := by
  have hlength (b : Fin M) :
      (lengthColumn (a := a) g base c b).size =
        (lengthColumn (a := a) g base c' b).size := by
    simp [lengthColumn, startColumn, setRemaining, lengthBody, incrementRow,
      decrementRows, Countdown.decrement, Countdown.size, Fragment.seq,
      Expr.assign_size, Expr.cost, Expr.cell, Expr.dec, hlen]
  have hsharedEq (b : Fin N) :
      (serial (List.ofFn fun j : Fin (D-1) =>
        Expr.assignCode a (fieldExpr D frames (2^g*b.val) (j.val+2)) (c.ptr b j))).size =
      (serial (List.ofFn fun j : Fin (D-1) =>
        Expr.assignCode a (fieldExpr D frames (2^g*b.val) (j.val+2)) (c'.ptr b j))).size := by
    simp only [serial_size, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Expr.assign_size, fieldExpr, Expr.cost, Expr.cell, hptr b j]
  have hgroup (b : Fin N) :
      (groupColumn (a := a) D N g k base frames W c b).size =
        (groupColumn (a := a) D N g k base frames W c' b).size := by
    simp [groupColumn, startColumn, setRemaining, groupBody, incrementRow,
      decrementRows, Countdown.decrement, Countdown.size, Fragment.seq,
      Expr.assign_size, Expr.cost, Expr.cell, Expr.dec,
      External.pack_size, hcache, hext, hbit, hsharedEq]
  have hlengths : List.ofFn (fun b : Fin M =>
      (lengthColumn (a := a) g base c b).size) = List.ofFn (fun b : Fin M =>
      (lengthColumn (a := a) g base c' b).size) := by
    exact congrArg List.ofFn (funext hlength)
  have hgroups : List.ofFn (fun b : Fin N =>
      (groupColumn (a := a) D N g k base frames W c b).size) = List.ofFn (fun b : Fin N =>
      (groupColumn (a := a) D N g k base frames W c' b).size) := by
    exact congrArg List.ofFn (funext hgroup)
  have hlengths' : List.ofFn (Fragment.size ∘ fun b : Fin M =>
      lengthColumn (a := a) g base c b) = List.ofFn (Fragment.size ∘ fun b : Fin M =>
      lengthColumn (a := a) g base c' b) := by
    simpa [Function.comp_def] using hlengths
  have hgroups' : List.ofFn (Fragment.size ∘ fun b : Fin N =>
      groupColumn (a := a) D N g k base frames W c b) = List.ofFn (Fragment.size ∘ fun b : Fin N =>
      groupColumn (a := a) D N g k base frames W c' b) := by
    simpa [Function.comp_def] using hgroups
  rw [run_size_eq, run_size_eq, hlengths', hgroups']

end SuperlinearMcsp.WordBlock.VM.Write
