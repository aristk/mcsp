/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityOutput
import SuperlinearMcsp.Compare

/-!
# The four primary routing banks are wires in the prescribed order
-/

noncomputable section

namespace SuperlinearMcsp.RouterPins

open Router ParityCost Wires Research.B2 Research.LookupBank

variable {H n m : ℕ}

theorem restore (x : List Bool) (hx : x.length = m) : List.ofFn (prefixBits m x) = x := by
  apply List.ext_getElem
  · simp [hx]
  · intro i _ hi
    simp [prefixBits,List.getD_eq_getElem?_getD,hi]

theorem field (H n i : ℕ) (xs : List Bool) (hi : i < n) :
    ((Packet.unpack (List.replicate n H) xs).map (readField H)).getD i ⟨0,Nat.two_pow_pos _⟩ =
      readField H ((xs.drop (i*H)).take H) := by
  induction n generalizing i xs with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,Packet.unpack,List.map_cons]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ,ih _ _ (by omega),List.drop_drop,Nat.succ_mul,Nat.add_comm]

theorem pin (xs : List Bool) (i : Word H) (j : Fin H) :
    (readBank H xs i).val.testBit j.val = xs.getD (i.val*H+j.val) false := by
  rw [readBank,field _ _ _ _ i.isLt]
  simp only [readField,Nat.testBit_mod_two_pow,decide_true,Bool.true_and,
    WordRead.encode_testBit,List.getD_eq_getElem?_getD,List.getElem?_take,
    j.isLt,↓reduceIte,List.getElem?_drop]

structure Live (A : Set (Table n)) (z : Bits n → Instance H) : Prop where
  a : ∀ i, Ready A (fun b ↦ Compare.bits H ((z b).a i))
  p : ∀ i, Ready A (fun b ↦ Compare.bits H ((z b).p i))
  x : ∀ i, Ready A (fun b ↦ Compare.bits H ((z b).x i))
  y : ∀ i, Ready A (fun b ↦ Compare.bits H ((z b).y i))

def ports (H : ℕ) : Ports (Instance H) where
  live := Live
  more h hs := ⟨fun i ↦ (h.a i).more hs,fun i ↦ (h.p i).more hs,
    fun i ↦ (h.x i).more hs,fun i ↦ (h.y i).more hs⟩

def read (H : ℕ) (x : Bits (inputs H)) := parse H (List.ofFn x)

variable {A : Set (Table n)} {x : Bits n → Bits (inputs H)}

theorem supplied (hx : WiresFor A x) {u : ℕ} (h : u+width H ≤ inputs H) (i : Word H) :
    Ready A (fun b ↦ Compare.bits H (readBank H ((List.ofFn (x b)).drop u) i)) := by
  intro j
  have hc : i.val*H+H ≤ width H := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  have hl : u+(i.val*H+j.val) < inputs H := by omega
  let k : Fin (inputs H) := ⟨_,hl⟩
  have he : encoded (fun b ↦ Compare.bits H (readBank H ((List.ofFn (x b)).drop u) i)) j =
      fun b ↦ x b k := by
    funext b
    simp only [encoded,Compare.bits,pin,Research.WireBuild.right,
      List.getD_eq_getElem?_getD,List.getElem?_drop,List.getElem?_ofFn,dite_eq_left hl]
    rfl
  rw [he]
  exact hx _

theorem wired (x : Bits n → Bits (inputs H)) (hx : WiresFor A x) :
    (ports H).live A (read H ∘ x) := by
  constructor
  · intro i
    simpa only [read,Function.comp_apply,parse,List.drop_zero] using supplied hx (u := 0) (by unfold inputs; omega) i
  · intro i
    exact supplied hx (u := width H) (by unfold inputs; omega) i
  · intro i
    simp only [read,Function.comp_apply,parse,List.drop_drop]
    exact supplied hx (by unfold inputs; omega) i
  · intro i
    simp only [read,Function.comp_apply,parse,List.drop_drop]
    exact supplied hx (by unfold inputs; omega) i

end SuperlinearMcsp.RouterPins
