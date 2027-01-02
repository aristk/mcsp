/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleGraph
import SuperlinearMcsp.ListCode
import SuperlinearMcsp.PacketTable

/-!
# Local records for the first bundled layer

A record contains one truth table on three bits and at most three low
shift masks. External port addresses stay out of the record. Only actual
external port data are included in the extra packet.
-/

noncomputable section

namespace SuperlinearMcsp.BundleRules

open FactorNet XorNetwork Router WordRead
open scoped Classical

variable {X M E : Type} {ℓ p w d : ℕ}

abbrev Table := (Fin 3 → Bool) → ZMod 2
abbrev Label (w : ℕ) := Table × (Fin 3 → Option (Word w))

def length (w : ℕ) := 8 + 3*(w+1)

theorem encoded (w : ℕ) : Nonempty (ListCode (Label w) (length w)) := by
  obtain ⟨a⟩ := ListCode.exists_code
    (show Fintype.card Table ≤ 2^8 by
      simp only [Table,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card]
      decide)
  obtain ⟨b⟩ := ListCode.exists_code
    (show Fintype.card (Option (Word w)) ≤ 2^(w+1) by
      rw [Fintype.card_option,Fintype.card_fin,pow_succ]
      have := Nat.two_pow_pos w
      omega)
  exact ⟨a.pair (b.vector 3)⟩

def takeWidth : Option (Word w) → ℕ
  | none => 2^w
  | some _ => 0

def widths (l : Label w) := List.ofFn (takeWidth ∘ l.2)

def unpack (u : Bits) (l : Label w) (k : Fin 3) : Bits :=
  (Packet.unpack (widths l) u).getD k.val []

def bank (q : Fin 3 → Bits) := (List.ofFn q).flatten

theorem unpack_bank (l : Label w) (q : Fin 3 → Bits)
    (hq : ∀ i, (q i).length = takeWidth (l.2 i)) (k : Fin 3) :
    unpack (bank q) l k = q k := by
  have hw : (List.ofFn q).map List.length = widths l := by
    rw [List.map_ofFn,widths]
    exact congrArg List.ofFn (funext hq)
  have he := Packet.unpack_flatten (List.ofFn q) []
  rw [List.append_nil,hw] at he
  rw [unpack,bank,he]
  exact GraphPackets.get_ofFn _ _ _

def call (h : 3 ≤ d) (l : Label w) (u : Bits) (y : Fin d → Bits) (j : Word w)
    (k : Fin 3) : Bool :=
  match l.2 k with
  | none => (unpack u l k).getD j.val false
  | some m => (y (k.castLE h)).getD (ShiftLeg.xor j m).val false

def rule (h : 3 ≤ d) : GraphPackets.Rule (Label w) d 2 :=
  fun l u y ↦ ∏ j : Word w, l.1 (call h l u y j)

variable (s : ℓ = p+w) (f : M → Word ℓ)

def low : BundleEnds.End X M E → Option (Word w)
  | .inl _ => none
  | .inr (e,k) => some (if k = 0 then 0 else (Bundles.mask s f e).2)

def block (x : Word ℓ × X → Bool) (i : Word p) : BundleEnds.End X M E → Bits
  | .inl a => List.ofFn (fun j : Word w ↦ x (BundleIndex.join s (i,j),a))
  | .inr _ => []

variable (x : Word ℓ × X → Bool) (i : Word p)

theorem block_length (b : BundleEnds.End X M E) :
    (block s x i b).length = takeWidth (low s f b) := by
  cases b with
  | inl a => exact List.length_ofFn
  | inr e => rfl

variable [Fintype X] [Fintype M] (B : Net (Interface X M) (ZMod 2))

def label (v : B.V) : Label w :=
  (fun t ↦ (B.cell v).factor (fun k ↦ t (k.castLE (B.cell v).degree)),fun k ↦
    if hk : k.val < (B.cell v).size then low s f (BundleEnds.index B ⟨v,⟨k.val,hk⟩⟩)
    else some 0)

def parts (v : B.V) (k : Fin 3) : Bits :=
  if hk : k.val < (B.cell v).size then block s x i (BundleEnds.index B ⟨v,⟨k.val,hk⟩⟩)
  else []

theorem parts_length (v : B.V) (k : Fin 3) :
    (parts s x i B v k).length = takeWidth ((label s f B v).2 k) := by
  by_cases hk : k.val < (B.cell v).size
  · simp only [parts,label,dite_eq_left hk,block_length s f]
  · simp only [parts,label,dite_eq_right hk,List.length_nil,takeWidth]

end SuperlinearMcsp.BundleRules
