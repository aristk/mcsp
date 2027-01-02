/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Execution
import SuperlinearMcsp.Codec
import SuperlinearMcsp.CompactGuess
import SuperlinearMcsp.SlotBits
import SuperlinearMcsp.Checks
import SuperlinearMcsp.ParityBatch

/-!
# Transparent ports for live and halted RAM states

The public state ports expose an active bit, a payload using a caller supplied
default on halted states, and an accepting bit forced to false on live states.
-/

noncomputable section

namespace SuperlinearMcsp.StatePins

open Execution ParityCost SlotBits
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {σ U : Type} {k a c n : ℕ} {P : Ports σ} {A : Set (Table n)}

/-- True exactly for live states. -/
def active : Execution.State σ → Bool
  | .halt _ => false
  | .live _ => true

/-- The register payload, using `d` when the state has halted. -/
def payload (d : σ) : Execution.State σ → σ
  | .halt _ => d
  | .live r => r

/-- The accepting tag, forced to false while the state is live. -/
def accepted : Execution.State σ → Bool
  | .halt b => b
  | .live _ => false

/-- The three directly accessible state fields. -/
def fields (d : σ) (s : Execution.State σ) : Bool × (σ × Bool) :=
  (active s, (payload d s, accepted s))

/-- Port bundle for the active flag, payload, and accepting flag. -/
def fieldPorts (P : Ports σ) : Ports (Bool × (σ × Bool)) :=
  SlotBits.boolean.pair (P.pair SlotBits.boolean)

/-- State ports expose `active`, `payload d`, and `accepted` as separate
live input ports. -/
def ports (P : Ports σ) (d : σ) : Ports (Execution.State σ) where
  live A x := (fieldPorts P).live A (fields d ∘ x)
  more hx hs := (fieldPorts P).more hx hs

/-- A Boolean port has a one-bit, zero-gate codec. -/
def boolGuess : Guess Bool 1 where
  encode b := Fin.cons b (fun _ ↦ false)
  decode z := z 0
  exact b := by simp

theorem codec_bool : Codec SlotBits.boolean 1 0 := by
  refine ⟨boolGuess, ?_, ?_⟩
  · intro n A x hx i
    change (fun b ↦ x b) ∈ A at hx
    refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
    simpa [boolGuess] using hx
  · apply Prepares.free
    intro n A x hx
    change (fun b ↦ x b 0) ∈ A
    exact hx 0

/-- The payload bits following the active tag in a state code. -/
def payloadSlice (z : Bits ((k + 1) + 1)) : Bits k :=
  fun i ↦ z (Fin.succ i.castSucc)

/-- Halted states decode the fixed register payload `d`, independently of the
unused payload bits carried by the input code. -/
def payloadSelect (g : Guess σ k) (d : σ) (z : Bits ((k + 1) + 1)) : Bits k :=
  fun i ↦ if z 0 then payloadSlice z i else g.encode d i

/-- The final bit stores the accepting tag. -/
def acceptSlice (z : Bits ((k + 1) + 1)) : Bool := z (Fin.last (k + 1))

/-- Decode a state code. On an inactive code the state is halted and its
payload accessor returns `d`; all payload bits are then ignored. -/
def decode (g : Guess σ k) (d : σ) (z : Bits ((k + 1) + 1)) : Execution.State σ :=
  if z 0 then .live (g.decode (payloadSelect g d z)) else .halt (acceptSlice z)

/-- Encode the three state fields as the active bit, register code, and
accepting bit. -/
def encode (g : Guess σ k) (d : σ) (s : Execution.State σ) : Bits ((k + 1) + 1) :=
  Fin.cons (α := fun _ ↦ Bool) (active s)
    (Fin.append (g.encode (payload d s)) (fun _ : Fin 1 ↦ accepted s))

/-- The register slice of a canonical state code is its register encoding. -/
theorem payloadSlice_encode (g : Guess σ k) (d : σ) (s : Execution.State σ) :
    payloadSlice (encode g d s) = g.encode (payload d s) := by
  funext i
  simp only [payloadSlice, encode, Fin.cons_succ]
  exact Fin.append_left _ _ i

/-- The final bit of a canonical state code is its accepting tag. -/
theorem acceptSlice_encode (g : Guess σ k) (d : σ) (s : Execution.State σ) :
    acceptSlice (encode g d s) = accepted s := by
  change (Fin.cons (α := fun _ ↦ Bool) (active s)
    (Fin.append (g.encode (payload d s)) (fun _ : Fin 1 ↦ accepted s)))
    (Fin.last (k + 1)) = _
  rw [show (Fin.last (k + 1) : Fin ((k + 1) + 1)) = Fin.succ (Fin.last k) by
    apply Fin.ext
    rfl]
  rw [Fin.cons_succ]
  rw [show (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) by
    apply Fin.ext
    rfl]
  exact Fin.append_right _ _ _

/-- Equality with a state code can be checked field by field. -/
theorem encode_eq_iff (g : Guess σ k) (d : σ) (s : Execution.State σ)
    (z : Bits ((k + 1) + 1)) :
    encode g d s = z ↔ active s = z 0 ∧
      g.encode (payload d s) = payloadSlice z ∧ accepted s = acceptSlice z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun h 0
      simpa only [encode, Fin.cons_zero] using h0
    · have hp := congrArg payloadSlice h
      simpa only [payloadSlice_encode] using hp
    · have ha := congrArg acceptSlice h
      simpa only [acceptSlice_encode] using ha
  · rintro ⟨h0, hp, ha⟩
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [encode, Fin.cons_zero] using h0
    · simp only [encode, Fin.cons_succ]
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · simp only [Fin.append_left]
        exact congrFun hp j
      · simp only [Fin.append_right]
        have hj : j = 0 := Fin.eq_zero j
        subst j
        exact ha

/-- A canonical guess for a RAM state from a register guess. -/
def stateGuess (g : Guess σ k) (d : σ) : Guess (Execution.State σ) ((k + 1) + 1) where
  encode := encode g d
  decode := decode g d
  exact s := by
    cases s with
    | halt b =>
      rw [decode]
      have hactive : encode g d (.halt b) 0 = false := by simp [encode, active]
      rw [hactive]
      change Execution.State.halt (acceptSlice (encode g d (.halt b))) =
        Execution.State.halt b
      rw [acceptSlice_encode]
      simp [accepted]
    | live r =>
      rw [decode]
      have hactive : encode g d (.live r) 0 = true := by simp [encode, active]
      rw [hactive]
      have hbits : payloadSelect g d (encode g d (.live r)) = g.encode r := by
        funext i
        simp only [payloadSelect, hactive, ite_true]
        exact congrFun (payloadSlice_encode g d (.live r)) i
      rw [hbits, g.exact r]
      rfl

theorem payload_decode (g : Guess σ k) (d : σ) (z : Bits ((k + 1) + 1)) :
    payload d (decode g d z) = g.decode (payloadSelect g d z) := by
  by_cases h : z 0 = true
  · rw [decode, h]
    rfl
  · have hf : z 0 = false := Bool.eq_false_iff.mpr h
    rw [decode, hf]
    have hbits : payloadSelect g d z = g.encode d := by
      funext i
      simp [payloadSelect, hf]
    rw [hbits]
    exact (g.exact d).symm

/-- The decoded active bit is the leading code bit. -/
theorem active_decode (g : Guess σ k) (d : σ) (z : Bits ((k + 1) + 1)) :
    active (decode g d z) = z 0 := by
  cases h : z 0 <;> simp [decode, active, h]

/-- Halted codes retain their accept bit; live codes force it to false. -/
theorem accepted_decode (g : Guess σ k) (d : σ) (z : Bits ((k + 1) + 1)) :
    accepted (decode g d z) = (!z 0 && acceptSlice z) := by
  cases h : z 0 <;> simp [decode, accepted, h]

/-- The decoder exposes the active, payload, and accepted values in the
transparent state ports. -/
theorem fields_decode (g : Guess σ k) (d : σ) (z : Bits ((k + 1) + 1)) :
    fields d (decode g d z) =
      (z 0, (g.decode (payloadSelect g d z), !z 0 && acceptSlice z)) := by
  simp only [fields, active_decode, payload_decode, accepted_decode]

/-- A state code is legal precisely when its active branch's redundant fields
agree: live payloads are legal register codes and have a false accept bit;
halted payloads use the fixed default register code. -/
theorem stateGuess_legal (g : Guess σ k) (d : σ) (z : Bits ((k + 1) + 1)) :
    (stateGuess g d).Legal z ↔
      if z 0 then g.Legal (payloadSlice z) ∧ acceptSlice z = false
      else payloadSlice z = g.encode d := by
  change (encode g d (decode g d z) = z) ↔ _
  rw [encode_eq_iff]
  by_cases h : z 0 = true
  · have hbits : payloadSelect g d z = payloadSlice z := by
      funext i
      simp [payloadSelect, h]
    simp [decode, h, active, payload, accepted, hbits, Guess.Legal]
  · have hf : z 0 = false := Bool.eq_false_iff.mpr h
    simp [decode, hf, active, payload, accepted, eq_comm]

/-- Select either the supplied register bits or the fixed code for `d`. -/
theorem payloadSelect_prepares (g : Guess σ k) (d : σ) :
    Prepares (wires ((k + 1) + 1)) (wires k)
      (fun z i ↦ payloadSelect g d z i) k := by
  intro n A j x hx hs
  let f (i : Fin k) (z : Bits n) :=
    payloadSelect g d (x z) i
  have hg (i : Fin k) : Build A (f i) 1 := by
    exact gate (ready (hx 0)) (ready (hx (Fin.succ i.castSucc)))
      (fun active raw ↦ if active then raw else g.encode d i)
  have hbulk := hs.bulk f 1 hg
  rw [Fintype.card_fin, Nat.mul_one] at hbulk
  refine ⟨_, Set.subset_union_right, hbulk, ?_⟩
  intro i
  exact Or.inl ⟨i, rfl⟩

/-- Build the accepted output bit, ignoring it on live states. -/
theorem accepted_prepares :
    Prepares (wires ((k + 1) + 1)) SlotBits.boolean
      (fun z ↦ if z 0 then false else acceptSlice z) 1 := by
  intro n A j x hx hs
  let out : Table n := fun b ↦ if x b 0 then false else acceptSlice (x b)
  have hb : Build A out 1 :=
    gate (ready (hx 0)) (ready (hx (Fin.last (k + 1))))
      (fun active accepted ↦ if active then false else accepted)
  let B := insert out A
  have hAB : A ⊆ B := fun _ h ↦ Or.inr h
  have hB : Store B (j + 1) := hb A j (Set.Subset.refl _) hs
  refine ⟨B, hAB, hB, ?_⟩
  change out ∈ B
  exact Or.inl rfl

/-- Decode a state while exposing all three semantic fields. -/
theorem decode_prepares_state (g : Guess σ k) (d : σ)
    (hd : Prepares (wires k) P g.decode a) :
    Prepares (wires ((k + 1) + 1)) (ports P d) (decode g d) (k + a + 1) := by
  have hactive : Prepares (wires ((k + 1) + 1)) SlotBits.boolean
      (fun z ↦ z 0) 0 := Prepares.free (fun hx ↦ hx 0)
  have hpayload := (payloadSelect_prepares g d).then_do hd
  have hfields := hactive.both (hpayload.both accepted_prepares)
  have hfields' : Prepares (wires ((k + 1) + 1)) (fieldPorts P)
      (fun z ↦ (z 0, (g.decode (payloadSelect g d z),
        (!z 0 && acceptSlice z)))) (k + a + 1) := by
    simpa [fieldPorts, Nat.zero_add, Function.comp_def] using hfields
  intro n A j x hx hs
  obtain ⟨B, hAB, hB, hlive⟩ := hfields' x hx hs
  have hcomp : fields d ∘ (decode g d ∘ x) =
      (fun z ↦ (z 0, (g.decode (payloadSelect g d z),
        (!z 0 && acceptSlice z)))) ∘ x := by
    funext b
    by_cases h : x b 0 = true
    · simp [Function.comp_apply, fields, active, accepted, payload, decode, h]
    · have hf : x b 0 = false := Bool.eq_false_iff.mpr h
      have hpd : d = g.decode (payloadSelect g d (x b)) := by
        simpa [decode, payload, hf] using payload_decode g d (x b)
      simp [Function.comp_apply, fields, active, accepted, payload, decode, hf,
        hpd.symm]
  refine ⟨B, hAB, hB, ?_⟩
  change (fieldPorts P).live B (fields d ∘ (decode g d ∘ x))
  rw [hcomp]
  exact hlive

/-- Register codec lifted to the state ports. There are two additional tag
bits; selecting the default payload costs one gate per register bit. -/
theorem codec_state (hp : Codec P k a) (d : σ) :
    Codec (ports P d) ((k + 1) + 1) (k + a + 1) := by
  obtain ⟨g, hencode, hdecode⟩ := hp
  refine ⟨stateGuess g d, ?_, ?_⟩
  · intro n A x hx i
    change SlotBits.boolean.live A (active ∘ x) ∧
      P.live A (payload d ∘ x) ∧ SlotBits.boolean.live A (accepted ∘ x) at hx
    rcases hx with ⟨hactive, hpayload, haccepted⟩
    change (fun b ↦ active (x b)) ∈ A at hactive
    change (fun b ↦ accepted (x b)) ∈ A at haccepted
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (fun b ↦ encode g d (x b) 0) ∈ A
      simpa [encode, active] using hactive
    · simp only [stateGuess, encode, Function.comp_apply, Fin.cons_succ]
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · simp only [Fin.append_left]
        exact hencode hpayload j
      · simp only [Fin.append_right]
        exact haccepted
  · exact decode_prepares_state g d hdecode

/-- Encode a finite vector by concatenating independent register codes. -/
theorem Codec.array (hp : Codec P k a) (m : ℕ) :
    Codec (P.family (Fin m)) (m * k) (m * a) := by
  obtain ⟨g, hencode, hdecode⟩ := hp
  refine ⟨g.array m, ?_, ?_⟩
  · intro n A x hx idx
    let ij := finProdFinEquiv.symm idx
    change (fun b ↦ g.encode (x b ij.1) ij.2) ∈ A
    exact hencode (hx ij.1) ij.2
  · have hselect : Prepares (wires (m * k)) ((wires k).family (Fin m))
        (fun z i j ↦ z (finProdFinEquiv (i, j))) 0 :=
      Prepares.free (fun hx i j ↦ hx (finProdFinEquiv (i, j)))
    have hparallel := Prepares.parallel (I := Fin m) hdecode
    have h := hselect.then_do hparallel
    rw [zero_add, Fintype.card_fin] at h
    exact h

/-- Legality of the state code uses one old legality test, one gate to guard
it by the active bit, one gate per default payload bit, and one accept-bit
guard. -/
theorem stateGuess_checks (g : Guess σ k) (d : σ)
    (hlegal : Checks (wires k) g.Legal c) :
    Checks (wires ((k + 1) + 1)) (stateGuess g d).Legal (c + 2 * k + 4) := by
  let liveCheck (z : Bits ((k + 1) + 1)) :=
    z 0 = false ∨ g.Legal (payloadSlice z)
  have hliveCheck : Checks (wires ((k + 1) + 1)) liveCheck (c + 1) := by
    intro n A x hx
    have hslice : (wires k).live A (fun b ↦ payloadSlice (x b)) := by
      intro i
      exact hx (Fin.succ i.castSucc)
    have hbase := hlegal (fun b ↦ payloadSlice (x b)) hslice
    let out : Table n := fun b ↦ @decide (liveCheck (x b)) (Classical.propDecidable _)
    have hout : Build A out (c + 1) := by
      convert gate (ready (hx 0)) hbase (fun active legal ↦ if active then legal else true)
        using 1
      · funext b
        by_cases h : x b 0 = true <;> simp [out, liveCheck, h]
      · omega
    exact hout
  let payloadCheck (z : Bits ((k + 1) + 1)) :=
    ∀ i : Fin k, z 0 = true ∨ payloadSlice z i = g.encode d i
  have hpayload_i (i : Fin k) :
      Checks (wires ((k + 1) + 1))
        (fun z ↦ z 0 = true ∨ payloadSlice z i = g.encode d i) 1 := by
    intro n A x hx
    convert gate (ready (hx 0)) (ready (hx (Fin.succ i.castSucc)))
      (fun active raw ↦ if active then true else decide (raw = g.encode d i)) using 1
    · funext b
      by_cases h : x b 0 = true <;> simp [payloadSlice, h]
  have hpayload : Checks (wires ((k + 1) + 1)) payloadCheck
      (k * (1 + 1)) := by
    simpa [payloadCheck, Fintype.card_fin] using
      (Checks.all (F := fun (i : Fin k) (z : Bits ((k + 1) + 1)) ↦
        z 0 = true ∨ payloadSlice z i = g.encode d i) hpayload_i)
  let acceptCheck (z : Bits ((k + 1) + 1)) :=
    z 0 = false ∨ acceptSlice z = false
  have haccept : Checks (wires ((k + 1) + 1)) acceptCheck 1 := by
    intro n A x hx
    convert gate (ready (hx 0)) (ready (hx (Fin.last (k + 1))))
      (fun active accept ↦ if active then decide (accept = false) else true) using 1
    · funext b
      by_cases h : x b 0 = true <;> simp [acceptCheck, acceptSlice, h]
  have hcombined := (hliveCheck.and hpayload).and haccept
  have hrel : ∀ z, (liveCheck z ∧ payloadCheck z) ∧ acceptCheck z ↔
      (stateGuess g d).Legal z := by
    intro z
    rw [stateGuess_legal]
    by_cases h : z 0 = true
    · simp only [h, ite_true]
      constructor
      · rintro ⟨⟨hl, hp⟩, ha⟩
        refine ⟨hl.resolve_left (by simp [h]), ha.resolve_left (by simp [h])⟩
      · rintro ⟨hl, ha⟩
        refine ⟨⟨Or.inr hl, ?_⟩, Or.inr ha⟩
        intro i
        exact Or.inl h
    · have hf : z 0 = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨⟨_, hp⟩, _⟩
        funext i
        exact (hp i).resolve_left (by simp [hf])
      · intro hp
        refine ⟨⟨Or.inl hf, ?_⟩, Or.inl hf⟩
        intro i
        exact Or.inr (congrFun hp i)
  exact (hcombined.congr hrel).mono (by omega)

/-- Lift an encoded register value to a halted/live state. -/
theorem encodes_state (h : Encodes P k a) (d : σ) :
    Encodes (ports P d) (k + 2) (a + 2 * k + 4) := by
  obtain ⟨g, hdecode, hlegal⟩ := h
  refine ⟨stateGuess g d, ?_, ?_⟩
  · exact (decode_prepares_state g d hdecode).mono (by omega)
  · exact stateGuess_checks g d hlegal

/-- A compact register family gives a compact halted/live state family. -/
theorem compact_state (h : Compact P c) (d : σ) :
    Compact (ports P d) (3 * c + 4) := by
  obtain ⟨k, hk, he⟩ := h
  refine ⟨k + 2, ?_, ?_⟩
  · omega
  · exact (encodes_state he d).mono (by omega)

end SuperlinearMcsp.StatePins
