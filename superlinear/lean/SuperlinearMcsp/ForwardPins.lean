/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.TracePins
import SuperlinearMcsp.MovePrepare

/-!
# Supplying the six fields in the forward lookup

On the first half, move the request addresses. On the second half,
move the table addresses and the five data words. Both unused address
fields are coded as blanks, and unused data words as zero.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires

theorem Prepares.use {U V R : Type} {P : Ports U} {Q : Ports V} {T : Ports R}
    {f : U → V} {g : U → R} {a : ℕ} (h : Prepares P Q f a)
    (hu : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      Q.live A (f ∘ x) → T.live A (g ∘ x)) : Prepares P T g a := by
  intro n A j x hx hs
  obtain ⟨B,hAB,hB,hr⟩ := h _ hx hs
  let D := insert (fun _ ↦ true) (insert (fun _ ↦ false) B)
  have hc : B ⊆ D := fun _ h' ↦ Or.inr (Or.inr h')
  have ht : Constants D := by
    rintro (_|_)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  exact ⟨D,hAB.trans hc,(hB.constant false).constant true,hu ht
    (P.more hx (hAB.trans hc)) (Q.more hr hc)⟩

end SuperlinearMcsp.ParityCost

namespace SuperlinearMcsp.ForwardPins

open ParityCost LookupRows ChoicePorts
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {U : Type} {P : Ports U} {m q n w a r d : ℕ} {p : Collector m q}
  {hm : m = 2^r} {hw : 2*m+1 ≤ 2^w} {A : Set (Table n)}

def onRequests (hw : 2*m+1 ≤ 2^w) (d : Fin m → Fin m) :=
  fun i ↦ SlotBits.tag m w hw (.ask (d i))

def onTable (hw : 2*m+1 ≤ 2^w) :=
  fun i ↦ SlotBits.tag m w hw (.table i)

def lanes (hw : 2*m+1 ≤ 2^w) (p : Collector m q) (S : Finset (Fin m))
    (v : Words m w) (i : Fin q) :=
  ((p S i).map v).getD (SlotBits.tag m w hw .blank)

variable {s t : Bits n → Finset (Fin m)} {u : Bits n → Fin m → Fin m}
    {v : Bits n → Rows m w}

theorem names (hr : (blocks q w).live A (fun b ↦ lanes hw p (s b) (onRequests hw (u b))))
    (he : (blocks q w).live A (fun b ↦ lanes hw p (t b) (onTable hw))) (i : Fin (q+q)) :
    Ready A (fun b ↦ SlotBits.tag m w hw (slots (u b) (p (s b)) (p (t b)) i)) := by
  obtain ⟨j,rfl⟩ := (halves q).surjective i
  cases j with
  | inl j =>
    have hh (b) : SlotBits.tag m w hw (slots (u b) (p (s b)) (p (t b))
        (halves q (.inl j))) = lanes hw p (s b) (onRequests hw (u b)) j := by
      simp only [slots,Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_apply,lanes]
      cases p (s b) j <;> rfl
    simp only [hh]
    exact hr j
  | inr j =>
    have hh (b) : SlotBits.tag m w hw (slots (u b) (p (s b)) (p (t b))
        (halves q (.inr j))) = lanes hw p (t b) (onTable hw) j := by
      simp only [slots,Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_apply,lanes]
      cases p (t b) j <;> rfl
    simp only [hh]
    exact he j

theorem sent (hc : Constants A) (he : (bank q w).live A (fun b ↦ moved p (t b) (v b))) :
    (bank (q+q) w).live A (fun b ↦ send (v b) ∘ slots (u b) (p (s b)) (p (t b))) := by
  intro i
  obtain ⟨j,rfl⟩ := (halves q).surjective i
  cases j with
  | inl j =>
    have hh (b) : send (v b) (slots (u b) (p (s b)) (p (t b))
        (halves q (.inl j))) = 0 := by
      simp only [slots,Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_apply]
      cases p (s b) j <;> rfl
    simp only [Function.comp_apply,hh]
    exact fun _ ↦ hc.fixed 0
  | inr j =>
    have hh (b) : send (v b) (slots (u b) (p (s b)) (p (t b))
        (halves q (.inr j))) = moved p (t b) (v b) j := by
      simp only [slots,Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_apply,moved]
      cases p (t b) j <;> rfl
    simp only [Function.comp_apply,hh]
    exact he j

def budget (m q w a : ℕ) := m*w+(a+q*w) + (m*w+(a+q*w)+5*a)

theorem build (hp : Moves p w a) (hm : m = 2^r) (hw : 2*m+1 ≤ 2^w)
    {s t : U → Finset (Fin m)} {u : U → Fin m → Fin m} {v : U → Rows m w}
    {z : U → Trace m (q+q) (Fin w → ZMod 2)}
    (hs : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, P.live A x →
      (flags (Fin m)).live A (s ∘ x) ∧ (flags (Fin m)).live A (t ∘ x))
    (hv : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, Constants A → P.live A x →
      ((integer m r).family (Fin m)).live A (u ∘ x) ∧ (bank m w).live A (v ∘ x))
    (hz : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, P.live A x →
      (trace (q+q) d w hm).live A (z ∘ x)) :
    Prepares P (TracePins.supply (q+q) d w)
      (fun x ↦ ahead (SlotBits.tag m w hw) (slots (u x) (p (s x)) (p (t x))) (v x) (z x))
      (budget m q w a) := by
  let blank := SlotBits.tag m w hw .blank
  have ha := hp.default (P := P) (s := s) (v := onRequests hw ∘ u) blank
    (by
      intro n A x hc hx
      refine ⟨(hs hx).1,fun i ↦ ?_⟩
      exact SlotBits.ready (hm := hm) (x := fun b ↦ .ask (u (x b) i))
        hc ⟨hc false,hc true,(hv hc hx).1 i⟩ hw)
  have hb := hp.default (P := P) (s := t) (v := fun _ ↦ onTable hw) blank
    (fun hc hx ↦ ⟨(hs hx).2,fun i ↦ hc.fixed (onTable hw i)⟩)
  have hc := hp.fields (P := P) (s := t) (v := v) (fun hd hx ↦ ⟨(hs hx).2,(hv hd hx).2⟩)
  apply (ha.both (hb.both hc)).use
  intro n A x hd hx ho
  exact TracePins.forward hd (hz hx) hw
    (names (p := p) (u := u ∘ x) (s := s ∘ x) (t := t ∘ x) ho.1 ho.2.1)
    (sent (p := p) (s := s ∘ x) (t := t ∘ x) (u := u ∘ x) (v := v ∘ x) hd ho.2.2)

end SuperlinearMcsp.ForwardPins
