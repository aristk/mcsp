/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Timeout

/-!
# Shared streams as one canonical assignment

The shape of a layout fixes a list of widths per shared slot. Each assignment
determines a wiring by unpacking the streams at the first endpoints. The same
packet is used by every incident endpoint, including parallel and loop ports.
-/

namespace SuperlinearMcsp.SharedTape

open WordRead Accounting Forest Evaluator Streams
open Control (Format)

abbrev Widths := List (List Nat)

def sizes (packets : List Accounting.Packet) : Widths :=
  packets.map fun p ↦ p.map List.length

def lengths (ws : Widths) := ws.map List.sum

def receive : Widths → Bits → List Accounting.Packet
  | [], _ => []
  | w :: ws, z => Packet.unpack w z :: receive ws (z.drop w.sum)

theorem unpack_exact (w : List Nat) (z : Bits) (h : w.sum ≤ z.length) :
    (Packet.unpack w z).map List.length = w ∧
    (Packet.unpack w z).flatten = z.take w.sum := by
  induction w generalizing z with
  | nil => simp [Packet.unpack]
  | cons n w ih =>
    rw [List.sum_cons] at h
    obtain ⟨hl, he⟩ := ih (z.drop n) (by rw [List.length_drop]; omega)
    rw [Packet.unpack, List.map_cons, List.length_take, Nat.min_eq_left (by omega), hl,
      List.flatten_cons, he, List.sum_cons]
    exact ⟨rfl, List.take_add.symm⟩

theorem receive_exact (ws : Widths) (z : Bits) (h : z.length = (lengths ws).sum) :
    sizes (receive ws z) = ws ∧ (receive ws z).flatten.flatten = z := by
  induction ws generalizing z with
  | nil => simp [lengths] at h; simp [h, sizes, receive]
  | cons w ws ih =>
    rw [lengths, List.map_cons, List.sum_cons] at h
    have hr : (z.drop w.sum).length = (lengths ws).sum := by
      rw [List.length_drop, lengths]
      omega
    obtain ⟨hw, hz⟩ := ih _ hr
    obtain ⟨h₁, h₂⟩ := unpack_exact w z (by omega)
    rw [receive, List.flatten_cons, List.flatten_append, h₂, hz, List.take_append_drop]
    unfold sizes at *
    rw [List.map_cons, h₁, hw]
    exact ⟨rfl, rfl⟩

theorem serialize (ps : List Accounting.Packet) (tail : Bits) :
    receive (sizes ps) (ps.flatten.flatten ++ tail) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatten_cons, List.flatten_append, List.append_assoc]
    change receive (p.map List.length :: sizes ps) _ = _
    rw [receive, Packet.unpack_flatten, ← List.length_flatten, List.drop_left, ih]

theorem total_length (ps : List Accounting.Packet) :
    (lengths (sizes ps)).sum = ps.flatten.flatten.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.map List.length).sum + (lengths (sizes ps)).sum = _
    rw [List.flatten_cons, List.flatten_append, List.length_append, List.length_flatten, ih]

/-- Supply bits just once for each shared slot. -/
def assign (w : Wiring) (z : Bits) : Wiring := { w with shared := receive (sizes w.shared) z }

theorem assign_serialized (w : Wiring) (f : Format) (h : w.Valid f) :
    assign w (w.sharedStreams f) = w := by
  rw [assign, sharedStreams_eq_flatten _ _ h, ← List.append_nil (w.shared.flatten.flatten),
    serialize]

theorem same_size {ps qs : List Accounting.Packet} (hs : sizes ps = sizes qs) :
    ps.length = qs.length := by
  simpa only [sizes, List.length_map] using congrArg List.length hs

theorem same_packet {ps qs : List Accounting.Packet} (hs : sizes ps = sizes qs) (i : Nat) :
    (ps.getD i []).map List.length = (qs.getD i []).map List.length := by
  induction ps generalizing qs i with
  | nil =>
    have : qs = [] := List.eq_nil_of_length_eq_zero (same_size hs).symm
    subst qs
    rfl
  | cons p ps ih =>
    cases qs with
    | nil => simp [sizes] at hs
    | cons q qs =>
      change (p.map List.length :: sizes ps) = (q.map List.length :: sizes qs) at hs
      obtain ⟨hp, ht⟩ := List.cons.inj hs
      cases i with
      | zero => exact hp
      | succ i => exact ih ht i

theorem sized {ps qs : List Accounting.Packet} {J : Nat} (hs : sizes ps = sizes qs)
    (hq : ∀ q ∈ qs, q.length = J) :
    ∀ p ∈ ps, p.length = J := by
  intro p hp
  have he : p.map List.length ∈ sizes qs := hs ▸ (List.mem_map_of_mem hp)
  obtain ⟨q, hq', heq⟩ := List.mem_map.mp he
  have hlen := congrArg List.length (show q.map List.length = p.map List.length from heq)
  rw [List.length_map, List.length_map] at hlen
  exact hlen.symm.trans (hq _ hq')

theorem endpoint_equiv {ps : List Accounting.Packet} {w : Wiring} (hs : sizes ps = sizes w.shared)
    (ref : StreamRef) :
    (({ w with shared := ps } : Wiring).packet ref).map List.length =
      (w.packet ref).map List.length := by
  cases ref with
  | shared i => exact same_packet hs i
  | external => rfl

theorem same_shape {ps : List Accounting.Packet} {w : Wiring} (hs : sizes ps = sizes w.shared)
    (g : Group) :
    (({ w with shared := ps } : Wiring).inputs g).map shape = (w.inputs g).map shape := by
  rw [Wiring.inputs, Wiring.inputs, List.map_map, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, Wiring.input, shape, endpoint_equiv hs]

theorem valid {ps : List Accounting.Packet} {w : Wiring} {f : Format}
    (hs : sizes ps = sizes w.shared) (hw : w.Valid f) :
    ({ w with shared := ps } : Wiring).Valid f := by
  refine ⟨hw.externalCount, sized hs hw.sharedPacketsSized, hw.externalPacketsSized,
    hw.endpointMasksLow, ?_, ?_⟩
  · intro g hg e he
    have hlen := congrArg List.length (endpoint_equiv hs e.source)
    rw [List.length_map, List.length_map] at hlen
    exact hlen.trans (hw.endpointPacketsSized g hg e he)
  · simpa only [Wiring.requiredIncidence, Wiring.sharedRefs, Wiring.externalRefs,
      Wiring.incidence, same_size hs] using hw.incidenceExact

theorem ready {w : Wiring} {f : Format} {H : Nat} (hw : Ready w f H)
    {z : Bits} (hz : z.length = w.sharedBits f) : Ready (assign w z) f H := by
  rw [Wiring.sharedBits, sharedStreams_eq_flatten _ _ hw.shape, ← total_length] at hz
  have hs := (receive_exact _ _ hz).1
  refine ⟨valid hs hw.shape, ?_, ?_⟩
  · intro g hg
    unfold assign group
    rw [same_shape hs]
    exact hw.fields g hg
  · intro g hg i hi
    unfold widthAt assign
    rw [same_shape hs]
    exact hw.single g hg i hi

theorem assigned_bits {w : Wiring} {f : Format} (hw : w.Valid f)
    {z : Bits} (hz : z.length = w.sharedBits f) :
    (assign w z).sharedStreams f = z := by
  rw [Wiring.sharedBits, sharedStreams_eq_flatten _ _ hw, ← total_length] at hz
  have hs := receive_exact _ _ hz
  rw [assign, sharedStreams_eq_flatten _ _ (valid hs.1 hw)]
  exact hs.2

end SuperlinearMcsp.SharedTape
