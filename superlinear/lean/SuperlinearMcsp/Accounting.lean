/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Fragments

/-!
# Global accounting for shared and external streams

Each endpoint names one source packet and a low XOR mask. The generated stream
input stores the packet literally; its mask affects the endpoint's view only.
-/

set_option autoImplicit false

namespace SuperlinearMcsp.Accounting

open Bisection Control Streams WordRead XorInterval

abbrev Packet := List Bits

inductive StreamRef where
  | shared (index : Nat)
  | external (index : Nat)
  deriving Repr, DecidableEq

structure Endpoint where
  source : StreamRef
  mask : Nat
  deriving Repr, DecidableEq

structure Group where
  endpoints : List Endpoint
  short : Bits
  deriving Repr, DecidableEq

structure Wiring where
  shared : List Packet
  external : List Packet
  groups : List Group

def Wiring.packet (w : Wiring) : StreamRef → Packet
  | .shared index => w.shared.getD index []
  | .external index => w.external.getD index []

/-- A source packet is stored in the same canonical field order at both endpoints. -/
def Wiring.input (w : Wiring) (endpoint : Endpoint) : Streams.Input :=
  ⟨endpoint.mask, w.packet endpoint.source⟩

/-- These are the concrete `Streams.Input`s supplied to the fragment machinery. -/
def Wiring.inputs (w : Wiring) (group : Group) : List Streams.Input :=
  group.endpoints.map w.input

def packetStream (positions : Nat) (packet : Packet) : Bits :=
  fieldStream (fun index ↦ packet.getD index []) positions

def packetStreamLength (positions : Nat) (packet : Packet) : Nat :=
  (packetStream positions packet).length

def Wiring.sharedStreams (w : Wiring) (f : Format) : Bits :=
  (w.shared.map (packetStream f.positions)).flatten

def Wiring.externalStreams (w : Wiring) (f : Format) : Bits :=
  (w.external.map (packetStream f.positions)).flatten

def Wiring.sharedBits (w : Wiring) (f : Format) : Nat :=
  (w.sharedStreams f).length

def Wiring.externalBits (w : Wiring) (f : Format) : Nat :=
  (w.externalStreams f).length

def Wiring.incidence (w : Wiring) : List StreamRef :=
  (w.groups.flatMap (fun group ↦ group.endpoints)).map Endpoint.source

def Wiring.sharedRefs (w : Wiring) : List StreamRef :=
  (List.range' 0 w.shared.length).map StreamRef.shared

def Wiring.externalRefs (w : Wiring) : List StreamRef :=
  (List.range' 0 w.external.length).map StreamRef.external

/-- Shared source IDs appear twice, while each external packet's ID appears once. -/
def Wiring.requiredIncidence (w : Wiring) : List StreamRef :=
  w.sharedRefs ++ w.sharedRefs ++ w.externalRefs

def Wiring.sourceBits (w : Wiring) (f : Format) (source : StreamRef) : Nat :=
  packetStreamLength f.positions (w.packet source)

def Wiring.endpointBits (w : Wiring) (f : Format) (endpoint : Endpoint) : Nat :=
  w.sourceBits f endpoint.source

def Wiring.groupMass (w : Wiring) (f : Format) (group : Group) : Nat :=
  intervalMass (positionWidth ((w.inputs group).map Streams.shape)) 0 f.j

def Wiring.totalMass (w : Wiring) (f : Format) : Nat :=
  (w.groups.map (w.groupMass f)).sum

structure Wiring.Valid (w : Wiring) (f : Format) : Prop where
  externalCount : w.external.length = w.groups.length
  sharedPacketsSized : ∀ packet ∈ w.shared, packet.length = f.positions
  externalPacketsSized : ∀ packet ∈ w.external, packet.length = f.positions
  endpointMasksLow : ∀ group ∈ w.groups, ∀ endpoint ∈ group.endpoints,
    endpoint.mask < f.positions
  endpointPacketsSized : ∀ group ∈ w.groups, ∀ endpoint ∈ group.endpoints,
    (w.packet endpoint.source).length = f.positions
  incidenceExact : List.Perm w.incidence w.requiredIncidence

private theorem range_getD {α : Type} (values : List α) (fallback : α) :
    (List.range' 0 values.length).map (fun index ↦ values.getD index fallback) = values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      rw [List.length_cons, List.range'_succ]
      simp only [List.map_cons, List.getD_cons_zero, Nat.zero_add]
      rw [List.range'_succ_left, List.map_map]
      simp only [Function.comp_def, List.getD_cons_succ]
      exact congrArg (fun tail ↦ value :: tail) ih

theorem packetStream_eq_flatten {positions : Nat} {packet : Packet}
    (hsize : packet.length = positions) : packetStream positions packet = packet.flatten := by
  unfold packetStream fieldStream
  rw [streamFrom_eq_range_flatMap, ← hsize]
  change ((List.range' 0 packet.length).map (fun i ↦ packet.getD i [])).flatten = packet.flatten
  rw [range_getD]

theorem sharedStreams_eq_flatten (w : Wiring) (f : Format) (valid : w.Valid f) :
    w.sharedStreams f = w.shared.flatten.flatten := by
  calc
    w.sharedStreams f = (w.shared.map List.flatten).flatten := by
      apply congrArg List.flatten
      apply List.map_congr_left
      intro packet hpacket
      exact packetStream_eq_flatten (valid.sharedPacketsSized packet hpacket)
    _ = w.shared.flatten.flatten := List.flatten_flatten.symm

theorem externalStreams_eq_flatten (w : Wiring) (f : Format) (valid : w.Valid f) :
    w.externalStreams f = w.external.flatten.flatten := by
  calc
    w.externalStreams f = (w.external.map List.flatten).flatten := by
      apply congrArg List.flatten
      apply List.map_congr_left
      intro packet hpacket
      exact packetStream_eq_flatten (valid.externalPacketsSized packet hpacket)
    _ = w.external.flatten.flatten := List.flatten_flatten.symm

theorem input_fields (w : Wiring) (endpoint : Endpoint) :
    (w.input endpoint).fields = w.packet endpoint.source := rfl

theorem input_stream (w : Wiring) (f : Format) (endpoint : Endpoint) :
    Streams.stream f (w.input endpoint) = packetStream f.positions (w.packet endpoint.source) := rfl

theorem inputs_fields_sized (w : Wiring) (f : Format) (group : Group)
    (valid : w.Valid f) (hgroup : group ∈ w.groups) :
    ∀ input ∈ w.inputs group, input.fields.length = f.positions := by
  intro input hinput
  obtain ⟨endpoint, hendpoint, rfl⟩ := List.mem_map.1 hinput
  exact valid.endpointPacketsSized group hgroup endpoint hendpoint

theorem inputs_masks_low (w : Wiring) (f : Format) (group : Group)
    (valid : w.Valid f) (hgroup : group ∈ w.groups) :
    ∀ input ∈ w.inputs group, input.mask < f.positions := by
  intro input hinput
  obtain ⟨endpoint, hendpoint, rfl⟩ := List.mem_map.1 hinput
  exact valid.endpointMasksLow group hgroup endpoint hendpoint

theorem same_source_stream (w : Wiring) (f : Format) (left right : Endpoint)
    (hsame : left.source = right.source) :
    Streams.stream f (w.input left) = Streams.stream f (w.input right) := by
  rw [input_stream, input_stream, hsame]

private theorem endpoint_locate_length (w : Wiring) (f : Format) (endpoint : Endpoint)
    (hmask : endpoint.mask < f.positions) :
    (Streams.locate ⟨0, f.j⟩ (Streams.shape (w.input endpoint))).len =
      w.endpointBits f endpoint := by
  let input := w.input endpoint
  let port := Streams.shape input
  have haligned : (0 : Nat) % 2 ^ f.j = 0 := by simp
  have hmaskBits : endpoint.mask < 2 ^ f.j := by
    simpa [Format.positions] using hmask
  have htargetBase : ((0 ^^^ endpoint.mask) / 2 ^ f.j) * 2 ^ f.j = 0 := by
    rw [Nat.zero_xor, Nat.div_eq_of_lt hmaskBits]
    simp
  have hperm := xor_dyadic_range_perm 0 f.j endpoint.mask haligned
  have hwidthPerm := (hperm.map (Streams.width port)).sum_nat
  rw [List.map_map, htargetBase] at hwidthPerm
  have hstreamLength : widthSum (Streams.width port) 0 f.positions =
      (Streams.stream f input).length := by
    calc
      widthSum (Streams.width port) 0 f.positions =
          widthSum (XorInterval.fieldWidth (Streams.field input)) 0 f.positions := by
            congr 1
            funext i
            exact congrFun (Streams.shape_width input) i
      _ = (Streams.stream f input).length := by
        change widthSum (XorInterval.fieldWidth (Streams.field input)) 0 f.positions =
          (streamFrom (Streams.field input) 0 f.positions).length
        exact (streamFrom_length (Streams.field input) 0 f.positions).symm
  calc
    (Streams.locate ⟨0, f.j⟩ port).len =
        ((List.range' 0 f.positions).map
          (fun i ↦ Streams.width port (i ^^^ port.mask))).sum := by
            simpa [port, Streams.indices, Format.positions] using
              Streams.locate_length haligned port
    _ = ((List.range' 0 f.positions).map
        (fun i ↦ Streams.width port (i ^^^ endpoint.mask))).sum := by
          simp [port, input, Wiring.input, Streams.shape]
    _ = ((List.range' 0 f.positions).map (Streams.width port)).sum := hwidthPerm
    _ = widthSum (Streams.width port) 0 f.positions :=
      (Streams.widthSum_eq (Streams.width port) 0 f.positions).symm
    _ = (Streams.stream f input).length := hstreamLength
    _ = w.endpointBits f endpoint := rfl

theorem groupMass_eq_endpointBits (w : Wiring) (f : Format) (group : Group)
    (hmasks : ∀ endpoint ∈ group.endpoints, endpoint.mask < f.positions) :
    w.groupMass f group = (group.endpoints.map (w.endpointBits f)).sum := by
  let interval : Interval := ⟨0, f.j⟩
  have haligned : interval.start % 2 ^ interval.logSize = 0 := by simp [interval]
  have hlocations := Streams.sum_locations haligned ((w.inputs group).map Streams.shape)
  have hmap : (((w.inputs group).map Streams.shape).map (Streams.locate interval)).map
      Span.len = group.endpoints.map (w.endpointBits f) := by
    simp only [Wiring.inputs, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro endpoint hendpoint
    exact endpoint_locate_length w f endpoint (hmasks endpoint hendpoint)
  calc
    w.groupMass f group =
        ((((w.inputs group).map Streams.shape).map (Streams.locate interval)).map
          Span.len).sum := by
      simpa [Wiring.groupMass, interval] using hlocations.symm
    _ = (group.endpoints.map (w.endpointBits f)).sum := congrArg List.sum hmap

private theorem sum_groupMass_eq_incidenceBits (groups : List Group)
    (groupMass : Group → Nat) (endpointBits : Endpoint → Nat)
    (hgroup : ∀ group ∈ groups, groupMass group = (group.endpoints.map endpointBits).sum) :
    (groups.map groupMass).sum =
      ((groups.flatMap (fun group ↦ group.endpoints)).map endpointBits).sum := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
      have hhead := hgroup group (by simp)
      have htail : ∀ tail ∈ groups, groupMass tail = (tail.endpoints.map endpointBits).sum := by
        intro tail htail
        exact hgroup tail (List.mem_cons_of_mem _ htail)
      have hrest := ih htail
      calc
        ((group :: groups).map groupMass).sum =
            groupMass group + (groups.map groupMass).sum := by rfl
        _ = (group.endpoints.map endpointBits).sum + (groups.map groupMass).sum := by
              rw [hhead]
        _ = (group.endpoints.map endpointBits).sum +
              ((groups.flatMap (fun tail ↦ tail.endpoints)).map endpointBits).sum := by
                rw [hrest]
        _ = (((group :: groups).flatMap (fun tail ↦ tail.endpoints)).map endpointBits).sum := by
              simp only [List.flatMap_cons, List.map_append, List.sum_append]

theorem totalMass_eq_incidenceBits (w : Wiring) (f : Format) (valid : w.Valid f) :
    w.totalMass f = (w.incidence.map (w.sourceBits f)).sum := by
  have hgroups : (w.groups.map (w.groupMass f)).sum =
      ((w.groups.flatMap (fun group ↦ group.endpoints)).map (w.endpointBits f)).sum :=
    sum_groupMass_eq_incidenceBits w.groups (w.groupMass f) (w.endpointBits f)
      (fun group hgroup ↦ groupMass_eq_endpointBits w f group
        (fun endpoint hendpoint ↦ valid.endpointMasksLow group hgroup endpoint hendpoint))
  have hincidence :
      ((w.groups.flatMap (fun group ↦ group.endpoints)).map (w.endpointBits f)).sum =
        (w.incidence.map (w.sourceBits f)).sum := by
    congr 1
    change (w.groups.flatMap (fun group ↦ group.endpoints)).map
        (fun endpoint ↦ w.sourceBits f endpoint.source) = _
    rw [Wiring.incidence, List.map_map]
    rfl
  calc
    w.totalMass f = (w.groups.map (w.groupMass f)).sum := rfl
    _ = ((w.groups.flatMap (fun group ↦ group.endpoints)).map (w.endpointBits f)).sum := hgroups
    _ = (w.incidence.map (w.sourceBits f)).sum := hincidence

private theorem sharedRefsBits (w : Wiring) (f : Format) :
    (w.sharedRefs.map (w.sourceBits f)).sum = w.sharedBits f := by
  have hrefs : w.sharedRefs.map (w.sourceBits f) =
      w.shared.map (fun packet ↦ packetStreamLength f.positions packet) := by
    simp only [Wiring.sharedRefs, List.map_map, Function.comp_def, Wiring.sourceBits,
      Wiring.packet]
    calc
      (List.range' 0 w.shared.length).map
          (fun i ↦ packetStreamLength f.positions (w.shared.getD i [])) =
          List.map (packetStreamLength f.positions)
            ((List.range' 0 w.shared.length).map (fun i ↦ w.shared.getD i [])) := by
              simp only [List.map_map, Function.comp_def]
      _ = w.shared.map (packetStreamLength f.positions) :=
        congrArg (List.map (packetStreamLength f.positions)) (range_getD w.shared [])
  calc
    (w.sharedRefs.map (w.sourceBits f)).sum =
        (w.shared.map (fun packet ↦ packetStreamLength f.positions packet)).sum :=
          congrArg List.sum hrefs
    _ = w.sharedBits f := by
      simp [Wiring.sharedBits, Wiring.sharedStreams, packetStreamLength, List.length_flatten,
        List.map_map, Function.comp_def]

private theorem externalRefsBits (w : Wiring) (f : Format) :
    (w.externalRefs.map (w.sourceBits f)).sum = w.externalBits f := by
  have hrefs : w.externalRefs.map (w.sourceBits f) =
      w.external.map (fun packet ↦ packetStreamLength f.positions packet) := by
    simp only [Wiring.externalRefs, List.map_map, Function.comp_def, Wiring.sourceBits,
      Wiring.packet]
    calc
      (List.range' 0 w.external.length).map
          (fun i ↦ packetStreamLength f.positions (w.external.getD i [])) =
          List.map (packetStreamLength f.positions)
            ((List.range' 0 w.external.length).map (fun i ↦ w.external.getD i [])) := by
              simp only [List.map_map, Function.comp_def]
      _ = w.external.map (packetStreamLength f.positions) :=
        congrArg (List.map (packetStreamLength f.positions)) (range_getD w.external [])
  calc
    (w.externalRefs.map (w.sourceBits f)).sum =
        (w.external.map (fun packet ↦ packetStreamLength f.positions packet)).sum :=
          congrArg List.sum hrefs
    _ = w.externalBits f := by
      simp [Wiring.externalBits, Wiring.externalStreams, packetStreamLength, List.length_flatten,
        List.map_map, Function.comp_def]

theorem totalMass_eq_two_shared_add_external (w : Wiring) (f : Format) (valid : w.Valid f) :
    w.totalMass f = 2 * w.sharedBits f + w.externalBits f := by
  have hincidence := totalMass_eq_incidenceBits w f valid
  have hperm := (valid.incidenceExact.map (w.sourceBits f)).sum_nat
  have hrequired : (w.requiredIncidence.map (w.sourceBits f)).sum =
      (w.sharedRefs.map (w.sourceBits f)).sum +
        (w.sharedRefs.map (w.sourceBits f)).sum +
        (w.externalRefs.map (w.sourceBits f)).sum := by
    simp [Wiring.requiredIncidence, List.map_append, List.sum_append]
    omega
  calc
    w.totalMass f = (w.incidence.map (w.sourceBits f)).sum := hincidence
    _ = (w.requiredIncidence.map (w.sourceBits f)).sum := hperm
    _ = (w.sharedRefs.map (w.sourceBits f)).sum +
          (w.sharedRefs.map (w.sourceBits f)).sum +
          (w.externalRefs.map (w.sourceBits f)).sum := hrequired
    _ = 2 * w.sharedBits f + w.externalBits f := by
      rw [sharedRefsBits, externalRefsBits]
      omega
