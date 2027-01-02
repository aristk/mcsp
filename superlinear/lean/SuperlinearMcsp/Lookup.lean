/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Fragments
import SuperlinearMcsp.SpanWord
import SuperlinearMcsp.Parity

/-!
# One table for offsets and terminal products

The table depends on the layout of an address and on a local interpreter. The
interpreter only sees the short data, the within-group position, its incident
fields and its private assignment. Neither the absolute source pointers nor the
contents of the external input are additional arguments to the table.
-/

namespace SuperlinearMcsp.Evaluator

open Control Bisection WordRead Packet Streams

/-- The interpreter for the local factor K in the compression formula. -/
structure Rule where
  privateWidth : Bits → Nat → Nat
  test : Bits → Nat → List Bits → Bits → Bool

def factor (rule : Rule) (short : Bits) (i : Nat) (fields : List Bits) : Bool :=
  Parity.sumBits (rule.privateWidth short i) (rule.test short i fields)

/-- A direct evaluation used as the specification. -/
def localValue (rule : Rule) (short : Bits) (xs : List Input) (i : Nat) :=
  factor rule short i (xs.map (view i))

def group (short : Bits) (xs : List Input) : Group := ⟨xs.map shape, short⟩

def makeHeader (g : Group) (I : Interval) (product : Bool) : Header :=
  ⟨product, I.start, I.logSize, g⟩

/-- The only operations on the cache and payload are shifts and bitwise OR. -/
def address (f : Format) (H cached : Nat) (I : Interval) (product : Bool) (payload : Nat) :=
  (payload <<< controlWidth H) |||
    ((cached <<< (1 + f.b + f.b)) |||
      ((I.logSize <<< (1 + f.b)) ||| ((I.start <<< 1) ||| product.toNat)))

/-- An empty tail, even one containing zero-length fields, has zero payload. -/
def query (f : Format) (H : Nat) (table : List Nat) (cached : Nat) (I : Interval)
    (product : Bool) (payload : Nat) : Nat :=
  table.getD (address f H cached I product payload) 0

def askSpans (f : Format) (H : Nat) (table : List Nat) (cached : Nat) (I : Interval) :=
  offsets f (query f H table cached I false 0)

def askProduct (f : Format) (H k : Nat) (table : List Nat) (cached : Nat)
    (sources : List Bits) (I : Interval) (ss : List Span) :=
  query f H table cached I true (assemble k ss sources) == 1

/-- A terminal answer may depend on the cached data, the interval and the
restored incident fields inside it. -/
abbrev Operation := Bits → Interval → (Nat → List Bits) → Nat

def Local (op : Operation) := ∀ (short : Bits) (I : Interval) (a b : Nat → List Bits),
  (∀ i ∈ indices I, a i = b i) → op short I a = op short I b

/-- Operations below take place when the table is prepared, without a time bound.
Guard the interval coordinates before constructing the range. -/
def reply (op : Operation) (f : Format) (H : Nat) (key : Bits) : Nat :=
  let r := parseHeader f key
  if r.level ≤ f.j ∧ r.start < f.positions then
    let I : Interval := ⟨r.start, r.level⟩
    let ss := r.group.ports.map (locate I)
    if r.product then
      let parts := unpack (ss.map Span.len) (key.drop (controlWidth H))
      op r.group.short I (fun i ↦ List.zipWith (restore I i) r.group.ports parts)
    else encode (encodeSpans f ss)
  else 0

def boolean (rule : Rule) : Operation := fun short I atPort ↦
  ((indices I).all fun i ↦ factor rule short i (atPort i)).toNat

def answer (rule : Rule) := reply (boolean rule)

def table (rule : Rule) (f : Format) (H : Nat) : List Nat :=
  compile H (answer rule f H)

theorem table_length (rule : Rule) (f : Format) (H : Nat) :
    (table rule f H).length = 2 ^ (H / 2) := compile_length ..

theorem unpack_length (widths : List Nat) (xs : Bits) :
    (unpack widths xs).length = widths.length := by
  induction widths generalizing xs with
  | nil => rfl
  | cons w ws ih => simp [unpack, ih]

/-- Every table entry fits, including entries at unused addresses. -/
theorem reply_bound (op : Operation) (f : Format) (H : Nat) (key : Bits) {b : Nat}
    (hbits : replyBits f ≤ b) (hop : ∀ s I a, op s I a < 2 ^ b) :
    reply op f H key < 2 ^ b := by
  have hc : (parseHeader f key).group.ports.length = f.d := by
    simp only [parseHeader, parseCache, List.length_map, unpack_length, List.length_replicate]
  have hb (I : Interval) :
      encode (encodeSpans f ((parseHeader f key).group.ports.map (locate I))) <
        2 ^ b := by
    have hl := reply_length (f := f) (spans := (parseHeader f key).group.ports.map (locate I))
      (by rw [List.length_map, hc])
    have he := encode_lt (encodeSpans f ((parseHeader f key).group.ports.map (locate I)))
    rw [hl] at he
    exact Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hbits)
  unfold reply
  dsimp only
  split
  · split
    · exact hop _ _ _
    · exact hb _
  · exact Nat.two_pow_pos _

theorem answer_bound (rule : Rule) (f : Format) (H : Nat) (key : Bits) :
    answer rule f H key < 2 ^ (replyBits f + 1) := by
  apply reply_bound _ _ _ _ (Nat.le_succ _)
  intro s I a
  unfold boolean
  have hp := Nat.two_pow_pos (replyBits f)
  rw [Nat.pow_succ]
  exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega)

structure Fits (f : Format) (H : Nat) : Prop where
  coordinates : f.j ≤ f.b
  header : f.headerBits ≤ controlWidth H

variable {f : Format} {H k : Nat} {I : Interval} {g : Group} {short : Bits} {xs : List Input}

theorem contained (hi : Within f I) :
    I.logSize ≤ f.j ∧ I.start < f.positions := by
  have hs := hi.stop
  have hp := Nat.two_pow_pos I.logSize
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_, by omega⟩
  exact Nat.le_trans (Nat.le_add_left _ _) hs

theorem valid_header (hf : Fits f H) (hi : Within f I) (hg : g.Valid f) (op : Bool) :
    (makeHeader g I op).Valid f := by
  obtain ⟨hl, hs⟩ := contained hi
  exact ⟨Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hf.coordinates),
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans hl hf.coordinates)), hg⟩

theorem control_fits (hf : Fits f H) (hi : Within f I) (hg : g.Valid f) (op : Bool) :
    (header f (makeHeader g I op)).length ≤ controlWidth H := by
  rw [header_length (valid_header hf hi hg op)]
  exact hf.header

theorem tag_word {r : Header} (hr : r.Valid f) :
    encode (tag f r) =
      (r.level <<< (1 + f.b)) ||| ((r.start <<< 1) ||| r.product.toNat) := by
  rw [tag, encode_append, encode_append, List.length_append, List.length_singleton,
    digits_length, encode_digits hr.startFits, encode_digits hr.levelFits]
  simp [encode]

theorem address_eq (hf : Fits f H) (hi : Within f I) (hg : g.Valid f)
    (op : Bool) (fs : List Bits) :
    address f H (encode (cache f g)) I op (encode fs.flatten) =
      encode (request H (header f (makeHeader g I op)) fs) := by
  rw [request_word fs (control_fits hf hi hg op), reuse_cache,
    tag_word (valid_header hf hi hg op)]
  rfl

theorem address_bound (hf : Fits f H) (hi : Within f I) (hg : g.Valid f)
    (op : Bool) (fs : List Bits) (hp : fs.flatten.length ≤ H / 4) :
    address f H (encode (cache f g)) I op (encode fs.flatten) < 2 ^ (H / 2) := by
  rw [address_eq hf hi hg op fs]
  have he := encode_lt (request H (header f (makeHeader g I op)) fs)
  rw [request_length (control_fits hf hi hg op) hp] at he
  exact he

theorem query_eq (fn : Operation) (hf : Fits f H) (hi : Within f I) (hg : g.Valid f)
    (op : Bool) (fs : List Bits) (hp : fs.flatten.length ≤ H / 4) :
    query f H (compile H (reply fn f H)) (encode (cache f g)) I op (encode fs.flatten) =
      reply fn f H (request H (header f (makeHeader g I op)) fs) := by
  rw [query, address_eq hf hi hg, List.getD_eq_getElem?_getD,
    lookup (request_length (control_fits hf hi hg op) hp), Option.getD_some]

theorem askSpans_reply (fn : Operation) (hf : Fits f H) (hi : Within f I) (hg : g.Valid f) :
    askSpans f H (compile H (reply fn f H)) (encode (cache f g)) I = g.ports.map (locate I) := by
  have hq := query_eq fn hf hi hg false [] (Nat.zero_le _)
  rw [reply, parse_request (valid_header hf hi hg false)] at hq
  simp only [makeHeader, ite_eq_left (contained hi), Bool.false_eq_true, ite_false] at hq
  unfold askSpans
  exact (congrArg (offsets f) hq).trans (offsets_correct hi hg)

theorem askSpans_correct (rule : Rule) (hf : Fits f H) (hi : Within f I) (hg : g.Valid f) :
    askSpans f H (table rule f H) (encode (cache f g)) I = g.ports.map (locate I) :=
  askSpans_reply (boolean rule) hf hi hg

theorem all_congr_mem {α : Type} {p q : α → Bool} {as : List α}
    (h : ∀ a ∈ as, p a = q a) : as.all p = as.all q := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun hp a ha ↦ (h a ha).symm.trans (hp a ha),
    fun hq a ha ↦ (h a ha).trans (hq a ha)⟩

theorem terminal_reply (fn : Operation) (hl : Local fn) (hf : Fits f H) (hi : Within f I)
    (hg : (group short xs).Valid f) (hw : H / 4 ≤ wordWidth k)
    (hp : intervalMass (positionWidth (xs.map shape)) I.start I.logSize ≤ H / 4) :
    query f H (compile H (reply fn f H)) (encode (cache f (group short xs))) I true
      (assemble k ((xs.map shape).map (locate I)) (xs.map (stream f))) =
      fn short I (fun i ↦ xs.map (view i)) := by
  have hfit : (xs.map (fragment I)).flatten.length ≤ H / 4 :=
    (payload_length hi.aligned xs).symm ▸ hp
  have hq := query_eq fn hf hi hg true (xs.map (fragment I)) hfit
  rw [reply, parse_request (valid_header hf hi hg true)] at hq
  simp only [makeHeader, ite_eq_left (contained hi), ite_true] at hq
  have ht := recover_payload (xs.map (fragment I)) (control_fits hf hi hg true)
  rw [fragment_lengths] at ht
  change unpack ((((group short xs).ports).map (locate I)).map Span.len) _ = _ at ht
  erw [ht] at hq
  rw [assemble_correct hi hg.ports (Nat.le_trans hfit hw), hq]
  apply hl
  intro i him
  exact restore_fields hi.aligned him xs

theorem boolean_local (rule : Rule) : Local (boolean rule) := by
  intro s I a b hab
  unfold boolean
  apply congrArg Bool.toNat
  apply all_congr_mem
  intro i him
  rw [hab i him]

/-- Terminal query on a cached group. All widths, including empty fields,
are decoded from the first query. Private sums occur inside the table. -/
theorem askProduct_correct (rule : Rule) (hf : Fits f H) (hi : Within f I)
    (hg : (group short xs).Valid f) (hw : H / 4 ≤ wordWidth k)
    (hp : intervalMass (positionWidth (xs.map shape)) I.start I.logSize ≤ H / 4) :
    askProduct f H k (table rule f H) (encode (cache f (group short xs)))
      (xs.map (stream f)) I ((xs.map shape).map (locate I)) =
      (indices I).all (localValue rule short xs) := by
  unfold askProduct table answer
  rw [terminal_reply _ (boolean_local rule) hf hi hg hw hp,
    Bool.eq_iff_iff, beq_iff_eq, boolean, Bool.toNat_eq_one]
  rfl

end SuperlinearMcsp.Evaluator
