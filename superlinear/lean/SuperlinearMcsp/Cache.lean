/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShortData

/-!
# Constructing the ancestor cache with word operations

The graph-dependent plan stores a word address prefix, a group-index XOR
mask and a packed rule with a low mask for each node. A source contributes
one memory read, even when its column has many entries. The cached result
contains neither the address prefix nor the high mask.
-/

namespace SuperlinearMcsp.Cache

open WordRead Packet Dependencies ShortData

structure Addressing where
  vertexBits : Nat
  groupBits : Nat

def push (high low b : Nat) := (high <<< b) ||| low

theorem push_low {low b : Nat} (high : Nat) (hl : low < 2 ^ b) :
    push high low b &&& wordMask b = low := by
  rw [push, wordMask, Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftLeft_add_eq_or_of_lt hl,
    Nat.shiftLeft_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

theorem push_high {low b : Nat} (high : Nat) (hl : low < 2 ^ b) :
    push high low b >>> b = high := by
  rw [push, Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq,
    Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl,
    Nat.zero_add]

def cell (a : Layout) (mem : Memory) (stage vertex t : Nat) :=
  encode ((List.range' (t * a.J) a.J).map (mem stage vertex)).flatten

/-- This is the specification of the data stored in the packed RAM array. -/
def ram (addr : Addressing) (a : Layout) (mem : Memory) (pointer : Nat) :=
  let source := pointer >>> addr.groupBits
  cell a mem (source >>> addr.vertexBits) (source &&& wordMask addr.vertexBits)
    (pointer &&& wordMask addr.groupBits)

structure Entry where
  base : Nat
  highMask : Nat
  localWord : Nat

/-- Fixed data prepared from the dependency tree. -/
def plan (addr : Addressing) (a : Layout) (rules : Node → Bits) (n : Node) : Entry :=
  ⟨push n.stage n.ref.vertex addr.vertexBits, n.ref.mask >>> a.j,
    push (encode (rules n)) (n.ref.mask &&& wordMask a.j) a.j⟩

def pointer (addr : Addressing) (t : Nat) (e : Entry) :=
  push e.base (t ^^^ e.highMask) addr.groupBits

def fetch (addr : Addressing) (a : Layout) (data : Nat → Nat) (t : Nat) (e : Entry) :=
  push (data (pointer addr t e)) e.localWord (a.j + a.ruleBits)

def pack (addr : Addressing) (a : Layout) (data : Nat → Nat) (t : Nat) : List Entry → Nat
  | [] => 0
  | e :: es => push (pack addr a data t es) (fetch addr a data t e) a.stride

structure Addressed (addr : Addressing) (a : Layout) (n : Node) : Prop where
  vertex : n.ref.vertex < 2 ^ addr.vertexBits
  shift : n.ref.mask / a.J < 2 ^ addr.groupBits

variable {a : Layout} {addr : Addressing} {t : Nat} {n : Node}
  {mem : Memory} {rules : Node → Bits}

theorem cell_length (hv : Valid a rules mem) (stage vertex t : Nat) :
    cell a mem stage vertex t < 2 ^ (a.J * a.valueBits) := by
  have he := encode_lt ((List.range' (t * a.J) a.J).map (mem stage vertex)).flatten
  rw [Control.rows_length List.length_range' (fun i _ ↦ hv.values stage vertex i)] at he
  exact he

theorem read_column (rules : Node → Bits) (mem : Memory) (ht : t < 2 ^ addr.groupBits)
    (hn : Addressed addr a n) :
    ram addr a mem (pointer addr t (plan addr a rules n)) =
      encode (column a t mem n).flatten := by
  have hx := Nat.xor_lt_two_pow ht hn.shift
  unfold Layout.J at hx
  simp only [ram, pointer, plan, Nat.shiftRight_eq_div_pow n.ref.mask a.j]
  rw [push_high _ hx, push_high _ hn.vertex, push_low _ hn.vertex, push_low _ hx]
  rfl

theorem fetch_row (hv : Valid a rules mem) (ht : t < 2 ^ addr.groupBits)
    (hn : Addressed addr a n) :
    fetch addr a (ram addr a mem) t (plan addr a rules n) = encode (row a t rules mem n) := by
  have hlow : n.ref.mask % a.J < 2 ^ a.j := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [fetch, read_column rules mem ht hn, row, encode_append, encode_append,
    List.length_append, digits_length, hv.rules, encode_digits hlow]
  simp only [plan, push, wordMask, Nat.and_two_pow_sub_one_eq_mod, Layout.J]

theorem pack_rows (hv : Valid a rules mem) (ht : t < 2 ^ addr.groupBits)
    {nodes : List Node} (hn : ∀ n ∈ nodes, Addressed addr a n) (cap : Nat) :
    pack addr a (ram addr a mem) t (nodes.map (plan addr a rules)) =
      encode (gather cap a t rules mem nodes) := by
  rw [gather, encode_pad]
  induction nodes with
  | nil => rfl
  | cons n nodes ih =>
    rw [List.map_cons, pack, fetch_row hv ht (hn n List.mem_cons_self),
      ih (fun x hx ↦ hn x (List.mem_cons_of_mem _ hx)), List.map_cons,
      List.flatten_cons, encode_append, row_length hv]
    rfl

/-- The run-time reads are precisely the prescribed list, including repeats. -/
theorem pack_congr {data data' : Nat → Nat} {es : List Entry}
    (h : ∀ e ∈ es, data (pointer addr t e) = data' (pointer addr t e)) :
    pack addr a data t es = pack addr a data' t es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [pack, pack, ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)), fetch, fetch,
      h _ List.mem_cons_self]

theorem pack_bound {b s cap : Nat} {src : Sources} {root : Ref}
    (hv : Valid a rules mem) (ht : t < 2 ^ addr.groupBits)
    (hn : ∀ n, Needs src s root n → Addressed addr a n)
    (branch : ∀ u v, (src u v).length ≤ b) (room : (b + 1) ^ s * a.stride ≤ cap) :
    let es := (expand src s root).map (plan addr a rules)
    es.length ≤ (b + 1) ^ s ∧ pack addr a (ram addr a mem) t es < 2 ^ cap := by
  dsimp only
  constructor
  · rw [List.length_map]
    exact expand_length branch s root
  · rw [pack_rows hv ht (fun n hm ↦ hn n (mem_expand.mp hm)) cap]
    have he := encode_lt (gather cap a t rules mem (expand src s root))
    rw [gather_length hv branch room t root] at he
    exact he

end SuperlinearMcsp.Cache
