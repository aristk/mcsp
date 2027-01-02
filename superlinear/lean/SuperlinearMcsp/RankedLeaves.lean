/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WeightedForest

/-!
# A table of terminal intervals indexed by the group cache and rank
-/

noncomputable section

namespace SuperlinearMcsp.RankedLeaves

open Bisection Control Evaluator Packet Streams Weighted WordRead
open scoped Classical

variable {f : Format} {H k i p : ℕ} {g : Group} {short : Bits} {xs : List Input}

def leaves (f : Format) (H : ℕ) (g : Group) :=
  subdivide (positionWidth g.ports) H 0 f.j

theorem count (f : Format) (H : ℕ) (g : Group) :
    (leaves f H g).length = splitCount (positionWidth g.ports) H 0 f.j + 1 :=
  leaf_count_eq_split_count ..

theorem nonempty (f : Format) (H : ℕ) (g : Group) : 0 < (leaves f H g).length := by
  rw [count]
  exact Nat.succ_pos _

theorem bound (f : Format) (H : ℕ) (g : Group) :
    (leaves f H g).length ≤ f.positions := by
  suffices ∀ r start, (subdivide (positionWidth g.ports) H start r).length ≤ 2 ^ r from
    this f.j 0
  intro r
  induction r with
  | zero => intro start; simp [subdivide]
  | succ r ih =>
    intro start
    rw [subdivide]
    split
    · rw [List.length_append,pow_succ,mul_two]
      exact Nat.add_le_add (ih _) (ih _)
    · exact Nat.two_pow_pos _

def atRank (f : Format) (H : ℕ) (g : Group) (i : ℕ) : Interval :=
  (leaves f H g).getD i ⟨0,0⟩

theorem atRank_eq (hi : i < (leaves f H g).length) :
    atRank f H g i = (leaves f H g)[i] := by
  rw [atRank,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

theorem within (hi : i < (leaves f H g).length) : Within f (atRank f H g i) := by
  rw [atRank_eq hi]
  have hm := List.getElem_mem hi
  refine ⟨Nat.mod_eq_zero_of_dvd
    (aligned_leaves (positionWidth g.ports) H 0 f.j (dvd_zero _) _ hm),?_⟩
  have ht := (leaf_bounds (positionWidth g.ports) H 0 f.j _ hm).2.1
  rwa [zero_add] at ht

theorem fits (hs : ∀ i, i < f.positions → positionWidth g.ports i ≤ H/4)
    (hi : i < (leaves f H g).length) :
    intervalMass (positionWidth g.ports) (atRank f H g i).start (atRank f H g i).logSize ≤ H/4 := by
  rw [atRank_eq hi]
  have h := terminal_mass_le_on (positionWidth g.ports) H 0 f.j
    (fun p _ hp ↦ by rw [zero_add] at hp; have := hs p hp; omega) _ (List.getElem_mem hi)
  omega

def cached (f : Format) (g : Group) := encode (cache f g)

def recover (f : Format) (x : ℕ) := parseCache f (digits f.cacheBits x)

theorem recover_exact (hg : g.Valid f) : recover f (cached f g) = g := by
  have h := digits_encode (cache f g)
  rw [cache_length hg] at h
  rw [recover,cached,h]
  simpa only [List.append_nil] using parse_cache hg []

theorem cached_lt (hg : g.Valid f) : cached f g < 2 ^ f.cacheBits := by
  have h := encode_lt (cache f g)
  rwa [cache_length hg] at h

def key (f : Format) (x i : ℕ) := i + 2^f.j * x

theorem unpack_key (x : ℕ) (hi : i < f.positions) :
    key f x i / 2^f.j = x ∧ key f x i % 2^f.j = i := by
  change i < 2 ^ f.j at hi
  simp [key,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

theorem key_fits (hf : Fits f H) (hg : g.Valid f) (hi : i < f.positions) :
    2 * key f (cached f g) i + 1 < 2 ^ controlWidth H := by
  have hk : key f (cached f g) i < 2 ^ (f.j + f.cacheBits) := by
    have hc := Nat.mul_le_mul_left (2 ^ f.j) (Nat.succ_le_of_lt (cached_lt hg))
    change i < 2 ^ f.j at hi
    rw [key,pow_add]
    rw [Nat.mul_succ] at hc
    omega
  have hr := hf.header
  have hj := hf.coordinates
  unfold Format.headerBits at hr
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show f.j + f.cacheBits + 1 ≤ controlWidth H by omega)
  rw [pow_succ] at ht
  omega

def entry (f : Format) (H x : ℕ) :=
  let g := recover f (x / 2^f.j)
  let i := x % 2^f.j
  let I := atRank f H g i
  (g.ports.map (locate I), decide (i + 1 = (leaves f H g).length))

theorem offsets (hg : g.Valid f) (hi : i < (leaves f H g).length) :
    entry f H (key f (cached f g) i) =
      (g.ports.map (locate (atRank f H g i)), decide (i+1 = (leaves f H g).length)) := by
  obtain ⟨hx,hr⟩ := unpack_key (cached f g) (hi.trans_le (bound f H g))
  simp only [entry,hx,hr,recover_exact hg]

def packed (H key payload : ℕ) := key + 2 ^ controlWidth H * payload

theorem packed_lt {x y : ℕ} (hx : x < 2 ^ controlWidth H) (hy : y < 2 ^ (H/4)) :
    packed H x y < 2 ^ (H/2) := by
  have he : H/2 = controlWidth H + H/4 := by unfold controlWidth;omega
  have hm := Nat.mul_le_mul_left (2 ^ controlWidth H) (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at hm
  rw [packed, he,pow_add]
  omega

theorem unpack_packed {x : ℕ} (hx : x < 2 ^ controlWidth H) (y : ℕ) :
    packed H x y / 2 ^ controlWidth H = y ∧ packed H x y % 2 ^ controlWidth H = x := by
  simp [packed,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx]

/-- The product bank is the original lookup function precomposed with
the decoding of a rank. The VM never traverses an internal tree node. -/
def answer (K : Kernel p) (f : Format) (H x : ℕ) :=
  let z := x % 2 ^ controlWidth H / 2
  let c := z / 2^f.j
  let i := z % 2^f.j
  query f H (memory K f H) c (atRank f H (recover f c) i) true (x / 2 ^ controlWidth H)

def payload (f : Format) (H k : ℕ) (short : Bits) (xs : List Input) (i : ℕ) :=
  let x := key f (cached f (group short xs)) i
  assemble k (entry f H x).1 (xs.map (stream f))

theorem payload_lt (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (hw : H/4 ≤ wordWidth k) (hi : i < (leaves f H (group short xs)).length) :
    payload f H k short xs i < 2 ^ (H/4) := by
  let I := atRank f H (group short xs) i
  have hw' := within hi
  have hh : (xs.map (fragment I)).flatten.length ≤ H/4 := by
    rw [payload_length hw'.aligned]
    exact fits hs hi
  simp only [payload,offsets hg hi]
  change assemble k ((xs.map shape).map (locate I)) (xs.map (stream f)) < 2 ^ (H/4)
  rw [assemble_correct hw' hg.ports (hh.trans hw)]
  exact (encode_lt _).trans_le (Nat.pow_le_pow_right (by decide) hh)

theorem address_fits (hf : Fits f H) (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (hw : H/4 ≤ wordWidth k) (hi : i < (leaves f H (group short xs)).length) :
    let x := key f (cached f (group short xs)) i
    packed H (2*x) 0 < 2 ^ (H/2) ∧
    packed H (2*x+1) (payload f H k short xs i) < 2 ^ (H/2) := by
  have hk := key_fits hf hg (hi.trans_le (bound f H _))
  exact ⟨packed_lt (Nat.lt_of_succ_lt hk) (Nat.two_pow_pos _),
    packed_lt hk (payload_lt hg hs hw hi)⟩

theorem correct (K : Kernel p) (hf : Fits f H) (hg : (group short xs).Valid f)
    (hs : ∀ i, i < f.positions → positionWidth (xs.map shape) i ≤ H/4)
    (hw : H/4 ≤ wordWidth k) (hi : i < (leaves f H (group short xs)).length) :
    answer K f H (packed H (2 * key f (cached f (group short xs)) i + 1) (payload f H k short xs i)) =
      (intervalProduct K short xs (atRank f H (group short xs) i)).val := by
  have hbound := hi.trans_le (bound f H (group short xs))
  have hk := key_fits hf hg hbound
  obtain ⟨hq,hr⟩ := unpack_key (cached f (group short xs)) hbound
  obtain ⟨hy,hz⟩ := unpack_packed hk (payload f H k short xs i)
  have he (n : ℕ) : (2*n+1)/2 = n := by omega
  simp only [answer,hy,hz,he,hq,hr,recover_exact hg]
  simp only [payload,offsets hg hi]
  exact terminal_reply (productOp K) (product_local K) hf (within hi) hg hw (fits hs hi)

theorem product (K : Kernel p) (f : Format) (H : ℕ) (short : Bits) (xs : List Input) :
    ((leaves f H (group short xs)).map (intervalProduct K short xs)).prod =
      ((List.range' 0 f.positions).map (value K short xs)).prod := by
  have h : (leaves f H (group short xs)).flatMap indices = List.range' 0 f.positions :=
    coverage_ordered ..
  rw [← h,List.flatMap_def,List.map_flatten,List.prod_flatten,List.map_map,List.map_map]
  rfl

end SuperlinearMcsp.RankedLeaves
