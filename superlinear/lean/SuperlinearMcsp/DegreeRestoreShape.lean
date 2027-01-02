/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RestoreRoutes
import SuperlinearMcsp.Packet

/-!
# V-independent internal router shape and restored widths

Defines the V-independent internal router shape, replicated restored shape,
restored widths, width/energy bounds, and bundled external-wire unpacking equivalence.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace SuperlinearMcsp.DegreeCodedRestore

open Router ShiftLeg DegreeRestore RegularNetwork RegularNetwork.Shape Flow
open RegularNetwork.Family RestoreRoutes GlobalPrice Price WordRead
open scoped Classical

variable {H₀ : ℕ}

noncomputable instance paddingEdgesFintype {A B : Type} [Fintype A] [Fintype B]
    (e : A ↪ B) : Fintype (DegreeRestore.paddingEdges e) := by
  dsimp [DegreeRestore.paddingEdges]
  infer_instance

/-- Base internal shape on `Word (span H₀)` (independent of `V`!). -/
def basePos (f : FirstScale.Fixed H₀) :
    Flow.PhysicalEdges f.book.shiftNet × Fin 2 → Word (span H₀) :=
  fun a ↦ physicalSiteIndex f (f.book.position a)

theorem basePos_deg (f : FirstScale.Fixed H₀) (a : Word (span H₀)) :
    Flow.endsAt (basePos f) a ≤ baseDegree H₀ - 1 := by
  have hcount : Flow.endsAt (basePos f) a =
      Flow.endsAt f.book.position ((physicalSiteIndex f).symm a) := by
    let e : {x // basePos f x = a} ≃
        {x // f.book.position x = (physicalSiteIndex f).symm a} :=
      { toFun := fun x ↦ ⟨x.1, by
          simpa [basePos] using congrArg (physicalSiteIndex f).symm x.2⟩
        invFun := fun x ↦ ⟨x.1, by
          dsimp [basePos]
          rw [x.2]
          simp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    calc
      Flow.endsAt (basePos f) a = Fintype.card {x // basePos f x = a} :=
        Flow.ends_count (basePos f) a
      _ = Fintype.card {x // f.book.position x = (physicalSiteIndex f).symm a} :=
        Fintype.card_congr e
      _ = Flow.endsAt f.book.position ((physicalSiteIndex f).symm a) :=
        (Flow.ends_count f.book.position ((physicalSiteIndex f).symm a)).symm
  rw [hcount]
  have hdeg := f.degree ((physicalSiteIndex f).symm a)
  unfold baseDegree
  omega

theorem basePos_fiber (f : FirstScale.Fixed H₀) (a : Word (span H₀)) :
    Fintype.card (DegreeRestore.Fiber (basePos f) a) ≤ baseDegree H₀ - 1 := by
  rw [← Flow.ends_count]
  exact basePos_deg f a

abbrev BaseIntEdges (f : FirstScale.Fixed H₀) :=
  Flow.PhysicalEdges f.book.shiftNet ⊕
    DegreeRestore.paddingEdges
      (DegreeRestore.endpointEmbedding (basePos f) (baseDegree H₀ - 1) (basePos_fiber f))

noncomputable def baseInternal (f : FirstScale.Fixed H₀) :
    Shape (Word (span H₀)) (BaseIntEdges f) 0 (baseDegree H₀ - 1) := by
  have hpowEven : 2 ∣ 2 ^ span H₀ := by
    simpa [Router.Word] using physicalWord_even f
  have htarget : 2 ∣ Fintype.card (Word (span H₀) × Fin (baseDegree H₀ - 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact dvd_mul_of_dvd_left hpowEven _
  exact DegreeRestore.paddedShape (basePos f) (baseDegree H₀ - 1) (basePos_deg f) htarget

@[simp] theorem baseInternal_old_vertex (f : FirstScale.Fixed H₀)
    (pe : Flow.PhysicalEdges f.book.shiftNet) (k : Fin 2) :
    ((baseInternal f).port (Sum.inl pe, k)).1 = physicalSiteIndex f (f.book.position (pe, k)) := by
  change (DegreeRestore.endpointEmbedding (basePos f) (baseDegree H₀ - 1)
    (basePos_fiber f) (pe, k)).1 = _
  rfl

def baseSlot (f : FirstScale.Fixed H₀) (pe : Flow.PhysicalEdges f.book.shiftNet) (k : Fin 2) :
    Fin (baseDegree H₀) :=
  ⟨((baseInternal f).port (Sum.inl pe, k)).2.val + 1, by
    have := ((baseInternal f).port (Sum.inl pe, k)).2.isLt
    have := Nat.two_pow_pos (FirstScale.initial H₀)
    unfold baseDegree at *
    omega⟩

/-- Replicated internal shape across `V` and lifted to `g`. -/
def repInternal (f : FirstScale.Fixed H₀) (V : Type) [Fintype V] (g : ℕ) :
    Shape (Shape.Group (span H₀) V) (V × BaseIntEdges f) g (baseDegree H₀ - 1) where
  port :=
    { toFun := fun x ↦
        ((((baseInternal f).port (x.1.2, x.2)).1, x.1.1),
         ((baseInternal f).port (x.1.2, x.2)).2)
      invFun := fun y ↦
        let p := (baseInternal f).port.symm (y.1.1, y.2)
        ((y.1.2, p.1), p.2)
      left_inv := by
        rintro ⟨⟨v, e⟩, k⟩
        simp
      right_inv := by
        rintro ⟨⟨w, v⟩, d⟩
        simp }
  shift := fun _ ↦ 0

def restoreShape (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E] (g : ℕ)
    (S : Shape V E (g + span H₀) (D H₀)) :
    Shape (Shape.Group (span H₀) V) (E ⊕ V × BaseIntEdges f) g (baseDegree H₀) :=
  DegreeRestore.restore S (repInternal f V g) (power_D H₀) (Nat.two_pow_pos (FirstScale.initial H₀))

theorem restoreShape_internal_port (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    (g : ℕ) (S : Shape V E (g + span H₀) (D H₀))
    (v : V) (pe : Flow.PhysicalEdges f.book.shiftNet) (k : Fin 2) :
    (restoreShape f g S).port (Sum.inr (v, Sum.inl pe), k) =
      ((physicalSiteIndex f (f.book.position (pe, k)), v), baseSlot f pe k) := by
  unfold restoreShape
  obtain ⟨h1, h2⟩ := DegreeRestore.restore_internal_endpoint S (repInternal f V g)
    (power_D H₀) (Nat.two_pow_pos (FirstScale.initial H₀)) (v, Sum.inl pe) k
  apply Prod.ext
  · rw [h1]
    change (((baseInternal f).port (Sum.inl pe, k)).1, v) = _
    rw [baseInternal_old_vertex]
  · apply Fin.ext
    rw [h2]
    rfl

theorem restoreShape_external_port (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    (g : ℕ) (S : Shape V E (g + span H₀) (D H₀)) (e : E) (k : Fin 2) :
    (restoreShape f g S).port (Sum.inl e, k) =
      ((finCongr (power_D H₀) (S.port (e, k)).2, (S.port (e, k)).1), ⟨0, Nat.two_pow_pos _⟩) :=
  DegreeRestore.restore_external_endpoint S (repInternal f V g)
    (power_D H₀) (Nat.two_pow_pos (FirstScale.initial H₀)) e k

/-- Internal routed widths (zero on padding edges). -/
def intWidth (f : FirstScale.Fixed H₀) {V E : Type} {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) :
    Width g (V × BaseIntEdges f) :=
  fun z ↦ match z.2.2 with
  | Sum.inl pe => routeCap f (physicalSiteDemand f S w z.1 z.2.1) pe
  | Sum.inr _ => 0

/-- Restored widths combining bundled external wires and internal routed wires. -/
def outWidth (f : FirstScale.Fixed H₀) {V E : Type} {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) :
    Width g (E ⊕ V × BaseIntEdges f) :=
  DegreeRestore.restoredWidth w (intWidth f S w)

theorem outWidth_le (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E)
    (l J : ℕ) (hl : ∀ i, w i ≤ l)
    (hJ : RestorationBudget H₀ (routeAdditive f) J)
    (z : Word g × (E ⊕ V × BaseIntEdges f)) :
    outWidth f S w z ≤ D H₀ ^ 32 * l + J := by
  rcases z with ⟨i, e | ⟨v, pe | _⟩⟩
  · change DegreeRestore.bundleWidth w i e ≤ D H₀ ^ 32 * l + J
    have hb : DegreeRestore.bundleWidth w i e ≤ 2 ^ span H₀ * l :=
      DegreeRestore.bundleWidth_le w i e l hl
    rw [← power_D H₀] at hb
    have hD : D H₀ ≤ D H₀ ^ 32 := Nat.le_self_pow (by decide) (D H₀)
    exact hb.trans ((Nat.mul_le_mul_right l hD).trans (Nat.le_add_right _ _))
  · change routeCap f (physicalSiteDemand f S w i v) pe ≤ D H₀ ^ 32 * l + J
    exact template_width f (FirstScale.Fixed.site_count f)
      (fun ab ↦ physicalSiteDemand_le f S w l hl i v ab.1 ab.2)
      hJ.width (physicalRoute f (physicalSiteDemand f S w i v)).energy pe
  · simp [outWidth, intWidth]

theorem intPower_sum_le (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) :
    (∑ z : Word g × (V × BaseIntEdges f), slotPower (intWidth f S w z)) ≤
      charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
        (2 * ∑ z : Word (g + span H₀), ∑ e : E, slotPower (w (z, e))) +
      (Fintype.card (Shape.Group (g + span H₀) V) : ℝ) * routeAdditive f := by
  let routeEnergy (i : Word g) (v : V) :=
    Templates.energy Price.beta (routeCap f (physicalSiteDemand f S w i v))
  have hβ : Price.beta ≠ 0 := by
    have h := Price.parameters.1
    dsimp [Price.beta] at h ⊢
    linarith
  have hleft :
      (∑ z : Word g × (V × BaseIntEdges f), slotPower (intWidth f S w z)) =
        ∑ i : Word g, ∑ v : V, routeEnergy i v := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.sum_sum_type]
    have hpad : (∑ p : DegreeRestore.paddingEdges
        (DegreeRestore.endpointEmbedding (basePos f) (baseDegree H₀ - 1) (basePos_fiber f)),
        slotPower (intWidth f S w (i, (v, Sum.inr p)))) = 0 := by
      simp [intWidth, GlobalPrice.slotPower, Real.zero_rpow hβ]
    rw [hpad, add_zero]
    simp [intWidth, routeEnergy, Templates.energy, GlobalPrice.slotPower]
  have hroute :
      (∑ i : Word g, ∑ v : V, routeEnergy i v) ≤
        ∑ i : Word g, ∑ v : V,
          (charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
            Templates.energy Price.beta (physicalSiteDemand f S w i v) + routeAdditive f) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦ by
      simpa [routeEnergy, routeCap] using physicalRoute_energy_bound f S w i v
  have hmat :
      (∑ i : Word g, ∑ v : V,
        Templates.energy Price.beta (physicalSiteDemand f S w i v)) =
        2 * ∑ z : Word (g + span H₀), ∑ e : E, slotPower (w (z, e)) := by
    simpa only [Templates.energy, GlobalPrice.slotPower, Fintype.sum_prod_type] using
      physicalSiteDemand_power_sum f S w
  have hcost :
      (∑ i : Word g, ∑ v : V,
          (charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
            Templates.energy Price.beta (physicalSiteDemand f S w i v) + routeAdditive f)) =
        charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
          (2 * ∑ z : Word (g + span H₀), ∑ e : E, slotPower (w (z, e))) +
        (Fintype.card (Word g × V) : ℝ) * routeAdditive f := by
    calc
      _ = (∑ i : Word g, ∑ v : V,
            charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
              Templates.energy Price.beta (physicalSiteDemand f S w i v)) +
          ∑ i : Word g, ∑ v : V, routeAdditive f := by
        simp only [Finset.sum_add_distrib]
      _ = charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
            (∑ i : Word g, ∑ v : V,
              Templates.energy Price.beta (physicalSiteDemand f S w i v)) +
          (Fintype.card (Word g × V) : ℝ) * routeAdditive f := by
        simp_rw [← Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul]
        simp [Fintype.card_prod]
        ring_nf
      _ = _ := by rw [hmat]
  have hcard :
      Fintype.card (Word g × V) ≤ Fintype.card (Shape.Group (g + span H₀) V) := by
    calc
      Fintype.card (Word g × V) = 2 ^ g * Fintype.card V := by
        simp [Router.Word, Fintype.card_prod]
      _ ≤ (2 ^ g * 2 ^ span H₀) * Fintype.card V :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      _ = Fintype.card (Shape.Group (g + span H₀) V) := by
        simp [Shape.Group, Router.Word, Fintype.card_prod, pow_add]
  have hrouteadd : 0 ≤ routeAdditive f := by
    have hb : (1 : ℝ) ≤ FirstScale.factor H₀ := by exact_mod_cast FirstScale.factor_pos H₀
    have hrate := Flow.rate_pos (V := ShiftLeg.Site f.a H₀.log2) hb
    unfold routeAdditive
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hrate.le)
        (Real.rpow_nonneg (by positivity) _))
      (Nat.cast_nonneg _)
  have hcost_le :
      (∑ i : Word g, ∑ v : V,
          (charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
            Templates.energy Price.beta (physicalSiteDemand f S w i v) + routeAdditive f)) ≤
        charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
          (2 * ∑ z : Word (g + span H₀), ∑ e : E, slotPower (w (z, e))) +
        (Fintype.card (Shape.Group (g + span H₀) V) : ℝ) * routeAdditive f := by
    rw [hcost]
    have hcardR :
        (Fintype.card (Word g × V) : ℝ) ≤
          (Fintype.card (Shape.Group (g + span H₀) V) : ℝ) := by exact_mod_cast hcard
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcardR hrouteadd)
  rw [hleft]
  exact hroute.trans hcost_le

theorem outEnergy_le (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E)
    {J : ℕ} (hJ : RestorationBudget H₀ (routeAdditive f) J) :
    (restoreShape f g S).energy (outWidth f S w) ≤
      multiplier H₀ * S.energy w +
        (J : ℝ) * (Fintype.card (Shape.Group (g + span H₀) V) : ℝ) ^ Price.beta := by
  have he :
      (∑ x : Word g, ∑ e : E, slotPower (DegreeRestore.bundleWidth w x e)) ≤
        (D H₀ : ℝ) ^ (Price.beta - 1) * ∑ z : Word (g + span H₀) × E, slotPower (w z) := by
    simpa only [power_D H₀, Nat.cast_pow, Nat.cast_ofNat, Fintype.sum_prod_type] using
      DegreeRestore.bundlePower_sum_le w
  have hi :
      (∑ x : Word g, ∑ e : V × BaseIntEdges f, slotPower (intWidth f S w (x, e))) ≤
        charge H₀ * (D H₀ : ℝ) ^ (Price.beta - 1) *
          (2 * ∑ z : Word (g + span H₀) × E, slotPower (w z)) +
        (Fintype.card (Shape.Group (g + span H₀) V) : ℝ) * routeAdditive f := by
    simpa only [Fintype.sum_prod_type] using intPower_sum_le f S w
  have hu :
      (∑ z : Word g × (E ⊕ V × BaseIntEdges f), slotPower (outWidth f S w z)) ≤
        rawMultiplier H₀ * ∑ z : Word (g + span H₀) × E, slotPower (w z) +
          (Fintype.card (Shape.Group (g + span H₀) V) : ℝ) * routeAdditive f := by
    change (∑ z : Word g × (E ⊕ V × BaseIntEdges f),
      slotPower (DegreeRestore.restoredWidth w (intWidth f S w) z)) ≤ _
    rw [DegreeRestore.restoredPower_sum w (intWidth f S w)]
    exact raw_sum (Fintype.card (Shape.Group (g + span H₀) V)) he hi
  exact restore_energy hJ S (restoreShape f g S) hu

/-! ### Bundled bit-string unpacking equivalence (`chunkEquiv`) -/

private theorem sum_ofFn {n : ℕ} (f : Fin n → ℕ) : (List.ofFn f).sum = ∑ j, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem flatten_ofFn_length {n : ℕ} (len : Fin n → ℕ)
    (c : ∀ j : Fin n, PairProtocol.Bits (len j)) :
    (List.ofFn (fun j ↦ List.ofFn (c j))).flatten.length = ∑ j, len j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, Fin.sum_univ_succ]
    congr 1
    exact ih (fun j ↦ len j.succ) (fun j ↦ c j.succ)

private theorem map_length_ofFn {n : ℕ} (len : Fin n → ℕ)
    (c : ∀ j : Fin n, PairProtocol.Bits (len j)) :
    (List.ofFn (fun j ↦ List.ofFn (c j))).map List.length = List.ofFn len := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.map_cons, List.length_ofFn, List.ofFn_succ]
    congr 1
    exact ih (fun j ↦ len j.succ) (fun j ↦ c j.succ)

private theorem flatten_unpack (ws : List ℕ) (bs : WordRead.Bits) (h : ws.sum = bs.length) :
    (Packet.unpack ws bs).flatten = bs := by
  induction ws generalizing bs with
  | nil =>
    simp only [List.sum_nil] at h
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons w ws ih =>
    simp only [List.sum_cons] at h
    rw [Packet.unpack, List.flatten_cons]
    have hdrop : (bs.drop w).length = ws.sum := by
      rw [List.length_drop]
      omega
    rw [ih (bs.drop w) hdrop.symm, List.take_append_drop]

private theorem unpack_length (ws : List ℕ) (bs : WordRead.Bits) :
    (Packet.unpack ws bs).length = ws.length := by
  induction ws generalizing bs with
  | nil => rfl
  | cons w ws ih => simp [Packet.unpack, ih]

private theorem unpack_getD_length (ws : List ℕ) (bs : WordRead.Bits)
    (hle : ws.sum ≤ bs.length) (j : ℕ) (hj : j < ws.length) :
    ((Packet.unpack ws bs).getD j []).length = ws.getD j 0 := by
  induction ws generalizing bs j with
  | nil => simp at hj
  | cons w ws ih =>
    cases j with
    | zero =>
      simp only [Packet.unpack, List.getD_cons_zero, List.length_take]
      simp only [List.sum_cons] at hle
      omega
    | succ j =>
      simp only [Packet.unpack, List.getD_cons_succ]
      simp only [List.sum_cons] at hle
      simp only [List.length_cons] at hj
      exact ih (bs.drop w) (by rw [List.length_drop]; omega) j (by omega)

private theorem ofFn_getD_eq {α : Type} (d : α) {l : List α} {m : ℕ} (hm : l.length = m) :
    List.ofFn (fun i : Fin m ↦ l.getD i.val d) = l := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn]
  by_cases hi : i < m
  · rw [dite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hm.symm ▸ hi)]
    rfl
  · have hi' : l.length ≤ i := by omega
    rw [dite_eq_right hi, List.getElem?_eq_none hi']

def packChunks {n : ℕ} (len : Fin n → ℕ) (c : ∀ j : Fin n, PairProtocol.Bits (len j)) :
    PairProtocol.Bits (∑ j, len j) :=
  let bs := (List.ofFn (fun j ↦ List.ofFn (c j))).flatten
  fun i ↦ bs.getD i.val false

def unpackChunks {n : ℕ} (len : Fin n → ℕ) (z : PairProtocol.Bits (∑ j, len j)) :
    ∀ j : Fin n, PairProtocol.Bits (len j) :=
  let parts := Packet.unpack (List.ofFn len) (List.ofFn z)
  fun j i ↦ (parts.getD j.val []).getD i.val false

theorem packChunks_eq_flatten {n : ℕ} (len : Fin n → ℕ)
    (c : ∀ j : Fin n, PairProtocol.Bits (len j)) :
    List.ofFn (packChunks len c) = (List.ofFn (fun j ↦ List.ofFn (c j))).flatten := by
  apply ofFn_getD_eq false (flatten_ofFn_length len c)

theorem unpackChunks_packChunks {n : ℕ} (len : Fin n → ℕ)
    (c : ∀ j : Fin n, PairProtocol.Bits (len j)) :
    unpackChunks len (packChunks len c) = c := by
  funext j i
  simp only [unpackChunks]
  rw [packChunks_eq_flatten]
  have h := Packet.unpack_flatten (List.ofFn (fun j ↦ List.ofFn (c j))) []
  rw [List.append_nil, map_length_ofFn len c] at h
  rw [h]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_ofFn, dite_eq_left j.isLt]
  simp only [Option.getD_some]
  rw [List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

private theorem ofFn_unpackChunks {n : ℕ} (len : Fin n → ℕ)
    (z : PairProtocol.Bits (∑ j, len j)) :
    List.ofFn (fun j ↦ List.ofFn (unpackChunks len z j)) =
      Packet.unpack (List.ofFn len) (List.ofFn z) := by
  let parts := Packet.unpack (List.ofFn len) (List.ofFn z)
  have hsum : (List.ofFn len).sum = (List.ofFn z).length := by
    rw [sum_ofFn, List.length_ofFn]
  have hlen_parts : parts.length = n := by
    dsimp [parts]
    rw [unpack_length, List.length_ofFn]
  have hchunk (j : Fin n) : List.ofFn (unpackChunks len z j) = parts.getD j.val [] := by
    have hj_lt : j.val < (List.ofFn len).length := by
      rw [List.length_ofFn]
      exact j.isLt
    have hlen_j : (parts.getD j.val []).length = len j := by
      dsimp [parts]
      rw [unpack_getD_length (List.ofFn len) (List.ofFn z) hsum.le j.val hj_lt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left j.isLt]
      rfl
    exact ofFn_getD_eq false hlen_j
  simp_rw [hchunk]
  exact ofFn_getD_eq [] hlen_parts

theorem packChunks_unpackChunks {n : ℕ} (len : Fin n → ℕ)
    (z : PairProtocol.Bits (∑ j, len j)) :
    packChunks len (unpackChunks len z) = z := by
  funext i
  dsimp [packChunks]
  rw [ofFn_unpackChunks]
  have hsum : (List.ofFn len).sum = (List.ofFn z).length := by
    rw [sum_ofFn, List.length_ofFn]
  rw [flatten_unpack (List.ofFn len) (List.ofFn z) hsum]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

def chunkEquiv {n : ℕ} (len : Fin n → ℕ) :
    PairProtocol.Bits (∑ j, len j) ≃ (∀ j : Fin n, PairProtocol.Bits (len j)) where
  toFun := unpackChunks len
  invFun := packChunks len
  left_inv := fun z ↦ packChunks_unpackChunks len z
  right_inv := fun c ↦ unpackChunks_packChunks len c

end SuperlinearMcsp.DegreeCodedRestore
