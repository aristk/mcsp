/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.DegreeRestore
import SuperlinearMcsp.RoundStart
import SuperlinearMcsp.RestoreEnergy

/-!
# Fixed router template for degree restoration

The first-scale physical graph is copied into every old vertex. Its site
type is reindexed by the absorbed word, and its leftover ports are completed
to the common internal degree.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router ShiftLeg DegreeRestore RegularNetwork RegularNetwork.Shape
open GlobalPrice
open scoped Classical

variable {H : ℕ}
variable {g : ℕ}

/-- Reindex the fixed router sites by the word that names the old degree
positions. -/
def physicalSiteIndex (f : FirstScale.Fixed H) :
    ShiftLeg.Site f.a H.log2 ≃ Word (span H) :=
  Fintype.equivOfCardEq (by
    calc
      Fintype.card (ShiftLeg.Site f.a H.log2) = FirstScale.positions H := f.site_count
      _ = D H := rfl
      _ = 2 ^ span H := power_D H
      _ = Fintype.card (Word (span H)) := by simp [Router.Word])

theorem physicalWord_even (f : FirstScale.Fixed H) :
    2 ∣ Fintype.card (Word (span H)) := by
  have hpow : 2 ∣ 2 ^ span H := by
    have hexp : 0 < span H := by
      have := f.large
      unfold span
      omega
    have hsplit : span H = (span H - 1) + 1 := (Nat.sub_add_cancel hexp).symm
    rw [hsplit, pow_succ]
    refine ⟨2 ^ (span H - 1), ?_⟩
    omega
  simpa [Router.Word] using hpow

/-- Copying the router graph has maximum degree below the exact degree used
by the outer family. -/
theorem physicalCopyFiberBoundAtBase (f : FirstScale.Fixed H) (V : Type)
    [Fintype V] [DecidableEq V] :
    ∀ z, Fintype.card (DegreeRestore.Fiber
      (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V) z)
      ≤ baseDegree H - 1 := by
  intro z
  simpa [baseDegree, FirstScale.degree_eq H] using
    DegreeRestore.physicalCopyFiberBound f.book (FirstScale.factor_pos H)
      (physicalSiteIndex f) V z

/-- The old field at source position `i` and local direction `j` is sent to
the physical site named by that direction. Its multiplicity is unchanged. -/
def physicalDemand {V E : Type}
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E)
    (i : Word g) (v : V) (a b : Word (span H)) : ℕ :=
  let endpoint := S.incidence.symm
    (BundleIndex.join (rfl : g + span H = g + span H) (i,a),v,
      finCongr (power_D H).symm b)
  w (endpoint.1.1,endpoint.1.2)

/-- Reassociate the chart coordinates so that a source position and one of
its old port labels enumerate every old edge end exactly once. -/
def physicalEndReorder (V : Type) :
    ((Word g × V) × Word (span H)) × Word (span H) ≃
      (Word g × Word (span H)) × (V × Word (span H)) where
  toFun z := ((z.1.1.1,z.1.2),(z.1.1.2,z.2))
  invFun z := (((z.1.1,z.2.1),z.1.2),z.2.2)
  left_inv := by intro z; cases z with | mk x j => cases x with | mk a v => rfl
  right_inv := by intro z; cases z with | mk x y => cases x with | mk a i => cases y with | mk v j => rfl

def physicalEndEquiv {V E : Type}
    (S : Shape V E (g + span H) (D H)) :
    ((Word g × V) × Word (span H)) × Word (span H) ≃
      (Word (g + span H) × E) × Fin 2 :=
  (physicalEndReorder (H := H) (g := g) V).trans <|
    (BundleIndex.join (rfl : g + span H = g + span H)).prodCongr
      ((Equiv.refl V).prodCongr (finCongr (power_D H).symm)) |>.trans S.incidence.symm

/-- Summing the routed pair demands counts every old wire end once, so it
is exactly twice the old raw width-power sum. -/
theorem physicalDemand_power_sum {V E : Type}
    [Fintype V] [Fintype E]
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E) :
    (∑ i : Word g, ∑ v : V, ∑ a : Word (span H), ∑ b : Word (span H),
      slotPower (physicalDemand S w i v a b)) =
      2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e)) := by
  let η := physicalEndEquiv S
  let leftFun : ((Word g × V) × Word (span H)) × Word (span H) → ℝ :=
    fun z ↦ slotPower (physicalDemand S w z.1.1.1 z.1.1.2 z.1.2 z.2)
  let rightFun : (Word (g + span H) × E) × Fin 2 → ℝ :=
    fun z ↦ slotPower (w (z.1.1,z.1.2))
  have hsum :
      (∑ i : Word g, ∑ v : V, ∑ a : Word (span H), ∑ b : Word (span H),
        slotPower (physicalDemand S w i v a b)) = ∑ z, leftFun z := by
    simp only [leftFun, Fintype.sum_prod_type]
  calc
    _ = ∑ z, leftFun z := hsum
    _ = ∑ z, rightFun (η z) := by
      apply Finset.sum_congr rfl
      intro z hz
      rfl
    _ = ∑ z, rightFun z := Equiv.sum_comp η rightFun
    _ = 2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e)) := by
      simp [rightFun, Fintype.sum_prod_type,
        Finset.sum_add_distrib, two_mul]

/-- Matrix demand expressed on the fixed physical sites, ready for the
first-scale router's all-pairs routing theorem. -/
def physicalSiteDemand (f : FirstScale.Fixed H) {V E : Type}
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E)
    (i : Word g) (v : V) : ShiftLeg.Site f.a H.log2 × ShiftLeg.Site f.a H.log2 → ℕ :=
  fun ab ↦ physicalDemand S w i v (physicalSiteIndex f ab.1) (physicalSiteIndex f ab.2)

theorem physicalSiteDemand_le (f : FirstScale.Fixed H) {V E : Type}
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E)
    (m : ℕ) (hm : ∀ z, w z ≤ m) (i : Word g) (v : V)
    (a b : ShiftLeg.Site f.a H.log2) :
    physicalSiteDemand f S w i v (a,b) ≤ m :=
  hm _

/-- Reindexing by the physical site equivalence preserves the complete
matrix power sum. -/
theorem physicalSiteDemand_power_sum (f : FirstScale.Fixed H) {V E : Type}
    [Fintype V] [Fintype E]
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E) :
    (∑ i : Word g, ∑ v : V,
      ∑ a : ShiftLeg.Site f.a H.log2, ∑ b : ShiftLeg.Site f.a H.log2,
        slotPower (physicalSiteDemand f S w i v (a,b))) =
      2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e)) := by
  have hsite (i : Word g) (v : V) :
      (∑ a : ShiftLeg.Site f.a H.log2, ∑ b : ShiftLeg.Site f.a H.log2,
        slotPower (physicalSiteDemand f S w i v (a,b))) =
      ∑ a : Word (span H), ∑ b : Word (span H),
        slotPower (physicalDemand S w i v a b) := by
    calc
      _ = ∑ a : ShiftLeg.Site f.a H.log2, ∑ b : Word (span H),
        slotPower (physicalDemand S w i v (physicalSiteIndex f a) b) := by
              apply Finset.sum_congr rfl
              intro a _
              exact Equiv.sum_comp (physicalSiteIndex f)
                (fun b ↦ slotPower (physicalDemand S w i v (physicalSiteIndex f a) b))
      _ = _ := Equiv.sum_comp (physicalSiteIndex f)
        (fun a ↦ ∑ b : Word (span H), slotPower (physicalDemand S w i v a b))
  calc
    _ = ∑ i : Word g, ∑ v : V,
        ∑ a : Word (span H), ∑ b : Word (span H),
          slotPower (physicalDemand S w i v a b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro v _
      exact hsite i v
    _ = 2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e)) :=
      physicalDemand_power_sum S w

/-- One of the finitely many local routing certificates supplied by the
first-scale physical book. -/
structure PhysicalRoute (f : FirstScale.Fixed H)
    (d : ShiftLeg.Site f.a H.log2 × ShiftLeg.Site f.a H.log2 → ℕ) where
  layout : Flow.Grid (ShiftLeg.Site f.a H.log2)
  copies : ℕ
  diagram : Flow.Diagram f.book.shiftNet.net.E
    (f.book.schedules layout) (f.book.counts layout) copies d
  copies_le : copies ≤ Finset.univ.sup' Finset.univ_nonempty
    d
  correct : Flow.Correct f.low (FactorNet.routerWeight f.book.shiftNet.test) diagram
  energy : Templates.energy Price.beta
      (Flow.capacity f.book.shiftNet.net.E (f.book.schedules layout)
        (f.book.counts layout) copies) ≤
    2 ^ 100 * (FirstScale.factor H : ℝ) *
        Flow.matrixRate (ShiftLeg.Site f.a H.log2) *
        Templates.energy Price.beta d +
      2 * Flow.rate (ShiftLeg.Site f.a H.log2) (FirstScale.factor H) *
        (f.book.M : ℝ) ^ Price.beta *
        (Fintype.card (ShiftLeg.Site f.a H.log2) ^ 2 : ℕ)

/-- The additive energy term in one physical-book routing certificate. -/
def routeAdditive (f : FirstScale.Fixed H) : ℝ :=
  2 * Flow.rate (ShiftLeg.Site f.a H.log2) (FirstScale.factor H) *
    (f.book.M : ℝ) ^ Price.beta *
    (Fintype.card (ShiftLeg.Site f.a H.log2) ^ 2 : ℕ)

theorem physicalRoute_nonempty (f : FirstScale.Fixed H)
    (d : ShiftLeg.Site f.a H.log2 × ShiftLeg.Site f.a H.log2 → ℕ) :
    Nonempty (PhysicalRoute f d) := by
  obtain ⟨layout,copies,diagram,hcopies,hcorrect,henergy⟩ :=
    f.book.routing d
  exact ⟨⟨layout,copies,diagram,hcopies,hcorrect,henergy⟩⟩

/-- Fix the route as a function of its demand matrix alone. -/
noncomputable def physicalRoute (f : FirstScale.Fixed H)
    (d : ShiftLeg.Site f.a H.log2 × ShiftLeg.Site f.a H.log2 → ℕ) :
    PhysicalRoute f d :=
  Classical.choice (physicalRoute_nonempty f d)

theorem physicalRoute_energy_bound (f : FirstScale.Fixed H) {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V]
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E)
    (i : Word g) (v : V) :
    Templates.energy Price.beta
      (Flow.capacity f.book.shiftNet.net.E
        (f.book.schedules (physicalRoute f (physicalSiteDemand f S w i v)).layout)
        (f.book.counts (physicalRoute f (physicalSiteDemand f S w i v)).layout)
        (physicalRoute f (physicalSiteDemand f S w i v)).copies) ≤
      charge H * (D H : ℝ) ^ (Price.beta - 1) *
        Templates.energy Price.beta (physicalSiteDemand f S w i v) +
      routeAdditive f := by
  have hcard : (Fintype.card (ShiftLeg.Site f.a H.log2) : ℝ) = D H := by
    exact_mod_cast (show Fintype.card (ShiftLeg.Site f.a H.log2) = D H by simpa [D] using f.site_count)
  have hr := (physicalRoute f (physicalSiteDemand f S w i v)).energy
  unfold Flow.matrixRate at hr
  rw [hcard] at hr
  simpa only [routeAdditive, charge] using hr

/-- Change only the finite port bound of a shape. -/
def castDegree {U E : Type} {p d d' : ℕ} (S : Shape U E p d) (h : d = d') :
    Shape U E p d' where
  port := S.port.trans (Equiv.prodCongr (Equiv.refl _) (finCongr h))
  shift := S.shift

@[simp] theorem castDegree_port {U E : Type} {p d d' : ℕ}
    (S : Shape U E p d) (h : d = d') (e : E) (k : Fin 2) :
    (castDegree S h).port (e,k) =
      ((S.port (e,k)).1, finCongr h (S.port (e,k)).2) := rfl

/-- Fixed internal edge type used for every input shape at this scale. -/
abbrev physicalInternalEdges (f : FirstScale.Fixed H) (V : Type)
    [Fintype V] [DecidableEq V] :=
    (V × Flow.PhysicalEdges f.book.shiftNet) ⊕
    DegreeRestore.paddingEdges
      (DegreeRestore.endpointEmbedding
        (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V)
        (baseDegree H - 1)
        (physicalCopyFiberBoundAtBase f V))

set_option warn.classDefReducibility false
@[instance]
noncomputable abbrev physicalInternalEdgesFintype (f : FirstScale.Fixed H) (V : Type)
    [Fintype V] [DecidableEq V] : Fintype (physicalInternalEdges f V) := by
  classical
  letI : Fintype (V × Flow.PhysicalEdges f.book.shiftNet) :=
    instFintypeProd V (Flow.PhysicalEdges f.book.shiftNet)
  letI : Fintype (DegreeRestore.paddingEdges
      (DegreeRestore.endpointEmbedding
        (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V)
        (baseDegree H - 1) (physicalCopyFiberBoundAtBase f V))) := by
    dsimp [DegreeRestore.paddingEdges]
    infer_instance
  exact instFintypeSum (V × Flow.PhysicalEdges f.book.shiftNet)
    (DegreeRestore.paddingEdges
      (DegreeRestore.endpointEmbedding
        (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V)
        (baseDegree H - 1) (physicalCopyFiberBoundAtBase f V)))
set_option warn.classDefReducibility true

/-- One output width vector for the fixed graph, with zero width on the
padding edges. -/
noncomputable def routedInternalWidth (f : FirstScale.Fixed H) {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V]
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E) :
    Width g (physicalInternalEdges f V) := fun z ↦
  match z.2 with
  | Sum.inl ⟨v,e⟩ =>
      Flow.capacity f.book.shiftNet.net.E
        (f.book.schedules (physicalRoute f (physicalSiteDemand f S w z.1 v)).layout)
        (f.book.counts (physicalRoute f (physicalSiteDemand f S w z.1 v)).layout)
        (physicalRoute f (physicalSiteDemand f S w z.1 v)).copies e
  | Sum.inr _ => 0

/-- The first-scale template bound controls every routed internal slot by
the same old maximum width. -/
theorem routedInternalWidth_le (f : FirstScale.Fixed H) {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V]
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E)
    (m J : ℕ) (hm : ∀ z, w z ≤ m)
    (hbudget : RestorationBudget H (2 *
      Flow.rate (ShiftLeg.Site f.a H.log2) (FirstScale.factor H) *
        (f.book.M : ℝ) ^ Price.beta *
        (Fintype.card (ShiftLeg.Site f.a H.log2) ^ 2 : ℕ)) J)
    (z : Word g × physicalInternalEdges f V) :
    routedInternalWidth f S w z ≤ D H ^ 32 * m + J := by
  classical
  rcases z with ⟨i, e⟩
  cases e with
  | inl pair =>
      rcases pair with ⟨v,e⟩
      unfold routedInternalWidth
      dsimp only
      apply template_width f (FirstScale.Fixed.site_count f)
        (fun ab ↦ physicalSiteDemand_le f S w m hm i v ab.1 ab.2)
        hbudget.width
      exact (physicalRoute f (physicalSiteDemand f S w i v)).energy
  | inr pad =>
      simp [routedInternalWidth]

set_option linter.style.haveILetI false in
/-- Raw internal power cost is the route cost for the two copies of each
old endpoint, plus one fixed additive allowance per old position. -/
theorem routedInternalPower_sum_le (f : FirstScale.Fixed H) {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V]
    (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E) :
    (∑ z : Word g × physicalInternalEdges f V,
      slotPower (routedInternalWidth f S w z)) ≤
      charge H * (D H : ℝ) ^ (Price.beta - 1) *
        (2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e))) +
      (Fintype.card (Shape.Group (g + span H) V) : ℝ) * routeAdditive f := by
  classical
  let routeEnergy (i : Word g) (v : V) :=
    Templates.energy Price.beta
      (Flow.capacity f.book.shiftNet.net.E
        (f.book.schedules (physicalRoute f (physicalSiteDemand f S w i v)).layout)
        (f.book.counts (physicalRoute f (physicalSiteDemand f S w i v)).layout)
        (physicalRoute f (physicalSiteDemand f S w i v)).copies)
  have hleft :
      (∑ z : Word g × physicalInternalEdges f V,
        slotPower (routedInternalWidth f S w z)) =
        ∑ i : Word g, ∑ v : V, routeEnergy i v := by
    letI : Fintype (physicalInternalEdges f V) := physicalInternalEdgesFintype f V
    letI : Fintype (DegreeRestore.paddingEdges
        (DegreeRestore.endpointEmbedding
          (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V)
          (baseDegree H - 1) (physicalCopyFiberBoundAtBase f V))) := by
      dsimp [DegreeRestore.paddingEdges]
      infer_instance
    have hβ : Price.beta ≠ 0 := by
      have h := Price.parameters.1
      dsimp [Price.beta] at h ⊢
      linarith
    have hfirst (i : Word g) :
        (∑ p : V × Flow.PhysicalEdges f.book.shiftNet,
          slotPower (routedInternalWidth f S w (i, Sum.inl p))) =
          ∑ v : V, routeEnergy i v := by
      rw [Fintype.sum_prod_type]
      simp [routedInternalWidth, routeEnergy, Templates.energy, GlobalPrice.slotPower]
    have hpad (i : Word g) :
        (∑ p : DegreeRestore.paddingEdges
          (DegreeRestore.endpointEmbedding
            (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V)
            (baseDegree H - 1) (physicalCopyFiberBoundAtBase f V)),
          slotPower (routedInternalWidth f S w (i, Sum.inr p))) = 0 := by
      simp [routedInternalWidth, GlobalPrice.slotPower, Real.zero_rpow hβ]
    change (∑ z : Word g × ((V × Flow.PhysicalEdges f.book.shiftNet) ⊕
      DegreeRestore.paddingEdges
        (DegreeRestore.endpointEmbedding
          (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V)
          (baseDegree H - 1) (physicalCopyFiberBoundAtBase f V))),
      slotPower (routedInternalWidth f S w z)) = ∑ i : Word g, ∑ v : V, routeEnergy i v
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfirst i, hpad i]
    simp
  have hroute :
      (∑ i : Word g, ∑ v : V, routeEnergy i v) ≤
        ∑ i : Word g, ∑ v : V,
          (charge H * (D H : ℝ) ^ (Price.beta - 1) *
            Templates.energy Price.beta (physicalSiteDemand f S w i v) + routeAdditive f) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦
      physicalRoute_energy_bound f S w i v
  have hcost :
      (∑ i : Word g, ∑ v : V,
          (charge H * (D H : ℝ) ^ (Price.beta - 1) *
            Templates.energy Price.beta (physicalSiteDemand f S w i v) + routeAdditive f)) =
        charge H * (D H : ℝ) ^ (Price.beta - 1) *
          (2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e))) +
        (Fintype.card (Word g × V) : ℝ) * routeAdditive f := by
    have hmat :
        (∑ i : Word g, ∑ v : V,
          Templates.energy Price.beta (physicalSiteDemand f S w i v)) =
          2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e)) := by
      simpa only [Templates.energy, GlobalPrice.slotPower, Fintype.sum_prod_type] using
        physicalSiteDemand_power_sum f S w
    have hsplit :
        (∑ i : Word g, ∑ v : V,
          (charge H * (D H : ℝ) ^ (Price.beta - 1) *
            Templates.energy Price.beta (physicalSiteDemand f S w i v) + routeAdditive f)) =
          charge H * (D H : ℝ) ^ (Price.beta - 1) *
            (∑ i : Word g, ∑ v : V,
              Templates.energy Price.beta (physicalSiteDemand f S w i v)) +
          (Fintype.card (Word g × V) : ℝ) * routeAdditive f := by
      calc
        _ = (∑ i : Word g, ∑ v : V,
              charge H * (D H : ℝ) ^ (Price.beta - 1) *
                Templates.energy Price.beta (physicalSiteDemand f S w i v)) +
            ∑ i : Word g, ∑ v : V, routeAdditive f := by
          simp only [Finset.sum_add_distrib]
        _ = _ := by
          simp_rw [← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul]
          simp [Fintype.card_prod]
          ring_nf
    rw [hsplit, hmat]
  have hcard :
      Fintype.card (Word g × V) ≤ Fintype.card (Shape.Group (g + span H) V) := by
    calc
      Fintype.card (Word g × V) = 2 ^ g * Fintype.card V := by
        simp [Router.Word, Fintype.card_prod]
      _ ≤ (2 ^ g * 2 ^ span H) * Fintype.card V :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      _ = Fintype.card (Shape.Group (g + span H) V) := by
        simp [Shape.Group, Router.Word, Fintype.card_prod, pow_add]
  have hrouteadd : 0 ≤ routeAdditive f := by
    have hb : (1 : ℝ) ≤ FirstScale.factor H := by exact_mod_cast FirstScale.factor_pos H
    have hrate := Flow.rate_pos (V := ShiftLeg.Site f.a H.log2) hb
    unfold routeAdditive
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hrate.le)
        (Real.rpow_nonneg (by positivity) _))
      (Nat.cast_nonneg _)
  have hcost_le :
      (∑ i : Word g, ∑ v : V,
          (charge H * (D H : ℝ) ^ (Price.beta - 1) *
            Templates.energy Price.beta (physicalSiteDemand f S w i v) + routeAdditive f)) ≤
        charge H * (D H : ℝ) ^ (Price.beta - 1) *
          (2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e))) +
        (Fintype.card (Shape.Group (g + span H) V) : ℝ) * routeAdditive f := by
    rw [hcost]
    have hcardR :
        (Fintype.card (Word g × V) : ℝ) ≤
          (Fintype.card (Shape.Group (g + span H) V) : ℝ) := by exact_mod_cast hcard
    simpa [add_comm] using
      add_le_add_left (mul_le_mul_of_nonneg_right hcardR hrouteadd)
        (charge H * (D H : ℝ) ^ (Price.beta - 1) *
          (2 * ∑ z : Word (g + span H), ∑ e : E, slotPower (w (z,e))))
  rw [hleft]
  exact hroute.trans hcost_le

/-- One internal shape, shared by every old graph and every width assignment. -/
def physicalInternal (f : FirstScale.Fixed H) (V : Type) [Fintype V] :
    Shape (Shape.Group (span H) V) (physicalInternalEdges f V) 0 (baseDegree H - 1) := by
  classical
  have hpowEven : 2 ∣ 2 ^ span H := by
    simpa [Router.Word] using physicalWord_even f
  have htarget : 2 ∣ Fintype.card ((Word (span H) × V) × Fin (baseDegree H - 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpowEven _) _
  exact DegreeRestore.paddedShape
    (DegreeRestore.physicalCopyPosition f.book (physicalSiteIndex f) V)
    (baseDegree H - 1)
    (by
      intro z
      simpa [baseDegree, FirstScale.degree_eq H] using
        DegreeRestore.physicalCopyDegree f.book (FirstScale.factor_pos H)
          (physicalSiteIndex f) V z)
    htarget

/-- The reusable internal shape at surviving index `g`. -/
def physicalInternalLift (f : FirstScale.Fixed H) (V : Type) [Fintype V] (g : ℕ) :
    Shape (Shape.Group (span H) V) (physicalInternalEdges f V) g (baseDegree H - 1) :=
  DegreeRestore.liftZero (physicalInternal f V) g

/-- Apply the exact degree-restoration port construction with the fixed
first-scale router graph. -/
def restorePhysicalShape (f : FirstScale.Fixed H) {V E : Type}
    [Fintype V] [Fintype E] (g : ℕ)
    (S : Shape V E (g + span H) (D H)) :
    Shape (Shape.Group (span H) V) (E ⊕ physicalInternalEdges f V) g (baseDegree H) :=
  DegreeRestore.restore S (physicalInternalLift f V g) (power_D H)
    (Nat.two_pow_pos (FirstScale.initial H))

@[simp] theorem restorePhysicalShape_external_shift (f : FirstScale.Fixed H)
    {V E : Type} [Fintype V] [Fintype E] (g : ℕ)
    (S : Shape V E (g + span H) (D H)) (e : E) :
    (restorePhysicalShape f g S).shift (Sum.inl e) =
      DegreeRestore.retainedShift S e := rfl

@[simp] theorem restorePhysicalShape_internal_shift (f : FirstScale.Fixed H)
    {V E : Type} [Fintype V] [Fintype E] (g : ℕ)
    (S : Shape V E (g + span H) (D H)) (e : physicalInternalEdges f V) :
    (restorePhysicalShape f g S).shift (Sum.inr e) = 0 := rfl

end SuperlinearMcsp.RegularNetwork.Family

end
