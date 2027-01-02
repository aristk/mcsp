/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.GroupIndex
import SuperlinearMcsp.PhysicalBook
import SuperlinearMcsp.GraphEnergy
import SuperlinearMcsp.GlobalPrice

/-!
# Structural port bookkeeping for degree restoration

Split the old copy index into a surviving word and a group position. Each old
edge end is assigned to the group position named by its old degree label. An
internal shape uses all remaining ports, and the old shift is projected onto
the surviving word.
-/

set_option autoImplicit false

noncomputable section

namespace SuperlinearMcsp.DegreeRestore

open Router ShiftLeg BundleIndex RegularNetwork RegularNetwork.Shape Flow
open scoped Classical

variable {V E F : Type} {g t D d₀ : Nat}

abbrev Group (t : Nat) (V : Type) := Word t × V

/-- The surviving part of the old edge shift after `t` index bits are absorbed. -/
def retainedShift (S : Shape V E (g + t) D) (e : E) : Word g :=
  ((BundleIndex.join (rfl : g + t = g + t)).symm (S.shift e)).1

/-- Reinterpret each old slot label as the address of its responsible group
position, reserving the first output port for that old edge end. -/
def externalPort (S : Shape V E (g + t) D) (hd : D = 2 ^ t) :
    E × Fin 2 ≃ (Group t V) × Fin 1 where
  toFun x := (((finCongr hd (S.port x).2), (S.port x).1), 0)
  invFun x := S.port.symm (x.1.2, (finCongr hd).symm x.1.1)
  left_inv := by
    intro x
    simp
  right_inv := by
    rintro ⟨⟨j, v⟩, k⟩
    fin_cases k
    simp

/-- Split the output degree into one external port and `d₀-1` internal ports. -/
def degreeSlots (d₀ : Nat) (hd₀ : 0 < d₀) : Fin 1 ⊕ Fin (d₀ - 1) ≃ Fin d₀ :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Combine the old external ends with a regular internal shape. -/
def combinedPort (S : Shape V E (g + t) D)
    (I : Shape (Group t V) F g (d₀ - 1)) (hd : D = 2 ^ t) (hd₀ : 0 < d₀) :
    (E ⊕ F) × Fin 2 ≃ (Group t V) × Fin d₀ :=
  (Equiv.sumProdDistrib E F (Fin 2)).trans
    ((externalPort S hd).sumCongr I.port)
      |>.trans (Equiv.prodSumDistrib (Group t V) (Fin 1) (Fin (d₀ - 1))).symm
      |>.trans (Equiv.prodCongr (Equiv.refl _) (degreeSlots d₀ hd₀))

/-- The restored shape has the old edge shifts on their surviving bits and
zero shift on every internal edge. -/
def restore (S : Shape V E (g + t) D) (I : Shape (Group t V) F g (d₀ - 1))
    (hd : D = 2 ^ t) (hd₀ : 0 < d₀) :
    Shape (Group t V) (E ⊕ F) g d₀ where
  port := combinedPort S I hd hd₀
  shift := Sum.elim (retainedShift S) (fun _ ↦ 0)

@[simp] theorem restore_shift_external (S : Shape V E (g + t) D)
    (I : Shape (Group t V) F g (d₀ - 1)) (hd : D = 2 ^ t) (hd₀ : 0 < d₀)
    (e : E) : (restore S I hd hd₀).shift (Sum.inl e) = retainedShift S e := rfl

@[simp] theorem restore_shift_internal (S : Shape V E (g + t) D)
    (I : Shape (Group t V) F g (d₀ - 1)) (hd : D = 2 ^ t) (hd₀ : 0 < d₀)
    (e : F) : (restore S I hd hd₀).shift (Sum.inr e) = 0 := rfl

theorem restore_external_endpoint (S : Shape V E (g + t) D)
    (I : Shape (Group t V) F g (d₀ - 1)) (hd : D = 2 ^ t) (hd₀ : 0 < d₀)
    (e : E) (k : Fin 2) :
    (restore S I hd hd₀).port (Sum.inl e, k) =
      ((finCongr hd (S.port (e, k)).2, (S.port (e, k)).1),
        (⟨0, Nat.zero_lt_of_lt hd₀⟩ : Fin d₀)) := by
  simp [restore, combinedPort, externalPort, degreeSlots]
  apply Fin.ext
  rfl

theorem restore_internal_endpoint (S : Shape V E (g + t) D)
    (I : Shape (Group t V) F g (d₀ - 1)) (hd : D = 2 ^ t) (hd₀ : 0 < d₀)
    (e : F) (k : Fin 2) :
    ((restore S I hd hd₀).port (Sum.inr e, k)).1 = (I.port (e, k)).1 ∧
      ((restore S I hd hd₀).port (Sum.inr e, k)).2.val = (I.port (e, k)).2.val + 1 := by
  simp [restore, combinedPort, externalPort, degreeSlots, finSumFinEquiv]
  omega

theorem retainedShift_eq_reduced (S : Shape V E (g + t) D) (e : E) :
    retainedShift S e = (S.reduced (rfl : g + t = g + t)).shift e := rfl

/-! ### Bundling the wires over the absorbed position index -/

open Router GlobalPrice

/-- Width of one restored external edge: it contains all old wires whose
low position index is absorbed into the new group vertex. -/
def bundleWidth (w : Width (g + t) E) (x : Word g) (e : E) : ℕ :=
  ∑ j : Word t, w (BundleIndex.join (rfl : g + t = g + t) (x,j),e)

/-- The bundled width is at most the number of absorbed positions times the
old maximum width. -/
theorem bundleWidth_le (w : Width (g + t) E) (x : Word g) (e : E) (m : ℕ)
    (hm : ∀ i, w i ≤ m) : bundleWidth w x e ≤ 2 ^ t * m := by
  unfold bundleWidth
  calc
    _ ≤ ∑ _j : Word t, m := Finset.sum_le_sum (fun j _ ↦ hm _)
    _ = 2 ^ t * m := by simp [Router.Word, Nat.mul_comm]

/-- Convexity of the width power gives the sharp `D^(beta-1)` bundling
factor for each old edge. -/
theorem bundleWidth_power_le (w : Width (g + t) E) (x : Word g) (e : E) :
    slotPower (bundleWidth w x e) ≤ (2 ^ t : ℝ) ^ (Price.beta - 1) *
      ∑ j : Word t, slotPower (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e)) := by
  have hp := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Word t)))
    (f := fun j : Word t =>
      (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e) : ℝ))
    (p := Price.beta) (by linarith [Price.parameters.1])
    (by intro j hj; positivity)
  have hcast : (bundleWidth w x e : ℝ) =
      ∑ j : Word t, (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e) : ℝ) := by
    simp [bundleWidth, Nat.cast_sum]
  unfold slotPower
  rw [hcast]
  simpa [Router.Word] using hp

/-- Sum of bundled external wire powers, before applying the output
normalization. -/
theorem bundlePower_sum_le [Fintype E] (w : Width (g + t) E) :
    (∑ x : Word g, ∑ e : E, slotPower (bundleWidth w x e)) ≤
      (2 ^ t : ℝ) ^ (Price.beta - 1) *
        ∑ i : Word (g + t), ∑ e : E, slotPower (w (i,e)) := by
  calc
    _ ≤ ∑ x : Word g, ∑ e : E,
          ((2 ^ t : ℝ) ^ (Price.beta - 1) *
            ∑ j : Word t, slotPower (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e))) :=
      Finset.sum_le_sum (fun x _ ↦ Finset.sum_le_sum (fun e _ ↦ bundleWidth_power_le w x e))
    _ = (2 ^ t : ℝ) ^ (Price.beta - 1) *
          ∑ x : Word g, ∑ e : E, ∑ j : Word t,
            slotPower (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e)) := by
      simp_rw [Finset.mul_sum]
    _ = (2 ^ t : ℝ) ^ (Price.beta - 1) *
          ∑ i : Word (g + t), ∑ e : E, slotPower (w (i,e)) := by
      congr 1
      calc
        ∑ x : Word g, ∑ e : E, ∑ j : Word t,
            slotPower (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e))
            = ∑ e : E, ∑ x : Word g, ∑ j : Word t,
                slotPower (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e)) := by
              exact Finset.sum_comm
        _ = ∑ e : E, ∑ z : Word g × Word t,
                slotPower (w (BundleIndex.join (rfl : g + t = g + t) z,e)) := by
              congr 1
              funext e
              exact (Fintype.sum_prod_type'
                (fun x j ↦ slotPower (w (BundleIndex.join (rfl : g + t = g + t) (x,j),e)))).symm
        _ = ∑ e : E, ∑ i : Word (g + t), slotPower (w (i,e)) := by
              congr 1
              funext e
              exact Equiv.sum_comp (BundleIndex.join (rfl : g + t = g + t))
                (fun i : Word (g + t) ↦ slotPower (w (i,e)))
        _ = ∑ i : Word (g + t), ∑ e : E, slotPower (w (i,e)) := by
              exact Finset.sum_comm

/-- Put bundled external widths and a separately routed internal width on
the two summands of the restored edge type. -/
def restoredWidth (w : Width (g + t) E) (u : Width g F) : Width g (E ⊕ F) :=
  fun a ↦ Sum.elim (fun e ↦ bundleWidth w a.1 e) (fun f ↦ u (a.1,f)) a.2

@[simp] theorem restoredWidth_external (w : Width (g + t) E) (u : Width g F)
    (x : Word g) (e : E) : restoredWidth w u (x,Sum.inl e) = bundleWidth w x e := rfl

@[simp] theorem restoredWidth_internal (w : Width (g + t) E) (u : Width g F)
    (x : Word g) (e : F) : restoredWidth w u (x,Sum.inr e) = u (x,e) := rfl

/-- Maximum width after restoration, in terms of the old maximum and the
maximum internal template width. -/
theorem restoredWidth_le (w : Width (g + t) E) (u : Width g F) (m K : ℕ)
    (hm : ∀ i, w i ≤ m) (hK : ∀ i, u i ≤ K) (i : Word g × (E ⊕ F)) :
    restoredWidth w u i ≤ 2 ^ t * m + K := by
  rcases i with ⟨x,e|e⟩
  · rw [restoredWidth_external]
    exact (bundleWidth_le w x e m hm).trans (Nat.le_add_right _ _)
  · rw [restoredWidth_internal]
    exact (hK (x,e)).trans (Nat.le_add_left _ _)

/-- The raw power sum splits exactly into external and internal contributions. -/
theorem restoredPower_sum [Fintype E] [Fintype F]
    (w : Width (g + t) E) (u : Width g F) :
    (∑ i : Word g × (E ⊕ F), slotPower (restoredWidth w u i)) =
      (∑ x : Word g, ∑ e : E, slotPower (bundleWidth w x e)) +
        ∑ x : Word g, ∑ e : F, slotPower (u (x,e)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, restoredWidth,
    Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_add_distrib]

/-- The raw restored power sum is bounded by the bundling factor plus the
internal routing template's own power sum. -/
theorem restoredPower_sum_le [Fintype E] [Fintype F]
    (w : Width (g + t) E) (u : Width g F) :
    (∑ i : Word g × (E ⊕ F), slotPower (restoredWidth w u i)) ≤
      (2 ^ t : ℝ) ^ (Price.beta - 1) *
          ∑ i : Word (g + t) × E, slotPower (w i) +
        ∑ i : Word g × F, slotPower (u i) := by
  rw [restoredPower_sum]
  simpa only [Fintype.sum_prod_type] using
    add_le_add_left (bundlePower_sum_le w) (∑ x : Word g, ∑ e : F, slotPower (u (x,e)))

/-! ### Completing a subregular endpoint assignment -/

variable {A B : Type}

/-- The endpoints assigned to one vertex by a finite endpoint map. -/
abbrev Fiber [DecidableEq V] (p : A → V) (v : V) := {a : A // p a = v}

/-- The number of earlier endpoints at the same vertex in the fixed finite
enumeration of all endpoints. -/
def endpointRank [Fintype A] [DecidableEq A] (p : A → V) (a : A) : ℕ :=
  (Finset.univ.filter fun b : A => p b = p a ∧
    (Fintype.equivFin A b).val < (Fintype.equivFin A a).val).card

/-- The rank is a valid local slot whenever the vertex has at most `d` ends. -/
theorem endpointRank_lt [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
    (p : A → V) (d : ℕ) (hcard : ∀ v, Fintype.card (Fiber p v) ≤ d) (a : A) :
    endpointRank p a < d := by
  let prev : Finset A := Finset.univ.filter fun b =>
    p b = p a ∧ (Fintype.equivFin A b).val < (Fintype.equivFin A a).val
  let fiber : Finset A := Finset.univ.filter fun b => p b = p a
  have hsub : prev ⊂ fiber := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
    · intro heq
      have ha : a ∈ fiber := by simp [fiber]
      have hna : a ∉ prev := by simp [prev]
      apply hna
      rw [← heq] at ha
      exact ha
  have hlt : prev.card < fiber.card := Finset.card_lt_card hsub
  have hfiber : fiber.card = Fintype.card (Fiber p (p a)) := by
    symm
    rw [Fintype.card_subtype]
  have hlt' : endpointRank p a < Fintype.card (Fiber p (p a)) := by
    simpa [endpointRank, prev, hfiber] using hlt
  exact lt_of_lt_of_le hlt' (hcard (p a))

/-- The local ranks distinguish endpoints at the same vertex. -/
theorem endpointRank_injective [Fintype A] [DecidableEq A]
    (p : A → V) {a b : A} (hv : p a = p b)
    (hr : endpointRank p a = endpointRank p b) : a = b := by
  by_contra hab
  have hidx : (Fintype.equivFin A a).val ≠ (Fintype.equivFin A b).val := by
    intro heq
    apply hab
    apply (Fintype.equivFin A).injective
    exact Fin.ext heq
  rcases lt_or_gt_of_ne hidx with hlt | hgt
  · let pa : Finset A := Finset.univ.filter fun x =>
      p x = p a ∧ (Fintype.equivFin A x).val < (Fintype.equivFin A a).val
    let pb : Finset A := Finset.univ.filter fun x =>
      p x = p b ∧ (Fintype.equivFin A x).val < (Fintype.equivFin A b).val
    have hsub : pa ⊂ pb := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hx⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx.1.trans hv, lt_trans hx.2 hlt⟩⟩
      · intro heq
        have habmem : a ∈ pb := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hv, hlt⟩
        have hanmem : a ∉ pa := by simp [pa]
        apply hanmem
        rw [← heq] at habmem
        exact habmem
    have hc : endpointRank p a < endpointRank p b := by
      simpa [endpointRank, pa, pb] using Finset.card_lt_card hsub
    omega
  · let pa : Finset A := Finset.univ.filter fun x =>
      p x = p a ∧ (Fintype.equivFin A x).val < (Fintype.equivFin A a).val
    let pb : Finset A := Finset.univ.filter fun x =>
      p x = p b ∧ (Fintype.equivFin A x).val < (Fintype.equivFin A b).val
    have hsub : pb ⊂ pa := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hx⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx.1.trans hv.symm, lt_trans hx.2 hgt⟩⟩
      · intro heq
        have habmem : b ∈ pa := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hv.symm, hgt⟩
        have hbnmem : b ∉ pb := by simp [pb]
        apply hbnmem
        rw [← heq] at habmem
        exact habmem
    have hc : endpointRank p b < endpointRank p a := by
      simpa [endpointRank, pa, pb] using Finset.card_lt_card hsub
    omega

/-- Place the endpoints at a vertex in distinct slots, using their ranks in
the fixed enumeration of the complete endpoint set. -/
def endpointEmbedding [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
    (p : A → V) (d : ℕ) (hcard : ∀ v, Fintype.card (Fiber p v) ≤ d) : A ↪ V × Fin d where
  toFun a := (p a, ⟨endpointRank p a, endpointRank_lt p d hcard a⟩)
  inj' := by
    intro a b hab
    have hv : p a = p b := congrArg Prod.fst hab
    have hr : endpointRank p a = endpointRank p b := congrArg (fun x : V × Fin d => x.2.val) hab
    exact endpointRank_injective p hv hr

/-- The unused output slots of an injective endpoint placement. -/
abbrev Unused (e : A ↪ B) := {b : B // b ∉ Set.range e}

noncomputable instance unusedFintype [Fintype B] [DecidableEq B] (e : A ↪ B) :
    Fintype (Unused e) := Fintype.ofFinite _

/-- Split the output slots into the old endpoints and the unused slots. -/
def endpointCompletion [DecidableEq B] (e : A ↪ B) : A ⊕ Unused e ≃ B where
  toFun
    | Sum.inl a => e a
    | Sum.inr b => b.1
  invFun b :=
    if h : ∃ a, e a = b then Sum.inl (Classical.choose h)
    else Sum.inr ⟨b, by
      intro hb
      apply h
      rcases hb with ⟨a, ha⟩
      exact ⟨a, ha⟩⟩
  left_inv := by
    intro x
    rcases x with a | b
    · simp
    · have h : ¬ ∃ a, e a = b.1 := by
        intro hx
        exact b.2 ⟨Classical.choose hx, Classical.choose_spec hx⟩
      simp [h]
  right_inv := by
    intro b
    by_cases h : ∃ a, e a = b
    · have hc : e (Classical.choose h) = b := Classical.choose_spec h
      simp [h, hc]
    · simp [h]

/-- If both the old endpoint set and the port set have even cardinality,
then the unused ports can be paired into edges. -/
theorem unused_even [Fintype A] [Fintype B] [DecidableEq B] (e : A ↪ B)
    (ha : 2 ∣ Fintype.card A) (hb : 2 ∣ Fintype.card B) :
    2 ∣ Fintype.card (Unused e) := by
  have hsum : Fintype.card A + Fintype.card (Unused e) = Fintype.card B := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (endpointCompletion e)
  rcases ha with ⟨a, ha⟩
  rcases hb with ⟨b, hb⟩
  refine ⟨b - a, ?_⟩
  omega

def paddingEdges [Fintype A] [Fintype B] (_e : A ↪ B) :=
  Fin ((Fintype.card B - Fintype.card A) / 2)

/-- Pair the unused slots with a canonically sized set of padding edges. -/
def paddingToUnused [Fintype A] [Fintype B] [DecidableEq B] (e : A ↪ B)
    (ha : 2 ∣ Fintype.card A) (hb : 2 ∣ Fintype.card B) :
    (paddingEdges e × Fin 2) ≃ Unused e := by
  letI : Fintype (Unused e) := Fintype.ofFinite _
  letI : Fintype (paddingEdges e) := by
    dsimp [paddingEdges]
    infer_instance
  letI : Fintype (paddingEdges e × Fin 2) := inferInstance
  exact Fintype.equivOfCardEq (show Fintype.card (paddingEdges e × Fin 2) = Fintype.card (Unused e) from by
    have hsum : Fintype.card A + Fintype.card (Unused e) = Fintype.card B := by
      simpa only [Fintype.card_sum] using Fintype.card_congr (endpointCompletion e)
    have hmiss : Fintype.card (Unused e) = Fintype.card B - Fintype.card A := by omega
    have he := unused_even e ha hb
    rw [hmiss] at he
    rcases he with ⟨k, hk⟩
    have hk' : (Fintype.card B - Fintype.card A) / 2 = k := by omega
    change Fintype.card (Fin ((Fintype.card B - Fintype.card A) / 2) × Fin 2) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hk']
    rw [hmiss, hk]
    simp [Nat.mul_comm])

/-- Extend a subregular endpoint assignment to an exact regular port
equivalence by pairing all unused slots. -/
def completeEndpointPort [Fintype E] [Fintype B] [DecidableEq B]
    (e : E × Fin 2 ↪ B) (ha : 2 ∣ Fintype.card (E × Fin 2))
    (hb : 2 ∣ Fintype.card B) :
    (E ⊕ paddingEdges e) × Fin 2 ≃ B :=
  (Equiv.sumProdDistrib E (paddingEdges e) (Fin 2)).trans
    ((Equiv.sumCongr (Equiv.refl _) (paddingToUnused e ha hb)).trans
      (endpointCompletion e))

/-- Build an exact-degree shape from an endpoint map with at most `d` ends
at each vertex. The new edges pair all remaining ports and have zero shift. -/
def paddedShape [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    (p : E × Fin 2 → V) (d : ℕ)
    (hdeg : ∀ v, Flow.endsAt p v ≤ d) (heven : 2 ∣ Fintype.card (V × Fin d)) :
    Shape V (E ⊕ paddingEdges (endpointEmbedding p d (fun v ↦ by
      rw [← Flow.ends_count p v]
      exact hdeg v))) 0 d where
  port :=
    completeEndpointPort
      (endpointEmbedding p d (fun v ↦ by
        rw [← Flow.ends_count p v]
        exact hdeg v))
      (by
        refine ⟨Fintype.card E, ?_⟩
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega)
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using heven)
  shift := fun _ ↦ 0

@[simp] theorem paddedShape_old_vertex [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    (p : E × Fin 2 → V) (d : ℕ) (hdeg : ∀ v, Flow.endsAt p v ≤ d)
    (heven : 2 ∣ Fintype.card (V × Fin d)) (e : E) (k : Fin 2) :
    ((paddedShape p d hdeg heven).port (Sum.inl e, k)).1 = p (e, k) := by
  change (endpointEmbedding p d (fun v ↦ by
    rw [← Flow.ends_count p v]
    exact hdeg v) (e, k)).1 = p (e, k)
  rfl

theorem paddedShape_shift_zero [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    (p : E × Fin 2 → V) (d : ℕ) (hdeg : ∀ v, Flow.endsAt p v ≤ d)
    (heven : 2 ∣ Fintype.card (V × Fin d))
    (e : E ⊕ paddingEdges (endpointEmbedding p d (fun v ↦ by
      rw [← Flow.ends_count p v]
      exact hdeg v))) :
    (paddedShape p d hdeg heven).shift e = 0 := rfl

/-! ### Repeating a fixed router graph inside every old vertex -/

/-- Copy an endpoint assignment on `X` independently at every old vertex. -/
def replicateEnds {X Q : Type} (ix : X ≃ Word t) (p : Q × Fin 2 → X) :
    (V × Q) × Fin 2 → Word t × V :=
  fun a ↦ (ix (p (a.1.2,a.2)), a.1.1)

/-- The endpoints of one copied graph at `(i,v)` are in bijection with the
original router endpoints at `ix.symm i`. -/
def replicateFiberEquiv {X Q : Type} [DecidableEq X] [DecidableEq V]
    (ix : X ≃ Word t) (p : Q × Fin 2 → X) (x : X) (v : V) :
    {a : (V × Q) × Fin 2 // replicateEnds ix p a = (ix x,v)} ≃
      {a : Q × Fin 2 // p a = x} where
  toFun a :=
    ⟨(a.1.1.2,a.1.2), by
      have hv : a.1.1.1 = v := congrArg Prod.snd a.2
      have hx : ix (p (a.1.1.2,a.1.2)) = ix x := congrArg Prod.fst a.2
      exact ix.injective hx⟩
  invFun a :=
    ⟨((v,a.1.1),a.1.2), by
      exact Prod.ext (congrArg ix a.2) rfl⟩
  left_inv := by
    rintro ⟨⟨⟨v',q⟩,k⟩,h⟩
    apply Subtype.ext
    have hv : v' = v := congrArg Prod.snd h
    simp [hv]
  right_inv := by
    rintro ⟨⟨q,k⟩,h⟩
    apply Subtype.ext
    rfl

theorem replicateEnds_degree {X Q : Type} [Fintype V] [Fintype Q]
    [DecidableEq X] [DecidableEq V] (ix : X ≃ Word t)
    (p : Q × Fin 2 → X) (x : X) (v : V) :
    Flow.endsAt (replicateEnds ix p) (ix x,v) = Flow.endsAt p x := by
  calc
    Flow.endsAt (replicateEnds ix p) (ix x,v) =
        Fintype.card {a : (V × Q) × Fin 2 // replicateEnds ix p a = (ix x,v)} :=
      Flow.ends_count (replicateEnds ix p) (ix x,v)
    _ = Fintype.card {a : Q × Fin 2 // p a = x} :=
      Fintype.card_congr (replicateFiberEquiv ix p x v)
    _ = Flow.endsAt p x := (Flow.ends_count p x).symm

/-- Reuse a zero-shift shape at every surviving word index. -/
def liftZero {U K : Type} (S : Shape U K 0 d₀) (g : ℕ) : Shape U K g d₀ where
  port := S.port
  shift := fun _ ↦ 0

@[simp] theorem liftZero_port {U K : Type} (S : Shape U K 0 d₀) (g : ℕ)
    (e : K) (k : Fin 2) : (liftZero S g).port (e,k) = S.port (e,k) := rfl

@[simp] theorem liftZero_shift {U K : Type} (S : Shape U K 0 d₀) (g : ℕ)
    (e : K) : (liftZero S g).shift e = 0 := rfl

/-- One fixed physical router graph is copied into every old vertex and
completed to internal degree `2^16 * B - 1`. -/
def physicalCopyPosition {a j B t : ℕ} {hp : 2 ^ j ≤ a + j}
    (book : Flow.PhysicalBook hp B) (ix : Site a j ≃ Word t) (V : Type) :
    (V × Flow.PhysicalEdges book.shiftNet) × Fin 2 → Word t × V :=
  replicateEnds (V := V) ix book.position

theorem physicalCopyDegree {a j B t : ℕ} {hp : 2 ^ j ≤ a + j}
    (book : Flow.PhysicalBook hp B) (hB : 1 ≤ B) (ix : Site a j ≃ Word t)
    (V : Type) [Fintype V] [DecidableEq V] (z : Word t × V) :
    Flow.endsAt (physicalCopyPosition book ix V) z ≤ 2 ^ 16 * B - 1 := by
  classical
  have hc : Flow.endsAt (physicalCopyPosition book ix V) z =
      Flow.endsAt book.position (ix.symm z.1) := by
    rcases z with ⟨i,v⟩
    simpa [physicalCopyPosition] using
      replicateEnds_degree (V := V) ix book.position (ix.symm i) v
  rw [hc]
  have hd := book.degree hB (ix.symm z.1)
  have hlt : Flow.endsAt book.position (ix.symm z.1) < 2 ^ 16 * B := by omega
  exact Nat.le_sub_one_of_lt hlt

theorem physicalCopyFiberBound {a j B t : ℕ} {hp : 2 ^ j ≤ a + j}
    (book : Flow.PhysicalBook hp B) (hB : 1 ≤ B) (ix : Site a j ≃ Word t)
    (V : Type) [Fintype V] [DecidableEq V] :
    ∀ z, Fintype.card (Fiber (physicalCopyPosition book ix V) z) ≤ 2 ^ 16 * B - 1 := by
  classical
  intro z
  rw [← Flow.ends_count (physicalCopyPosition book ix V) z]
  exact physicalCopyDegree book hB ix V z

def physicalInternalShape {a j B t : ℕ} {hp : 2 ^ j ≤ a + j}
    (book : Flow.PhysicalBook hp B) (hB : 1 ≤ B) (ix : Site a j ≃ Word t)
    (V : Type) [Fintype V] (hwordEven : 2 ∣ Fintype.card (Word t)) :
    Shape (Word t × V)
      ((V × Flow.PhysicalEdges book.shiftNet) ⊕
        paddingEdges (endpointEmbedding
          (physicalCopyPosition book ix V) (2 ^ 16 * B - 1)
          (physicalCopyFiberBound book hB ix V)))
      0 (2 ^ 16 * B - 1) := by
  classical
  have hpowEven : 2 ∣ 2 ^ t := by
    simpa only [Router.Word, Fintype.card_fin] using hwordEven
  have htarget : 2 ∣ Fintype.card ((Word t × V) × Fin (2 ^ 16 * B - 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpowEven _) _
  exact paddedShape (physicalCopyPosition book ix V) (2 ^ 16 * B - 1)
    (physicalCopyDegree book hB ix V) htarget

@[simp] theorem physicalInternalShape_old_endpoint {a j B t : ℕ}
    {hp : 2 ^ j ≤ a + j} (book : Flow.PhysicalBook hp B) (hB : 1 ≤ B)
    (ix : Site a j ≃ Word t) (V : Type) [Fintype V]
    (hwordEven : 2 ∣ Fintype.card (Word t)) (v : V)
    (e : Flow.PhysicalEdges book.shiftNet) (k : Fin 2) :
    ((physicalInternalShape book hB ix V hwordEven).port (Sum.inl (v,e),k)).1 =
      (ix (book.position (e,k)),v) := by
  classical
  change (endpointEmbedding (physicalCopyPosition book ix V) (2 ^ 16 * B - 1)
      (physicalCopyFiberBound book hB ix V)
      ((v,e),k)).1 = _
  rfl

/-- Retain the same fixed router graph at every surviving word index. -/
def physicalInternalLift {a j B t g : ℕ} {hp : 2 ^ j ≤ a + j}
    (book : Flow.PhysicalBook hp B) (hB : 1 ≤ B) (ix : Site a j ≃ Word t)
    (V : Type) [Fintype V] (hwordEven : 2 ∣ Fintype.card (Word t)) :
    Shape (Word t × V)
      ((V × Flow.PhysicalEdges book.shiftNet) ⊕
        paddingEdges (endpointEmbedding
          (physicalCopyPosition book ix V) (2 ^ 16 * B - 1)
          (physicalCopyFiberBound book hB ix V)))
      g (2 ^ 16 * B - 1) :=
  liftZero (physicalInternalShape book hB ix V hwordEven) g

end SuperlinearMcsp.DegreeRestore
