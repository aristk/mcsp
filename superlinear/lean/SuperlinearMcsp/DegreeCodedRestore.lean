/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.DegreeRestoreShape
import SuperlinearMcsp.GraphCodebook
import SuperlinearMcsp.SignedPackingRealization

/-!
# Coded degree restoration router implementation and compression theorem
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace SuperlinearMcsp.DegreeCodedRestore

open Router ShiftLeg DegreeRestore RegularNetwork RegularNetwork.Shape Flow
open RegularNetwork.Family RestoreRoutes GraphPackets WordRead LocalChart LocalProduct GlobalPrice Price
open scoped Classical

variable {H₀ : ℕ}

abbrev RestoreLabel (H₀ b : ℕ) :=
  Word (span H₀) × Word (span H₀) × (Word (span H₀) × Word (span H₀) → Word b)

def restoreK (H₀ : ℕ) : ℕ := 2 * span H₀ + D H₀ * D H₀

def labelCode (H₀ b : ℕ) : ListCode (RestoreLabel H₀ b) (restoreK H₀ * (b + 1)) := by
  have h_bound : span H₀ + (span H₀ + b * (D H₀ * D H₀)) ≤ restoreK H₀ * (b + 1) := by
    unfold restoreK
    have h1 : span H₀ + (span H₀ + b * (D H₀ * D H₀)) ≤ 2 * span H₀ + D H₀ * D H₀ * b := by
      rw [Nat.mul_comm b (D H₀ * D H₀)]
      omega
    have h2 : 2 * span H₀ + D H₀ * D H₀ * b ≤ (2 * span H₀ + D H₀ * D H₀) * (b + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    exact h1.trans h2
  have h_card : Fintype.card (RestoreLabel H₀ b) ≤ 2 ^ (restoreK H₀ * (b + 1)) := by
    simp only [RestoreLabel, Router.Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    simpa [power_D H₀] using h_bound
  exact Classical.choice (ListCode.exists_code h_card)

def restorePatch (f : FirstScale.Fixed H₀) (b : ℕ) :
    RestoreLabel H₀ b → Patch 1 (D H₀) (baseDegree H₀) (ZMod 2) :=
  fun ⟨a, sh_lo, d⟩ old new ↦
    let d_site (st : Site f.a H₀.log2 × Site f.a H₀.log2) : ℕ :=
      (d (physicalSiteIndex f st.1, physicalSiteIndex f st.2)).val
    let P := Panel.make (physicalRoute_routes f d_site)
    let oldBus : LocalProduct.Bus (demandWidth f d_site) := fun st_k ↦
      if st_k.2 = 0 then
        fun i ↦ (old (0, finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2))).getD i.val false
      else
        let parts := Packet.unpack
          (List.ofFn (fun j : Word (span H₀) ↦ (d (ShiftLeg.xor j sh_lo, a)).val))
          (new ⟨0, Nat.two_pow_pos _⟩)
        fun i ↦ (parts.getD (ShiftLeg.xor (physicalSiteIndex f st_k.1.1) sh_lo).val []).getD i.val false
    let newBus : LocalProduct.Bus (routeCap f d_site) := fun pe ↦
      if h : ∃ k : Fin 2, physLeg f pe k = (physicalSiteIndex f).symm a then
        fun i ↦ (new (baseSlot f pe h.choose)).getD i.val false
      else
        fun _ ↦ false
    P.rule ((physicalSiteIndex f).symm a) (oldBus, newBus)

def groupE (H₀ g : ℕ) (V : Type) :
    Shape.Group (g + span H₀) V ≃ Shape.Group g (Shape.Group (span H₀) V) × Fin 1 where
  toFun x :=
    let xa := (BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm x.1
    ((xa.1, (xa.2, x.2)), 0)
  invFun y := (BundleIndex.join (rfl : g + span H₀ = g + span H₀) (y.1.1, y.1.2.1), y.1.2.2)
  left_inv x := by
    rcases x with ⟨x1, v⟩
    simp
  right_inv y := by
    rcases y with ⟨⟨x_hi, ⟨a, v⟩⟩, k⟩
    fin_cases k
    simp

def labelOf (_f : FirstScale.Fixed H₀) {V E : Type} {g b : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) (hw : ∀ i, w i < 2 ^ b) :
    Shape.Group g (Shape.Group (span H₀) V) → RestoreLabel H₀ b :=
  fun ⟨x_hi, (a, v)⟩ ↦
    let e_k := S.port.symm (v, finCongr (power_D H₀).symm a)
    let sh_lo := if e_k.2 = 0 then 0 else
      ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2
    let d (ij : Word (span H₀) × Word (span H₀)) : Word b :=
      ⟨physicalDemand S w x_hi v ij.1 ij.2,
        show physicalDemand S w x_hi v ij.1 ij.2 < 2 ^ b from hw _⟩
    (a, sh_lo, d)

/-! ### Incidence and bit-packing helpers -/

private theorem incidence_bundle_at {V E : Type} {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (x_hi : Word g) (v : V) (a₁ a₂ : Word (span H₀)) :
    let e_k := S.port.symm (v, finCongr (power_D H₀).symm a₂)
    let sh_hi := if e_k.2 = 0 then 0 else retainedShift S e_k.1
    let sh_lo := if e_k.2 = 0 then 0 else
      ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2
    S.incidence.symm (BundleIndex.join rfl (x_hi, a₁), v, finCongr (power_D H₀).symm a₂) =
      ((BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, ShiftLeg.xor a₁ sh_lo), e_k.1), e_k.2) := by
  intro e_k sh_hi sh_lo
  apply S.incidence.injective
  rw [Equiv.apply_symm_apply]
  symm
  change (S.side (BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, ShiftLeg.xor a₁ sh_lo)) e_k.1 e_k.2,
    S.port (e_k.1, e_k.2)) = _
  have hport : S.port (e_k.1, e_k.2) = (v, finCongr (power_D H₀).symm a₂) :=
    S.port.apply_symm_apply (v, finCongr (power_D H₀).symm a₂)
  have hside : S.side (BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, ShiftLeg.xor a₁ sh_lo)) e_k.1 e_k.2 =
      BundleIndex.join rfl (x_hi, a₁) := by
    by_cases hk : e_k.2 = 0
    · simp [Shape.side, hk, sh_hi, sh_lo]
    · simp only [Shape.side, hk, ite_false, sh_hi, sh_lo]
      have hsh : BundleIndex.join (rfl : g + span H₀ = g + span H₀)
          (retainedShift S e_k.1,
            ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2) =
          S.shift e_k.1 :=
        (BundleIndex.join (rfl : g + span H₀ = g + span H₀)).apply_symm_apply (S.shift e_k.1)
      have hjoin : BundleIndex.join (rfl : g + span H₀ = g + span H₀)
          (ShiftLeg.xor x_hi (retainedShift S e_k.1),
            ShiftLeg.xor a₁ ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2) =
          ShiftLeg.xor (BundleIndex.join rfl (x_hi, a₁)) (S.shift e_k.1) := by
        calc
          _ = BundleIndex.join (rfl : g + span H₀ = g + span H₀)
                (ShiftLeg.change (x_hi, a₁)
                  (retainedShift S e_k.1,
                    ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2)) := rfl
          _ = ShiftLeg.xor (BundleIndex.join rfl (x_hi, a₁))
                (BundleIndex.join (rfl : g + span H₀ = g + span H₀)
                  (retainedShift S e_k.1,
                    ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2)) :=
            BundleIndex.join_xor rfl (x_hi, a₁) _
          _ = _ := by rw [hsh]
      rw [hjoin, ShiftLeg.cancel]
  exact Prod.ext hside hport

private theorem physicalDemand_eq_bundle_at {V E : Type} {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E)
    (x_hi : Word g) (v : V) (a₁ a₂ : Word (span H₀)) :
    let e_k := S.port.symm (v, finCongr (power_D H₀).symm a₂)
    let sh_hi := if e_k.2 = 0 then 0 else retainedShift S e_k.1
    let sh_lo := if e_k.2 = 0 then 0 else
      ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2
    physicalDemand S w x_hi v a₁ a₂ =
      w (BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, ShiftLeg.xor a₁ sh_lo), e_k.1) := by
  intro e_k sh_hi sh_lo
  unfold physicalDemand
  rw [incidence_bundle_at S x_hi v a₁ a₂]

private theorem restoreShape_external_shift (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    (g : ℕ) (S : Shape V E (g + span H₀) (D H₀)) (e : E) :
    (restoreShape f g S).shift (Sum.inl e) = retainedShift S e := rfl

private theorem restoreShape_internal_shift (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    (g : ℕ) (S : Shape V E (g + span H₀) (D H₀)) (e : V × BaseIntEdges f) :
    (restoreShape f g S).shift (Sum.inr e) = 0 := rfl

private theorem getD_ofFn_cast {n m : ℕ} (h : n = m) (f : Fin m → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f ⟨i.val, h ▸ i.isLt⟩ := by
  subst h
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem cut_eq_of_end_eq {E : Type} {g : ℕ}
    {w : Width (g + span H₀) E}
    (x : Cut w) {y₁ y₂ : (Word (g + span H₀) × E) × Fin 2} (h : y₁ = y₂)
    (i : Fin (w y₁.1)) :
    x y₂ ⟨i.val, h ▸ i.isLt⟩ = x y₁ i := by
  subst h
  rfl

private theorem unpack_getD_eq_chunk {n m : ℕ} (len₁ len₂ : Fin n → ℕ) (hlen : len₁ = len₂)
    (z₀ : PairProtocol.Bits (∑ j, len₂ j)) (bs : WordRead.Bits) (hbs : bs = List.ofFn z₀)
    (j₀ : Fin n) (hm : m = len₂ j₀) (i : Fin m) :
    ((Packet.unpack (List.ofFn len₁) bs).getD j₀.val []).getD i.val false =
      chunkEquiv len₂ z₀ j₀ ⟨i.val, hm ▸ i.isLt⟩ := by
  subst hlen hbs hm
  rfl

private def globalOld (f : FirstScale.Fixed H₀) {V E : Type} {g : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E)
    (x : Cut w) (z_ext : ∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2))
    (x_hi : Word g) (v : V) :
    LocalProduct.Bus (demandWidth f (physicalSiteDemand f S w x_hi v)) := fun st_k ↦
  if st_k.2 = 0 then
    fun i ↦ x (S.endPort.symm
      ((BundleIndex.join rfl (x_hi, physicalSiteIndex f st_k.1.1), v),
       finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2)))
      ⟨i.val, show i.val < RegularNetwork.ends w (S.endPort.symm
        ((BundleIndex.join rfl (x_hi, physicalSiteIndex f st_k.1.1), v),
         finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2))) from i.isLt⟩
  else
    let e_k := S.port.symm (v, finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2))
    let sh_hi := if e_k.2 = 0 then 0 else retainedShift S e_k.1
    let sh_lo := if e_k.2 = 0 then 0 else
      ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2
    let j := ShiftLeg.xor (physicalSiteIndex f st_k.1.1) sh_lo
    let chunk := chunkEquiv
      (fun j' : Word (span H₀) ↦ w (BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, j'), e_k.1))
      (z_ext (ShiftLeg.xor x_hi sh_hi, e_k.1))
    fun i ↦ chunk j ⟨i.val, (physicalDemand_eq_bundle_at S w x_hi v
      (physicalSiteIndex f st_k.1.1) (physicalSiteIndex f st_k.1.2)) ▸ i.isLt⟩

private theorem unpack_eq_globalOld_one {V E : Type} {g : ℕ}
    (f : FirstScale.Fixed H₀) (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E)
    (x : Cut w) (z_ext : ∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2))
    (x_hi : Word g) (v : V) (s₁ s₂ : Site f.a H₀.log2) (a : Word (span H₀))
    (ha : physicalSiteIndex f s₂ = a) (bs : WordRead.Bits)
    (hbs : bs = List.ofFn (z_ext (ShiftLeg.xor x_hi
      (let e_k := S.port.symm (v, finCongr (power_D H₀).symm a)
       if e_k.2 = 0 then 0 else retainedShift S e_k.1),
      (S.port.symm (v, finCongr (power_D H₀).symm a)).1)))
    (h1 : (⟨(s₁, s₂), (1 : Fin 2)⟩ : DemandEnd f).2 ≠ 0) :
    (fun i : Fin (physicalSiteDemand f S w x_hi v (s₁, s₂)) ↦
      ((Packet.unpack
        (List.ofFn (fun j : Word (span H₀) ↦ physicalDemand S w x_hi v
          (ShiftLeg.xor j
            (let e_k := S.port.symm (v, finCongr (power_D H₀).symm a)
             if e_k.2 = 0 then 0 else
               ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2)) a))
        bs).getD
        (ShiftLeg.xor (physicalSiteIndex f s₁)
          (let e_k := S.port.symm (v, finCongr (power_D H₀).symm a)
           if e_k.2 = 0 then 0 else
             ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2)).val
        []).getD i.val false) =
    globalOld f S w x z_ext x_hi v ((s₁, s₂), 1) := by
  subst ha
  dsimp only [globalOld]
  rw [ite_eq_right h1]
  set e_k := S.port.symm (v, finCongr (power_D H₀).symm (physicalSiteIndex f s₂))
  set sh_hi := if e_k.2 = 0 then (0 : Word g) else retainedShift S e_k.1
  set sh_lo := if e_k.2 = 0 then (0 : Word (span H₀)) else
    ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2
  let len₁ : Word (span H₀) → ℕ := fun j ↦
    physicalDemand S w x_hi v (ShiftLeg.xor j sh_lo) (physicalSiteIndex f s₂)
  let len₂ : Word (span H₀) → ℕ := fun j ↦
    w (BundleIndex.join (rfl : g + span H₀ = g + span H₀) (ShiftLeg.xor x_hi sh_hi, j), e_k.1)
  have hlen : len₁ = len₂ := by
    funext j
    have heq := physicalDemand_eq_bundle_at S w x_hi v (ShiftLeg.xor j sh_lo) (physicalSiteIndex f s₂)
    simpa [len₁, len₂, e_k, sh_hi, sh_lo, ShiftLeg.cancel] using heq
  have hm : physicalSiteDemand f S w x_hi v (s₁, s₂) = len₂ (ShiftLeg.xor (physicalSiteIndex f s₁) sh_lo) := by
    have heq := physicalDemand_eq_bundle_at S w x_hi v (physicalSiteIndex f s₁) (physicalSiteIndex f s₂)
    simpa [physicalSiteDemand, len₂, e_k, sh_hi, sh_lo] using heq
  funext i
  exact unpack_getD_eq_chunk len₁ len₂ hlen (z_ext (ShiftLeg.xor x_hi sh_hi, e_k.1)) bs hbs
    (ShiftLeg.xor (physicalSiteIndex f s₁) sh_lo) hm i

/-! ### Helper A (`panel_agree_at`) -/

private theorem panel_agree_at (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] {g b : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) (hw : ∀ i, w i < 2 ^ b)
    (x : Cut w) (z : Fields (outWidth f S w)) (x_hi : Word g) (v : V) (a : Word (span H₀)) :
    let d_site := physicalSiteDemand f S w x_hi v
    let P := Panel.make (physicalRoute_routes f d_site)
    let z_ext : ∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2) :=
      fun p ↦ z (p.1, Sum.inl p.2)
    let globalNew : LocalProduct.Bus (routeCap f d_site) :=
      fun pe ↦ z (x_hi, Sum.inr (v, Sum.inl pe))
    restorePatch f b (labelOf f S w hw (x_hi, (a, v)))
      (localView S w (groupE H₀ g V) x (x_hi, (a, v)))
      ((restoreShape f g S).panel (outWidth f S w) (x_hi, (a, v)) z) =
    P.rule ((physicalSiteIndex f).symm a) (globalOld f S w x z_ext x_hi v, globalNew) := by
  intro d_site P z_ext globalNew
  set e_k := S.port.symm (v, finCongr (power_D H₀).symm a)
  set sh_hi := if e_k.2 = 0 then (0 : Word g) else retainedShift S e_k.1
  set sh_lo := if e_k.2 = 0 then (0 : Word (span H₀)) else
    ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2
  let oldBus : LocalProduct.Bus (demandWidth f d_site) := fun st_k ↦
    if st_k.2 = 0 then
      fun i ↦ (localView S w (groupE H₀ g V) x (x_hi, (a, v))
        (0, finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2))).getD i.val false
    else
      let parts := Packet.unpack
        (List.ofFn (fun j : Word (span H₀) ↦ physicalDemand S w x_hi v (ShiftLeg.xor j sh_lo) a))
        ((restoreShape f g S).panel (outWidth f S w) (x_hi, (a, v)) z ⟨0, Nat.two_pow_pos _⟩)
      fun i ↦ (parts.getD (ShiftLeg.xor (physicalSiteIndex f st_k.1.1) sh_lo).val []).getD i.val false
  let newBus : LocalProduct.Bus (routeCap f d_site) := fun pe ↦
    if h : ∃ k : Fin 2, physLeg f pe k = (physicalSiteIndex f).symm a then
      fun i ↦ ((restoreShape f g S).panel (outWidth f S w) (x_hi, (a, v)) z
        (baseSlot f pe h.choose)).getD i.val false
    else
      fun _ ↦ false
  change P.rule ((physicalSiteIndex f).symm a) (oldBus, newBus) =
    P.rule ((physicalSiteIndex f).symm a) (globalOld f S w x z_ext x_hi v, globalNew)
  apply P.localRule ((physicalSiteIndex f).symm a)
  refine ⟨?_, ?_⟩
  · intro st_k hown
    change demandOwner f st_k = (physicalSiteIndex f).symm a at hown
    by_cases hside : st_k.2 = 0
    · have ha1 : physicalSiteIndex f st_k.1.1 = a := by
        have hs : st_k.1.1 = (physicalSiteIndex f).symm a := by
          simpa [demandOwner, hside] using hown
        rw [hs]
        simp
      have h_end :
          S.endPort.symm ((BundleIndex.join rfl (x_hi, physicalSiteIndex f st_k.1.1), v),
            finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2)) =
          S.endPort.symm ((BundleIndex.join rfl (x_hi, a), v),
            finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2)) :=
        congrArg (fun u ↦ S.endPort.symm ((BundleIndex.join rfl (x_hi, u), v),
          finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2))) ha1
      dsimp only [oldBus, globalOld]
      rw [ite_eq_left hside, ite_eq_left hside]
      funext i
      have h_lv : localView S w (groupE H₀ g V) x (x_hi, (a, v))
            (0, finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2)) =
          List.ofFn (x (S.endPort.symm ((BundleIndex.join rfl (x_hi, a), v),
            finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2)))) := rfl
      let y₁ := S.endPort.symm ((BundleIndex.join rfl (x_hi, physicalSiteIndex f st_k.1.1), v),
        finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2))
      let y₂ := S.endPort.symm ((BundleIndex.join rfl (x_hi, a), v),
        finCongr (power_D H₀).symm (physicalSiteIndex f st_k.1.2))
      let i' : Fin (w y₁.1) := ⟨i.val, i.isLt⟩
      exact (congrArg (fun bs ↦ bs.getD i.val false) h_lv).trans
        ((getD_ofFn_cast (congrArg (fun y : (Word (g + span H₀) × E) × Fin 2 ↦ w y.1) h_end)
          (x y₂) i').trans (cut_eq_of_end_eq x h_end i'))
    · have ha2 : physicalSiteIndex f st_k.1.2 = a := by
        have hs : st_k.1.2 = (physicalSiteIndex f).symm a := by
          simpa [demandOwner, hside] using hown
        rw [hs]
        simp
      have hside1 : st_k.2 = 1 := by
        rcases st_k with ⟨st, k2⟩
        fin_cases k2
        · exact absurd rfl hside
        · rfl
      have hhome : (restoreShape f g S).homeOf (ShiftLeg.xor x_hi sh_hi, Sum.inl e_k.1) e_k.2 =
          (x_hi, (a, v)) := by
        have hport := restoreShape_external_port f g S e_k.1 e_k.2
        have hep : S.port (e_k.1, e_k.2) = (v, finCongr (power_D H₀).symm a) :=
          S.port.apply_symm_apply _
        have h1 : ((restoreShape f g S).port (Sum.inl e_k.1, e_k.2)).1 = (a, v) := by
          rw [hport, hep]
          simp
        have hside_ext : (restoreShape f g S).side (ShiftLeg.xor x_hi sh_hi) (Sum.inl e_k.1) e_k.2 =
            x_hi := by
          by_cases hk : e_k.2 = 0
          · simp [Shape.side, hk, sh_hi]
          · rw [Shape.side, ite_eq_right hk, restoreShape_external_shift]
            simp only [sh_hi, ite_eq_right hk, ShiftLeg.cancel]
        exact Prod.ext hside_ext h1
      have hslot : ((restoreShape f g S).port (Sum.inl e_k.1, e_k.2)).2 = ⟨0, Nat.two_pow_pos _⟩ := by
        rw [restoreShape_external_port]
      have hbs : (restoreShape f g S).panel (outWidth f S w) (x_hi, (a, v)) z
            ⟨0, Nat.two_pow_pos _⟩ =
          List.ofFn (z_ext (ShiftLeg.xor x_hi sh_hi, e_k.1)) := by
        have hat := (restoreShape f g S).at_own_port (outWidth f S w) z
          (ShiftLeg.xor x_hi sh_hi, Sum.inl e_k.1) e_k.2
        rw [hhome, hslot] at hat
        exact hat
      rcases st_k with ⟨⟨s₁, s₂⟩, k2⟩
      dsimp only at hside1
      subst hside1
      dsimp only [oldBus]
      rw [ite_eq_right hside]
      exact unpack_eq_globalOld_one f S w x z_ext x_hi v s₁ s₂ a ha2
        ((restoreShape f g S).panel (outWidth f S w) (x_hi, (a, v)) z ⟨0, Nat.two_pow_pos _⟩)
        hbs hside
  · intro pe k hk
    change physLeg f pe k = (physicalSiteIndex f).symm a at hk
    have hex : ∃ k' : Fin 2, physLeg f pe k' = (physicalSiteIndex f).symm a := ⟨k, hk⟩
    dsimp only [newBus]
    rw [dite_eq_left hex]
    let k₀ := hex.choose
    have hk₀ : f.book.position (pe, k₀) = (physicalSiteIndex f).symm a := hex.choose_spec
    have ha_pos : physicalSiteIndex f (f.book.position (pe, k₀)) = a := by
      rw [hk₀]
      simp
    have hport := restoreShape_internal_port f g S v pe k₀
    have hhome : (restoreShape f g S).homeOf (x_hi, Sum.inr (v, Sum.inl pe)) k₀ = (x_hi, (a, v)) := by
      have hside_int : (restoreShape f g S).side x_hi (Sum.inr (v, Sum.inl pe)) k₀ = x_hi := by
        by_cases hk0 : k₀ = 0
        · simp [Shape.side, hk0]
        · rw [Shape.side, ite_eq_right hk0, restoreShape_internal_shift, ShiftLeg.xor_zero]
      have h1 : ((restoreShape f g S).port (Sum.inr (v, Sum.inl pe), k₀)).1 = (a, v) := by
        rw [hport, ha_pos]
      exact Prod.ext hside_int h1
    have h2 : ((restoreShape f g S).port (Sum.inr (v, Sum.inl pe), k₀)).2 = baseSlot f pe k₀ := by
      rw [hport]
    have hbs : (restoreShape f g S).panel (outWidth f S w) (x_hi, (a, v)) z (baseSlot f pe k₀) =
        List.ofFn (globalNew pe) := by
      have hat := (restoreShape f g S).at_own_port (outWidth f S w) z
        (x_hi, Sum.inr (v, Sum.inl pe)) k₀
      rw [hhome, h2] at hat
      exact hat
    funext i
    rw [hbs]
    exact getD_ofFn_cast rfl (globalNew pe) i

/-! ### Helper B (`sum_internal_eq`) -/

private def fieldsSplitEquiv (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    {g : ℕ} (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) :
    Fields (outWidth f S w) ≃
      (∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2)) ×
      (∀ q : Word g × V, LocalProduct.Bus (routeCap f (physicalSiteDemand f S w q.1 q.2))) ×
      (Word g × (V × DegreeRestore.paddingEdges
          (DegreeRestore.endpointEmbedding (basePos f) (baseDegree H₀ - 1) (basePos_fiber f))) →
        PairProtocol.Bits 0) where
  toFun z :=
    (fun p ↦ z (p.1, Sum.inl p.2),
     fun q pe ↦ z (q.1, Sum.inr (q.2, Sum.inl pe)),
     fun p ↦ z (p.1, Sum.inr (p.2.1, Sum.inr p.2.2)))
  invFun z p := match p with
    | (x_hi, Sum.inl e) => z.1 (x_hi, e)
    | (x_hi, Sum.inr (v, Sum.inl pe)) => z.2.1 (x_hi, v) pe
    | (x_hi, Sum.inr (v, Sum.inr pad)) => z.2.2 (x_hi, (v, pad))
  left_inv z := by
    funext p
    rcases p with ⟨x_hi, e | ⟨v, pe | pad⟩⟩ <;> rfl
  right_inv := by
    rintro ⟨z_ext, z_int, z_pad⟩
    rfl

private def groupReorder (f : FirstScale.Fixed H₀) (V : Type) (g : ℕ) :
    Shape.Group g (Shape.Group (span H₀) V) ≃ (Word g × V) × Site f.a H₀.log2 where
  toFun p := ((p.1, p.2.2), (physicalSiteIndex f).symm p.2.1)
  invFun q := (q.1.1, (physicalSiteIndex f q.2, q.1.2))
  left_inv p := by
    rcases p with ⟨x_hi, ⟨a, v⟩⟩
    simp
  right_inv q := by
    rcases q with ⟨⟨x_hi, v⟩, s⟩
    simp

private theorem sum_internal_eq (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] {g b : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) (hw : ∀ i, w i < 2 ^ b)
    (x : Cut w) :
    LocalChart.contract S w (groupE H₀ g V) (restoreShape f g S) (outWidth f S w)
      (restorePatch f b ∘ labelOf f S w hw) x =
    ∑ z_ext : (∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2)),
      ∏ x_hi : Word g, ∏ v : V,
        demandValue f (physicalSiteDemand f S w x_hi v) (globalOld f S w x z_ext x_hi v) := by
  have hprod (z : Fields (outWidth f S w)) :
      LocalChart.core S w (groupE H₀ g V) (restoreShape f g S) (outWidth f S w)
        (restorePatch f b ∘ labelOf f S w hw) x z =
      ∏ q : Word g × V, ∏ s : Site f.a H₀.log2,
        (Panel.make (physicalRoute_routes f (physicalSiteDemand f S w q.1 q.2))).rule s
          (globalOld f S w x (fieldsSplitEquiv f S w z).1 q.1 q.2,
           (fieldsSplitEquiv f S w z).2.1 q) := by
    unfold LocalChart.core
    rw [← Equiv.prod_comp (groupReorder f V g).symm, Fintype.prod_prod_type]
    refine Fintype.prod_congr _ _ fun q ↦ Fintype.prod_congr _ _ fun s ↦ ?_
    simpa [groupReorder, fieldsSplitEquiv] using
      panel_agree_at f S w hw x z q.1 q.2 (physicalSiteIndex f s)
  have hsum1 :
      LocalChart.contract S w (groupE H₀ g V) (restoreShape f g S) (outWidth f S w)
        (restorePatch f b ∘ labelOf f S w hw) x =
      ∑ z : Fields (outWidth f S w),
        ∏ q : Word g × V, ∏ s : Site f.a H₀.log2,
          (Panel.make (physicalRoute_routes f (physicalSiteDemand f S w q.1 q.2))).rule s
            (globalOld f S w x (fieldsSplitEquiv f S w z).1 q.1 q.2,
             (fieldsSplitEquiv f S w z).2.1 q) := by
    unfold LocalChart.contract
    exact Finset.sum_congr
      (congrArg (fun inst ↦ @Finset.univ (Fields (outWidth f S w)) inst) (Subsingleton.elim _ _))
      (fun z _ ↦ hprod z)
  refine hsum1.trans ?_
  have hsum2 :
      (∑ z : Fields (outWidth f S w),
        ∏ q : Word g × V, ∏ s : Site f.a H₀.log2,
          (Panel.make (physicalRoute_routes f (physicalSiteDemand f S w q.1 q.2))).rule s
            (globalOld f S w x (fieldsSplitEquiv f S w z).1 q.1 q.2,
             (fieldsSplitEquiv f S w z).2.1 q)) =
      ∑ z : (∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2)) ×
            (∀ q : Word g × V, LocalProduct.Bus (routeCap f (physicalSiteDemand f S w q.1 q.2))) ×
            (Word g × (V × DegreeRestore.paddingEdges
                (DegreeRestore.endpointEmbedding (basePos f) (baseDegree H₀ - 1) (basePos_fiber f))) →
              PairProtocol.Bits 0),
        ∏ q : Word g × V, ∏ s : Site f.a H₀.log2,
          (Panel.make (physicalRoute_routes f (physicalSiteDemand f S w q.1 q.2))).rule s
            (globalOld f S w x z.1 q.1 q.2, z.2.1 q) :=
    Fintype.sum_equiv (fieldsSplitEquiv f S w) _ _ (fun _ ↦ rfl)
  refine hsum2.trans ?_
  simp only [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro z_ext
  have hpad_card : Fintype.card
      (Word g × (V × DegreeRestore.paddingEdges
          (DegreeRestore.endpointEmbedding (basePos f) (baseDegree H₀ - 1) (basePos_fiber f))) →
        PairProtocol.Bits 0) = 1 := by
    simp [PairProtocol.Bits]
  simp_rw [Finset.sum_const, Finset.card_univ, hpad_card, one_nsmul]
  rw [← Fintype.prod_sum (fun (q : Word g × V)
      (y : LocalProduct.Bus (routeCap f (physicalSiteDemand f S w q.1 q.2))) ↦
    ∏ s : Site f.a H₀.log2,
      (Panel.make (physicalRoute_routes f (physicalSiteDemand f S w q.1 q.2))).rule s
        (globalOld f S w x z_ext q.1 q.2, y))]
  rw [Fintype.prod_prod_type]
  refine Fintype.prod_congr _ _ fun x_hi ↦ Fintype.prod_congr _ _ fun v ↦ ?_
  exact (Panel.make (physicalRoute_routes f (physicalSiteDemand f S w x_hi v))).total
    (globalOld f S w x z_ext x_hi v)

/-! ### Helper C (`sum_external_eq`) -/

private def extIndexEquiv (E : Type) (g spanH : ℕ) :
    Word (g + spanH) × E ≃ Σ _ : Word g × E, Word spanH where
  toFun q :=
    let xj := (BundleIndex.join (rfl : g + spanH = g + spanH)).symm q.1
    ⟨(xj.1, q.2), xj.2⟩
  invFun p := (BundleIndex.join (rfl : g + spanH = g + spanH) (p.1.1, p.2), p.1.2)
  left_inv := by
    rintro ⟨i, e⟩
    simp
  right_inv := by
    rintro ⟨⟨x_hi, e⟩, j⟩
    simp

private def busToExtEquiv {E : Type} {g : ℕ}
    (w : Width (g + span H₀) E) :
    LocalProduct.Bus w ≃ (∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2)) :=
  (Equiv.piCongrLeft' (fun i ↦ PairProtocol.Bits (w i)) (extIndexEquiv E g (span H₀))).trans
    ((Equiv.piCurry (fun p j ↦
      PairProtocol.Bits (w ((extIndexEquiv E g (span H₀)).symm ⟨p, j⟩)))).trans
      (Equiv.piCongrRight (fun p : Word g × E ↦
        (chunkEquiv (fun j : Word (span H₀) ↦ w (BundleIndex.join rfl (p.1, j), p.2))).symm)))

private theorem chunkEquiv_busToExtEquiv {E : Type} {g : ℕ}
    (w : Width (g + span H₀) E) (c : LocalProduct.Bus w) (p : Word g × E) (j : Word (span H₀)) :
    chunkEquiv (fun j' : Word (span H₀) ↦ w (BundleIndex.join rfl (p.1, j'), p.2))
      (busToExtEquiv (H₀ := H₀) w c p) j =
      c (BundleIndex.join rfl (p.1, j), p.2) :=
  congrFun ((chunkEquiv (fun j' : Word (span H₀) ↦ w (BundleIndex.join rfl (p.1, j'), p.2))).apply_symm_apply
    (fun j' : Word (span H₀) ↦ c (BundleIndex.join rfl (p.1, j'), p.2))) j

private theorem bits_eq_of_end_eq {E : Type} {g : ℕ} {w : Width (g + span H₀) E}
    {y₁ y₂ : Word (g + span H₀) × E} (h : y₁ = y₂) (c : LocalProduct.Bus w)
    (h1 : w y₁ = w y₂) :
    (fun i : Fin (w y₁) ↦ c y₂ ⟨i.val, h1 ▸ i.isLt⟩) = c y₁ := by
  subst h
  rfl

private theorem check_globalOld_at {V E : Type} {g : ℕ}
    (f : FirstScale.Fixed H₀) (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E)
    (x : Cut w) (c : LocalProduct.Bus w) (x_hi : Word g) (v : V) (s₁ s₂ : Site f.a H₀.log2) :
    let a₁ := physicalSiteIndex f s₁
    let a₂ := physicalSiteIndex f s₂
    let y := S.endPort.symm ((BundleIndex.join rfl (x_hi, a₁), v), finCongr (power_D H₀).symm a₂)
    LocalProduct.check (ZMod 2)
      (globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v ((s₁, s₂), 0))
      (globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v ((s₁, s₂), 1)) =
    LocalProduct.check (ZMod 2) (x y) (c y.1) := by
  intro a₁ a₂ y
  have h0 : globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v ((s₁, s₂), 0) = x y :=
    rfl
  have h1 : globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v ((s₁, s₂), 1) = c y.1 := by
    dsimp [globalOld]
    set e_k := S.port.symm (v, finCongr (power_D H₀).symm a₂)
    set sh_hi := if e_k.2 = 0 then (0 : Word g) else retainedShift S e_k.1
    set sh_lo := if e_k.2 = 0 then (0 : Word (span H₀)) else
      ((BundleIndex.join (rfl : g + span H₀ = g + span H₀)).symm (S.shift e_k.1)).2
    set j := ShiftLeg.xor a₁ sh_lo
    have hchunk : (fun i : Fin (physicalSiteDemand f S w x_hi v (s₁, s₂)) ↦
        chunkEquiv (fun j' : Word (span H₀) ↦ w (BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, j'), e_k.1))
          (busToExtEquiv (H₀ := H₀) w c (ShiftLeg.xor x_hi sh_hi, e_k.1)) j
          ⟨i.val, (physicalDemand_eq_bundle_at S w x_hi v a₁ a₂) ▸ i.isLt⟩) =
        (fun i : Fin (w y.1) ↦ c (BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, j), e_k.1)
          ⟨i.val, (physicalDemand_eq_bundle_at S w x_hi v a₁ a₂) ▸ i.isLt⟩) := by
      funext i
      exact congrFun (chunkEquiv_busToExtEquiv (H₀ := H₀) w c
        (ShiftLeg.xor x_hi sh_hi, e_k.1) j) _
    have hy1 : y.1 = (BundleIndex.join rfl (ShiftLeg.xor x_hi sh_hi, j), e_k.1) :=
      congrArg Prod.fst (incidence_bundle_at S x_hi v a₁ a₂)
    exact hchunk.trans (bits_eq_of_end_eq hy1 c (physicalDemand_eq_bundle_at S w x_hi v a₁ a₂))
  rw [h0, h1]
  rfl

private theorem sum_external_eq (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    {g : ℕ} (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) (x : Cut w) :
    (∑ z_ext : (∀ p : Word g × E, PairProtocol.Bits (bundleWidth w p.1 p.2)),
      ∏ x_hi : Word g, ∏ v : V,
        demandValue f (physicalSiteDemand f S w x_hi v) (globalOld f S w x z_ext x_hi v)) =
    ∏ i, agree (ZMod 2) w x i := by
  rw [← Equiv.sum_comp (busToExtEquiv (H₀ := H₀) w)]
  have hprod (c : LocalProduct.Bus w) :
      (∏ x_hi : Word g, ∏ v : V,
        demandValue f (physicalSiteDemand f S w x_hi v)
          (globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v)) =
      ∏ i : Word (g + span H₀) × E,
        LocalProduct.check (ZMod 2) (x (i, 0)) (c i) *
          LocalProduct.check (ZMod 2) (x (i, 1)) (c i) := by
    have h1 : (∏ x_hi : Word g, ∏ v : V,
        demandValue f (physicalSiteDemand f S w x_hi v)
          (globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v)) =
        ∏ x_hi : Word g, ∏ v : V, ∏ a₁ : Word (span H₀), ∏ a₂ : Word (span H₀),
          LocalProduct.check (ZMod 2)
            (x (S.endPort.symm ((BundleIndex.join rfl (x_hi, a₁), v),
              finCongr (power_D H₀).symm a₂)))
            (c (S.endPort.symm ((BundleIndex.join rfl (x_hi, a₁), v),
              finCongr (power_D H₀).symm a₂)).1) := by
      refine Fintype.prod_congr _ _ fun x_hi ↦ Fintype.prod_congr _ _ fun v ↦ ?_
      unfold demandValue
      rw [Fintype.prod_prod_type]
      have hst : (∏ s₁ : Site f.a H₀.log2, ∏ s₂ : Site f.a H₀.log2,
          LocalProduct.check (ZMod 2)
            (globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v ((s₁, s₂), 0))
            (globalOld f S w x (busToExtEquiv (H₀ := H₀) w c) x_hi v ((s₁, s₂), 1))) =
          ∏ s₁ : Site f.a H₀.log2, ∏ s₂ : Site f.a H₀.log2,
            LocalProduct.check (ZMod 2)
              (x (S.endPort.symm ((BundleIndex.join rfl (x_hi, physicalSiteIndex f s₁), v),
                finCongr (power_D H₀).symm (physicalSiteIndex f s₂))))
              (c (S.endPort.symm ((BundleIndex.join rfl (x_hi, physicalSiteIndex f s₁), v),
                finCongr (power_D H₀).symm (physicalSiteIndex f s₂))).1) :=
        Fintype.prod_congr _ _ fun s₁ ↦ Fintype.prod_congr _ _ fun s₂ ↦
          check_globalOld_at f S w x c x_hi v s₁ s₂
      rw [hst]
      calc
        _ = ∏ s₁ : Site f.a H₀.log2, ∏ a₂ : Word (span H₀),
              LocalProduct.check (ZMod 2)
                (x (S.endPort.symm ((BundleIndex.join rfl (x_hi, physicalSiteIndex f s₁), v),
                  finCongr (power_D H₀).symm a₂)))
                (c (S.endPort.symm ((BundleIndex.join rfl (x_hi, physicalSiteIndex f s₁), v),
                  finCongr (power_D H₀).symm a₂)).1) := by
          refine Fintype.prod_congr _ _ fun s₁ ↦ ?_
          exact Fintype.prod_equiv (physicalSiteIndex f) _ _ (fun _ ↦ rfl)
        _ = _ := Fintype.prod_equiv (physicalSiteIndex f) _ _ (fun _ ↦ rfl)
    rw [h1]
    have h2 : (∏ x_hi : Word g, ∏ v : V, ∏ a₁ : Word (span H₀), ∏ a₂ : Word (span H₀),
        LocalProduct.check (ZMod 2)
          (x (S.endPort.symm ((BundleIndex.join rfl (x_hi, a₁), v),
            finCongr (power_D H₀).symm a₂)))
          (c (S.endPort.symm ((BundleIndex.join rfl (x_hi, a₁), v),
            finCongr (power_D H₀).symm a₂)).1)) =
        ∏ y : (Word (g + span H₀) × E) × Fin 2,
          LocalProduct.check (ZMod 2) (x y) (c y.1) := by
      calc
        _ = ∏ xv : Word g × V, ∏ a₁ : Word (span H₀), ∏ a₂ : Word (span H₀),
              LocalProduct.check (ZMod 2)
                (x (S.endPort.symm ((BundleIndex.join rfl (xv.1, a₁), xv.2),
                  finCongr (power_D H₀).symm a₂)))
                (c (S.endPort.symm ((BundleIndex.join rfl (xv.1, a₁), xv.2),
                  finCongr (power_D H₀).symm a₂)).1) := (Fintype.prod_prod_type' _).symm
        _ = ∏ xva : (Word g × V) × Word (span H₀), ∏ a₂ : Word (span H₀),
              LocalProduct.check (ZMod 2)
                (x (S.endPort.symm ((BundleIndex.join rfl (xva.1.1, xva.2), xva.1.2),
                  finCongr (power_D H₀).symm a₂)))
                (c (S.endPort.symm ((BundleIndex.join rfl (xva.1.1, xva.2), xva.1.2),
                  finCongr (power_D H₀).symm a₂)).1) := (Fintype.prod_prod_type' _).symm
        _ = ∏ z : ((Word g × V) × Word (span H₀)) × Word (span H₀),
              LocalProduct.check (ZMod 2)
                (x (S.endPort.symm ((BundleIndex.join rfl (z.1.1.1, z.1.2), z.1.1.2),
                  finCongr (power_D H₀).symm z.2)))
                (c (S.endPort.symm ((BundleIndex.join rfl (z.1.1.1, z.1.2), z.1.1.2),
                  finCongr (power_D H₀).symm z.2)).1) := (Fintype.prod_prod_type' _).symm
        _ = ∏ y : (Word (g + span H₀) × E) × Fin 2,
              LocalProduct.check (ZMod 2) (x y) (c y.1) :=
            Fintype.prod_equiv (physicalEndEquiv S) _ _ (fun _ ↦ rfl)
    rw [h2, Fintype.prod_prod_type]
    refine Fintype.prod_congr _ _ fun i ↦ ?_
    exact Fin.prod_univ_two _
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Word (g + span H₀) × E) (u : PairProtocol.Bits (w i)) ↦
    LocalProduct.check (ZMod 2) (x (i, 0)) u * LocalProduct.check (ZMod 2) (x (i, 1)) u)]
  refine Fintype.prod_congr _ _ fun i ↦ ?_
  rw [Finset.sum_eq_single (x (i, 0))]
  · simp [LocalProduct.check, agree, eq_comm]
  · intro u _ hu
    simp [LocalProduct.check, Ne.symm hu]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

theorem contract_eq (f : FirstScale.Fixed H₀) {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] {g b : ℕ}
    (S : Shape V E (g + span H₀) (D H₀)) (w : Width (g + span H₀) E) (hw : ∀ i, w i < 2 ^ b)
    (x : Cut w) :
    LocalChart.contract S w (groupE H₀ g V) (restoreShape f g S) (outWidth f S w)
      (restorePatch f b ∘ labelOf f S w hw) x = ∏ i, agree (ZMod 2) w x i := by
  rw [sum_internal_eq f S w hw x, sum_external_eq f S w x]

theorem codedRestore (H₀ : ℕ) (f : FirstScale.Fixed H₀) :
    ∃ J K, RegularNetwork.Family.CodedRestore 2 H₀ J K := by
  obtain ⟨J, hJ⟩ := restoration_budget H₀ (routeAdditive f)
  refine ⟨J, restoreK H₀, ?_⟩
  intro V E _ _ g
  refine ⟨E ⊕ V × BaseIntEdges f, inferInstance, restoreShape f g, ?_⟩
  intro b
  refine ⟨RestoreLabel H₀ b, labelCode H₀ b, restorePatch f b, ?_⟩
  intro S w hw
  refine ⟨outWidth f S w, groupE H₀ g V, labelOf f S w hw, ?_, ?_, ?_⟩
  · intro l hl i
    exact outWidth_le f S w l J hl hJ i
  · exact outEnergy_le f S w hJ
  · intro x
    exact contract_eq f S w hw x

theorem restoration : IndexLanguage.Restoration := fun H f ↦ codedRestore H f

theorem compression : GraphReduction.Compression IndexLanguage.language :=
  IndexLanguage.compression restoration SignedPacking.blockV_lower SignedPacking.blockV_upper
    (SignedPacking.protocol (ZMod 2))

end SuperlinearMcsp.DegreeCodedRestore
