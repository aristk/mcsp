/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnLimits
import SuperlinearMcsp.BinaryGraph

/-!
# A compressed network with one static source directory per layout
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Family InitialBundles PreparedInput WordRead
open LaterScale FinalLayer GraphPackets DegreeCodedRestore LayoutFit
open scoped Classical

variable {H₀ H J₀ c v n : ℕ} {G : Repeated H₀ H}

structure Packed (G : Repeated H₀ H) (c n : ℕ) where
  out : Output G c
  S : Type
  [finite : Fintype S]
  z : out.sums.Term ≃ Tape S (LaterScale.copies H)
  X : Type
  rules : Rules out.sums X (U H)
  external : External out rules
  profile : Profile (budget H₀ H) out.sums rules z n
  credit : Fintype.card S * Z H + out.sums.positions ≤ P H₀ H
  layouts : out.sums.count ≤ n
  large : high H₀ H + D H₀ + 256 ≤ n
  small : n ^ 64 ≤ U H

attribute [instance] Packed.finite

theorem packed_at (G : Repeated H₀ H) (f : FirstScale.Fixed H₀)
    (hR : RestorationBudget H₀ (routeAdditive f) J₀)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol (ZMod 2) v)
    (hc : room H₀ J₀ ≤ (c:ℝ)^Price.beta)
    (hs : D H₀ ^ stages H₀ H ≤ U H)
    (hm : (D H₀ ^ 34)^stages H₀ H * (W H + J₀) ≤ U H * W H)
    (hl : labelBudget H₀ (restoreK H₀) (field H) (initialSize H₀ H) (stages H₀ H) ≤ U H)
    (ha : D H₀ ^ stages H₀ H * (3 * W H) ≤ U H * W H)
    (hsmall : sources f H ^ 64 ≤ U H) :
    Nonempty (Packed G c (sources f H)) := by
  obtain ⟨B⟩ := initial G
  let A := B.start
  have hp : A.positions = P H₀ H := Start.positions
  have hbk : A.EnergyBound (startEnergy H₀ (P H₀ H) (W H)) := by
    rw [← hp]
    exact fun i ↦ (A.shape i).width_energy (A.width i) (W H) (B.start_width i)
  have hb : 0 ≤ startEnergy H₀ (P H₀ H) (W H) := by unfold startEnergy; positivity
  have hc' : A.positions * baseDegree H₀ ≤ (budget H₀ H).columns * 2^(budget H₀ H).high := by
    rw [hp,capacity_eq]
    exact Nat.mul_le_mul_left _ (degree_le f)
  have h₁ := (start_supported B).mono (m := initBound f H) (by unfold initBound;omega)
    le_rfl le_rfl le_rfl
  obtain ⟨V,E,vi,ei,C,hC,hcC,hpC,ho,hw,hbC,hr,ht⟩ :=
    Column.iterate f hR A (stages H₀ H) (high_index H₀ H)
      (copies_pos H) hv hv' protocol hb B.start_width hbk h₁
      (lt_of_le_of_lt hm (field_bound H)) (lt_of_le_of_lt ha (field_bound H))
      le_rfl hc' le_rfl (by unfold initBound;omega) (by unfold initBound;omega)
  have hn : A.count = 1 := Fintype.card_unit
  erw [hn,one_mul] at hcC
  erw [hp] at hpC hbC
  let Y : Output G c := ⟨V,E,C,hC.trans B.start_value,hcC.trans hs,hpC,ho,
    fun i e ↦ (hw i e).trans hm,shared_bound C (scale_below f H) hc hbC⟩
  obtain ⟨S,si,z,X,r,hr',hh⟩ := hr.mono le_rfl hl ha le_rfl
  have hcredit := ht.credit_le
  rw [Fintype.card_congr z,card_eq,← pow_add] at hcredit
  have hA : Fintype.card A.Term = 1 := Fintype.card_unit
  erw [hA,one_mul,hp] at hcredit
  exact ⟨⟨Y,S,z,X,r,⟨hr'.each,hr'.total⟩,hh,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcredit,hcC.trans (layouts_le f H),
    le_trans (by unfold initBound;omega) (init_le f H),hsmall⟩⟩

theorem packed (f : FirstScale.Fixed H₀) :
    ∃ c N : ℕ, ∀ H, N ≤ H → ∀ G : Repeated H₀ H, Nonempty (Packed G c (sources f H)) := by
  obtain ⟨J₀,hR⟩ := restoration_budget H₀ (routeAdditive f)
  obtain ⟨c,_,he⟩ := limit_constant H₀ J₀
  obtain ⟨N,hN⟩ := final_bounds f J₀
  obtain ⟨M,hM⟩ := label_limits f (restoreK H₀)
  obtain ⟨L,hL⟩ := sources_limit f
  refine ⟨c,N+M+L,?_⟩
  intro H hh G
  exact packed_at G f hR SignedPacking.blockV_lower SignedPacking.blockV_upper
    (SignedPacking.protocol (ZMod 2)) he (hN H (by omega)).1 (hN H (by omega)).2
    (hM H (by omega)).1 (hM H (by omega)).2 (hL H (by omega))

namespace Packed

variable (B : Packed G c n)

def length := Fintype.card B.S * Z H

def cube : B.out.sums.Term ≃ (Fin B.length → Bool) :=
  B.z.trans (flat _)

theorem bound : B.length ≤ P H₀ H :=
  (Nat.le_add_right _ _).trans B.credit

def binary : IndexLanguage.Binary (ports H₀) (c+ports H₀) B.length G where
  kernel := kernel B.rules.code (j H) B.rules.table
  wiring D z := termWiring B.out.sums (row_bits H₀ H) B.rules D (B.cube.symm z)
  bound := B.bound
  size D z := fit B.out B.rules B.external D (B.cube.symm z)
  value D := by
    rw [← B.out.exactValue,RegularNetwork.Family.value,Finset.sum_apply]
    refine Fintype.sum_equiv B.cube _ _ fun i ↦ ?_
    rw [B.cube.symm_apply_apply]
    exact (term_value B.out.sums (row_bits H₀ H) B.rules D i).symm

end Packed

end SuperlinearMcsp.Column
