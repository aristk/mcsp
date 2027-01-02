/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.IndexLanguage
import SuperlinearMcsp.FinalTable

/-!
# Tabulated compression into one language at every sufficiently large scale
-/

noncomputable section

namespace SuperlinearMcsp.IndexLanguage

open PreparedInput LaterScale LayoutFit WordRead Accounting VerifierGraph
open scoped Classical

variable {H₀ H d c : ℕ}


open FinalLayer GraphPackets RegularNetwork.Family

variable {J₀ v K : ℕ}

theorem ports_large (H₀ : ℕ) : 64 ≤ ports H₀ := by
  have h : 64 ≤ baseDegree H₀ :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold FirstScale.initial; omega : 6 ≤ FirstScale.initial H₀)
  exact h.trans (Nat.le_succ _)

theorem entries (h : ∀ G : Repeated H₀ H, WithTable G c) :
    Available H₀ H (ports H₀) (c + ports H₀) := by
  intro G
  obtain ⟨B,L,r,he,ht⟩ := h G
  obtain ⟨a⟩ := ListCode.exists_code ht
  let e : Entry := ⟨kernel r.code (j H) r.table,
    GraphPackets.parse B.sums (row_bits H₀ H) r a⟩
  refine ⟨e,?_,?_⟩
  · intro x z w hw
    obtain ⟨i,_,rfl⟩ := GraphPackets.parsed B.sums (row_bits H₀ H) r a x z w hw
    exact FinalLayer.fit B r he x i
  · intro x
    exact (congrFun B.exactValue x).symm.trans
      (GraphPackets.network B.sums (row_bits H₀ H) r a x).symm

theorem at_scale (h : ∀ G : Repeated H₀ H, WithTable G c)
    (hh : 4 ≤ H) (hi : LaterScale.index H₀ H ≤ H) :
    Compresses H₀ H (ports H₀) (c + ports H₀)
      (language H₀ H (ports H₀) (c + ports H₀)) := by
  have he := index hh hi ((ports_large _).trans (Nat.le_add_left _ _)) (entries h)
  rw [language,dite_eq_left he]
  exact he.choose_spec.2

theorem eventual (f : FirstScale.Fixed H₀) (hR : CodedRestore 2 H₀ J₀ K)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol (ZMod 2) v) :
    ∃ c N : ℕ, ∀ H, N ≤ H →
      Compresses H₀ H (ports H₀) c (language H₀ H (ports H₀) c) := by
  obtain ⟨c,N,_,hN⟩ := FinalLayer.tables f hR hv hv' protocol
  obtain ⟨M,hM⟩ := LaterScale.eventual f (le_refl 8) (le_refl 1)
  refine ⟨c + ports H₀,max M N,?_⟩
  intro H hh
  have h := hM H (by omega)
  have := h.room
  exact at_scale (hN H (by omega)) h.large (by omega)

def Restoration := ∀ H, FirstScale.Fixed H → ∃ J K, CodedRestore 2 H J K

theorem compression (hR : Restoration) (hv : 24 ≤ v) (hv' : v ≤ 131072)
    (P : PairProtocol (ZMod 2) v) : GraphReduction.Compression language := by
  intro H f
  obtain ⟨J,K,h⟩ := hR H f
  exact ⟨ports H,eventual f h hv hv' P⟩

end SuperlinearMcsp.IndexLanguage
