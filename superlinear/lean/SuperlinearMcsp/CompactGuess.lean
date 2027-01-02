/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WireWords
import SuperlinearMcsp.MarkedPorts

/-!
# A shared bound on the number of private bits and decoding gates
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {U V I : Type} {a b k n : ℕ} {P : Ports U} {Q : Ports V}

def Compact (P : Ports U) (a : ℕ) :=
  ∃ k, k ≤ a ∧ Encodes P k a

theorem Compact.mono (h : Compact P a) (hle : a ≤ b) : Compact P b := by
  obtain ⟨k,hk,hg⟩ := h
  exact ⟨k,hk.trans hle,hg.mono hle⟩

theorem Compact.pair (hu : Compact P a) (hv : Compact Q b) :
    Compact (P.pair Q) (a+b+1) := by
  obtain ⟨k,hk,hg⟩ := hu
  obtain ⟨l,hl,hh⟩ := hv
  exact ⟨k+l,by omega,hg.pair hh⟩

theorem Compact.rewire (h : Compact P a) (e : U ≃ V)
    (he : ∀ {n} {A : Set (Table n)} {x : Bits n → U}, P.live A x → Q.live A (e ∘ x)) :
    Compact Q a := by
  obtain ⟨k,hk,hg⟩ := h
  exact ⟨k,hk,hg.rewire e he⟩

theorem Compact.array (hu : Compact P a) (m : ℕ) :
    Compact (P.family (Fin m)) (m*(a+1)) := by
  obtain ⟨k,hk,hg⟩ := hu
  exact ⟨m*k,Nat.mul_le_mul_left m (by omega),hg.array m⟩

theorem Compact.table (h : Compact P a) (e : I ≃ Fin n) :
    Compact (P.family I) (n*(a+1)) := by
  let f : (Fin n → U) ≃ (I → U) :=
    ⟨fun z ↦ z ∘ e,fun z ↦ z ∘ e.symm,
      by intro z; funext i; simp,by intro z; funext i; simp⟩
  exact (h.array n).rewire f (fun hx i ↦ hx (e i))

theorem Compact.marked (h : Compact P a) (d : U) : Compact (P.marked d) (3*a+1) := by
  obtain ⟨k,hk,hg⟩ := h
  exact ⟨k+1,by omega,(hg.marked d).mono (by omega)⟩

theorem Compact.integer {N h : ℕ} (hn : N = 2^h) :
    Compact (ParityCost.integer N h) h :=
  ⟨h,le_rfl,(Encodes.integer hn).mono (Nat.zero_le _)⟩

theorem Compact.binary (w : ℕ) : Compact (ParityCost.binary w) w :=
  ⟨w,le_rfl,(Encodes.binary w).mono (Nat.zero_le _)⟩

end SuperlinearMcsp.ParityCost
