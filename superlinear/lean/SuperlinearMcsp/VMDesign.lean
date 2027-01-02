/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMPort
import SuperlinearMcsp.ColumnOutput

/-!
# Static requests that implement one layout of the compressed graph
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead Router Column RegularNetwork GraphPackets BundleIndex
open scoped Classical

variable {a k g j L M n p l d ℓ H : ℕ} {S T V E X : Type}
  {ro s : Data a} {z : T → Column.Tape S L} {ok : T → Prop} {f : Control.Format}

open Accounting Family

structure Design (V E S : Type) (L d j n ℓ H : ℕ) where
  graph : Shape V E L d
  header : Request V S L (span d j n) ℕ
  lengths : Request E S L n ℕ
  direct : Guide V S L n ℓ H

abbrev Slot := Fin 3 ⊕ Fin 3

namespace Design

variable (R : Design V E S L d j n ℓ H)

def tables (l : ℕ) : Slot → ℕ → ℕ
  | .inl 0 => R.header.table
  | .inl 1 => R.lengths.table
  | .inl 2 => R.direct.count.table
  | .inr i => R.direct.tables l i

variable [Fintype V] [Fintype E] [Fintype S]

structure Exact (h : L = g+j) (f : Control.Format) (u : Column.Tape S L) (D : Bits)
    (w : Wiring) : Prop where
  layout : ∃ short ext data, w = wiring R.graph h short ext data
  header : ∀ v x, R.header.table (key h R.header.plan v x u).val = cacheWord f w (number (x,v))
  lengths : ∀ e x (hi : number (x,e) < w.shared.length),
    R.lengths.table (key h R.lengths.plan e x u).val =
      packetStreamLength (2^j) w.shared[number (x,e)]
  direct : ∀ v x, R.direct.stream h v x u D = outside w j (number (x,v))

variable {N B : ℕ} {A : Family (Inputs 2) V E L d} {c : Rules A X M}
    {y : A.Term ≃ Column.Tape S L} (h : L = g+f.j)

theorem of_profile (hp : Profile ⟨L,ℓ,H,N,B⟩ A c y n) (b : A.Layout) :
    ∃ R : Design V E S L d f.j n ℓ H, ∀ t, A.which t = b → ∀ D,
      R.Exact h f (y t) D (termWiring A h c D t) := by
  have he : Sources ℓ H y (fun t ↦ A.which t = b) n c.external := hp.external b
  obtain ⟨q,hq⟩ := cache_request (A.graph b) h f c.code (hp.label b) (hp.width b) he
  obtain ⟨r,hr⟩ := length_request h (hp.width b)
  obtain ⟨p,hp⟩ := guide h he
  refine ⟨⟨A.graph b,q,r,p⟩,?_⟩
  intro t ht D
  rw [termWiring,Family.shape,ht]
  refine ⟨⟨_,_,_,rfl⟩,?_,?_,?_⟩
  · intro v x
    rw [cache_eq]
    refine (hq v x t ht).trans ?_
    exact congrArg (encodeRow f c.code)
      (funext fun _ ↦ (record_independent _ _ he t ht D _ _ _ _).symm)
  · intro e x hi
    rw [len_at]
    exact hr e x t ht
  · intro v x
    rw [outside_at]
    exact hp v x t ht D

end Design

end SuperlinearMcsp.WordBlock.VM.Columns
