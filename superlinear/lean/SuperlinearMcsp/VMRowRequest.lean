/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRowShape

/-!
# One bank for the label, port widths, masks and external directory of a group
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead Router Column RegularNetwork GraphPackets BundleIndex
open scoped Classical

variable {a k g j L M n p l d ℓ H : ℕ} {S T V E X : Type}
  {ro s : Data a} {z : T → Column.Tape S L} {ok : T → Prop} {f : Control.Format}

variable {ext : T → Bits → Row L V → Bits} {w : T → Width L E}
  {labels : T → Row L V → X} {q : T → Row L V → X} (G : Shape V E L d) (h : L = g+j)

theorem at_zero (hq : Layer z ok n q) : Column.Local z ok n (fun v i t ↦ q t (i,v)) := by
  unfold Layer at hq
  exact (hq.pre (fun v ↦ ((0 : Word L),v))).congr fun _ _ _ _ ↦ by rw [step_same]

def Sources (ℓ H : ℕ) (z : T → Column.Tape S L) (ok : T → Prop) (n : ℕ)
    (ext : T → Bits → Row L V → Bits) :=
  Trace ℓ H z ok n (fun i x t D ↦ ext t D (Column.step x i))

theorem fixed_length (he : Sources ℓ H z ok n ext) (t : T) (ht : ok t)
    (D : Bits) (i : Row L V) : (ext t D i).length = (ext t [] i).length := by
  obtain ⟨r,u,_,he⟩ := he
  rcases i with ⟨x,v⟩
  have hh := he (0,v) x t ht
  simp only [step_same] at hh
  rw [hh,hh [],List.length_map,List.length_map]

theorem record_local (hl : Layer z ok n labels) (hw : Layer z ok n w)
    (he : Sources ℓ H z ok n ext) :
    Column.Local z ok (span d j n)
      (fun v x t ↦ record G h (labels t) (ext t []) (w t) v x) := by
  have hex : Layer z ok n (fun t i ↦ (ext t [] i).length) := Trace.length he
  unfold Layer at hw
  have he' : Column.Local z ok (Fintype.card (Fin d)*(j+n)) (fun v x t i ↦
      (GraphPackets.mask G h v i,w t (Column.step x (origin G h v i)))) := by
    refine Column.Local.vector fun i ↦ ?_
    exact (Column.Local.word _).pair (hw.pre (fun v ↦ origin G h v i))
  rw [Fintype.card_fin] at he'
  exact ((at_zero hl).pair (at_zero hex)).pair he'

variable [Fintype S]

theorem cache_request (f : Control.Format) (c : ListCode X M) (hl : Layer z ok n labels)
    (hw : Layer z ok n w) (he : Sources ℓ H z ok n ext) :
    Computes h z ok (span d j n) (fun v x t ↦ encodeRow f c (fun y ↦
      record G h (labels t) (ext t []) (w t) v (join h (x,y)))) :=
  grouped h (record_local G h hl hw he) (fun _ ↦ encodeRow f c) 0

theorem length_request (hw : Layer z ok n w) :
    Computes h z ok n (fun e x t ↦ ∑ y : Word j, w t (join h (x,y),e)) :=
  grouped h (at_zero hw) (fun _ u ↦ ∑ y, u y) 0

theorem guide (he : Sources ℓ H z ok n ext) :
    ∃ b : Guide V S L n ℓ H, ∀ v x t, ok t → ∀ D,
      b.stream h v x (z t) D = (fields h (ext t D) (x,v)).flatten := by
  obtain ⟨r,u,hu,hr⟩ := Trace.pre he (fun v ↦ ((0 : Word L),v))
  obtain ⟨q,hq⟩ := grouped h hu (fun _ ys ↦ (List.ofFn ys).flatten) []
  refine ⟨⟨r,q⟩,?_⟩
  intro v x t ht D
  change (q.table _).map (Column.read (r v) D) = _
  rw [hq _ _ _ ht,List.map_flatten,List.map_ofFn,fields]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun y ↦ ?_))
  simpa only [step_same,Function.comp_apply,fuse,Equiv.coe_fn_mk] using (hr v (join h (x,y)) t ht D).symm

omit [Fintype S] in
theorem record_independent (he : Sources ℓ H z ok n ext) (t : T) (ht : ok t)
    (D : Bits) (v : V) (x : Word L) (q : Row L V → X) (w : Width L E) :
    record G h q (ext t D) w v x = record G h q (ext t []) w v x := by
  rw [record,record,fixed_length he t ht D]

end SuperlinearMcsp.WordBlock.VM.Columns
