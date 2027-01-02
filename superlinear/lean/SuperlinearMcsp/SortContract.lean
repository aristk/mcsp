/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Stable

/-!
# An interface for using a record sorting circuit in the batch leaf

Two specifications suffice: permutation of complete blocks, and
monotonicity of the decoded key. The key must include the original slot.
There is no assumption of stability of the external sorter.
-/

noncomputable section

namespace SuperlinearMcsp.Stable

variable {α V B : Type*} [LinearOrder α] {n : ℕ}

theorem output_of_perm {u v : Fin n → V} (key : V → α) (hi : Function.Injective (key ∘ u))
    (p : (List.ofFn v).Perm (List.ofFn u)) (h : Monotone (key ∘ v)) :
    v = u ∘ Tuple.sort (key ∘ u) := by
  let σ := Tuple.sort (key ∘ u)
  have he : key ∘ v = (key ∘ u) ∘ σ := by
    apply List.ofFn_injective
    have hh := p.map key
    rw [List.map_ofFn,List.map_ofFn] at hh
    exact (hh.trans (σ.ofFn_comp_perm _).symm).eq_of_pairwise'
      h.sortedLE_ofFn.pairwise (Tuple.monotone_sort _).sortedLE_ofFn.pairwise
  funext i
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (p.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))
  exact hj.symm.trans (congrArg u (hi ((congrArg key hj).trans (congrFun he i))))

abbrev Record (n : ℕ) (V : Type*) := Fin n × Fin n × V

def recordKey (z : Record n V) : Fin n ×ₗ Fin n := toLex (z.1,z.2.1)

theorem index_sort (a : Fin n → α) :
    Tuple.sort (fun i ↦ toLex (a i,i)) = Tuple.sort a := by
  symm
  apply Tuple.eq_sort_iff.mpr
  have ht := (Tuple.eq_sort_iff' (σ := Tuple.sort a) (f := a)).mp rfl
  have hm : StrictMono ((fun i ↦ toLex (a i,i)) ∘ (Tuple.sort a)) :=
    fun _ _ h ↦ ht h
  exact ⟨hm.monotone, fun _ _ _ he ↦ (congrArg Prod.snd
    (congrArg ofLex he)).le⟩

theorem decoded_transfer (a p : Fin n → Fin n) (x y : Fin n → V)
    (decode : B → Record n V) (input output : Fin n → B)
    (data : ∀ i, decode (input i) = (a i,i,x i))
    (perm : (List.ofFn output).Perm (List.ofFn input))
    (mono : Monotone (recordKey ∘ decode ∘ output)) :
    Transfer a p x y ↔ ∀ j, decode (output j) = (j,p j,y j) := by
  have hu : decode ∘ input = (fun i ↦ (a i,i,x i)) := funext data
  have he := perm.map decode
  rw [List.map_ofFn,List.map_ofFn,hu] at he
  have hi : Function.Injective (fun i ↦ toLex (a i,i)) :=
    fun _ _ e ↦ congrArg Prod.snd (congrArg ofLex e)
  have hv := output_of_perm recordKey hi he mono
  change decode ∘ output = _ ∘ Tuple.sort (fun i ↦ toLex (a i,i)) at hv
  rw [index_sort] at hv
  rw [by_address]
  exact forall_congr' (fun j ↦ by rw [← Function.comp_apply (f := decode), hv]; rfl)

/-- Specializing the Batcher size formula to the address, index, and
payload fields. The hypothesis only counts the sorter. Decoding the
external basis and comparing the resulting records are separate costs. -/
theorem sorter_cost {h w g : ℕ} (hh : 1 ≤ h) (hw : h ≤ w)
    (formula : 4*g = h*(h+1)*2^h *
      (if 2*h+w = 0 then 0 else 6*(2*h)+6*(2*h+w)+2)) :
    g ≤ 16 * 2^h * w * h^2 := by
  have ha : h * (h+1) ≤ 2*h^2 := by
    calc
      _ ≤ h * (2*h) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*h^2 := by rw [Nat.pow_two]; ac_rfl
  have hb : (if 2*h+w = 0 then 0 else 6*(2*h)+6*(2*h+w)+2) ≤ 32*w := by
    split <;> omega
  have hc : 4*g ≤ 4*(16 * 2^h * w * h^2) := by
    rw [formula]
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right (2^h) ha) hb).trans_eq ?_
    rw [show 2*h^2*2^h*(32*w) = 2*32*2^h*w*h^2 by ac_rfl,
      show 2*32 = 4*16 by decide]
    ac_rfl
  omega

end SuperlinearMcsp.Stable
