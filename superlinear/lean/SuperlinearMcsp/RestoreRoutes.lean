/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.DegreePhysical
import SuperlinearMcsp.PanelRule
import SuperlinearMcsp.DisjointSums

/-!
# Site-local factorization of the degree-restoration router

Each demand matrix `d` on the fixed physical sites of a first-scale router book
is realized by a `LocalProduct.Routes` over the fixed physical edge graph
`f.book.position` with widths `Flow.capacity`. The four stages (left balancing
paths, two uniform shift legs, and reversed right balancing paths) use disjoint
summands of the physical edge slots, and the three intermediate boundary vectors
partition strictly by site and are summed out locally via `Product.sum_private`.
-/

noncomputable section

namespace SuperlinearMcsp.RestoreRoutes

open Router ShiftLeg FactorNet Flow Equality LocalProduct LocalChart
open RegularNetwork.Family
open scoped Classical

variable {H₀ : ℕ}

section Helpers

variable {V E I : Type} [Fintype V] [Fintype I]

/-- A single walk's relay factor is a local product over vertices when every edge
is visible at both of its endpoints. -/
private theorem walk_product {g : Flow.Graph V E} {ends : E → Fin 2 → V}
    (hends : ∀ e, (ends e 0 = g.src e ∧ ends e 1 = g.dst e) ∨
                  (ends e 0 = g.dst e ∧ ends e 1 = g.src e))
    {v w : V} {l : List E} (p : Flow.Walk g v w l) :
    Product
      (together (fun u (xy₁ xy₂ : Bool × Bool) ↦ (u = v → xy₁.1 = xy₂.1) ∧ (u = w → xy₁.2 = xy₂.2))
        (fun u (z₁ z₂ : Fin l.length → Bool) ↦
          ∀ (i : Fin l.length) (k : Fin 2), ends (l.get i) k = u → z₁ i = z₂ i))
      (fun a ↦ Flow.chain (ZMod 2) l a.1.1 a.1.2 a.2) := by
  induction p with
  | nil u₀ =>
      apply Product.single u₀
      intro a b hab
      simp only [Flow.chain]
      have h1 : a.1.1 = b.1.1 := hab.1.1 rfl
      have h2 : a.1.2 = b.1.2 := hab.1.2 rfl
      rw [h1, h2]
  | @cons j l e p ih =>
      have hhead : Product
          (together
            (fun u (xy₁ xy₂ : Bool × Bool) ↦
              (u = g.src e → xy₁.1 = xy₂.1) ∧ (u = j → xy₁.2 = xy₂.2))
            (fun u (z₁ z₂ : Fin (e :: l).length → Bool) ↦
              ∀ (i : Fin (e :: l).length) (k : Fin 2),
                ends ((e :: l).get i) k = u → z₁ i = z₂ i))
          (fun a ↦ if a.1.1 = a.2 0 then (1 : ZMod 2) else 0) := by
        apply Product.single (g.src e)
        intro a b hab
        have hx : a.1.1 = b.1.1 := hab.1.1 rfl
        have hz0 : a.2 0 = b.2 0 := by
          rcases hends e with ⟨h0, _⟩ | ⟨_, h1⟩
          · exact hab.2 0 0 h0
          · exact hab.2 0 1 h1
        rw [hx, hz0]
      have htail : Product
          (together
            (fun u (xy₁ xy₂ : Bool × Bool) ↦
              (u = g.src e → xy₁.1 = xy₂.1) ∧ (u = j → xy₁.2 = xy₂.2))
            (fun u (z₁ z₂ : Fin (e :: l).length → Bool) ↦
              ∀ (i : Fin (e :: l).length) (k : Fin 2),
                ends ((e :: l).get i) k = u → z₁ i = z₂ i))
          (fun a ↦ Flow.chain (ZMod 2) l (a.2 0) a.1.2 (fun i ↦ a.2 i.succ)) := by
        refine ih.pull
          (fun a : (Bool × Bool) × (Fin (e :: l).length → Bool) ↦
            ((a.2 0, a.1.2), fun i ↦ a.2 i.succ)) ?_
        intro u a b hab
        refine ⟨⟨?_, hab.1.2⟩, ?_⟩
        · intro hu
          subst u
          rcases hends e with ⟨_, h1⟩ | ⟨h0, _⟩
          · exact hab.2 0 1 h1
          · exact hab.2 0 0 h0
        · intro i k hik
          exact hab.2 i.succ k hik
      exact hhead.mul htail

/-- Installing an ordinary path-relay stage on physical edges `w` is a local
product over vertices with sum equal to coordinatewise equality of the two
boundary vectors. -/
private theorem ordinary_stage_routes [Fintype E] {g : Flow.Graph V E} {ends : E → Fin 2 → V}
    (hends : ∀ e, (ends e 0 = g.src e ∧ ends e 1 = g.dst e) ∨
                  (ends e 0 = g.dst e ∧ ends e 1 = g.src e))
    (p : I → Flow.Path g) (w : E → ℕ)
    (emb : Flow.Passage p ↪ Flow.Bus w)
    (hmatch : ∀ t, (emb t).1 = Flow.edgeOf p t) :
    Routes
      (together (atOwner (fun i ↦ (p i).first) (fun _ ↦ Bool))
                (atOwner (fun i ↦ (p i).last) (fun _ ↦ Bool)))
      ends w (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0) := by
  let H := together (atOwner (fun i ↦ (p i).first) (fun _ ↦ Bool))
                    (atOwner (fun i ↦ (p i).last) (fun _ ↦ Bool))
  let W := visible ends w
  let ebus : LocalProduct.Bus w ≃ (Flow.Bus w → Bool) :=
    { toFun := fun z t ↦ z t.1 t.2
      invFun := fun z e k ↦ z ⟨e, k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let gfun (a : ((I → Bool) × (I → Bool)) × LocalProduct.Bus w) : ZMod 2 :=
    Equality.install emb (Equality.ordinary (ZMod 2) p) a.1.1 a.1.2 (ebus a.2)
  have hzeros : Product (together H W)
      (fun a ↦ if Equality.Zeros emb (ebus a.2) then (1 : ZMod 2) else 0) := by
    have hpt (t : Flow.Bus w) : Product (together H W)
        (fun a ↦ if (¬ ∃ s, emb s = t) → ebus a.2 t = false then (1 : ZMod 2) else 0) := by
      apply Product.single (ends t.1 0)
      intro a b hab
      have he : a.2 t.1 = b.2 t.1 := hab.2 t.1 0 rfl
      have ht : ebus a.2 t = ebus b.2 t := congrFun he t.2
      rw [ht]
    refine (Product.all hpt).congr ?_
    intro a
    by_cases hz : Equality.Zeros emb (ebus a.2)
    · rw [ite_eq_left hz]
      exact Finset.prod_eq_one (fun t _ ↦ by rw [ite_eq_left (hz t)])
    · rw [ite_eq_right hz]
      unfold Equality.Zeros at hz
      push Not at hz
      obtain ⟨t, hnt, hne⟩ := hz
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hnt, hne])
  have hrelay : Product (together H W)
      (fun a ↦ Equality.ordinary (ZMod 2) p a.1.1 a.1.2 (Equality.unpack emb (ebus a.2))) := by
    have hpath (i : I) : Product (together H W)
        (fun a ↦ Flow.chain (ZMod 2) (p i).edges (a.1.1 i) (a.1.2 i)
          (fun k ↦ Equality.unpack emb (ebus a.2) ⟨i, k⟩)) := by
      refine (walk_product hends (p i).chain).pull
        (fun a : ((I → Bool) × (I → Bool)) × LocalProduct.Bus w ↦
          ((a.1.1 i, a.1.2 i), fun k ↦ Equality.unpack emb (ebus a.2) ⟨i, k⟩)) ?_
      intro u a b hab
      refine ⟨⟨fun hu ↦ hab.1.1 i hu.symm, fun hu ↦ hab.1.2 i hu.symm⟩, ?_⟩
      intro k s hks
      have hm : (emb ⟨i, k⟩).1 = (p i).edges.get k := hmatch ⟨i, k⟩
      have he : a.2 (emb ⟨i, k⟩).1 = b.2 (emb ⟨i, k⟩).1 := hab.2 (emb ⟨i, k⟩).1 s (hm.symm ▸ hks)
      exact congrFun he (emb ⟨i, k⟩).2
    exact Product.all hpath
  have hprod : Product (together H W) gfun := by
    refine (hzeros.mul hrelay).congr ?_
    intro a
    dsimp only [gfun, Equality.install]
    by_cases hz : Equality.Zeros emb (ebus a.2) <;> simp [hz]
  refine ⟨gfun, hprod, ?_⟩
  intro xy
  change (∑ z : LocalProduct.Bus w,
    Equality.install emb (Equality.ordinary (ZMod 2) p) xy.1 xy.2 (ebus z)) = _
  rw [Equiv.sum_comp ebus (fun z ↦ Equality.install emb (Equality.ordinary (ZMod 2) p) xy.1 xy.2 z)]
  have hinst := (Equality.ordinary_exact (R := ZMod 2) p).install emb xy.1 xy.2
  convert hinst

/-- Reversing the two endpoints of an ordinary stage swaps the two boundary roles. -/
private theorem ordinary_stage_reverse_routes [Fintype E] {g : Flow.Graph V E} {ends : E → Fin 2 → V}
    (hends : ∀ e, (ends e 0 = g.src e ∧ ends e 1 = g.dst e) ∨
                  (ends e 0 = g.dst e ∧ ends e 1 = g.src e))
    (p : I → Flow.Path g) (w : E → ℕ)
    (emb : Flow.Passage p ↪ Flow.Bus w)
    (hmatch : ∀ t, (emb t).1 = Flow.edgeOf p t) :
    Routes
      (together (atOwner (fun i ↦ (p i).last) (fun _ ↦ Bool))
                (atOwner (fun i ↦ (p i).first) (fun _ ↦ Bool)))
      ends w (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0) := by
  obtain ⟨gfun, hprod, hsum⟩ := ordinary_stage_routes hends p w emb hmatch
  refine ⟨fun a ↦ gfun ((a.1.2, a.1.1), a.2), ?_, ?_⟩
  · exact hprod.pull
      (fun a : ((I → Bool) × (I → Bool)) × LocalProduct.Bus w ↦ ((a.1.2, a.1.1), a.2))
      (fun v a b hab ↦ ⟨⟨hab.1.2, hab.1.1⟩, hab.2⟩)
  · intro xy
    rw [hsum (xy.2, xy.1)]
    exact if_congr eq_comm rfl rfl

end Helpers

section ShiftStage

variable {a j B n : ℕ} {hp : 2 ^ j ≤ a + j} {I : Type} [Fintype I]

/-- Evaluating one copy of the placed two-test shift network at a fixed mask `m`
factors over the sites via `b.sites`. -/
private theorem placed_shiftNet_product (b : RouterIndex.Realization hp B) (m : Site a j) :
    Product
      (together
        (together (atOwner (id : Site a j → Site a j) (fun _ ↦ Bool))
                  (atOwner (id : Site a j → Site a j) (fun _ ↦ Bool)))
        (visible (fun e k ↦ b.sites.location (e, k)) (fun _ ↦ 1)))
      (fun u ↦ ∏ v : b.net.V,
        (b.net.cell v).eval (Sum.elim (Sum.elim u.1.1 u.1.2) (fun e ↦ u.2 e 0)) m) := by
  let K := together
    (together (atOwner (id : Site a j → Site a j) (fun _ ↦ Bool))
              (atOwner (id : Site a j → Site a j) (fun _ ↦ Bool)))
    (visible (fun e k ↦ b.sites.location (e, k)) (fun _ ↦ 1))
  refine ⟨fun s u ↦ ∏ v ∈ Finset.univ.filter (fun v : b.net.V ↦ b.sites.site v = s),
      (b.net.cell v).eval (Sum.elim (Sum.elim u.1.1 u.1.2) (fun e ↦ u.2 e 0)) m, ?_, ?_⟩
  · intro s u₁ u₂ hu
    apply Finset.prod_congr rfl
    intro v hv
    have hvs : b.sites.site v = s := (Finset.mem_filter.mp hv).2
    apply congrArg (fun f ↦ (b.net.cell v).factor f m)
    funext k
    change Sum.elim (Sum.elim u₁.1.1 u₁.1.2) (fun e ↦ u₁.2 e 0) ((b.net.cell v).port k) =
      Sum.elim (Sum.elim u₂.1.1 u₂.1.2) (fun e ↦ u₂.2 e 0) ((b.net.cell v).port k)
    cases hlbl : (b.net.cell v).port k with
    | inl ext =>
        have hloc := b.sites.located (u := ⟨v, k⟩) hlbl
        rw [hvs] at hloc
        cases ext with
        | inl s' =>
            have hs' : s' = s := hloc.symm
            exact hu.1.1 s' hs'
        | inr s' =>
            have hs' : s' = s := hloc.symm
            exact hu.1.2 s' hs'
    | inr e =>
        obtain ⟨r, hr, _⟩ := b.net.exhaust e (u := ⟨v, k⟩) hlbl
        have hloc : b.sites.location (e, r) = s := by
          unfold Net.Placement.location
          rw [hr]
          exact hvs
        exact congrFun (hu.2 e r hloc) 0
  · intro u
    exact Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- One uniform shift leg (covering all `n` lanes and all `Site a j` shifts)
factors over sites on the physical shift-network wires `w`. -/
private theorem shift_stage_routes (b : RouterIndex.Realization hp B)
    (e : I ↪ Fin n × (Site a j × Site a j)) (w : b.net.E → ℕ)
    (hfits : ∀ u, Fintype.card (Site a j) * n ≤ w u) :
    Routes
      (together (atOwner (fun i ↦ (e i).2.1) (fun _ ↦ Bool))
                (atOwner (fun i ↦ (e i).2.2) (fun _ ↦ Bool)))
      (fun u k ↦ b.sites.location (u, k)) w
      (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0) := by
  let S := Site a j
  let H := together (atOwner (fun i ↦ (e i).2.1) (fun _ ↦ Bool))
                    (atOwner (fun i ↦ (e i).2.2) (fun _ ↦ Bool))
  let W := visible (fun u k ↦ b.sites.location (u, k)) w
  have hemb_ex (u : b.net.E) : Nonempty ((Fin n × S) ↪ Fin (w u)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      exact hfits u)
  let emb (u : b.net.E) : (Fin n × S) ↪ Fin (w u) := Classical.choice (hemb_ex u)
  let used (u : b.net.E) (idx : Fin (w u)) : Prop := ∃ lm, emb u lm = idx
  let zeroOk (z : LocalProduct.Bus w) : Prop :=
    ∀ u idx, ¬ used u idx → z u idx = false
  let slice (z : LocalProduct.Bus w) (l : Fin n) (m : S) : b.net.E → Bool :=
    fun u ↦ z u (emb u (l, m))
  let gfun (a : ((I → Bool) × (I → Bool)) × LocalProduct.Bus w) : ZMod 2 :=
    (if zeroOk a.2 then (1 : ZMod 2) else 0) *
      ∏ l : Fin n, ∏ m : S, ∏ v : b.net.V,
        (b.net.cell v).eval
          (Sum.elim (Sum.elim (send (boundary e a.1.1 l) m) (receive (boundary e a.1.2 l) m))
            (slice a.2 l m)) m
  have hzeroProd : Product (together H W) (fun a ↦ if zeroOk a.2 then (1 : ZMod 2) else 0) := by
    have hpt (t : Σ u : b.net.E, Fin (w u)) : Product (together H W)
        (fun a ↦ if ¬ used t.1 t.2 → a.2 t.1 t.2 = false then (1 : ZMod 2) else 0) := by
      apply Product.single (b.sites.location (t.1, 0))
      intro a₁ a₂ ha
      have he' := congrFun (ha.2 t.1 0 rfl) t.2
      rw [he']
    refine (Product.all hpt).congr ?_
    intro a
    by_cases hz : zeroOk a.2
    · rw [ite_eq_left hz]
      exact Finset.prod_eq_one (fun t _ ↦ by rw [ite_eq_left (hz t.1 t.2)])
    · rw [ite_eq_right hz]
      unfold zeroOk at hz
      push Not at hz
      obtain ⟨u, idx, hnu, hne⟩ := hz
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨u, idx⟩ : Σ u : b.net.E, Fin (w u)))
        (by simp [hnu, hne])
  have hcopyProd (lm : Fin n × S) : Product (together H W)
      (fun a ↦ ∏ v : b.net.V,
        (b.net.cell v).eval
          (Sum.elim
            (Sum.elim (send (boundary e a.1.1 lm.1) lm.2)
                      (receive (boundary e a.1.2 lm.1) lm.2))
            (slice a.2 lm.1 lm.2)) lm.2) := by
    refine (placed_shiftNet_product b lm.2).pull
      (fun a : ((I → Bool) × (I → Bool)) × LocalProduct.Bus w ↦
        ((send (boundary e a.1.1 lm.1) lm.2, receive (boundary e a.1.2 lm.1) lm.2),
         fun u (_ : Fin 1) ↦ slice a.2 lm.1 lm.2 u)) ?_
    intro s a₁ a₂ ha
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s' hs'
      subst hs'
      change pad e a₁.1.1 (lm.1, s', shift s' lm.2) = pad e a₂.1.1 (lm.1, s', shift s' lm.2)
      by_cases hex : ∃ i, e i = (lm.1, s', shift s' lm.2)
      · obtain ⟨i, hi⟩ := hex
        rw [← hi, pad_at, pad_at]
        have hown : (e i).2.1 = s' := by rw [hi]
        exact ha.1.1 i hown
      · rw [pad_unused _ _ _ hex, pad_unused _ _ _ hex]
    · intro s' hs'
      subst hs'
      change pad e a₁.1.2 (lm.1, shift s' lm.2, s') = pad e a₂.1.2 (lm.1, shift s' lm.2, s')
      by_cases hex : ∃ i, e i = (lm.1, shift s' lm.2, s')
      · obtain ⟨i, hi⟩ := hex
        rw [← hi, pad_at, pad_at]
        have hown : (e i).2.2 = s' := by rw [hi]
        exact ha.1.2 i hown
      · rw [pad_unused _ _ _ hex, pad_unused _ _ _ hex]
    · intro u k huk
      funext _
      exact congrFun (ha.2 u k huk) (emb u (lm.1, lm.2))
  have hprod : Product (together H W) gfun := by
    have hall := Product.all hcopyProd
    refine (hzeroProd.mul hall).congr ?_
    intro a
    dsimp only [gfun]
    rw [Fintype.prod_prod_type]
  refine ⟨gfun, hprod, ?_⟩
  intro xy
  -- Biject zeroOk wire assignments with `(Fin n × S → b.net.E → Bool)`
  let packZ (f : Fin n × S → b.net.E → Bool) : LocalProduct.Bus w :=
    fun u idx ↦ if h : ∃ lm, emb u lm = idx then f h.choose u else false
  have hpack_ok (f : Fin n × S → b.net.E → Bool) : zeroOk (packZ f) := by
    intro u idx hnu
    dsimp only [packZ]
    exact dite_eq_right hnu
  have hpack_slice (f : Fin n × S → b.net.E → Bool) (l : Fin n) (m : S) :
      slice (packZ f) l m = f (l, m) := by
    funext u
    have h : ∃ lm, emb u lm = emb u (l, m) := ⟨(l, m), rfl⟩
    simp only [slice, packZ, dite_eq_left h]
    rw [(emb u).injective h.choose_spec]
  have hpack_inj : Function.Injective packZ := by
    intro f₁ f₂ hf
    funext lm u
    have h := congrFun (hpack_slice f₁ lm.1 lm.2) u
    have h' := congrFun (hpack_slice f₂ lm.1 lm.2) u
    rw [hf] at h
    exact h.symm.trans h'
  have hpack_surj (z : LocalProduct.Bus w) (hz : zeroOk z) :
      packZ (fun lm u ↦ slice z lm.1 lm.2 u) = z := by
    funext u idx
    by_cases h : ∃ lm, emb u lm = idx
    · simp only [packZ, dite_eq_left h, slice]
      rw [h.choose_spec]
    · simp only [packZ, dite_eq_right h]
      exact (hz u idx h).symm
  rcases xy with ⟨x, y⟩
  calc
    (∑ z : LocalProduct.Bus w, gfun ((x, y), z)) =
        ∑ z ∈ Finset.univ.image packZ, gfun ((x, y), z) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hnz
      have hbad : ¬ zeroOk z := fun hz ↦ hnz (Finset.mem_image.mpr
        ⟨fun lm u ↦ slice z lm.1 lm.2 u, Finset.mem_univ _, hpack_surj z hz⟩)
      simp [gfun, hbad]
    _ = ∑ f : Fin n × S → b.net.E → Bool,
          ∏ l : Fin n, ∏ m : S, ∏ v : b.net.V,
            (b.net.cell v).eval
              (Sum.elim
                (Sum.elim (send (boundary e x l) m) (receive (boundary e y l) m))
                (f (l, m))) m := by
      rw [Finset.sum_image (hpack_inj.injOn)]
      apply Finset.sum_congr rfl
      intro f _
      simp only [gfun, ite_eq_left (hpack_ok f), one_mul, hpack_slice]
    _ = ∏ lm : Fin n × S,
          b.net.eval (Sum.elim (send (boundary e x lm.1) lm.2)
                               (receive (boundary e y lm.1) lm.2)) lm.2 := by
      have hrew : (∑ f : Fin n × S → b.net.E → Bool,
          ∏ l : Fin n, ∏ m : S, ∏ v : b.net.V,
            (b.net.cell v).eval
              (Sum.elim
                (Sum.elim (send (boundary e x l) m) (receive (boundary e y l) m))
                (f (l, m))) m) =
        ∑ f : Fin n × S → b.net.E → Bool,
          ∏ lm : Fin n × S, ∏ v : b.net.V,
            (b.net.cell v).eval
              (Sum.elim
                (Sum.elim (send (boundary e x lm.1) lm.2) (receive (boundary e y lm.1) lm.2))
                (f lm)) lm.2 := by
        apply Finset.sum_congr rfl
        intro f _
        exact (Fintype.prod_prod_type (fun lm : Fin n × S ↦
          ∏ v : b.net.V, (b.net.cell v).eval
            (Sum.elim
              (Sum.elim (send (boundary e x lm.1) lm.2) (receive (boundary e y lm.1) lm.2))
              (f lm)) lm.2)).symm
      rw [hrew, ← Fintype.prod_sum (fun (lm : Fin n × S) (z : b.net.E → Bool) ↦
        ∏ v : b.net.V, (b.net.cell v).eval
          (Sum.elim (Sum.elim (send (boundary e x lm.1) lm.2)
                              (receive (boundary e y lm.1) lm.2)) z) lm.2)]
      apply Fintype.prod_congr
      intro lm
      simp only [FactorNet.Net.eval, Finset.sum_apply, Finset.prod_apply]
    _ = ∏ l : Fin n, ∏ m : S,
          if moved m (send (boundary e x l) m) = receive (boundary e y l) m
          then (1 : ZMod 2) else 0 := by
      rw [Fintype.prod_prod_type]
      apply Fintype.prod_congr
      intro l
      apply Fintype.prod_congr
      intro m
      exact b.correct m (send (boundary e x l) m) (receive (boundary e y l) m)
    _ = if x = y then (1 : ZMod 2) else 0 := by
      simp only [Finset.prod_boole, Finset.mem_univ, forall_const]
      by_cases h : x = y
      · subst h
        have hall : ∀ l : Fin n, ∀ m : S,
            moved m (send (boundary e x l) m) = receive (boundary e x l) m :=
          fun l ↦ (ShiftLeg.all_shifts (boundary e x l) (boundary e x l)).mpr rfl
        simp [hall]
      · have hnot : ¬ ∀ l : Fin n, ∀ m : S,
            moved m (send (boundary e x l) m) = receive (boundary e y l) m := by
          intro hall
          apply h
          apply boundary_injective e
          funext l
          exact (ShiftLeg.all_shifts (boundary e x l) (boundary e y l)).mp (hall l)
        simp [h, hnot]

end ShiftStage

section CompleteRouter

/-- Endpoint map of the physical restoration graph in `LocalProduct` format. -/
def physLeg (f : FirstScale.Fixed H₀) :
    Flow.PhysicalEdges f.book.shiftNet → Fin 2 → Site f.a H₀.log2 :=
  fun e k ↦ f.book.position (e, k)

/-- Capacity width vector chosen by `physicalRoute` for a site demand matrix `d`. -/
def routeCap (f : FirstScale.Fixed H₀)
    (d : Site f.a H₀.log2 × Site f.a H₀.log2 → ℕ) :
    Flow.PhysicalEdges f.book.shiftNet → ℕ :=
  Flow.capacity f.book.shiftNet.net.E
    (f.book.schedules (physicalRoute f d).layout)
    (f.book.counts (physicalRoute f d).layout)
    (physicalRoute f d).copies

abbrev DemandEnd (f : FirstScale.Fixed H₀) :=
  (Site f.a H₀.log2 × Site f.a H₀.log2) × Fin 2

def demandOwner (f : FirstScale.Fixed H₀) : DemandEnd f → Site f.a H₀.log2 :=
  fun x ↦ if x.2 = 0 then x.1.1 else x.1.2

def demandWidth (f : FirstScale.Fixed H₀)
    (d : Site f.a H₀.log2 × Site f.a H₀.log2 → ℕ) : DemandEnd f → ℕ :=
  fun x ↦ d x.1

def demandValue (f : FirstScale.Fixed H₀)
    (d : Site f.a H₀.log2 × Site f.a H₀.log2 → ℕ)
    (x : LocalProduct.Bus (demandWidth f d)) : ZMod 2 :=
  ∏ st : Site f.a H₀.log2 × Site f.a H₀.log2,
    LocalProduct.check (ZMod 2) (x (st, 0)) (x (st, 1))

private theorem orient_permEnds {a j : ℕ} (τ : Fin 48 → Equiv.Perm (Site a j))
    (cur : Fin 48 × Site a j → ℝ) (e : Fin 48 × Site a j) :
    (Flow.permEnds τ (e, 0) = (Flow.orient (Flow.permGraph τ) cur).src e ∧
     Flow.permEnds τ (e, 1) = (Flow.orient (Flow.permGraph τ) cur).dst e) ∨
    (Flow.permEnds τ (e, 0) = (Flow.orient (Flow.permGraph τ) cur).dst e ∧
     Flow.permEnds τ (e, 1) = (Flow.orient (Flow.permGraph τ) cur).src e) := by
  by_cases h : 0 ≤ cur e
  · left
    simp [Flow.permEnds, Flow.orient, Flow.permGraph, h]
  · right
    simp [Flow.permEnds, Flow.orient, Flow.permGraph, h]

/-- Abstract four-stage router composition: combine four local-product equality stages
on disjoint edge summands, summing out three site-owned intermediate vectors. -/
private theorem four_stage_routes {S J E₁ E₂ E₃ E₄ I : Type}
    [Fintype S] [Fintype J] [Fintype E₁] [Fintype E₂] [Fintype E₃] [Fintype E₄] [Fintype I]
    {owner : J → S} {dw : J → ℕ}
    {ends₁ : E₁ → Fin 2 → S} {ends₂ : E₂ → Fin 2 → S}
    {ends₃ : E₃ → Fin 2 → S} {ends₄ : E₄ → Fin 2 → S}
    {cap : (E₁ ⊕ E₄) ⊕ (E₂ ⊕ E₃) → ℕ}
    {o0 o1 o2 o3 o4 : I → S}
    (inX inY : LocalProduct.Bus dw → (I → Bool))
    (hinX : ∀ s x₁ x₂, atRole owner dw s x₁ x₂ → ∀ i, o0 i = s → inX x₁ i = inX x₂ i)
    (hinY : ∀ s x₁ x₂, atRole owner dw s x₁ x₂ → ∀ i, o4 i = s → inY x₁ i = inY x₂ i)
    (h1 : Routes (together (atOwner o0 (fun _ ↦ Bool)) (atOwner o1 (fun _ ↦ Bool)))
      ends₁ (fun e ↦ cap (.inl (.inl e))) (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0))
    (h2 : Routes (together (atOwner o1 (fun _ ↦ Bool)) (atOwner o2 (fun _ ↦ Bool)))
      ends₂ (fun e ↦ cap (.inr (.inl e))) (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0))
    (h3 : Routes (together (atOwner o2 (fun _ ↦ Bool)) (atOwner o3 (fun _ ↦ Bool)))
      ends₃ (fun e ↦ cap (.inr (.inr e))) (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0))
    (h4 : Routes (together (atOwner o3 (fun _ ↦ Bool)) (atOwner o4 (fun _ ↦ Bool)))
      ends₄ (fun e ↦ cap (.inl (.inr e))) (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0)) :
    Routes (atRole owner dw)
      (fun e k ↦ match e with
        | .inl (.inl e) => ends₁ e k
        | .inl (.inr e) => ends₄ e k
        | .inr (.inl e) => ends₂ e k
        | .inr (.inr e) => ends₃ e k)
      cap
      (fun x ↦ if inX x = inY x then (1 : ZMod 2) else 0) := by
  obtain ⟨g1, hp1, hs1⟩ := h1
  obtain ⟨g2, hp2, hs2⟩ := h2
  obtain ⟨g3, hp3, hs3⟩ := h3
  obtain ⟨g4, hp4, hs4⟩ := h4
  let ends : (E₁ ⊕ E₄) ⊕ (E₂ ⊕ E₃) → Fin 2 → S := fun e k ↦ match e with
    | .inl (.inl e) => ends₁ e k
    | .inl (.inr e) => ends₄ e k
    | .inr (.inl e) => ends₂ e k
    | .inr (.inr e) => ends₃ e k
  let z1 (z : LocalProduct.Bus cap) : LocalProduct.Bus (fun e ↦ cap (.inl (.inl e))) :=
    fun e ↦ z (.inl (.inl e))
  let z4 (z : LocalProduct.Bus cap) : LocalProduct.Bus (fun e ↦ cap (.inl (.inr e))) :=
    fun e ↦ z (.inl (.inr e))
  let z2 (z : LocalProduct.Bus cap) : LocalProduct.Bus (fun e ↦ cap (.inr (.inl e))) :=
    fun e ↦ z (.inr (.inl e))
  let z3 (z : LocalProduct.Bus cap) : LocalProduct.Bus (fun e ↦ cap (.inr (.inr e))) :=
    fun e ↦ z (.inr (.inr e))
  let splitBus : LocalProduct.Bus cap ≃
      LocalProduct.Bus (fun e ↦ cap (.inl (.inl e))) ×
      LocalProduct.Bus (fun e ↦ cap (.inl (.inr e))) ×
      LocalProduct.Bus (fun e ↦ cap (.inr (.inl e))) ×
      LocalProduct.Bus (fun e ↦ cap (.inr (.inr e))) :=
    { toFun := fun z ↦ (z1 z, z4 z, z2 z, z3 z)
      invFun := fun ⟨a, b, f', t'⟩ e ↦ match e with
        | .inl (.inl e) => a e
        | .inl (.inr e) => b e
        | .inr (.inl e) => f' e
        | .inr (.inr e) => t' e
      left_inv := fun z ↦ by funext e; rcases e with (e|e)|(e|e) <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  let H := atRole owner dw
  let W := visible ends cap
  let M1 := atOwner o1 (fun _ : I ↦ Bool)
  let M2 := atOwner o2 (fun _ : I ↦ Bool)
  let M3 := atOwner o3 (fun _ : I ↦ Bool)
  let Q := together (together (together (together H W) M1) M2) M3
  let Dom :=
    (((LocalProduct.Bus dw × LocalProduct.Bus cap) × (I → Bool)) × (I → Bool)) × (I → Bool)
  let F1 (u : Dom) : ZMod 2 := g1 ((inX u.1.1.1.1, u.1.1.2), z1 u.1.1.1.2)
  let F2 (u : Dom) : ZMod 2 := g2 ((u.1.1.2, u.1.2), z2 u.1.1.1.2)
  let F3 (u : Dom) : ZMod 2 := g3 ((u.1.2, u.2), z3 u.1.1.1.2)
  let F4 (u : Dom) : ZMod 2 := g4 ((u.2, inY u.1.1.1.1), z4 u.1.1.1.2)
  have hF1 : Product Q F1 := by
    refine hp1.pull (fun u : Dom ↦ ((inX u.1.1.1.1, u.1.1.2), z1 u.1.1.1.2)) ?_
    intro s u₁ u₂ hu
    exact ⟨⟨hinX s u₁.1.1.1.1 u₂.1.1.1.1 hu.1.1.1.1, hu.1.1.2⟩,
      fun e k hk ↦ hu.1.1.1.2 (.inl (.inl e)) k hk⟩
  have hF2 : Product Q F2 := by
    refine hp2.pull (fun u : Dom ↦ ((u.1.1.2, u.1.2), z2 u.1.1.1.2)) ?_
    intro s u₁ u₂ hu
    exact ⟨⟨hu.1.1.2, hu.1.2⟩, fun e k hk ↦ hu.1.1.1.2 (.inr (.inl e)) k hk⟩
  have hF3 : Product Q F3 := by
    refine hp3.pull (fun u : Dom ↦ ((u.1.2, u.2), z3 u.1.1.1.2)) ?_
    intro s u₁ u₂ hu
    exact ⟨⟨hu.1.2, hu.2⟩, fun e k hk ↦ hu.1.1.1.2 (.inr (.inr e)) k hk⟩
  have hF4 : Product Q F4 := by
    refine hp4.pull (fun u : Dom ↦ ((u.2, inY u.1.1.1.1), z4 u.1.1.1.2)) ?_
    intro s u₁ u₂ hu
    exact ⟨⟨hu.2, hinY s u₁.1.1.1.1 u₂.1.1.1.1 hu.1.1.1.1⟩,
      fun e k hk ↦ hu.1.1.1.2 (.inl (.inr e)) k hk⟩
  have hAll : Product Q (fun u : Dom ↦ F1 u * F2 u * F3 u * F4 u) :=
    ((hF1.mul hF2).mul hF3).mul hF4
  have hHW_refl : ∀ v (p : LocalProduct.Bus dw × LocalProduct.Bus cap),
      together H W v p p := fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hstep3 := Product.sum_private o3 hAll
    (fun v u ↦ ⟨⟨hHW_refl v u.1.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
  have hstep2 := Product.sum_private o2 hstep3
    (fun v u ↦ ⟨hHW_refl v u.1, fun _ _ ↦ rfl⟩)
  have hstep1 := Product.sum_private o1 hstep2 hHW_refl
  refine ⟨_, hstep1, ?_⟩
  intro x
  calc
    (∑ z : LocalProduct.Bus cap, ∑ m1 : I → Bool, ∑ m2 : I → Bool, ∑ m3 : I → Bool,
        F1 ((((x, z), m1), m2), m3) * F2 ((((x, z), m1), m2), m3) *
        F3 ((((x, z), m1), m2), m3) * F4 ((((x, z), m1), m2), m3))
      = ∑ m1 : I → Bool, ∑ m2 : I → Bool, ∑ m3 : I → Bool, ∑ z : LocalProduct.Bus cap,
          g1 ((inX x, m1), z1 z) * g2 ((m1, m2), z2 z) *
          g3 ((m2, m3), z3 z) * g4 ((m3, inY x), z4 z) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m2 _
        rw [Finset.sum_comm]
    _ = ∑ m1 : I → Bool, ∑ m2 : I → Bool, ∑ m3 : I → Bool,
          (if inX x = m1 then (1 : ZMod 2) else 0) *
          (if m1 = m2 then (1 : ZMod 2) else 0) *
          (if m2 = m3 then (1 : ZMod 2) else 0) *
          (if m3 = inY x then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl; intro m1 _
        apply Finset.sum_congr rfl; intro m2 _
        apply Finset.sum_congr rfl; intro m3 _
        rw [← Equiv.sum_comp splitBus.symm]
        simp only [Fintype.sum_prod_type]
        have hsplit (a : LocalProduct.Bus (fun e ↦ cap (.inl (.inl e))))
            (b : LocalProduct.Bus (fun e ↦ cap (.inl (.inr e))))
            (f' : LocalProduct.Bus (fun e ↦ cap (.inr (.inl e))))
            (t' : LocalProduct.Bus (fun e ↦ cap (.inr (.inr e)))) :
            z1 (splitBus.symm (a, b, f', t')) = a ∧
            z4 (splitBus.symm (a, b, f', t')) = b ∧
            z2 (splitBus.symm (a, b, f', t')) = f' ∧
            z3 (splitBus.symm (a, b, f', t')) = t' := ⟨rfl, rfl, rfl, rfl⟩
        simp only [hsplit]
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hs1, hs2, hs3, hs4]
    _ = if inX x = inY x then (1 : ZMod 2) else 0 := by
        rw [Finset.sum_eq_single (inX x)]
        · rw [Finset.sum_eq_single (inX x)]
          · rw [Finset.sum_eq_single (inX x)]
            · simp
            · intro m3 _ hm3; simp [Ne.symm hm3]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro m2 _ hm2; simp [Ne.symm hm2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m1 _ hm1; simp [Ne.symm hm1]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-- Full site-local factorization of the first-scale router for any demand matrix `d`. -/
theorem physicalRoute_routes (f : FirstScale.Fixed H₀)
    (d : Site f.a H₀.log2 × Site f.a H₀.log2 → ℕ) :
    Routes (atRole (demandOwner f) (demandWidth f d)) (physLeg f) (routeCap f d)
      (demandValue f d) := by
  let route := physicalRoute f d
  let c := route.diagram
  let cap := routeCap f d
  let I := Flow.Channel (f.book.counts route.layout) route.copies
  let sL := (f.book.schedules route.layout).left
  let sR := (f.book.schedules route.layout).right
  have h1 := ordinary_stage_routes (ends := fun e k ↦ Flow.permEnds f.book.π (e, k))
    (orient_permEnds f.book.π sL.current)
    (fun i : I ↦ (c.trip i).left) (Flow.leftWidth cap) c.left c.matchesLeft
  have h2_raw := shift_stage_routes f.book.shiftNet (c.legs false)
    (fun e ↦ cap (Flow.uniformSlot false e)) (c.fits false)
  have h3_raw := shift_stage_routes f.book.shiftNet (c.legs true)
    (fun e ↦ cap (Flow.uniformSlot true e)) (c.fits true)
  have h4 := ordinary_stage_reverse_routes (ends := fun e k ↦ Flow.permEnds f.book.π (e, k))
    (orient_permEnds f.book.π sR.current)
    (fun i : I ↦ (c.trip i).right) (Flow.rightWidth cap) c.right c.matchesRight
  have h2 : Routes
      (together (atOwner (fun i : I ↦ (c.trip i).left.last) (fun _ ↦ Bool))
                (atOwner (fun i : I ↦ (c.trip i).mid) (fun _ ↦ Bool)))
      (fun u k ↦ f.book.shiftNet.sites.location (u, k))
      (fun e ↦ cap (.inr (.inl e)))
      (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0) := by
    have he1 : (fun i : I ↦ (c.legs false i).2.1) = (fun i : I ↦ (c.trip i).left.last) := by
      funext i; have hm := c.matchesPair false i; exact congrArg Prod.fst hm
    have he2 : (fun i : I ↦ (c.legs false i).2.2) = (fun i : I ↦ (c.trip i).mid) := by
      funext i; have hm := c.matchesPair false i; exact congrArg Prod.snd hm
    have h2cap : (fun e => cap (Flow.uniformSlot false e)) = (fun e => cap (.inr (.inl e))) := by
      funext e; rfl
    have h2_rw := h2cap ▸ h2_raw
    have heq1 : (fun i : I => ((c.legs false) i).2.1) = (fun i : I => (c.trip i).left.last) := he1
    have heq2 : (fun i : I => ((c.legs false) i).2.2) = (fun i : I => (c.trip i).mid) := he2
    have heq1_c := congrArg (atOwner · (fun _ => Bool)) heq1
    have heq2_c := congrArg (atOwner · (fun _ => Bool)) heq2
    exact heq1_c ▸ heq2_c ▸ h2_rw
  have h3 : Routes
      (together (atOwner (fun i : I ↦ (c.trip i).mid) (fun _ ↦ Bool))
                (atOwner (fun i : I ↦ (c.trip i).right.last) (fun _ ↦ Bool)))
      (fun u k ↦ f.book.shiftNet.sites.location (u, k))
      (fun e ↦ cap (.inr (.inr e)))
      (fun xy ↦ if xy.1 = xy.2 then (1 : ZMod 2) else 0) := by
    have he1 : (fun i : I ↦ (c.legs true i).2.1) = (fun i : I ↦ (c.trip i).mid) := by
      funext i; have hm := c.matchesPair true i; exact congrArg Prod.fst hm
    have he2 : (fun i : I ↦ (c.legs true i).2.2) = (fun i : I ↦ (c.trip i).right.last) := by
      funext i; have hm := c.matchesPair true i; exact congrArg Prod.snd hm
    have h3cap : (fun e => cap (Flow.uniformSlot true e)) = (fun e => cap (.inr (.inr e))) := by
      funext e; rfl
    have h3_rw := h3cap ▸ h3_raw
    have heq1 : (fun i : I => ((c.legs true) i).2.1) = (fun i : I => (c.trip i).mid) := he1
    have heq2 : (fun i : I => ((c.legs true) i).2.2) = (fun i : I => (c.trip i).right.last) := he2
    have heq1_c := congrArg (atOwner · (fun _ => Bool)) heq1
    have heq2_c := congrArg (atOwner · (fun _ => Bool)) heq2
    exact heq1_c ▸ heq2_c ▸ h3_rw
  let inX (x : LocalProduct.Bus (demandWidth f d)) : I → Bool :=
    Flow.pad c.input (fun t ↦ x (t.1, 0) t.2)
  let inY (x : LocalProduct.Bus (demandWidth f d)) : I → Bool :=
    Flow.pad c.input (fun t ↦ x (t.1, 1) t.2)
  have hfour := four_stage_routes (owner := demandOwner f) (cap := cap) inX inY
    (fun s x₁ x₂ hx i hi ↦ by
      by_cases hex : ∃ t, c.input t = i
      · obtain ⟨t, rfl⟩ := hex
        simp only [inX, Flow.pad_at]
        have hs : (t.1).1 = s :=
          (congrArg Prod.fst (c.matchesInput t)).symm.trans ((c.trip (c.input t)).src.symm.trans hi)
        exact congrFun (hx (t.1, 0) hs) t.2
      · simp only [inX, Flow.pad_unused _ _ _ hex])
    (fun s x₁ x₂ hx i hi ↦ by
      by_cases hex : ∃ t, c.input t = i
      · obtain ⟨t, rfl⟩ := hex
        simp only [inY, Flow.pad_at]
        have hs : (t.1).2 = s :=
          (congrArg Prod.snd (c.matchesInput t)).symm.trans ((c.trip (c.input t)).dst.symm.trans hi)
        exact congrFun (hx (t.1, 1) hs) t.2
      · simp only [inY, Flow.pad_unused _ _ _ hex])
    h1 h2 h3 h4
  have hends : (fun (e : Flow.PhysicalEdges f.book.shiftNet) (k : Fin 2) ↦ match e with
      | .inl (.inl e) => Flow.permEnds f.book.π (e, k)
      | .inl (.inr e) => Flow.permEnds f.book.π (e, k)
      | .inr (.inl e) => f.book.shiftNet.sites.location (e, k)
      | .inr (.inr e) => f.book.shiftNet.sites.location (e, k)) = physLeg f := by
    funext e k
    rcases e with (e | e) | (e | e) <;> rfl
  have hval : (fun x ↦ if inX x = inY x then (1 : ZMod 2) else 0) = demandValue f d := by
    funext x
    have hiff : inX x = inY x ↔ ∀ st, x (st, 0) = x (st, 1) := by
      constructor
      · intro heq st
        funext k
        exact congrFun (Flow.pad_injective c.input heq) ⟨st, k⟩
      · intro hall
        apply congrArg (Flow.pad c.input)
        funext t
        exact congrFun (hall t.1) t.2
    unfold demandValue LocalProduct.check
    by_cases h : ∀ st, x (st, 0) = x (st, 1)
    · rw [ite_eq_left (hiff.mpr h)]
      exact (Finset.prod_eq_one (fun st _ ↦ by rw [ite_eq_left (h st)])).symm
    · rw [ite_eq_right (fun he ↦ h (hiff.mp he))]
      push Not at h
      obtain ⟨st, hne⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ st) (by rw [ite_eq_right hne])).symm
  obtain ⟨g, hp, hs⟩ := hfour
  refine ⟨g, ?_, ?_⟩
  · change Product (together (atRole (demandOwner f) (demandWidth f d)) (visible (physLeg f) cap)) g
    rw [← hends]
    convert hp
    rename_i e _
    rcases e with (e | e) | (e | e) <;> rfl
  · intro x
    rw [← hval]
    convert hs x

end CompleteRouter

end SuperlinearMcsp.RestoreRoutes
