import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Mathlib.CategoryTheory.CofilteredSystem
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerKonigLemma
open CategoryTheory

theorem konig {H : ℕ → Type} (p : ∀ {i i' : ℕ}, i ≤ i' → H i' → H i) (pid : ∀ i y, p (le_refl i) y = y)
    (pp : ∀ {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') y, p h (p h' y) = p (h.trans h') y)
    (G : ∀ i, Set (H i)) (hfin : ∀ i, Finite (G i)) (hne : ∀ i, (G i).Nonempty)
    (hmap : ∀ {i i' : ℕ} (h : i ≤ i') y, y ∈ G i' → p h y ∈ G i) :
    ∃ x : ∀ i, H i, (∀ i, x i ∈ G i) ∧ ∀ {i i' : ℕ} (h : i ≤ i'), p h (x i') = x i := by
  let F : CategoryTheory.Functor ℕᵒᵖ Type :=
    { obj := fun k => G k.unop
      map := fun {k k'} f => TypeCat.ofHom fun w => ⟨p (CategoryTheory.leOfHom f.unop) w.1, hmap _ _ w.2⟩
      map_id := fun k => by ext w; exact pid _ _
      map_comp := fun {a b c} f g => by ext w; exact (pp _ _ _).symm }
  have : ∀ k : ℕᵒᵖ, Finite (F.obj k) := fun k => hfin k.unop
  have : ∀ k : ℕᵒᵖ, Nonempty (F.obj k) := fun k => (hne k.unop).to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun i => (s (Opposite.op i)).1, fun i => (s (Opposite.op i)).2, fun {i i'} h => ?_⟩
  have := hs (CategoryTheory.homOfLE h).op
  exact congrArg Subtype.val this

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem tr_tr (T : ComplexTower₂ R) (j : ℕ) {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') (y : T.UltraproductCohomology₂ U j i'') :
    upH U (fun n => T.tr n h) j (upH U (fun n => T.tr n h') j y) = upH U (fun n => T.tr n (h.trans h')) j y := by
  have e1 := ChangeOfWeight.Pk.upMap_comp (U := U) (fun n => hm (T.tr n h') j) (fun n => hm (T.tr n h) j) y
  have e2 := ChangeOfWeight.Pk.upMap_congr (U := U) (fun n => (hm (T.tr n h) j).comp (hm (T.tr n h') j))
    (fun n => hm (T.tr n (h.trans h')) j) (Filter.Eventually.of_forall fun n v => by
      show hm (T.tr n h) j (hm (T.tr n h') j v) = _
      rw [cohomologyMap_comp₅]
      exact cohomologyMap_congr₃ _ _ j (fun w => T.tr_tr n h h' j w) v) y
  exact e1.trans e2

theorem tr_refl (T : ComplexTower₂ R) (j i : ℕ) (y : T.UltraproductCohomology₂ U j i) : upH U (fun n => T.tr n (le_refl i)) j y = y := by
  refine ChangeOfWeight.Pk.upMap_id (U := U) (fun n => hm (T.tr n (le_refl i)) j) (Filter.Eventually.of_forall fun n v => ?_) y
  induction v using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (T.tr_id n i j v.1))

theorem agree (T : ComplexTower₂ R) (j : ℕ) (x y : T.L U j) {i i' : ℕ} (h : i ≤ i') (e : x.1 i' = y.1 i') : x.1 i = y.1 i := by
  have hx := x.2 i i' h
  have hy := y.2 i i' h
  rw [← hx, ← hy, e]

theorem finite_cohomologyUltraproduct_of_bdd (T : ComplexTower₂ R) (hb : T.Bdd U) (j i : ℕ) : Finite (T.UltraproductCohomology₂ U j i) := by
  obtain ⟨c, hc⟩ := hb i j
  exact ChangeOfWeight.Pk.up_fin c hc

end
end TowerKonigLemma
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerStableImages
open TowerKonigLemma

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

def img (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (j i d : ℕ) : Set (T.UltraproductCohomology₂ U j i) :=
  {v | ∃ (z : T.UltraproductCohomology₂ U j d) (h : i ≤ d), upH U (fun n => T.tr n h) j z = v}

theorem img_anti (T : ComplexTower₂ R) (j i : ℕ) {d d' : ℕ} (hd : i ≤ d) (h : d ≤ d') : img U T j i d' ⊆ img U T j i d := by
  rintro v ⟨z, h', rfl⟩
  exact ⟨upH U (fun n => T.tr n h) j z, hd, tr_tr T j hd h z⟩

def mkL (T : ComplexTower₂ R) (j : ℕ) (x : ∀ i, T.UltraproductCohomology₂ U j i)
    (hx : ∀ {i i' : ℕ} (h : i ≤ i'), upH U (fun n => T.tr n h) j (x i') = x i) : T.L U j :=
  ⟨x, fun i i' h => hx h⟩

theorem stab (T : ComplexTower₂ R) (j : ℕ) (hb : T.Bdd U) (i : ℕ) :
    ∃ D, i ≤ D ∧ ∀ d, D ≤ d → img U T j i d = img U T j i D := by
  have hf : (img U T j i i).Finite := by
    have := finite_cohomologyUltraproduct_of_bdd T hb j i
    exact Set.toFinite _
  let S : Set ℕ := {c | ∃ d, i ≤ d ∧ (img U T j i d).ncard = c}
  have hS : S.Nonempty := ⟨_, i, le_refl i, rfl⟩
  obtain ⟨D, hD, hDc⟩ := Nat.sInf_mem hS
  refine ⟨D, hD, fun d hd => ?_⟩
  have hsub := img_anti (U := U) T j i hD hd
  have hfin : (img U T j i D).Finite := hf.subset (img_anti (U := U) T j i (le_refl i) hD)
  refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
  rw [hDc]
  exact Nat.sInf_le ⟨d, hD.trans hd, rfl⟩

theorem lift (T : ComplexTower₂ R) (j : ℕ) (hb : T.Bdd U) (i : ℕ) :
    ∃ (i' : ℕ) (h : i ≤ i'), ∀ y : T.UltraproductCohomology₂ U j i', ∃ x : T.L U j, x.1 i = upH U (fun n => T.tr n h) j y := by
  obtain ⟨D, hD, hst⟩ := stab T j hb i
  refine ⟨D, hD, fun y => ?_⟩
  set v := upH U (fun n => T.tr n hD) j y
  let G : ∀ m, Set (T.UltraproductCohomology₂ U j m) := fun m =>
    {w | ∃ (z : T.UltraproductCohomology₂ U j (D + m)) (h1 : m ≤ D + m) (h2 : i ≤ D + m),
      upH U (fun n => T.tr n h1) j z = w ∧ upH U (fun n => T.tr n h2) j z = v}
  have hfin : ∀ m, Finite (G m) := fun m => by
    have := finite_cohomologyUltraproduct_of_bdd T hb j m
    exact Subtype.finite
  have hne : ∀ m, (G m).Nonempty := fun m => by
    have hv : v ∈ img U T j i (D + m) := by
      rw [hst (D + m) (Nat.le_add_right D m)]
      exact ⟨y, hD, rfl⟩
    obtain ⟨z, h2, hz⟩ := hv
    exact ⟨_, z, Nat.le_add_left m D, h2, rfl, hz⟩
  have hmap : ∀ {m m' : ℕ} (h : m ≤ m') w, w ∈ G m' → upH U (fun n => T.tr n h) j w ∈ G m := by
    rintro m m' h w ⟨z, h1, h2, rfl, hz⟩
    have hDm : D + m ≤ D + m' := Nat.add_le_add_left h D
    refine ⟨upH U (fun n => T.tr n hDm) j z, Nat.le_add_left m D, hD.trans (Nat.le_add_right D m), ?_, ?_⟩
    · rw [tr_tr, tr_tr]
    · rw [tr_tr, ← hz]
  obtain ⟨x, hxG, hx⟩ := konig (H := fun m => T.UltraproductCohomology₂ U j m) (fun h y => upH U (fun n => T.tr n h) j y)
    (tr_refl T j) (tr_tr T j) G hfin hne hmap
  refine ⟨mkL T j x hx, ?_⟩
  obtain ⟨z, h1, h2, e1, e2⟩ := hxG i
  show x i = v
  rw [← e1, ← e2]

end TowerStableImages
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerImageClosedness
open TowerKonigLemma TowerStableImages

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem sub_at (T : ComplexTower₂ R) (j : ℕ) (x y : T.L U j) (k : ℕ) : (x - y).1 k = x.1 k - y.1 k := rfl

theorem neg_at (T : ComplexTower₂ R) (j : ℕ) (x : T.L U j) (k : ℕ) : (-x).1 k = -x.1 k := rfl

theorem zero_at (T : ComplexTower₂ R) (j : ℕ) (k : ℕ) : (0 : T.L U j).1 k = 0 := rfl

theorem opn (T : ComplexTower₂ R) (j : ℕ) (S : AddSubgroup (T.L U j)) (hS : T.IsClosedInLimit U j S) (hfi : S.FiniteIndex) :
    ∃ i, ∀ x : T.L U j, x.1 i = 0 → x ∈ S := by
  by_contra hne
  push Not at hne
  choose x hx0 hxS using hne
  have : Finite (T.L U j ⧸ S) := AddSubgroup.finite_quotient_of_finiteIndex
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber (fun i => (QuotientAddGroup.mk (x i) : T.L U j ⧸ S))
  have hq' := Set.infinite_coe_iff.1 hq
  obtain ⟨i0, hi0⟩ := hq'.nonempty
  have hi0' : (QuotientAddGroup.mk (x i0) : T.L U j ⧸ S) = q := hi0
  have hneg : -x i0 ∈ S := by
    refine hS _ fun k => ?_
    obtain ⟨i, hi, hki'⟩ := Set.Infinite.exists_gt hq' k
    have hki := hki'.le
    have hi' : (QuotientAddGroup.mk (x i) : T.L U j ⧸ S) = q := hi
    have hmem : -x i0 + x i ∈ S := QuotientAddGroup.eq.1 (hi0'.trans hi'.symm)
    have h0 : (x i).1 k = 0 := by
      have := agree T j (x i) 0 hki (by rw [hx0 i]; rfl)
      rw [this]; rfl
    refine ⟨_, hmem, ?_⟩
    show -(x i0).1 k + (x i).1 k = -(x i0).1 k
    rw [h0, add_zero]
  exact hxS i0 (by simpa using S.neg_mem hneg)

theorem clo_range (T T' : ComplexTower₂ R) (f : T'.Hom T) (hb' : T'.Bdd U) (hσ : Tendsto f.σ atTop atTop) (j : ℕ) :
    T.IsClosedInLimit U j (Set.range (f.lm U j)) := by
  intro x hx
  let G : ∀ k, Set (T'.UltraproductCohomology₂ U j k) := fun k =>
    {w | ∃ z : T'.L U j, z.1 k = w ∧ ∀ i, f.σ i ≤ k → (f.lm U j z).1 i = x.1 i}
  have hfin : ∀ k, Finite (G k) := fun k => by
    have := finite_cohomologyUltraproduct_of_bdd T' hb' j k
    exact Subtype.finite
  have hne : ∀ k, (G k).Nonempty := fun k => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hσ (k + 1))
    obtain ⟨y, ⟨z, rfl⟩, hy⟩ := hx N
    refine ⟨z.1 k, z, rfl, fun i hi => ?_⟩
    have hiN : i ≤ N := by
      by_contra hc
      have := hN i (le_of_not_ge hc)
      omega
    exact agree T j _ x hiN hy
  have hmap : ∀ {k k' : ℕ} (h : k ≤ k') w, w ∈ G k' → upH U (fun n => T'.tr n h) j w ∈ G k := by
    rintro k k' h w ⟨z, rfl, hz⟩
    exact ⟨z, (z.2 k k' h).symm, fun i hi => hz i (hi.trans h)⟩
  obtain ⟨w, hwG, hw⟩ := konig (H := fun k => T'.UltraproductCohomology₂ U j k) (fun h y => upH U (fun n => T'.tr n h) j y)
    (tr_refl T' j) (tr_tr T' j) G hfin hne hmap
  refine ⟨mkL T' j w hw, Subtype.ext (funext fun i => ?_)⟩
  obtain ⟨z, hz1, hz2⟩ := hwG (f.σ i)
  have e : (f.lm U j z).1 i = upH U (fun n => f.f n i) j (z.1 (f.σ i)) := rfl
  show upH U (fun n => f.f n i) j (w (f.σ i)) = x.1 i
  rw [← hz1, ← e]
  exact hz2 i (le_refl _)

end TowerImageClosedness
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerClosedSubmodules
open TowerKonigLemma TowerStableImages

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem smul_at (T : ComplexTower₂ R) (j : ℕ) (b : ∀ n, R n) (x : T.L U j) (k : ℕ) : (b • x).1 k = b • x.1 k := rfl

theorem add_at (T : ComplexTower₂ R) (j : ℕ) (x y : T.L U j) (k : ℕ) : (x + y).1 k = x.1 k + y.1 k := rfl

theorem clo_preimage_smul (T : ComplexTower₂ R) (j : ℕ) (b : ∀ n, R n) (S : AddSubgroup (T.L U j)) (hS : T.IsClosedInLimit U j S) :
    T.IsClosedInLimit U j ((b • ·) ⁻¹' S) := by
  intro x hx
  refine hS _ fun k => ?_
  obtain ⟨y, hy, e⟩ := hx k
  refine ⟨b • y, hy, ?_⟩
  rw [smul_at, smul_at, e]

theorem clo_image_smul (T : ComplexTower₂ R) (hb : T.Bdd U) (j : ℕ) (b : ∀ n, R n) (S : AddSubgroup (T.L U j)) (hS : T.IsClosedInLimit U j S) :
    T.IsClosedInLimit U j ((b • ·) '' S) := by
  intro x hx
  let G : ∀ k, Set (T.UltraproductCohomology₂ U j k) := fun k => {w | ∃ s ∈ S, s.1 k = w ∧ b • w = x.1 k}
  have hfin : ∀ k, Finite (G k) := fun k => by
    have := finite_cohomologyUltraproduct_of_bdd T hb j k
    exact Subtype.finite
  have hne : ∀ k, (G k).Nonempty := fun k => by
    obtain ⟨y, ⟨s, hs, rfl⟩, e⟩ := hx k
    exact ⟨s.1 k, s, hs, rfl, e⟩
  have hmap : ∀ {k k' : ℕ} (h : k ≤ k') w, w ∈ G k' → upH U (fun n => T.tr n h) j w ∈ G k := by
    rintro k k' h w ⟨s, hs, rfl, e⟩
    refine ⟨s, hs, (s.2 k k' h).symm, ?_⟩
    rw [← map_smul, e]
    exact x.2 k k' h
  obtain ⟨w, hwG, hw⟩ := konig (H := fun k => T.UltraproductCohomology₂ U j k) (fun h y => upH U (fun n => T.tr n h) j y)
    (tr_refl T j) (tr_tr T j) G hfin hne hmap
  refine ⟨mkL T j w hw, hS _ fun k => ?_, Subtype.ext (funext fun k => ?_)⟩
  · obtain ⟨s, hs, e, -⟩ := hwG k
    exact ⟨s, hs, e⟩
  · obtain ⟨s, hs, e, e'⟩ := hwG k
    exact e'

theorem clo_sup (T : ComplexTower₂ R) (hb : T.Bdd U) (j : ℕ) (S S' : AddSubgroup (T.L U j)) (hS : T.IsClosedInLimit U j S)
    (hS' : T.IsClosedInLimit U j S') : T.IsClosedInLimit U j (S ⊔ S' : AddSubgroup _) := by
  intro x hx
  let p : ∀ {k k' : ℕ}, k ≤ k' → T.UltraproductCohomology₂ U j k' × T.UltraproductCohomology₂ U j k' → T.UltraproductCohomology₂ U j k × T.UltraproductCohomology₂ U j k :=
    fun h w => (upH U (fun n => T.tr n h) j w.1, upH U (fun n => T.tr n h) j w.2)
  let G : ∀ k, Set (T.UltraproductCohomology₂ U j k × T.UltraproductCohomology₂ U j k) := fun k =>
    {w | ∃ s ∈ S, ∃ s' ∈ S', s.1 k = w.1 ∧ s'.1 k = w.2 ∧ w.1 + w.2 = x.1 k}
  have hfin : ∀ k, Finite (G k) := fun k => by
    have := finite_cohomologyUltraproduct_of_bdd T hb j k
    exact Subtype.finite
  have hne : ∀ k, (G k).Nonempty := fun k => by
    obtain ⟨y, hy, e⟩ := hx k
    obtain ⟨s, hs, s', hs', rfl⟩ := AddSubgroup.mem_sup.1 hy
    exact ⟨(s.1 k, s'.1 k), s, hs, s', hs', rfl, rfl, e⟩
  have hmap : ∀ {k k' : ℕ} (h : k ≤ k') w, w ∈ G k' → p h w ∈ G k := by
    rintro k k' h w ⟨s, hs, s', hs', e1, e2, e⟩
    refine ⟨s, hs, s', hs', ?_, ?_, ?_⟩
    · exact (s.2 k k' h).symm.trans (congrArg (upH U (fun n => T.tr n h) j) e1)
    · exact (s'.2 k k' h).symm.trans (congrArg (upH U (fun n => T.tr n h) j) e2)
    · show upH U (fun n => T.tr n h) j w.1 + upH U (fun n => T.tr n h) j w.2 = x.1 k
      rw [← map_add, e]
      exact x.2 k k' h
  obtain ⟨w, hwG, hw⟩ := konig (H := fun k => T.UltraproductCohomology₂ U j k × T.UltraproductCohomology₂ U j k) p
    (fun k y => Prod.ext (tr_refl T j k y.1) (tr_refl T j k y.2))
    (fun h h' y => Prod.ext (tr_tr T j h h' y.1) (tr_tr T j h h' y.2)) G hfin hne hmap
  have m1 : mkL T j (fun k => (w k).1) (fun h => congrArg Prod.fst (hw h)) ∈ S := hS _ fun k => by
    obtain ⟨s, hs, s', hs', e1, -, -⟩ := hwG k
    exact ⟨s, hs, e1⟩
  have m2 : mkL T j (fun k => (w k).2) (fun h => congrArg Prod.snd (hw h)) ∈ S' := hS' _ fun k => by
    obtain ⟨s, hs, s', hs', -, e2, -⟩ := hwG k
    exact ⟨s', hs', e2⟩
  have hx' : x = mkL T j (fun k => (w k).1) (fun h => congrArg Prod.fst (hw h)) +
      mkL T j (fun k => (w k).2) (fun h => congrArg Prod.snd (hw h)) := by
    refine Subtype.ext (funext fun k => ?_)
    obtain ⟨s, hs, s', hs', -, -, e⟩ := hwG k
    exact e.symm
  rw [hx']
  exact AddSubgroup.add_mem_sup m1 m2

end TowerClosedSubmodules
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerAnnihilatorValues
open TowerKonigLemma

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem hc_kill {S : Type} [CommRing S] (C : NonnegCochainComplex S) (j : ℕ) (c : S) (h : ∀ v : C.X j, c • v = 0) (v : ComplexCohomology C j) :
    c • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    have hw : c • w = 0 := Subtype.ext (h w.1)
    exact (Submodule.Quotient.mk_smul _ c w).symm.trans ((congrArg Submodule.Quotient.mk hw).trans (Submodule.Quotient.mk_zero _))

variable {A : Type} [CommRing A]

def ann (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (j i : ℕ) (α : A →+* ∀ n, R n) : Ideal A :=
  RingHom.ker ((algebraMap (∀ n, R n) (Module.End (∀ n, R n) (T.UltraproductCohomology₂ U j i))).comp α)

theorem mem_ann (T : ComplexTower₂ R) (j i : ℕ) (α : A →+* ∀ n, R n) (a : A) :
    a ∈ ann U T j i α ↔ ∀ v : T.UltraproductCohomology₂ U j i, α a • v = 0 := by
  rw [ann, RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h v
    have := LinearMap.congr_fun h v
    simpa [Module.algebraMap_end_apply] using this
  · intro h
    ext v
    simpa [Module.algebraMap_end_apply] using h v

theorem ann_pow [IsNoetherianRing A] [IsLocalRing A] (T : ComplexTower₂ R) (j : ℕ) (α : A →+* ∀ n, R n)
    (hnil : ∀ x ∈ IsLocalRing.maximalIdeal A, T.Nil U (α x)) (i : ℕ) :
    ∃ N, IsLocalRing.maximalIdeal A ^ N ≤ ann U T j i α := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg (fun g hg => ?_) (IsNoetherian.noetherian _)
  obtain ⟨e, he⟩ := hnil g hg i
  refine ⟨e, (mem_ann T j i α _).2 fun v => ?_⟩
  rw [map_pow]
  refine ChangeOfWeight.Pk.up_kill ((α g) ^ e) ?_ v
  filter_upwards [he] with n hn
  intro w
  exact hc_kill _ j _ (fun u => by rw [Pi.pow_apply]; exact hn j u) w

def val (T : ComplexTower₂ R) (j : ℕ) (α : A →+* ∀ n, R n) {r : ℕ} (y : Fin r → T.L U j) (a : Fin r → A) : T.L U j :=
  ∑ k, α (a k) • y k

theorem val_at (T : ComplexTower₂ R) (j : ℕ) (α : A →+* ∀ n, R n) {r : ℕ} (y : Fin r → T.L U j) (a : Fin r → A) (i : ℕ) :
    (val T j α y a).1 i = ∑ k, α (a k) • (y k).1 i := by
  exact (congrFun (Submodule.coe_sum (p := T.LimitCohomologySubmodule U j) (fun k => α (a k) • y k) Finset.univ) i).trans
    (Finset.sum_apply _ _ _)

theorem val_congr (T : ComplexTower₂ R) (j : ℕ) (α : A →+* ∀ n, R n) {r : ℕ} (y : Fin r → T.L U j) (a a' : Fin r → A)
    (i : ℕ) (h : ∀ k, a k - a' k ∈ ann U T j i α) : (val T j α y a).1 i = (val T j α y a').1 i := by
  rw [val_at, val_at, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← sub_smul, ← map_sub]
  exact (mem_ann T j i α _).1 (h k) _

end TowerAnnihilatorValues
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace AdicCompatibleSequenceLimit
open TowerKonigLemma TowerAnnihilatorValues

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {A : Type} [CommRing A]

theorem ann_fin (T : ComplexTower₂ R) (hb : T.Bdd U) (j i : ℕ) (α : A →+* ∀ n, R n) : Finite (A ⧸ ann U T j i α) := by
  have := finite_cohomologyUltraproduct_of_bdd T hb j i
  have : Finite (Module.End (∀ n, R n) (T.UltraproductCohomology₂ U j i)) :=
    Finite.of_injective (fun f : Module.End (∀ n, R n) (T.UltraproductCohomology₂ U j i) => (f : T.UltraproductCohomology₂ U j i → T.UltraproductCohomology₂ U j i))
      DFunLike.coe_injective
  exact Finite.of_injective _ (RingHom.kerLift_injective _)

theorem res_fin [IsLocalRing A] (T : ComplexTower₂ R) (hb : T.Bdd U) (j i : ℕ) (α : A →+* ∀ n, R n)
    (hnt : Nontrivial (T.UltraproductCohomology₂ U j i)) : Finite (A ⧸ IsLocalRing.maximalIdeal A) := by
  have hne : ann U T j i α ≠ ⊤ := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : T.UltraproductCohomology₂ U j i)
    have h1 : (1 : A) ∈ ann U T j i α := h ▸ Submodule.mem_top
    have := (mem_ann T j i α 1).1 h1 v
    rw [map_one, one_smul] at this
    exact hv this
  have hle := IsLocalRing.le_maximalIdeal hne
  have := ann_fin T hb j i α
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

theorem smul_top (I : Ideal A) : (I • ⊤ : Submodule A A) = I := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem lim_of [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (M : ℕ → ℕ) (hMk : ∀ k, k ≤ M k) (c : ℕ → A)
    (hc : ∀ k k', k ≤ k' → c k' - c k ∈ IsLocalRing.maximalIdeal A ^ M k) :
    ∃ L : A, ∀ n, c n - L ∈ IsLocalRing.maximalIdeal A ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal A) inferInstance (f := c)
    (fun {k k'} h => by
      rw [SModEq.sub_mem, smul_top]
      have := Ideal.pow_le_pow_right (hMk k) (hc k k' h)
      rw [← neg_sub]
      exact neg_mem this)
  refine ⟨L, fun n => ?_⟩
  have := SModEq.sub_mem.1 (hL n)
  rwa [smul_top] at this

end AdicCompatibleSequenceLimit
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerSpanClosedness
open TowerKonigLemma TowerAnnihilatorValues AdicCompatibleSequenceLimit

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem clo_span (T : ComplexTower₂ R) (hb : T.Bdd U) (j : ℕ) (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (α : A →+* ∀ n, R n) (r : ℕ) (y : Fin r → T.L U j)
    (hnil : ∀ x ∈ IsLocalRing.maximalIdeal A, T.Nil U (α x)) :
    T.IsClosedInLimit U j {x | ∃ a : Fin r → A, x = ∑ k, α (a k) • y k} := by
  intro x hx
  by_cases hall : ∀ i, Subsingleton (T.UltraproductCohomology₂ U j i)
  · obtain ⟨z, ⟨a, -⟩, -⟩ := hx 0
    exact ⟨a, Subtype.ext (funext fun i => (hall i).elim _ _)⟩
  push Not at hall
  obtain ⟨i0, hi0⟩ := hall
  have : Finite (A ⧸ IsLocalRing.maximalIdeal A) :=
    res_fin T hb j i0 α hi0
  set m := IsLocalRing.maximalIdeal A with hm
  choose N hN using ann_pow T j α hnil
  let M : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), N i
  have hMmono : Monotone M := fun a b h =>
    Nat.add_le_add h (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)))
  have hMk : ∀ k, k ≤ M k := fun k => Nat.le_add_right _ _
  have hMJ : ∀ {i k : ℕ}, i ≤ k → m ^ M k ≤ ann U T j i α := fun {i k} h =>
    (Ideal.pow_le_pow_right (le_add_left (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))))).trans (hN i)
  have hfq : ∀ k, Finite (A ⧸ m ^ M k) := fun k => Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _
  let p : ∀ {k k' : ℕ}, k ≤ k' → (Fin r → A ⧸ m ^ M k') → (Fin r → A ⧸ m ^ M k) :=
    fun h w l => Ideal.Quotient.factor (Ideal.pow_le_pow_right (hMmono h)) (w l)
  have pid : ∀ k w, p (le_refl k) w = w := fun k w => funext fun l => by
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w l)
    show Ideal.Quotient.factor _ (w l) = w l
    rw [← hc, Ideal.Quotient.factor_mk]
  have pp : ∀ {k k' k'' : ℕ} (h : k ≤ k') (h' : k' ≤ k'') w, p h (p h' w) = p (h.trans h') w :=
    fun h h' w => funext fun l => by
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w l)
      show Ideal.Quotient.factor _ (Ideal.Quotient.factor _ (w l)) = Ideal.Quotient.factor _ (w l)
      rw [← hc, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
  let G : ∀ k, Set (Fin r → A ⧸ m ^ M k) := fun k =>
    {w | ∃ a : Fin r → A, (∀ l, Ideal.Quotient.mk _ (a l) = w l) ∧ ∀ i ≤ k, (val T j α y a).1 i = x.1 i}
  have hfin : ∀ k, Finite (G k) := fun k => by
    have := hfq k
    exact Subtype.finite
  have hne : ∀ k, (G k).Nonempty := fun k => by
    obtain ⟨z, ⟨a, ha⟩, e⟩ := hx k
    refine ⟨fun l => Ideal.Quotient.mk _ (a l), a, fun l => rfl, fun i hi => agree T j _ x hi ?_⟩
    rw [← e, ha]
    rfl
  have hmap : ∀ {k k' : ℕ} (h : k ≤ k') w, w ∈ G k' → p h w ∈ G k := by
    rintro k k' h w ⟨a, ha, hv⟩
    refine ⟨a, fun l => ?_, fun i hi => hv i (hi.trans h)⟩
    show _ = Ideal.Quotient.factor _ (w l)
    rw [← ha l, Ideal.Quotient.factor_mk]
  obtain ⟨w, hwG, hw⟩ := konig (H := fun k => Fin r → A ⧸ m ^ M k) p pid pp G hfin hne hmap
  choose c hc using fun k l => Ideal.Quotient.mk_surjective (w k l)
  have hcomp : ∀ l k k', k ≤ k' → c k' l - c k l ∈ m ^ M k := fun l k k' h => by
    have := congrFun (hw h) l
    change Ideal.Quotient.factor _ (w k' l) = w k l at this
    rw [← hc k' l, ← hc k l, Ideal.Quotient.factor_mk] at this
    exact Ideal.Quotient.eq.1 this
  choose a ha using fun l => lim_of M hMk (fun n => c n l) (hcomp l)
  refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
  obtain ⟨a', ha', hv⟩ := hwG i
  show x.1 i = (val T j α y a).1 i
  rw [← hv i le_rfl]
  refine val_congr T j α y a' a i fun l => ?_
  have e1 : a' l - c i l ∈ m ^ M i := by
    refine Ideal.Quotient.eq.1 ?_
    rw [ha' l, hc i l]
  have e2 := hcomp l i (M i) (hMk i)
  have e3 := ha l (M i)
  have : a' l - a l = (a' l - c i l) + (c (M i) l - c i l) * (-1) + (c (M i) l - a l) := by ring
  rw [this]
  exact hMJ le_rfl (Ideal.add_mem _ (Ideal.add_mem _ e1 (Ideal.mul_mem_right _ _ e2)) e3)

end TowerSpanClosedness
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerDepthIteration
open TowerKonigLemma TowerAnnihilatorValues

variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem iter {A : Type} [CommRing A] (T : ComplexTower₂ R) (j : ℕ) (α : A →+* ∀ n, R n) (x : A) {r : ℕ}
    (y : Fin r → T.L U j)
    (hy : ∀ z : T.L U j, ∃ (a : Fin r → A) (z' : T.L U j), z = ∑ k, α (a k) • y k + α x • z') (z : T.L U j) (s : ℕ) :
    ∃ (a : Fin r → A) (z' : T.L U j), z = ∑ k, α (a k) • y k + α (x ^ s) • z' := by
  induction s with
  | zero => exact ⟨0, z, by simp⟩
  | succ s ih =>
    obtain ⟨a, z', ha⟩ := ih
    obtain ⟨b, z'', hb⟩ := hy z'
    refine ⟨fun k => a k + x ^ s * b k, z'', ?_⟩
    rw [ha, hb]
    simp only [map_add, map_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, pow_succ,
      map_pow]
    abel

end TowerDepthIteration

theorem twDep_holds : Classicality.T.TwDep := by
  intro R _ U T j hb
  exact ⟨TowerStableImages.lift T j hb, fun S hS hfi => TowerImageClosedness.opn T j S hS hfi,
    fun T' f hb' hσ => TowerImageClosedness.clo_range T T' f hb' hσ j,
    fun b S hS => ⟨TowerClosedSubmodules.clo_image_smul T hb j b S hS, TowerClosedSubmodules.clo_preimage_smul T j b S hS,
      fun S' hS' => TowerClosedSubmodules.clo_sup T hb j S S' hS hS'⟩,
    fun A _ _ _ _ α r y hnil => TowerSpanClosedness.clo_span T hb j A α r y hnil⟩

theorem towerNakayama_holds : Classicality.T.TowerNakayama := by
  intro R _ U A _ _ _ _ α T x j hx hb hnil hgen
  obtain ⟨r, y, hy⟩ := hgen
  refine ⟨0, r, y, fun z => ?_⟩
  rw [pow_zero, one_smul]
  refine TowerSpanClosedness.clo_span T hb j A α r y hnil z fun i => ?_
  obtain ⟨N, hN⟩ := TowerAnnihilatorValues.ann_pow T j α hnil i
  obtain ⟨a, z', e⟩ := TowerDepthIteration.iter T j α x y hy z N
  refine ⟨∑ k, α (a k) • y k, ⟨a, rfl⟩, ?_⟩
  have h0 : (α (x ^ N) • z').1 i = 0 :=
    (TowerAnnihilatorValues.mem_ann T j i α _).1 (hN (Ideal.pow_mem_pow hx N)) (z'.1 i)
  rw [e]
  show _ = (∑ k, α (a k) • y k).1 i + (α (x ^ N) • z').1 i
  rw [h0, add_zero]

end Classicality
end
end
section

set_option linter.unusedVariables false
namespace Classicality
namespace FiniteUpToPFormImplications
def IntervalImpliesUniformForm : Prop := T.ConsecutiveDegreesOfWangSequences → T.IntervalPropertyUniform
def DichotomyImpliesUniformForm : Prop := T.DichotomySecondBranch → T.DichotomyUniform
def NotTorsP : Prop := T.NotTors → T.NotTorsU
def FibreImpliesUniformForm : Prop := T.FibreNonvanishing → T.FibreSupportUniform
end FiniteUpToPFormImplications
end Classicality
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformAnnihilationNakayama
variable {A T : Type} [CommRing A] [CommRing T] (α : A →+* T) (p : ℕ)

theorem kill_sum {N : Type} [AddCommGroup N] [Module T N] {r : ℕ} (y : Fin r → N) (w : T)
    (hw : ∀ k, w • y k = 0) (a : Fin r → A) : w • ∑ k, α (a k) • y k = 0 := by
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [smul_comm, hw k, smul_zero]

theorem uniform_kill (z : Ideal T) [z.IsPrime] (hp : (p : T) ∉ z) {N : Type} [AddCommGroup N] [Module T N]
    (hN : IsFiniteUpToPower α p N) (h0 : ZeroAt z N) : ∃ b ∉ z, ∀ x : N, b • x = 0 := by
  classical
  obtain ⟨c, r, y, hy⟩ := hN
  choose b hb hby using fun k => h0 (y k)
  refine ⟨(p : T) ^ c * ∏ k, b k, ?_, fun x => ?_⟩
  · refine Ideal.IsPrime.mul_notMem ‹_› (fun h => hp (Ideal.IsPrime.mem_of_pow_mem ‹_› c h)) ?_
    intro h
    obtain ⟨k, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hb k hk
  · obtain ⟨a, ha⟩ := hy x
    rw [mul_comm, mul_smul, ha]
    refine kill_sum α y _ (fun k => ?_) a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm, mul_smul, hby k, smul_zero]

theorem finiteUpTo_quotient {N : Type} [AddCommGroup N] [Module T N] (hN : IsFiniteUpToPower α p N) (S : Submodule T N) :
    IsFiniteUpToPower α p (N ⧸ S) := by
  obtain ⟨c, r, y, hy⟩ := hN
  refine ⟨c, r, fun k => S.mkQ (y k), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := S.mkQ_surjective x
  obtain ⟨a, ha⟩ := hy x
  exact ⟨a, by rw [← map_smul, ha, map_sum]; simp⟩

theorem eval_notMem (z : Ideal T) [z.IsPrime] (I : Ideal T) (hI : I ≤ z) (P : Polynomial T) (hm : P.Monic)
    (hc : ∀ k, P.coeff k ∈ I ^ (P.natDegree - k)) (b : T) (hb : b ∉ z) : P.eval b ∉ z := by
  intro h
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h
  have hs : ∑ i ∈ Finset.range P.natDegree, P.coeff i * b ^ i ∈ z := by
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hI (Ideal.pow_le_self ?_ (hc i)))
    have := Finset.mem_range.1 hi
    omega
  have h2 := z.sub_mem h hs
  rw [add_sub_cancel_left, show P.coeff P.natDegree = 1 from hm, one_mul] at h2
  exact hb (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h2)

theorem nakayama_zeroAt_of_zeroAt_quotient (z : Ideal T) [z.IsPrime] (hp : (p : T) ∉ z) {N : Type} [AddCommGroup N] [Module T N]
    (hN : IsFiniteUpToPower α p N) (s : T) (hs : s ∈ z) (h0 : ZeroAt z (N ⧸ (Ideal.span {s} • ⊤ : Submodule T N))) :
    ZeroAt z N := by
  obtain ⟨b, hb, hbk⟩ := uniform_kill α p z hp (finiteUpTo_quotient α p hN _) h0
  obtain ⟨c, r, y, hy⟩ := hN
  set M := Submodule.span T (Set.range y) with hMdef
  have hpM : ∀ x : N, (p : T) ^ c • x ∈ M := fun x => by
    obtain ⟨a, ha⟩ := hy x
    rw [ha]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  haveI : Module.Finite T M := Module.Finite.span_of_finite T (Set.finite_range y)
  let f : Module.End T M := algebraMap T (Module.End T M) ((p : T) ^ c * b)
  have hf : LinearMap.range f ≤ (Ideal.span {s}) • ⊤ := by
    rintro _ ⟨m, rfl⟩
    have h1 := hbk (Submodule.Quotient.mk (m : N))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨n, -, hn⟩ := h1
    have : f m = s • (⟨(p : T) ^ c • n, hpM n⟩ : M) := by
      apply Subtype.ext
      simp only [f, Module.algebraMap_end_apply, Submodule.coe_smul]
      rw [mul_smul, ← hn, smul_comm]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self s) trivial
  obtain ⟨P, hm, -, hc, hP⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero T f _ hf
  have hkill : ∀ m : M, P.eval ((p : T) ^ c * b) • m = 0 := by
    intro m
    have hP' : algebraMap T (Module.End T M) (P.eval ((p : T) ^ c * b)) = 0 := by
      rw [← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_algebraMap_apply]
      exact hP
    have h3 := LinearMap.congr_fun hP' m
    rwa [Module.algebraMap_end_apply] at h3
  have hpz : (p : T) ^ c ∉ z := fun h => hp (Ideal.IsPrime.mem_of_pow_mem ‹_› c h)
  intro x
  refine ⟨P.eval ((p : T) ^ c * b) * (p : T) ^ c, Ideal.IsPrime.mul_notMem ‹_›
    (eval_notMem z _ (by rwa [Ideal.span_le, Set.singleton_subset_iff]) P hm hc _ (Ideal.IsPrime.mul_notMem ‹_› hpz hb)) hpz, ?_⟩
  rw [mul_smul]
  exact congrArg Subtype.val (hkill ⟨_, hpM x⟩)
end UniformAnnihilationNakayama
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SequenceAnnihilationFiniteness
variable {A T : Type} [CommRing A] [IsNoetherianRing A] [CommRing T] (α : A →+* T) (p : ℕ)

theorem finiteUpTo_submodule {N : Type} [AddCommGroup N] [Module T N] (hN : IsFiniteUpToPower α p N) (S : Submodule T N) :
    IsFiniteUpToPower α p S := by
  classical
  obtain ⟨c, r, y, hy⟩ := hN
  letI : Module A N := Module.compHom N α
  let M0 : Submodule A N := Submodule.span A (Set.range y)
  haveI : IsNoetherian A M0 := isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range y))
  let SA : Submodule A N :=
    { carrier := S, add_mem' := S.add_mem, zero_mem' := S.zero_mem, smul_mem' := fun a x hx => S.smul_mem (α a) hx }
  let S' : Submodule A M0 := SA.comap M0.subtype
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian S')
  have hgS : ∀ k, ((g k : M0) : N) ∈ S := fun k => by
    have : g k ∈ S' := hg ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have hpM : ∀ x : N, (p : T) ^ c • x ∈ M0 := fun x => by
    obtain ⟨a, ha⟩ := hy x
    rw [ha]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem M0 (a k) (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨c, n, fun k => ⟨g k, hgS k⟩, fun x => ?_⟩
  have hx : (⟨(p : T) ^ c • (x : N), hpM x⟩ : M0) ∈ S' := S.smul_mem _ x.2
  rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, Subtype.ext ?_⟩
  have h2 := congrArg (fun v : M0 => (v : N)) ha
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2 ⊢
  exact h2.symm

theorem seq_kill (z : Ideal T) [z.IsPrime] (hp : (p : T) ∉ z) {N : Type} [AddCommGroup N] [Module T N]
    (hN : IsFiniteUpToPower α p N) (s : T) (h : ℕ → N) (h0 : s • h 0 = 0) (hs : ∀ l, s • h (l + 1) = h l) :
    ∃ b ∉ z, ∀ l, b • h l = 0 := by
  classical
  obtain ⟨c, r, y, hy⟩ := hN
  letI : Module A N := Module.compHom N α
  let M0 : Submodule A N := Submodule.span A (Set.range y)
  haveI : IsNoetherian A M0 := isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range y))
  have hpM : ∀ x : N, (p : T) ^ c • x ∈ M0 := fun x => by
    obtain ⟨a, ha⟩ := hy x
    rw [ha]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem M0 (a k) (Submodule.subset_span ⟨k, rfl⟩)
  have hsh : ∀ k l, s ^ k • h (l + k) = h l := by
    intro k
    induction k with
    | zero => intro l; simp
    | succ k ih => intro l; rw [pow_succ, mul_smul, ← add_assoc, hs, ih]
  have hk : ∀ l, s ^ (l + 1) • h l = 0 := fun l => by
    have := hsh l 0
    rw [zero_add] at this
    rw [pow_succ', mul_smul, this, h0]
  let K : ℕ →o Submodule A M0 := ⟨fun l =>
    { carrier := {m | s ^ (l + 1) • (m : N) = 0}
      add_mem' := fun {x w} hx hw => by
        have hx' : s ^ (l + 1) • (x : N) = 0 := hx
        have hw' : s ^ (l + 1) • (w : N) = 0 := hw
        show s ^ (l + 1) • ((x : N) + w) = 0
        rw [smul_add, hx', hw', add_zero]
      zero_mem' := by show s ^ (l + 1) • (0 : N) = 0; exact smul_zero _
      smul_mem' := fun a m hm => by
        have hm' : s ^ (l + 1) • (m : N) = 0 := hm
        show s ^ (l + 1) • (α a • (m : N)) = 0
        rw [smul_comm, hm', smul_zero] }, fun l l' hll m hm => by
      have hm' : s ^ (l + 1) • (m : N) = 0 := hm
      show s ^ (l' + 1) • (m : N) = 0
      rw [show l' + 1 = (l' - l) + (l + 1) by omega, pow_add, mul_smul, hm', smul_zero]⟩
  have memK : ∀ l (m : M0), m ∈ K l ↔ s ^ (l + 1) • (m : N) = 0 := fun _ _ => Iff.rfl
  obtain ⟨L, hL⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance K
  have hall : ∀ l, s ^ (L + 1) • ((p : T) ^ c • h l) = 0 := by
    intro l
    have hm : (⟨(p : T) ^ c • h l, hpM (h l)⟩ : M0) ∈ K l := by
      rw [memK]
      show s ^ (l + 1) • ((p : T) ^ c • h l) = 0
      rw [smul_comm, hk, smul_zero]
    by_cases hl : l ≤ L
    · exact (memK _ _).1 (K.monotone hl hm)
    · rw [← hL l (by omega)] at hm
      exact (memK _ _).1 hm
  refine ⟨(p : T) ^ c, fun h' => hp (Ideal.IsPrime.mem_of_pow_mem ‹_› c h'), fun l => ?_⟩
  rw [← hsh (L + 1) l, smul_comm, hall]
end SequenceAnnihilationFiniteness
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NoetherianAnnihilatorFiniteness
variable {A T : Type} [CommRing A] [IsNoetherianRing A] [CommRing T] (α : A →+* T)

theorem exists_fin_generators_submodule_of_le_span {N : Type} [AddCommGroup N] [Module T N] {r : ℕ} (y : Fin r → N) (S : Submodule T N)
    (hS : ∀ x ∈ S, ∃ a : Fin r → A, x = ∑ k, α (a k) • y k) :
    ∃ (n : ℕ) (g : Fin n → S), ∀ x : S, ∃ a : Fin n → A, x = ∑ k, α (a k) • g k := by
  classical
  letI : Module A N := Module.compHom N α
  let M0 : Submodule A N := Submodule.span A (Set.range y)
  haveI : IsNoetherian A M0 := isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range y))
  let SA : Submodule A N :=
    { carrier := S, add_mem' := S.add_mem, zero_mem' := S.zero_mem, smul_mem' := fun a x hx => S.smul_mem (α a) hx }
  let S' : Submodule A M0 := SA.comap M0.subtype
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian S')
  have hgS : ∀ k, ((g k : M0) : N) ∈ S := fun k => by
    have : g k ∈ S' := hg ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have hM : ∀ x ∈ S, x ∈ M0 := fun x hx => by
    obtain ⟨a, ha⟩ := hS x hx
    rw [ha]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem M0 (a k) (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨n, fun k => ⟨g k, hgS k⟩, fun x => ?_⟩
  have hx : (⟨(x : N), hM x x.2⟩ : M0) ∈ S' := x.2
  rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, Subtype.ext ?_⟩
  have h2 := congrArg (fun v : M0 => (v : N)) ha
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2 ⊢
  exact h2.symm

theorem noeth_ann {M : Type} [AddCommGroup M] [Module T M] {n : ℕ} (g : Fin n → M)
    (hg : ∀ x, ∃ a : Fin n → A, x = ∑ k, α (a k) • g k) :
    ∃ I : Ideal T, IsNoetherianRing (T ⧸ I) ∧ Module.Finite T M ∧ ∀ t, t ∈ I ↔ ∀ x : M, t • x = 0 := by
  classical
  letI : Algebra A T := α.toAlgebra
  letI : Module A M := Module.compHom M α
  haveI : IsScalarTower A T M := ⟨fun a t x => by
    show (α a * t) • x = α a • t • x
    exact mul_smul _ _ _⟩
  haveI : Module.Finite A M := ⟨by
    refine ⟨Finset.univ.image g, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Submodule.eq_top_iff']
    intro x
    obtain ⟨a, rfl⟩ := hg x
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (a k) (Submodule.subset_span ⟨k, rfl⟩)⟩
  haveI : IsNoetherian T M := isNoetherian_of_tower A inferInstance
  let φ : T →ₗ[T] (Fin n → M) := LinearMap.pi fun k => LinearMap.toSpanSingleton T M (g k)
  have hker : ∀ t, t ∈ LinearMap.ker φ ↔ ∀ x : M, t • x = 0 := by
    intro t
    rw [LinearMap.mem_ker]
    constructor
    · intro ht x
      have hk : ∀ k, t • g k = 0 := fun k => by
        have := congrFun ht k
        simpa [φ] using this
      obtain ⟨a, rfl⟩ := hg x
      exact UniformAnnihilationNakayama.kill_sum α g t hk a
    · intro ht
      funext k
      simp [φ, ht]
  refine ⟨LinearMap.ker φ, ?_, Module.Finite.of_restrictScalars_finite A T M, hker⟩
  haveI : IsNoetherian T (T ⧸ LinearMap.ker φ) := isNoetherian_of_linearEquiv φ.quotKerEquivRange.symm
  exact isNoetherian_of_tower T this
end NoetherianAnnihilatorFiniteness
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NotTorsionReduction
variable {A T : Type} [CommRing A] [IsNoetherianRing A] [CommRing T] (α : A →+* T) (p : ℕ)

theorem reduce_fin {N : Type} [AddCommGroup N] [Module T N] (hN : IsFiniteUpToPower α p N) :
    ∃ (c : ℕ) (I : Ideal T), IsNoetherianRing (T ⧸ I) ∧
      Module.Finite T (LinearMap.range (LinearMap.lsmul T N ((p : T) ^ c))) ∧
      ∀ t, t ∈ I ↔ ∀ x : N, t • ((p : T) ^ c • x) = 0 := by
  obtain ⟨c, r, y, hy⟩ := hN
  obtain ⟨n, g, hg⟩ := NoetherianAnnihilatorFiniteness.exists_fin_generators_submodule_of_le_span α y (LinearMap.range (LinearMap.lsmul T N ((p : T) ^ c))) (fun x hx => by
    obtain ⟨x', rfl⟩ := hx
    exact hy x')
  obtain ⟨I, hI, hfin, hIk⟩ := NoetherianAnnihilatorFiniteness.noeth_ann α g hg
  refine ⟨c, I, hI, hfin, fun t => ?_⟩
  rw [hIk]
  constructor
  · intro h x
    have := congrArg Subtype.val (h ⟨(p : T) ^ c • x, x, rfl⟩)
    exact this
  · intro h x
    obtain ⟨x', hx'⟩ := x.2
    apply Subtype.ext
    show t • (x : N) = 0
    rw [← hx']
    exact h x'

theorem notTorsP : FiniteUpToPFormImplications.NotTorsP := by
  intro hNT A T _ _ _ α p z _ hp s N _ _ hN hnt
  obtain ⟨c, I, hI, hfin, hIk⟩ := reduce_fin α p hN
  have hpc : (p : T) ^ c ∉ z := fun h => hp (Ideal.IsPrime.mem_of_pow_mem ‹_› c h)
  have hkill : ∀ t ∈ I, ∀ x : LinearMap.range (LinearMap.lsmul T N ((p : T) ^ c)), t • x = 0 := by
    intro t ht x
    obtain ⟨x', hx'⟩ := x.2
    apply Subtype.ext
    show t • (x : N) = 0
    rw [← hx']
    exact (hIk t).1 ht x'
  have hnS : ¬ TorsAt z s (LinearMap.range (LinearMap.lsmul T N ((p : T) ^ c))) := fun hS => hnt fun x => by
    obtain ⟨b, hb, e, he⟩ := hS ⟨(p : T) ^ c • x, x, rfl⟩
    refine ⟨b * (p : T) ^ c, Ideal.IsPrime.mul_notMem ‹_› hb hpc, e, ?_⟩
    have := congrArg Subtype.val he
    rw [show b * (p : T) ^ c * s ^ e = (b * s ^ e) * (p : T) ^ c by ring, mul_smul]
    exact this
  have hIz : I ≤ z := fun t ht => by
    by_contra htz
    exact hnS fun x => ⟨t, htz, 0, by rw [pow_zero, mul_one]; exact hkill t ht x⟩
  obtain ⟨q, hq, hqz, hsq, hq0⟩ := hNT T I z s _ hI hIz hfin hkill hnS
  refine ⟨q, hq, hqz, hsq, fun h => hq0 fun x => ?_⟩
  obtain ⟨b, hb, hbx⟩ := h x
  exact ⟨b, hb, Subtype.ext hbx⟩
end NotTorsionReduction
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DichotomyUpToPProof

theorem dichotomyImpliesUltrafilterForm_holds : FiniteUpToPFormImplications.DichotomyImpliesUniformForm := by
  intro hD A T _ _ _ α p z _ hp s Nc N' N Pc P Nc' _ _ _ _ _ _ _ _ _ _ _ _ i j π δ ρ κ hs hN hiπ hπδ hcomm hNc'
    hreg htors hnz
  obtain ⟨c, I, hI, hfin, hIk⟩ := NotTorsionReduction.reduce_fin α p hN
  have hpc : (p : T) ^ c ∉ z := fun h => hp (Ideal.IsPrime.mem_of_pow_mem ‹_› c h)
  let S := LinearMap.range (LinearMap.lsmul T N ((p : T) ^ c))
  have hkill : ∀ t ∈ I, ∀ x : S, t • x = 0 := by
    intro t ht x
    obtain ⟨x', hx'⟩ := x.2
    apply Subtype.ext
    show t • (x : N) = 0
    rw [← hx']
    exact (hIk t).1 ht x'
  let jn : N' →ₗ[T] S := LinearMap.codRestrict S ((LinearMap.lsmul T N ((p : T) ^ c)) ∘ₗ j)
    (fun v => LinearMap.mem_range_self _ _)
  let ρn : S →ₗ[T] P := ρ ∘ₗ S.subtype
  let κn : Pc →ₗ[T] P := (p : T) ^ c • κ
  have hcommn : ∀ v, ρn (jn v) = κn (π v) := fun v => by
    show ρ ((p : T) ^ c • j v) = (p : T) ^ c • κ (π v)
    rw [map_smul, hcomm]
  have hIz : I ≤ z := fun t ht => by
    by_contra htz
    refine hnz fun w0 => ?_
    obtain ⟨w, hw0⟩ := w0.2
    obtain ⟨b, hb, hbw⟩ := hNc' (δ w)
    have hmem : b • w ∈ LinearMap.ker δ := by rw [LinearMap.mem_ker, map_smul, hbw]
    rw [← hπδ] at hmem
    obtain ⟨v, hv⟩ := hmem
    refine ⟨t * (p : T) ^ c * b, Ideal.IsPrime.mul_notMem ‹_› (Ideal.IsPrime.mul_notMem ‹_› htz hpc) hb, ?_⟩
    apply Subtype.ext
    show (t * (p : T) ^ c * b) • (w0 : P) = 0
    rw [← hw0, mul_smul, ← map_smul, ← hv, ← hcomm, mul_smul, ← map_smul, ← map_smul, (hIk t).1 ht, map_zero]
  have hregn : RegAt z s S := fun x hx => by
    obtain ⟨b, hb, hbx⟩ := hreg x (congrArg Subtype.val hx)
    exact ⟨b, hb, Subtype.ext hbx⟩
  have htorsn : TorsAt z s (⊤ : Submodule T Pc) := fun x => by
    obtain ⟨b, hb, e, he⟩ := htors x
    exact ⟨b, hb, e, Subtype.ext he⟩
  have hnzn : ¬ ZeroAt z ((⊤ : Submodule T Pc).map κn) := fun h => hnz fun w0 => by
    obtain ⟨w, hw0⟩ := w0.2
    obtain ⟨b, hb, hbw⟩ := h ⟨κn w, w, trivial, rfl⟩
    refine ⟨b * (p : T) ^ c, Ideal.IsPrime.mul_notMem ‹_› hb hpc, Subtype.ext ?_⟩
    have := congrArg Subtype.val hbw
    show (b * (p : T) ^ c) • (w0 : P) = 0
    rw [← hw0, mul_smul]
    exact this
  obtain ⟨q, hq, hqz, hsq, hq0⟩ := hD T I z s Nc N' S Pc P Nc' i jn π δ ρn κn ⊤ hI hIz hs hfin hkill hiπ hπδ
    hcommn hNc' hregn htorsn hnzn
  refine ⟨q, hq, hqz, hsq, fun h => hq0 fun x0 => ?_⟩
  obtain ⟨x, hx0⟩ := x0.2
  obtain ⟨b, hb, hbx⟩ := h ⟨j (i x), x, rfl⟩
  refine ⟨b, hb, Subtype.ext (Subtype.ext ?_)⟩
  have := congrArg Subtype.val hbx
  show b • ((x0 : S) : N) = 0
  rw [← hx0]
  show b • ((p : T) ^ c • j (i x)) = 0
  rw [smul_comm]
  change b • j (i x) = 0 at this
  rw [this, smul_zero]
end DichotomyUpToPProof
end Classicality
end
end
section

set_option linter.unusedVariables false
namespace Classicality
namespace UniformNakayamaProof
theorem nakayamaUniform_holds : T.NakayamaUniform := by
  intro A T _ _ _ α p z _ hp N _ _ hN
  exact ⟨UniformAnnihilationNakayama.uniform_kill α p z hp hN, fun s hs h0 => UniformAnnihilationNakayama.nakayama_zeroAt_of_zeroAt_quotient α p z hp hN s hs h0,
    fun S => ⟨SequenceAnnihilationFiniteness.finiteUpTo_submodule α p hN S, UniformAnnihilationNakayama.finiteUpTo_quotient α p hN S⟩,
    fun s hs h h0 hsl => SequenceAnnihilationFiniteness.seq_kill α p z hp hN s h h0 hsl⟩
end UniformNakayamaProof

theorem locU_holds (hI : FiniteUpToPFormImplications.IntervalImpliesUniformForm) (hF : FiniteUpToPFormImplications.FibreImpliesUniformForm) : T.UniformLocalisationProperties := fun a b c d =>
  ⟨hI a, DichotomyUpToPProof.dichotomyImpliesUltrafilterForm_holds b, NotTorsionReduction.notTorsP c, hF d, UniformNakayamaProof.nakayamaUniform_holds⟩
end Classicality

end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedMapSectionLift
section cy
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

def sect {V W : Type} [AddCommGroup V] [AddCommGroup W] (u : V → W) (x : W) : V :=
  if h : x ≠ 0 ∧ ∃ w, u w = x then h.2.choose else 0

theorem sect_spec {V W : Type} [AddCommGroup V] [AddCommGroup W] (u : V → W) (hu : u 0 = 0) (x : W)
    (hx : ∃ w, u w = x) : u (sect u x) = x := by
  unfold sect
  by_cases h0 : x = 0
  · subst h0; rw [dif_neg (fun h => h.1 rfl)]; exact hu
  · rw [dif_pos ⟨h0, hx⟩]; exact (⟨h0, hx⟩ : x ≠ 0 ∧ ∃ w, u w = x).2.choose_spec

theorem sect_zero {V W : Type} [AddCommGroup V] [AddCommGroup W] (u : V → W) : sect u 0 = 0 := by
  unfold sect; rw [dif_neg (fun h => h.1 rfl)]

def cochainLiftFun {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (f : (Fin (j + 1) → Γ × Y) → N'.V) :
    (Fin (j + 1) → Γ × Y) → N.V :=
  fun y => N.ρ (y 0).1 (sect (fun w => u.hom w) (f ((y 0).1⁻¹ • y)))

theorem exists_cochain_lift {N N' : Rep.{0} T Γ} (u : N ⟶ N') (j : ℕ) (f : (cyC 𝒜 ℬ N').X j)
    (hf : ∀ y, 𝒜.fr.mem (Set.range y) → ∃ w, u.hom w = f.1 y) :
    ∃ f' : (cyC 𝒜 ℬ N).X j, (coefficientChangeMap 𝒜 ℬ u).f j f' = f := by
  have hinv : ∀ (γ : Γ) (y : Fin (j + 1) → Γ × Y), ((γ • y) 0).1 = γ * (y 0).1 := fun γ y => rfl
  refine ⟨⟨cochainLiftFun u j f.1, fun γ y => ?_, fun y hy => ?_⟩, ?_⟩
  · show N.ρ ((γ • y) 0).1 _ = N.ρ γ (N.ρ (y 0).1 _)
    rw [hinv, map_mul, Module.End.mul_apply, mul_inv_rev, mul_smul, inv_smul_smul]
  · show N.ρ (y 0).1 _ = 0
    have h2 : ¬ 𝒜.fr.mem (Set.range ((y 0).1⁻¹ • y)) ∨ ℬ.fr.mem (Set.range ((y 0).1⁻¹ • y)) := by
      rwa [𝒜.fr.smul_iff, ℬ.fr.smul_iff]
    rw [f.2.2 _ h2, sect_zero, map_zero]
  · refine Subtype.ext (funext fun y => ?_)
    show (if 𝒜.fr.mem (Set.range y) then u.hom (cochainLiftFun u j f.1 y) else 0) = f.1 y
    split_ifs with hy
    · unfold cochainLiftFun
      rw [Rep.hom_comm_apply]
      have hm : 𝒜.fr.mem (Set.range ((y 0).1⁻¹ • y)) := (𝒜.fr.smul_iff _ _).2 hy
      rw [sect_spec (fun w => u.hom w) (map_zero _) _ (hf _ hm)]
      rw [← f.2.1, smul_inv_smul]
    · exact (f.2.2 y (Or.inl hy)).symm
end cy
section ind
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)

def rep (g : 𝒢) : 𝒢 := (QuotientGroup.mk g : 𝒢 ⧸ P.K).out

theorem rep_mem (g : 𝒢) : g⁻¹ * rep P g ∈ P.K := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul P.K g
  unfold rep; rw [e, inv_mul_cancel_left]; exact h.2

theorem rep_mul (g k : 𝒢) (hk : k ∈ P.K) : rep P (g * k) = rep P g := by
  unfold rep; congr 1; exact QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact inv_mem hk)

def lv {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (f : IndS P F M') (g c : 𝒢) (hc : g⁻¹ * c ∈ P.K) : FX P F M :=
  fm F (M.act ⟨g⁻¹ * c, P.le _ hc⟩) (sect (fun w => fm F φ.1 w) (f.1 c))

theorem inducedValue_congr {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (f : IndS P F M') (g c c' : 𝒢) (hc : g⁻¹ * c ∈ P.K)
    (hc' : g⁻¹ * c' ∈ P.K) (e : c = c') : lv P F φ f g c hc = lv P F φ f g c' hc' := by subst e; rfl

theorem indLift {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (f : IndS P F M') (hf : ∀ g, ∃ w, fm F φ.1 w = f.1 g) :
    ∃ f' : IndS P F M, ∀ g, fm F φ.1 (f'.1 g) = f.1 g := by
  refine ⟨⟨fun g => lv P F φ f g (rep P g) (rep_mem P g), fun k hk g => ?_⟩, fun g => ?_⟩
  · beta_reduce
    rw [inducedValue_congr P F φ f (g * k) _ (rep P g) _ (by rw [mul_inv_rev, mul_assoc]; exact mul_mem (inv_mem hk) (rep_mem P g))
      (rep_mul P g k hk)]
    unfold lv
    rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul]
    congr 3
    exact Subtype.ext (by simp [mul_assoc])
  · show fm F φ.1 (fm F (M.act _) _) = _
    rw [functorMap_comp₂, show φ.1 ∘ₗ M.act ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩ =
        M'.act ⟨g⁻¹ * rep P g, P.le _ (rep_mem P g)⟩ ∘ₗ φ.1 from LinearMap.ext fun v => φ.2 _ v, ← functorMap_comp₂,
      sect_spec (fun w => fm F φ.1 w) (map_zero _) _ (hf _)]
    have := f.2 _ (rep_mem P g) g
    rwa [mul_inv_cancel_left] at this

theorem indMap_val {M M' : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M M') (f : Ind P F M) (g : 𝒢) :
    ((indMap P F φ).hom f).1 g = fm F φ.1 (f.1 g) := rfl
end ind
end InducedMapSectionLift
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FunctorExactnessAnnihilation
section ex
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)

theorem killed {X : Type} [AddCommGroup X] [Module A X] {k n : ℕ} (hk : (𝒳.I ^ k • ⊤ : Submodule A X) = ⊥) (hn : k ≤ 𝒳.κ n) :
    (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A X) = ⊥ :=
  eq_bot_iff.2 (hk ▸ Submodule.smul_mono_left (Ideal.pow_le_pow_right hn))

theorem exS {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (hX : Finite X) {k n : ℕ}
    (hk : (𝒳.I ^ k • ⊤ : Submodule A X) = ⊥) (hn : k ≤ 𝒳.κ n) (ψ : X →ₗ[A] Y) (hψ : Function.Surjective ψ) :
    Function.Surjective (fm (𝒳.F n) ψ) :=
  (𝒳.exact n (LinearMap.ker ψ) X Y (LinearMap.ker ψ).subtype ψ hX (killed 𝒳 hk hn) Subtype.val_injective hψ
    (LinearMap.exact_subtype_ker_map ψ)).2.1

theorem exI {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (hY : Finite Y) {k n : ℕ}
    (hk : (𝒳.I ^ k • ⊤ : Submodule A Y) = ⊥) (hn : k ≤ 𝒳.κ n) (φ : X →ₗ[A] Y) (hφ : Function.Injective φ) :
    Function.Injective (fm (𝒳.F n) φ) :=
  (𝒳.exact n X Y (Y ⧸ LinearMap.range φ) φ (LinearMap.range φ).mkQ hY (killed 𝒳 hk hn) hφ
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range φ)).1

theorem exE {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
    (hY : Finite Y) {k n : ℕ} (hk : (𝒳.I ^ k • ⊤ : Submodule A Y) = ⊥) (hn : k ≤ 𝒳.κ n) (φ : X →ₗ[A] Y) (ψ : Y →ₗ[A] Z)
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ) (h : Function.Exact φ ψ) :
    Function.Exact (fm (𝒳.F n) φ) (fm (𝒳.F n) ψ) :=
  (𝒳.exact n X Y Z φ ψ hY (killed 𝒳 hk hn) hφ hψ h).2.2

theorem functorMap_apply_eq_zero_of_eq_zero (n : ℕ) {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (ψ : X →ₗ[A] Y)
    (h : ψ = 0) (v) : fm (𝒳.F n) ψ v = 0 := by
  have e : ψ = ((0 : A) • LinearMap.id) ∘ₗ ψ := by rw [h]; ext; simp
  rw [e, ← functorMap_comp₂, 𝒳.smul, map_zero, zero_smul]
end ex
end FunctorExactnessAnnihilation
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TowerConstructionClauses
def NilpotentModuleTowerClause : Prop := ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U _ _ 𝒳 P 𝒜 ℬ D =>
  ∀ M : ProfiniteCoefficientModule A P.Δ, IsTopologicallyNilpotentOn 𝒳.I M → (𝒳.cy P 𝒜 ℬ M).Bdd U ∧ (𝒳.cy P 𝒜 ℬ M).Top U D ∧ (𝒳.cy P 𝒜 ℬ M).Onto U ∧
    (∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective ((𝒳.tw P M).tr n h).hom) ∧
    (∀ x : A, IsTopologicallyNilpotentOn (Ideal.span {x}) M → (𝒳.cy P 𝒜 ℬ M).Nil U (𝒳.al σ x)) ∧
    ∀ j g, 𝒳.Van P 𝒜 ℬ j g → (𝒳.cy P 𝒜 ℬ M).KillsCohomology₂ U j g
def ShortExactSequenceTowerClause : Prop := ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U _ _ 𝒳 P 𝒜 ℬ D =>
  ∀ (M N L : ProfiniteCoefficientModule A P.Δ) (f : M.X →ₗ[A] N.X) hf τ hτ h (g : N.X →ₗ[A] L.X) hg τ' hτ' h', IsTopologicallyNilpotentOn 𝒳.I M → IsTopologicallyNilpotentOn 𝒳.I N →
    Tendsto τ atTop atTop → Tendsto τ' atTop atTop → Function.Surjective g → Function.Exact f g →
    (∀ i, ∃ k, (N.F k).comap f ≤ M.F i) → (∀ i, ∃ k, L.F k ≤ (N.F i).map g) →
    ComplexTower₂.Ses U (𝒳.hom P 𝒜 ℬ (M := M) (N := N) f hf τ hτ h) (𝒳.hom P 𝒜 ℬ (M := N) (N := L) g hg τ' hτ' h')
def RegularElementLongExactClause : Prop := T.TowerLongExactSequence → T.TwLaw → NilpotentModuleTowerClause → ShortExactSequenceTowerClause → ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U _ _ 𝒳 P 𝒜 ℬ D =>
  ∀ (M : ProfiniteCoefficientModule A P.Δ) (x : A) θ, IsTopologicallyNilpotentOn 𝒳.I M → IsContinuouslyRegular M x → ∀ h,
    ∃ δ : ∀ j, ((𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M x)).cone θ).L U j →ₗ[_] ((𝒳.cy P 𝒜 ℬ M).cone θ).L U (j + 1), ∀ j,
    (∀ v, ((𝒳.hom P 𝒜 ℬ (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id h).cone θ).lm U j v = 0 ↔
      ∃ w, v = 𝒳.al σ x • w) ∧
    LinearMap.range (((𝒳.hom P 𝒜 ℬ (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id h).cone θ).lm U j) =
      LinearMap.ker (δ j) ∧ ∀ v, v ∈ LinearMap.range (δ j) ↔ 𝒳.al σ x • v = 0
theorem twOf_of (hL : T.TowerLongExactSequence) (hW : T.TwLaw) (h1 : NilpotentModuleTowerClause) (h2 : ShortExactSequenceTowerClause) (h3 : RegularElementLongExactClause) : T.TwOf := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB
  exact ⟨h1 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB, h2 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB,
    h3 hL hW h1 h2 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB⟩
end TowerConstructionClauses
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace QuotientNilpotence
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem exists_ideal_pow_smul_quotient_eq_bot {M : ProfiniteCoefficientModule A P.Δ} {I : Ideal A} (hM : IsTopologicallyNilpotentOn I M) (i : ℕ) : ∃ k, (I ^ k • ⊤ : Submodule A (M.q i).X) = ⊥ := by
  obtain ⟨k, hk⟩ := hM i
  refine ⟨k, eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => ?_)⟩
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    show r • (Submodule.Quotient.mk v : M.X ⧸ M.F i) ∈ (⊥ : Submodule A (M.X ⧸ M.F i))
    rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hk (Submodule.smul_mem_smul hr Submodule.mem_top)

theorem quotient_transition_surjective (M : ProfiniteCoefficientModule A P.Δ) {i i' : ℕ} (h : i ≤ i') : Function.Surjective (quotientTransition M h).1 := fun y => by
  induction y using Submodule.Quotient.induction_on with
  | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩

theorem twSurj {M : ProfiniteCoefficientModule A P.Δ} (hM : IsTopologicallyNilpotentOn 𝒳.I M) (i i' : ℕ) (h : i ≤ i') :
    ∀ᶠ n in (U : Filter ℕ), Function.Surjective ((𝒳.tw P M).tr n h).hom := by
  obtain ⟨k, hk⟩ := exists_ideal_pow_smul_quotient_eq_bot P hM i'
  filter_upwards [𝒳.lim.eventually_ge_atTop k] with n hn
  intro f
  obtain ⟨f', hf'⟩ := InducedMapSectionLift.indLift P (𝒳.F n) (quotientTransition M h) f
    (fun g => FunctorExactnessAnnihilation.exS 𝒳 (M.q i').fin hk hn _ (quotient_transition_surjective P M h) (f.1 g))
  exact ⟨f', Subtype.ext (funext hf')⟩

theorem onto {M : ProfiniteCoefficientModule A P.Δ} (hM : IsTopologicallyNilpotentOn 𝒳.I M) : (𝒳.cy P 𝒜 ℬ M).Onto U := by
  intro i i' h
  filter_upwards [twSurj 𝒳 P hM i i' h] with n hn j f
  exact InducedMapSectionLift.exists_cochain_lift 𝒜 ℬ _ j f (fun y _ => hn (f.1 y))

theorem induced_C_smul_apply₃ {n : ℕ} (a : FiniteCoefficientModule A P.Δ) (r : R n) (w : Ind P (𝒳.F n) a) (g : 𝒢) :
    ((MvPolynomial.C r : MvPolynomial σ (R n)) • w).1 g = r • w.1 g := by
  show (indA P (𝒳.F n) a (MvPolynomial.C r) w).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl

theorem nil {M : ProfiniteCoefficientModule A P.Δ} (x : A) (hx : IsTopologicallyNilpotentOn (Ideal.span {x}) M) : (𝒳.cy P 𝒜 ℬ M).Nil U (𝒳.al σ x) := by
  intro i
  obtain ⟨k, hk⟩ := hx i
  refine ⟨k, Eventually.of_forall fun n j v => ?_⟩
  have hz : ((x ^ k) • LinearMap.id : (M.q i).X →ₗ[A] (M.q i).X) = 0 := LinearMap.ext fun w => by
    induction w using Submodule.Quotient.induction_on with
    | H w =>
      show (x ^ k) • Submodule.Quotient.mk w = (0 : M.X ⧸ M.F i)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hk (Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) k) Submodule.mem_top)
  have hv : 𝒳.al σ x n ^ k = MvPolynomial.C (𝒳.s n (x ^ k)) := by
    rw [map_pow, map_pow]; rfl
  rw [hv]
  refine Subtype.ext (funext fun y => Subtype.ext (funext fun g => ?_))
  refine (induced_C_smul_apply₃ 𝒳 P (M.q i) _ (v.1 y) g).trans ?_
  rw [← 𝒳.smul, FunctorExactnessAnnihilation.functorMap_apply_eq_zero_of_eq_zero 𝒳 n _ hz]
  rfl

theorem cl1 : TowerConstructionClauses.NilpotentModuleTowerClause := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB M hM
  refine ⟨fun i j => ?_, fun i j hj => ?_, onto 𝒳 P 𝒜 ℬ hM, twSurj 𝒳 P hM, fun x hx => nil 𝒳 P 𝒜 ℬ x hx,
    fun j g hg i => ?_⟩
  · obtain ⟨c, hc⟩ := hB (M.q i) (exists_ideal_pow_smul_quotient_eq_bot P hM i) j
    exact ⟨c, hc.mono fun n h => ⟨h.1, h.2.1⟩⟩
  · obtain ⟨c, hc⟩ := hB (M.q i) (exists_ideal_pow_smul_quotient_eq_bot P hM i) j
    exact hc.mono fun n h => h.2.2 hj
  · exact hg (M.q i) (exists_ideal_pow_smul_quotient_eq_bot P hM i)
end QuotientNilpotence
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainMapExactness
variable {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem cv {a b : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P F a)).X j) (y) (g : 𝒢) :
    (((coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j v).1 y).1 g = if 𝒜.fr.mem (Set.range y) then fm F φ.1 ((v.1 y).1 g) else 0 := by
  show ((if 𝒜.fr.mem (Set.range y) then (indMap P F φ).hom (v.1 y) else 0 : Ind P F b)).1 g = _
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · simp only [hy, if_true]; rfl
  · simp only [hy, if_false]; rfl

theorem cochainMap_indMap_eq_zero {a b : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P F a)).X j)
    (h : ∀ y, 𝒜.fr.mem (Set.range y) → ∀ g, fm F φ.1 ((v.1 y).1 g) = 0) : (coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j v = 0 :=
  Subtype.ext (funext fun y => Subtype.ext (funext fun g => by
    rw [cv]
    split_ifs with hy
    · exact h y hy g
    · rfl))

theorem value_eq_zero_of_cochainMap_eq_zero {a b : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P F a)).X j)
    (h0 : (coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j v = 0) (y) (hy : 𝒜.fr.mem (Set.range y)) (g : 𝒢) : fm F φ.1 ((v.1 y).1 g) = 0 := by
  have := cv P F 𝒜 ℬ φ j v y g
  rw [if_pos hy, h0] at this
  exact this.symm

theorem cochainMap_indMap_comp_eq_zero {a b c : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (ψ : FiniteCoefficientModule.Hom b c) (h0 : ∀ x, fm F ψ.1 (fm F φ.1 x) = 0) (j : ℕ)
    (v : (cyC 𝒜 ℬ (indRep P F a)).X j) : (coefficientChangeMap 𝒜 ℬ (indMap P F ψ)).f j ((coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j v) = 0 :=
  cochainMap_indMap_eq_zero P F 𝒜 ℬ ψ j _ fun y hy g => by rw [cv, if_pos hy]; exact h0 _

theorem exists_cochain_lift_indMap {a b : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P F b)).X j)
    (hv : ∀ y, 𝒜.fr.mem (Set.range y) → ∀ g, ∃ w, fm F φ.1 w = (v.1 y).1 g) :
    ∃ v', (coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j v' = v := by
  refine InducedMapSectionLift.exists_cochain_lift 𝒜 ℬ _ j v fun y hy => ?_
  obtain ⟨f', hf'⟩ := InducedMapSectionLift.indLift P F φ (v.1 y) (hv y hy)
  exact ⟨f', Subtype.ext (funext hf')⟩

theorem coefficientChangeMap_eq_zero_of_eq_zero {a b c : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (ψ : FiniteCoefficientModule.Hom a c) (h : ∀ x, fm F φ.1 x = 0 → fm F ψ.1 x = 0)
    (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P F a)).X j) (h0 : (coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j v = 0) :
    (coefficientChangeMap 𝒜 ℬ (indMap P F ψ)).f j v = 0 :=
  cochainMap_indMap_eq_zero P F 𝒜 ℬ ψ j v fun y hy g => h _ (value_eq_zero_of_cochainMap_eq_zero P F 𝒜 ℬ φ j v h0 y hy g)

theorem cyMid {a b c d : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom a b) (ψ : FiniteCoefficientModule.Hom c b) (χ : FiniteCoefficientModule.Hom c d)
    (h : ∀ x, fm F χ.1 x = 0 → ∃ w, fm F φ.1 w = fm F ψ.1 x) (j : ℕ) (v : (cyC 𝒜 ℬ (indRep P F c)).X j)
    (h0 : (coefficientChangeMap 𝒜 ℬ (indMap P F χ)).f j v = 0) :
    ∃ w, (coefficientChangeMap 𝒜 ℬ (indMap P F φ)).f j w = (coefficientChangeMap 𝒜 ℬ (indMap P F ψ)).f j v :=
  exists_cochain_lift_indMap P F 𝒜 ℬ φ j _ fun y hy g => by
    rw [cv, if_pos hy]
    exact h _ (value_eq_zero_of_cochainMap_eq_zero P F 𝒜 ℬ χ j v h0 y hy g)
end CochainMapExactness
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InclusionProjectionExactness
section alg
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)
  {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

theorem iota_inj (f : X →ₗ[A] Y) (q : Submodule A Y) : Function.Injective (Submodule.mapQ (q.comap f) q f le_rfl) := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]

theorem pi_surj (g : Y →ₗ[A] Z) (gs : Function.Surjective g) (q : Submodule A Y) :
    Function.Surjective (Submodule.mapQ q (q.map g) g (Submodule.le_comap_map _ _)) := fun y => by
  induction y using Submodule.Quotient.induction_on with
  | H z => obtain ⟨v, rfl⟩ := gs z; exact ⟨Submodule.Quotient.mk v, rfl⟩

theorem exact_mapQ_comap_map (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (ex : Function.Exact f g) (q : Submodule A Y) :
    Function.Exact (Submodule.mapQ (q.comap f) q f le_rfl) (Submodule.mapQ q (q.map g) g (Submodule.le_comap_map _ _)) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    show (Submodule.Quotient.mk (g v) : Z ⧸ q.map g) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨u, hu, he⟩
      obtain ⟨m, hm⟩ := (ex (v - u)).1 (by rw [map_sub, he, sub_self])
      refine ⟨Submodule.Quotient.mk m, ?_⟩
      show (Submodule.Quotient.mk (f m) : Y ⧸ q) = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, hm, sub_sub_cancel_left]
      exact q.neg_mem hu
    · rintro ⟨a, ha⟩
      induction a using Submodule.Quotient.induction_on with
      | H m =>
        have h1 : f m - v ∈ q := (Submodule.Quotient.eq q).1 ha
        refine ⟨v - f m, by rw [← neg_sub]; exact q.neg_mem h1, ?_⟩
        rw [map_sub, ex.apply_apply_eq_zero, sub_zero]

theorem exists_functorMap_mapQ_eq_factor_of_exact (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (ex : Function.Exact f g) (gs : Function.Surjective g)
    (p : Submodule A X) (q q' : Submodule A Y) (r : Submodule A Z) (hp : p ≤ q.comap f) (hq' : q' ≤ q) (hr' : q' ≤ r.comap g)
    (hr : r ≤ q.map g) (hY : Finite (Y ⧸ q)) (hX : Finite (X ⧸ p)) {k₁ k₂ n : ℕ} (hk₁ : (𝒳.I ^ k₁ • ⊤ : Submodule A (Y ⧸ q)) = ⊥)
    (hk₂ : (𝒳.I ^ k₂ • ⊤ : Submodule A (X ⧸ p)) = ⊥) (hn₁ : k₁ ≤ 𝒳.κ n) (hn₂ : k₂ ≤ 𝒳.κ n) (x)
    (hx : fm (𝒳.F n) (Submodule.mapQ q' r g hr') x = 0) :
    ∃ w, fm (𝒳.F n) (Submodule.mapQ p q f hp) w = fm (𝒳.F n) (Submodule.factor hq') x := by
  have s1 : fm (𝒳.F n) (Submodule.mapQ q (q.map g) g (Submodule.le_comap_map _ _)) (fm (𝒳.F n) (Submodule.factor hq') x) = 0 := by
    rw [functorMap_comp₂, show Submodule.mapQ q (q.map g) g (Submodule.le_comap_map _ _) ∘ₗ Submodule.factor hq' =
      Submodule.factor hr ∘ₗ Submodule.mapQ q' r g hr' from Submodule.linearMap_qext _ rfl, ← functorMap_comp₂, hx, map_zero]
  obtain ⟨z, hz⟩ := (FunctorExactnessAnnihilation.exE 𝒳 hY hk₁ hn₁ _ _ (iota_inj f q) (pi_surj g gs q) (exact_mapQ_comap_map f g ex q) _).1 s1
  obtain ⟨w, hw⟩ := FunctorExactnessAnnihilation.exS 𝒳 hX hk₂ hn₂ (Submodule.factor hp) (Submodule.factor_surjective hp) z
  refine ⟨w, ?_⟩
  rw [← hz, ← hw, functorMap_comp₂]
  congr 2
  exact Submodule.linearMap_qext _ rfl

theorem functorMap_factor_eq_zero_of_mapQ_eq_zero (f : X →ₗ[A] Y) (p s : Submodule A X) (q : Submodule A Y) (hp : p ≤ q.comap f) (hs : q.comap f ≤ s)
    (hps : p ≤ s) (hY : Finite (Y ⧸ q)) {k n : ℕ} (hk : (𝒳.I ^ k • ⊤ : Submodule A (Y ⧸ q)) = ⊥) (hn : k ≤ 𝒳.κ n) (x)
    (hx : fm (𝒳.F n) (Submodule.mapQ p q f hp) x = 0) : fm (𝒳.F n) (Submodule.factor hps) x = 0 := by
  have e1 : Submodule.mapQ p q f hp = Submodule.mapQ (q.comap f) q f le_rfl ∘ₗ Submodule.factor hp :=
    Submodule.linearMap_qext _ rfl
  have e2 : Submodule.factor hps = Submodule.factor hs ∘ₗ Submodule.factor hp := Submodule.linearMap_qext _ rfl
  rw [e1, ← functorMap_comp₂] at hx
  have h0 := FunctorExactnessAnnihilation.exI 𝒳 hY hk hn _ (iota_inj f q) (hx.trans (map_zero _).symm)
  rw [e2, ← functorMap_comp₂, h0, map_zero]
end alg
section cl
variable {A Δ : Type} [CommRing A] [Monoid Δ]
def fH (M N : ProfiniteCoefficientModule A Δ) (f : M.X →ₗ[A] N.X) (hf : ∀ δ v, f (M.act δ v) = N.act δ (f v)) (τ : ℕ → ℕ)
    (h : ∀ i, M.F (τ i) ≤ (N.F i).comap f) (i : ℕ) : FiniteCoefficientModule.Hom (M.q (τ i)) (N.q i) :=
  ⟨Submodule.mapQ _ _ f (h i), fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (hf δ v)⟩
end cl

theorem cl2 : TowerConstructionClauses.ShortExactSequenceTowerClause := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB M N L f hf τ hτ h g hg τ' hτ' h' hM hN cτ cτ' gs ex hi hm
  refine ⟨cτ, cτ', fun i => Eventually.of_forall fun n j v => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · refine CochainMapExactness.cochainMap_indMap_comp_eq_zero P (𝒳.F n) 𝒜 ℬ (fH M N f hf τ h (τ' i)) (fH N L g hg τ' h' i) (fun x => ?_) j v
    rw [functorMap_comp₂]
    refine FunctorExactnessAnnihilation.functorMap_apply_eq_zero_of_eq_zero 𝒳 n _ (Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)) x
    show (Submodule.Quotient.mk (g (f v)) : L.X ⧸ L.F i) = 0
    rw [ex.apply_apply_eq_zero]; rfl
  · obtain ⟨k, hk⟩ := QuotientNilpotence.exists_ideal_pow_smul_quotient_eq_bot P hN (τ' i)
    have gsurj : Function.Surjective (Submodule.mapQ (N.F (τ' i)) (L.F i) g (h' i)) := fun y => by
      induction y using Submodule.Quotient.induction_on with
      | H z => obtain ⟨v, rfl⟩ := gs z; exact ⟨Submodule.Quotient.mk v, rfl⟩
    filter_upwards [𝒳.lim.eventually_ge_atTop k] with n hn j v
    exact CochainMapExactness.exists_cochain_lift_indMap P (𝒳.F n) 𝒜 ℬ (fH N L g hg τ' h' i) j v
      (fun y _ gg => FunctorExactnessAnnihilation.exS 𝒳 (N.q (τ' i)).fin hk hn _ gsurj _)
  · obtain ⟨k, hk⟩ := hm i
    obtain ⟨i', hi1, hi2⟩ := ((cτ'.eventually_ge_atTop i).and (eventually_ge_atTop k)).exists
    refine ⟨i', hi1, ?_⟩
    obtain ⟨k₁, hk₁⟩ := QuotientNilpotence.exists_ideal_pow_smul_quotient_eq_bot P hN i
    obtain ⟨k₂, hk₂⟩ := QuotientNilpotence.exists_ideal_pow_smul_quotient_eq_bot P hM (τ i)
    filter_upwards [𝒳.lim.eventually_ge_atTop k₁, 𝒳.lim.eventually_ge_atTop k₂] with n hn₁ hn₂ j v hv
    exact CochainMapExactness.cyMid P (𝒳.F n) 𝒜 ℬ (fH M N f hf τ h i) (quotientTransition N hi1) (fH N L g hg τ' h' i') (fun x hx =>
      exists_functorMap_mapQ_eq_factor_of_exact 𝒳 f g ex gs (M.F (τ i)) (N.F i) (N.F (τ' i')) (L.F i') (h i) (N.anti hi1) (h' i') ((L.anti hi2).trans hk)
        (N.fin i) (M.fin (τ i)) hk₁ hk₂ hn₁ hn₂ x hx) j v hv
  · obtain ⟨k, hk⟩ := hi i
    obtain ⟨i', hi1, hi2⟩ := ((cτ.eventually_ge_atTop i).and (eventually_ge_atTop k)).exists
    refine ⟨i', hi1, ?_⟩
    obtain ⟨k₁, hk₁⟩ := QuotientNilpotence.exists_ideal_pow_smul_quotient_eq_bot P hN i'
    filter_upwards [𝒳.lim.eventually_ge_atTop k₁] with n hn j v hv
    exact CochainMapExactness.coefficientChangeMap_eq_zero_of_eq_zero P (𝒳.F n) 𝒜 ℬ (fH M N f hf τ h i') (quotientTransition M hi1) (fun x hx => functorMap_factor_eq_zero_of_mapQ_eq_zero 𝒳 f (M.F (τ i')) (M.F i) (N.F i')
      (h i') ((Submodule.comap_mono (N.anti hi2)).trans hk) (M.anti hi1) (N.fin i') hk₁ hn x hx) j v hv
end InclusionProjectionExactness
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RegularElementLongExactProof
theorem nilpotent_action_mod_element {A Δ : Type} [CommRing A] [Monoid Δ] {M : ProfiniteCoefficientModule A Δ} {I : Ideal A} (hM : IsTopologicallyNilpotentOn I M) (x : A) :
    IsTopologicallyNilpotentOn I (filteredQuotientSMul M x) := by
  intro i
  obtain ⟨k, hk⟩ := hM i
  refine ⟨k, Submodule.smul_le.2 fun r hr v _ => ?_⟩
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    show r • (Submodule.Quotient.mk w : M.X ⧸ LinearMap.range (LinearMap.lsmul A M.X x)) ∈
      (M.F i).map (Submodule.mkQ _)
    exact ⟨r • w, hk (Submodule.smul_mem_smul hr Submodule.mem_top), rfl⟩

section cx
variable {S : Type} [CommRing S]
theorem coneMap_apply_eq_smul {C : NonnegCochainComplex S} {φ : NonnegCochainMap C C} (f : NonnegCochainMap C C) (h : ∀ j v, f.f j (φ.f j v) = φ.f j (f.f j v)) (b : S)
    (hf : ∀ j v, f.f j v = b • v) (j : ℕ) (w : (C.cone φ).X j) : (NonnegCochainMap.coneMap f h).f j w = b • w := by
  obtain ⟨a, c⟩ := w
  refine Prod.ext (hf j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact hf k c

theorem hmS {C : NonnegCochainComplex S} (f : NonnegCochainMap C C) (b : S) (hf : ∀ j v, f.f j v = b • v) (j : ℕ) (x : ComplexCohomology C j) : hm f j x = b • x := by
  induction x using Submodule.Quotient.induction_on with
  | H z => exact congrArg Submodule.Quotient.mk (Subtype.ext (hf j z.1))
end cx

section ch
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)

theorem hom_smul_chain_map (M : ProfiniteCoefficientModule A P.Δ) (x : A) hfx hx0 (n i j : ℕ) (v) :
    ((𝒳.hom P 𝒜 ℬ (M := M) (N := M) (x • LinearMap.id) hfx id monotone_id hx0).f n i).f j v = 𝒳.al σ x n • v := by
  refine Subtype.ext (funext fun y => Subtype.ext (funext fun g => ?_))
  refine (CochainMapExactness.cv P (𝒳.F n) 𝒜 ℬ (InclusionProjectionExactness.fH M M _ hfx id hx0 i) j v y g).trans ?_
  refine Eq.trans ?_ (QuotientNilpotence.induced_C_smul_apply₃ 𝒳 P (M.q i) (𝒳.s n x) (v.1 y) g).symm
  split_ifs with hy
  · have e : (InclusionProjectionExactness.fH M M _ hfx id hx0 i).1 = (x • LinearMap.id : (M.q i).X →ₗ[A] (M.q i).X) :=
      Submodule.linearMap_qext _ rfl
    rw [e, 𝒳.smul]
  · rw [v.2.2 y (Or.inl hy)]
    exact (smul_zero _).symm
end ch

theorem cl3 : TowerConstructionClauses.RegularElementLongExactClause := by
  intro hL hW h1 h2 A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB M x θ hM hx h
  have hMx := nilpotent_action_mod_element hM x
  have hfx : ∀ δ v, (x • LinearMap.id : M.X →ₗ[A] M.X) (M.act δ v) = M.act δ ((x • LinearMap.id : M.X →ₗ[A] M.X) v) :=
    fun δ v => by simp
  have hx0 : ∀ i, M.F (id i) ≤ (M.F i).comap (x • LinearMap.id) := fun i v hv => (M.F i).smul_mem x hv
  have ex : Function.Exact (x • LinearMap.id : M.X →ₗ[A] M.X) (LinearMap.range (LinearMap.lsmul A M.X x)).mkQ := by
    intro v
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have ses := h2 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB M M (filteredQuotientSMul M x) _ hfx id monotone_id hx0 _ (fun _ _ => rfl) id monotone_id h
    hM hM tendsto_id tendsto_id (Submodule.mkQ_surjective _) ex (fun i => (hx i).imp fun k hk v hv => hk v hv)
    (fun i => ⟨i, le_rfl⟩)
  have hC := (hW (fun n => MvPolynomial σ (R n)) U).2.2.2.2.1
  have hsc := (hW (fun n => MvPolynomial σ (R n)) U).2.2.2.2.2.1 _ _ _ _ _ θ ses
  obtain ⟨bM, -, oM, -⟩ := h1 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB M hM
  obtain ⟨bQ, -, oQ, -⟩ := h1 A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB (filteredQuotientSMul M x) hMx
  obtain ⟨δ, -, hδ⟩ := hL (fun n => MvPolynomial σ (R n)) U _ _ _ _ _ hsc ((hC _ θ).1 bM) ((hC _ θ).1 bM) ((hC _ θ).1 bQ) ((hC _ θ).2.1 oM)
    ((hC _ θ).2.1 oM) ((hC _ θ).2.1 oQ)
  have hs := (hW (fun n => MvPolynomial σ (R n)) U).2.1 _ ((𝒳.hom P 𝒜 ℬ (M := M) (N := M) (x • LinearMap.id) hfx id monotone_id hx0).cone θ) (𝒳.al σ x)
    (fun i => ⟨Nat.le_refl i, Eventually.of_forall fun n j v => by
      refine (hmS (((𝒳.hom P 𝒜 ℬ (M := M) (N := M) (x • LinearMap.id) hfx id monotone_id hx0).cone θ).f n i) (𝒳.al σ x n)
        (fun j w => coneMap_apply_eq_smul (φ := mulC _ (θ n)) ((𝒳.hom P 𝒜 ℬ (M := M) (N := M) (x • LinearMap.id) hfx id monotone_id hx0).f n i)
          (fun j v => by simp [mulC]) _ (hom_smul_chain_map 𝒳 P 𝒜 ℬ M x hfx hx0 n i) j w) j v).trans ?_
      congr 1
      exact ((hmS _ 1 (fun j w => ((((𝒳.cy P 𝒜 ℬ M).cone θ).tr_id n i j w)).trans (one_smul _ _).symm) j v).trans
        (one_smul _ _)).symm⟩)
  refine ⟨δ, fun j => ⟨fun v => ?_, (hδ j).2.1, fun v => ?_⟩⟩
  · rw [← LinearMap.mem_ker, ← (hδ j).1, LinearMap.mem_range]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w, by rw [← hw, hs]⟩
    · rintro ⟨w, hw⟩; exact ⟨w, by rw [hw, hs]⟩
  · rw [(hδ j).2.2, LinearMap.mem_ker, hs]
end RegularElementLongExactProof
end Classicality
end
end
section

namespace Classicality
theorem twOf_holds (hL : T.TowerLongExactSequence) (hW : T.TwLaw) : T.TwOf :=
  TowerConstructionClauses.twOf_of hL hW QuotientNilpotence.cl1 InclusionProjectionExactness.cl2 RegularElementLongExactProof.cl3
end Classicality

end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace SupportVanishingMonotonicity

theorem zeroAt_mono {T : Type} [CommRing T] {q y : Ideal T} (hqy : q ≤ y) (N : Type) [AddCommGroup N] [Module T N]
    (hz : ZeroAt y N) : ZeroAt q N := fun x => by
  obtain ⟨b, hb, e⟩ := hz x
  exact ⟨b, fun hq => hb (hqy hq), e⟩

theorem zeroAt_map_of_square {T : Type} [CommRing T] {N₁ N N₂ N₃ : Type} [AddCommGroup N₁] [Module T N₁] [AddCommGroup N]
    [Module T N] [AddCommGroup N₂] [Module T N₂] [AddCommGroup N₃] [Module T N₃] (f : N₁ →ₗ[T] N) (red : N →ₗ[T] N₃)
    (red' : N₁ →ₗ[T] N₂) (f' : N₂ →ₗ[T] N₃) (hsq : ∀ u, red (f u) = f' (red' u)) (t : T)
    (hker : ∀ v, red v = 0 → ∃ w, v = t • w) (y : Ideal T) (hz : ZeroAt y (LinearMap.range f')) :
    ZeroAt y ((LinearMap.range f).map (Ideal.span {t} • ⊤ : Submodule T N).mkQ) := by
  rintro ⟨x, hx⟩
  obtain ⟨m, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨b, hb, hb0⟩ := hz ⟨f' (red' u), ⟨_, rfl⟩⟩
  refine ⟨b, hb, Subtype.ext ?_⟩
  have h0 : red (b • f u) = 0 := by
    rw [map_smul, hsq]; exact congrArg Subtype.val hb0
  obtain ⟨w, hw⟩ := hker _ h0
  show b • (Ideal.span {t} • ⊤ : Submodule T N).mkQ (f u) = 0
  rw [← map_smul, hw, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) Submodule.mem_top

theorem not_zeroAt_range {T S : Type} [CommRing T] [CommRing S] (ρ₀ : T →+* S) {Pc Pw : Type} [AddCommGroup Pc] [Module S Pc]
    [Module T Pc] [AddCommGroup Pw] [Module S Pw] [Module T Pw] (hw : ∀ (b : T) (x : Pw), b • x = ρ₀ b • x)
    (κ : Pc →ₗ[S] Pw) (κT : Pc →ₗ[T] Pw) (hκ : ∀ x, κT x = κ x) (z : Ideal T) (z₂ : Ideal S) [z₂.IsPrime]
    (hz : z₂.comap ρ₀ = z) (h1 : ¬ ZeroAt z₂ Pw) (h2 : ZeroAt z₂ (Pw ⧸ LinearMap.range κ)) :
    ¬ ZeroAt z (LinearMap.range κT) := by
  intro h3
  refine h1 fun x => ?_
  obtain ⟨c, hc, hc0⟩ := h2 (Submodule.Quotient.mk x)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc0
  obtain ⟨u, hu⟩ := hc0
  obtain ⟨b, hb, hb0⟩ := h3 ⟨κT u, ⟨u, rfl⟩⟩
  have hb0' : b • κT u = 0 := congrArg Subtype.val hb0
  refine ⟨ρ₀ b * c, fun hm => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem inferInstance hm with hm | hm
    · exact hb (hz ▸ (Ideal.mem_comap.2 hm))
    · exact hc hm
  · rw [mul_smul, ← hu, ← hκ, ← hw]; exact hb0'

theorem isUnit_one_add {A : Type} [CommRing A] [IsLocalRing A] (Y : A) (hY : Y ∈ IsLocalRing.maximalIdeal A) :
    IsUnit (1 + Y) := by
  by_contra hn
  have h1 : 1 + Y ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 hn
  have h2 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    have := Ideal.sub_mem _ h1 hY; rwa [add_sub_cancel_right] at this
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h2)

theorem isUnit_pow_sub_one {A : Type} [CommRing A] [IsLocalRing A] (x : A) (hx : x ∈ IsLocalRing.maximalIdeal A) (k : ℕ)
    (hk : 0 < k) : IsUnit (x ^ k - 1) := by
  have h := isUnit_one_add (-(x ^ k)) ((Ideal.neg_mem_iff _).2 (Ideal.pow_mem_of_mem _ hx k hk))
  have e : x ^ k - 1 = -(1 + -(x ^ k)) := by ring
  rw [e]; exact h.neg

theorem nilpotent_action_of_le {A Δ : Type} [CommRing A] [Monoid Δ] {I J : Ideal A} (hIJ : I ≤ J) (M : ProfiniteCoefficientModule A Δ) (h : IsTopologicallyNilpotentOn J M) :
    IsTopologicallyNilpotentOn I M := fun i => by
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, le_trans (Submodule.smul_mono_left (Ideal.pow_right_mono hIJ k)) hk⟩

end SupportVanishingMonotonicity
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LimitMapSquares
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem lm_square {T₁ T₂ T₃ T₄ : ComplexTower₂ R} (f₁ : T₁.Hom T₂) (g₁ : T₂.Hom T₄) (f₂ : T₁.Hom T₃) (g₂ : T₃.Hom T₄)
    (h : ∀ i, ∃ (i' : ℕ) (h₁ : f₁.σ (g₁.σ i) ≤ i') (h₂ : f₂.σ (g₂.σ i) ≤ i'), ∀ n j x,
      (g₁.f n i).f j ((f₁.f n (g₁.σ i)).f j ((T₁.tr n h₁).f j x)) =
        (g₂.f n i).f j ((f₂.f n (g₂.σ i)).f j ((T₁.tr n h₂).f j x))) (j : ℕ) (x : T₁.L U j) :
    g₁.lm U j (f₁.lm U j x) = g₂.lm U j (f₂.lm U j x) := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨i', h₁, h₂, H⟩ := h i
  show upH U (fun n => g₁.f n i) j (upH U (fun n => f₁.f n (g₁.σ i)) j (x.1 (f₁.σ (g₁.σ i)))) =
    upH U (fun n => g₂.f n i) j (upH U (fun n => f₂.f n (g₂.σ i)) j (x.1 (f₂.σ (g₂.σ i))))
  rw [← x.2 _ _ h₁, ← x.2 _ _ h₂]
  induction x.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show hm (g₁.f n i) j (hm (f₁.f n (g₁.σ i)) j (hm (T₁.tr n h₁) j (v n))) =
      hm (g₂.f n i) j (hm (f₂.f n (g₂.σ i)) j (hm (T₁.tr n h₂) j (v n)))
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (H n j w.1))
end

section
variable {A Γ 𝒢 σ Y₀ : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y₀] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem base_square (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) (M : ProfiniteCoefficientModule A P.Δ) (x : A)
    (hh : ∀ i, M.F (id i) ≤ ((filteredQuotientSMul M x).F i).comap (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A M.X x)))) (n i j : ℕ)
    (c : ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).X n i).X j) :
    ((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id hh).f n i).f j
      ((((𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).f n i).f j c) =
    ((((𝒳.tw P (filteredQuotientSMul M x)).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).f n i).f j
      (((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all 𝒮 (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id hh).f n i).f j c)) := by
  refine Subtype.ext (funext fun y => ?_)
  by_cases hy : (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y₀).fr.mem (Set.range y)
  · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
    refine (congrArg _ (if_pos hy)).trans (Eq.trans ?_ (congrArg _ (if_pos hy)).symm)
    rfl
  · exact (if_neg hy).trans (if_neg hy).symm

theorem square (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) (M : ProfiniteCoefficientModule A P.Δ) (x : A)
    (hh : ∀ i, M.F (id i) ≤ ((filteredQuotientSMul M x).F i).comap (Submodule.mkQ (LinearMap.range (LinearMap.lsmul A M.X x))))
    (θ : ∀ n, MvPolynomial σ (R n)) (j : ℕ) (u : ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U j) :
    ((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id hh).cone θ).lm U j
      (((((𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U j u)) =
    ((((𝒳.tw P (filteredQuotientSMul M x)).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U j
      (((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all 𝒮 (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id hh).cone θ).lm U j u)) := by
  refine lm_square _ _ _ _ (fun i => ⟨i, le_refl i, le_refl i, fun n j' w => ?_⟩) j u
  erw [ComplexTower₂.tr_id]
  obtain ⟨a, b⟩ := w
  refine Prod.ext (base_square 𝒳 P 𝒮 M x hh n i j' a) ?_
  cases j' with
  | zero => rfl
  | succ k => exact base_square 𝒳 P 𝒮 M x hh n i k b

theorem square' (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) (M : ProfiniteCoefficientModule A P.Δ) (x : A)
    (θ : ∀ n, MvPolynomial σ (R n)) (j : ℕ) : ∀ hh (u : ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U j),
    ((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id hh).cone θ).lm U j
      (((((𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U j u)) =
    ((((𝒳.tw P (filteredQuotientSMul M x)).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
        (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U j
      (((𝒳.hom P IntegralDuality.InvariantDownwardFamily.all 𝒮 (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _) (fun _ _ => rfl) id monotone_id hh).cone θ).lm U j u)) :=
  fun hh u => square 𝒳 P 𝒮 M x hh θ j u

theorem fibre (hTwOf : T.TwOf) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀) (D : ℕ) (M : ProfiniteCoefficientModule A P.Δ)
    (hB : 𝒳.HasBoundedCohomology (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D) (hnil : IsTopologicallyNilpotentOn 𝒳.I M) (x : A) (hreg : IsContinuouslyRegular M x)
    (θ : ∀ n, MvPolynomial σ (R n)) (j : ℕ) (y : Ideal (∀ n, MvPolynomial σ (R n)))
    (hZ : ZeroAt y (LinearMap.range ((((𝒳.tw P (filteredQuotientSMul M x)).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all)
      (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U j))) :
    ZeroAt y ((LinearMap.range ((((𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all)
      (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U j)).map
      (Ideal.span {𝒳.al σ x} • ⊤ : Submodule (∀ n, MvPolynomial σ (R n))
        (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U j)).mkQ) := by
  obtain ⟨δ', hδ'⟩ := (hTwOf A Γ 𝒢 σ Y₀ U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hB).2.2 M x θ hnil hreg
    (fun i v hv => Submodule.mem_map_of_mem hv)
  exact SupportVanishingMonotonicity.zeroAt_map_of_square _ _ _ _ (square' 𝒳 P 𝒮 M x θ j _) _ (fun v hv => ((hδ' j).1 v).1 hv) y hZ
end
end LimitMapSquares
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralActionProducts
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

theorem fm_act_one (v : FX P F M) : fm F (M.act 1) v = v := by
  rw [map_one, Module.End.one_eq_id]; unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl

variable {P} in
theorem rep_central (a : σ) (ha : ∀ k ∈ P.K, Commute (P.t a : 𝒢) k) (x : P.Δ) (hx : x ∈ P.rep a) :
    (x : 𝒢)⁻¹ * P.t a ∈ P.K := by
  obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
  have hc := (ha k hk).eq
  rw [e, ← hc, show ((P.t a : 𝒢) * k * k')⁻¹ * P.t a = k'⁻¹ * k⁻¹ by group]
  exact mul_mem (inv_mem hk') (inv_mem hk)

variable {P} in
theorem rep_single (a : σ) (ha : ∀ k ∈ P.K, Commute (P.t a : 𝒢) k) :
    ∃ x₀ : P.Δ, P.rep a = {x₀} ∧ (x₀ : 𝒢)⁻¹ * P.t a ∈ P.K := by
  obtain ⟨x₀, ⟨hx₀, h₀⟩, hu⟩ := P.uniq a 1 (one_mem _)
  refine ⟨x₀, Finset.eq_singleton_iff_unique_mem.2 ⟨hx₀, fun x hx => hu x ⟨hx, ?_⟩⟩, by simpa using h₀⟩
  simpa using rep_central a ha x hx

theorem inducedHecke_apply_of_commute (a : σ) (ha : ∀ k ∈ P.K, Commute (P.t a : 𝒢) k) (f : IndS P F M) (g : 𝒢) :
    (indU P F M a f).1 g = fm F (M.act (P.t a)) (f.1 (g * P.t a)) := by
  obtain ⟨x₀, hr, h₀⟩ := rep_single a ha
  show ∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x)) = _
  rw [hr, Finset.sum_singleton]
  exact (induced_act_eq_of_coset P F M f g x₀ (P.t a) h₀).symm

theorem inducedHecke_inducedHecke_of_mul_eq_one (a b : σ) (ha : ∀ k ∈ P.K, Commute (P.t a : 𝒢) k) (hb : ∀ k ∈ P.K, Commute (P.t b : 𝒢) k)
    (hab : (P.t a : 𝒢) * P.t b = 1) (f : IndS P F M) : indU P F M a (indU P F M b f) = f := by
  have h1 : P.t a * P.t b = 1 := Subtype.ext hab
  refine Subtype.ext (funext fun g => ?_)
  rw [inducedHecke_apply_of_commute P F M a ha, inducedHecke_apply_of_commute P F M b hb, functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul, h1,
    mul_assoc, hab, mul_one, fm_act_one]

theorem prod_one {ι : Type} (a b : ι → σ) (k : ι → ℕ) (s : Finset ι) :
    (∀ i ∈ s, ∀ f, indU P F M (a i) (indU P F M (b i) f) = f) →
    indA P F M (∏ i ∈ s, (MvPolynomial.X (a i) * MvPolynomial.X (b i)) ^ k i) = 1 := by
  induction s using Finset.induction_on with
  | empty => intro _; rw [Finset.prod_empty, map_one]
  | insert i s hi ih =>
    intro h
    rw [Finset.prod_insert hi, map_mul, ih fun j hj => h j (Finset.mem_insert_of_mem hj), mul_one, map_pow, map_mul,
      indA_X, indA_X]
    have : indU P F M (a i) * indU P F M (b i) = 1 := LinearMap.ext fun f => h i (Finset.mem_insert_self i s) f
    rw [this, one_pow]

theorem prod_act {ι : Type} (s : Finset ι) (a b : ι → σ) (k : ι → ℕ)
    (h : ∀ i ∈ s, ∀ f, indU P F M (a i) (indU P F M (b i) f) = f) (x : Ind P F M) :
    (∏ i ∈ s, (MvPolynomial.X (a i) * MvPolynomial.X (b i)) ^ k i : MvPolynomial σ R) • x = x := by
  show indA P F M _ x = x
  rw [prod_one P F M a b k s h]; rfl
end
end CentralActionProducts
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality

set_option maxHeartbeats 1000000 in
theorem intP_holds : Classicality.T.InteriorPrimeAndFibrePoints := by
  intro hTwOf hTowerLongExactSequence hTwLaw hTwDep hTwFin hTowerNakayama hFinM hRegM hRegTw hJord hDichotomyUniform hFibreSupportUniform hNakayamaUniform
    A Γ 𝒢 σ Y₀ O _ _ _ _ _ _ _ _ _ _ _ _ U R _ 𝒳 P 𝒮 D D₀ k h e p M a ϖ v w s Y l g R₀ z _ S Pc Pw _ _ _ _ _ ρ₀ z₂ _ κ
    θ int hB1 hB2 hirr hhk hp he hmax hI hnil hregs hregj hfil hfil2 hpow hR₀ hvan1 hvan2 hg hpz hsz hz₂ hsieg htors hPw hq
  have hϖ : algebraMap O A ϖ ∈ IsLocalRing.maximalIdeal A := hmax _ (by simp)
  have hYm : Y ∈ IsLocalRing.maximalIdeal A := hmax _ (by simp)
  have hlm : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal A := fun x hx => hmax x (by simp [hx])
  have hnilI : IsTopologicallyNilpotentOn 𝒳.I M := SupportVanishingMonotonicity.nilpotent_action_of_le hI M hnil
  have hu1 : IsUnit (1 + Y) := SupportVanishingMonotonicity.isUnit_one_add Y hYm
  let v' : Aˣ := Units.map (algebraMap O A : O →* A) v * hu1.unit
  let w' : Aˣ := Units.map (algebraMap O A : O →* A) w
  have hθ : θ = 𝒳.th a (algebraMap O A ϖ ^ h * (v' : A)) := by
    show 𝒳.th a (algebraMap O A (ϖ ^ h * v) * (1 + Y)) = _
    congr 1
    simp [v', map_mul, map_pow, mul_assoc]
  have hpA : (p : A) = algebraMap O A ϖ ^ e * (w' : A) := by
    rw [← map_natCast (algebraMap O A) p, hp]
    simp [w', map_mul, map_pow]
  have hfin : IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U (D₀ + 1)) := by
    have := (hFinM hTwOf hTowerLongExactSequence hTwLaw hTwFin hTowerNakayama hTwDep A Γ 𝒢 σ Y₀ U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hB1 M a
      (algebraMap O A ϖ) v' w' k h e p l hhk hpA he hϖ hlm hI hnil hfil).1 (D₀ + 1)
    rw [hθ]; exact this
  have hreg : RegAt z (𝒳.al σ s) (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U (D₀ + 1)) := fun x hx =>
    ⟨g ^ 2, fun hg2 => hg (Ideal.IsPrime.mem_of_pow_mem inferInstance 2 hg2),
      hRegM hTwOf hTowerLongExactSequence hTwLaw hFinM hRegTw hJord hTwDep hTwFin hTowerNakayama A Γ 𝒢 σ Y₀ U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hB1 O M a ϖ
        v s Y k h e p D₀ w g R₀ hirr hhk hp he hϖ hu1 hI hnil hregs hfil2 hpow hR₀ hvan1 x hx⟩
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7⟩ := hTwLaw (fun n => MvPolynomial σ (R n)) U
  have hK := ((hTwOf A Γ 𝒢 σ Y₀ U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all 𝒮 D hB2).1 M hnilI).2.2.2.2.2
  have hk1 : (𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).KillsCohomology₂ U (D₀ + 1) g := hK (D₀ + 1) g (hvan2 _ (by omega))
  have hk2 : (𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).KillsCohomology₂ U (D₀ + 1 + 1) g := hK (D₀ + 2) g (hvan2 _ (by omega))
  have hkc : ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).KillsCohomology₂ U (D₀ + 1 + 1) (g * g) :=
    (hL5 (𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M) θ).2.2.2.2.2.2.1 (D₀ + 1) g g hk1 hk2
  have hgg : g * g ∉ z := fun hm => hg ((Ideal.IsPrime.mem_or_mem inferInstance hm).elim id id)
  have hzero : ZeroAt z (((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U (D₀ + 2)) := by
    rw [show D₀ + 2 = D₀ + 1 + 1 from rfl]
    exact fun x =>
    ⟨g * g, hgg, hL4 ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ) (D₀ + 1 + 1) (g * g) hkc x⟩
  have exists_place_above₆ : ∀ (j : ℕ) (y : Ideal (∀ n, MvPolynomial σ (R n))),
      ZeroAt y (LinearMap.range (int (filteredQuotientSMul M (s - (p : A) ^ j)))) →
      ZeroAt y ((LinearMap.range (int M)).map (Ideal.span {𝒳.al σ (s - (p : A) ^ j)} • ⊤ :
        Submodule (∀ n, MvPolynomial σ (R n)) (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U (D₀ + 1))).mkQ) :=
    fun j y hZ => LimitMapSquares.fibre hTwOf 𝒳 P 𝒮 D M hB1 hnilI (s - (p : A) ^ j) (hregj j) θ (D₀ + 1) y hZ
  obtain ⟨N', _, _, im, jm, π, δ, ρ, hji, hδ, hex1, hex2, hsq⟩ := hsieg
  letI : Module (∀ n, MvPolynomial σ (R n)) Pc := Module.compHom Pc ρ₀
  letI : Module (∀ n, MvPolynomial σ (R n)) Pw := Module.compHom Pw ρ₀
  let πT : N' →ₗ[∀ n, MvPolynomial σ (R n)] Pc :=
    { toFun := π, map_add' := π.map_add, map_smul' := fun b x => π.map_smulₛₗ b x }
  let δT : Pc →ₗ[∀ n, MvPolynomial σ (R n)] (((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U (D₀ + 2)) :=
    { toFun := δ, map_add' := δ.map_add, map_smul' := fun b x => hδ b x }
  let ρT : (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U (D₀ + 1)) →ₗ[∀ n, MvPolynomial σ (R n)] Pw :=
    { toFun := ρ, map_add' := ρ.map_add, map_smul' := fun b x => ρ.map_smulₛₗ b x }
  let κT : Pc →ₗ[∀ n, MvPolynomial σ (R n)] Pw :=
    { toFun := κ, map_add' := κ.map_add, map_smul' := fun b x => κ.map_smul (ρ₀ b) x }
  have hnz : ¬ ZeroAt z (LinearMap.range κT) :=
    SupportVanishingMonotonicity.not_zeroAt_range ρ₀ (fun _ _ => rfl) κ κT (fun _ => rfl) z z₂ hz₂ hPw hq
  have htors' : TorsAt z (𝒳.al σ s) Pc := fun x => htors x
  have hr1 : LinearMap.range im = LinearMap.ker πT := (LinearMap.exact_iff.1 hex1).symm
  have hr2 : LinearMap.range πT = LinearMap.ker δT := (LinearMap.exact_iff.1 hex2).symm
  obtain ⟨𝔮, h𝔮, h𝔮z, hs𝔮, hnz𝔮⟩ := hDichotomyUniform A (∀ n, MvPolynomial σ (R n)) (𝒳.al σ) p z hpz (𝒳.al σ s) _ N' _ Pc Pw _
    im jm πT δT ρT κT hsz hfin hr1 hr2 hsq hzero hreg htors' hnz
  have hji' : jm ∘ₗ im = int M := LinearMap.ext hji
  rw [hji'] at hnz𝔮
  refine ⟨hfin, 𝔮, h𝔮, h𝔮z, hs𝔮, hnz𝔮, ?_⟩
  have hpm : (p : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [hpA]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖ e he)
  have hunit : ∀ k > 0, IsUnit ((p : ∀ n, MvPolynomial σ (R n)) ^ k - 1) := fun k hk => by
    have := (SupportVanishingMonotonicity.isUnit_pow_sub_one (p : A) hpm k hk).map (𝒳.al σ)
    rwa [map_sub, map_pow, map_natCast, map_one] at this
  have hF := hFibreSupportUniform A (∀ n, MvPolynomial σ (R n)) (𝒳.al σ) p z hpz (𝒳.al σ s)
    (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone θ).L U (D₀ + 1)) (LinearMap.range (int M)) hfin hunit
  filter_upwards [hF] with j hj
  intro y hy h𝔮y hpy hsy hZ
  have hal : 𝒳.al σ (s - (p : A) ^ j) = 𝒳.al σ s - (p : ∀ n, MvPolynomial σ (R n)) ^ j := by
    rw [map_sub, map_pow, map_natCast]
  rw [hal] at hsy
  refine hj y hy hpy hsy (fun hZy => hnz𝔮 (SupportVanishingMonotonicity.zeroAt_mono h𝔮y _ hZy)) ?_
  rw [← hal]
  exact exists_place_above₆ j y hZ

end Classicality

end
end
