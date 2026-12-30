import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj TensorProduct

namespace HomomorphismGaloisDescent

section algebra
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem artin {I : Type} (b : I → L) (hb : LinearIndependent K b) (s : Finset I) (c : I → L)
    (h : ∀ σ : L ≃ₐ[K] L, ∑ i ∈ s, c i * σ (b i) = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  have h1 : LinearIndependent (FixedPoints.subfield (L ≃ₐ[K] L) L) b := by
    rw [linearIndependent_iff']
    intro t g hg i hi
    have : ∀ i, ∃ a : K, algebraMap K L a = g i := fun i =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (g i : L)).2 fun σ => (g i).2 σ
    choose a ha using this
    have h0 := linearIndependent_iff'.1 hb t a (by
      rw [← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ha]
      rfl) i hi
    apply Subtype.ext
    rw [← ha, h0, map_zero]
    rfl
  have h2 : LinearIndepOn (FixedPoints.subfield (L ≃ₐ[K] L) L) id ((s.image b : Finset L) : Set L) :=
    h1.linearIndepOn_id.mono (by
      rw [Finset.coe_image]
      exact Set.image_subset_range _ _)
  have h3 := FixedPoints.linearIndependent_smul_of_linearIndependent (L ≃ₐ[K] L) L h2
  rw [Finset.coe_image] at h3
  have h4 := h3.comp_of_image hb.injective.injOn
  refine linearIndepOn_finset_iff.1 h4 c ?_
  funext σ
  rw [Finset.sum_apply]
  exact h σ

abbrev graph {M : Type} [CommRing M] [Algebra K M] (j : L →ₐ[K] M) (σ : L ≃ₐ[K] L) : M ⊗[K] L →ₐ[K] M :=
  Algebra.TensorProduct.lift (AlgHom.id K M) (j.comp (σ : L →ₐ[K] L)) (fun _ _ => .all _ _)

theorem eq_zero_of_graphs {M : Type} [CommRing M] [Algebra K M] (j : L →ₐ[K] M) (w : M ⊗[K] L) (h : ∀ σ, graph j σ w = 0) : w = 0 := by
  let : Algebra L M := j.toRingHom.toAlgebra
  let b := Module.Basis.ofVectorSpace K L
  obtain ⟨m, rfl⟩ := TensorProduct.eq_repr_basis_right b w
  have hm : ∀ i ∈ m.support, m i = 0 := fun i hi => by
    rw [← Module.forall_dual_apply_eq_zero_iff L]
    intro l
    refine artin b b.linearIndependent m.support (fun i => l (m i)) (fun σ => ?_) i hi
    have := congrArg l (h σ)
    rw [map_zero, Finsupp.sum, map_sum, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm]
    rfl
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by rw [hm i hi, zero_tmul]
end algebra

instance isGalois (K : Type) [Field K] [PerfectField K] : IsGalois K (AlgebraicClosure K) := {}

theorem ext_of_family {N M : Type} [CommRing N] [CommRing M] {J : Type} (c : J → (N →+* M)) (hc₀ : ∀ w, (∀ i, c i w = 0) → w = 0)
    {Y S : Scheme.{0}} (p : Y ⟶ S) [IsSeparated p] (f g : Spec (.of N) ⟶ Y) (hp : f ≫ p = g ≫ p)
    (h : ∀ i, Spec.map (CommRingCat.ofHom (c i)) ≫ f = Spec.map (CommRingCat.ofHom (c i)) ≫ g) : f = g := by
  let f' : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk f rfl
  let g' : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk g hp.symm
  have : IsSeparated (Over.mk p).hom := ‹_›
  have hc : IsClosedImmersion (equalizer.ι f' g').left := inferInstance
  obtain ⟨I, e, he⟩ := (IsClosedImmersion.Spec_iff (R := .of N) (f := (equalizer.ι f' g').left)).1 hc
  have hI : I = ⊥ := by
    refine eq_bot_iff.2 fun w hw => hc₀ w fun i => ?_
    let t : Over.mk (Spec.map (CommRingCat.ofHom (c i)) ≫ f ≫ p) ⟶ Over.mk (f ≫ p) := Over.homMk (Spec.map (CommRingCat.ofHom (c i))) rfl
    have ht : t ≫ f' = t ≫ g' := Over.OverMorphism.ext (h i)
    have h1 : (equalizer.lift t ht).left ≫ (equalizer.ι f' g').left = Spec.map (CommRingCat.ofHom (c i)) := congrArg CommaMorphism.left (equalizer.lift_ι t ht)
    rw [he] at h1
    obtain ⟨k, hk⟩ := Spec.map_surjective (R := .of (N ⧸ I)) (S := .of M) ((equalizer.lift t ht).left ≫ e.hom)
    have h2 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ k) = Spec.map (CommRingCat.ofHom (c i)) := by
      rw [Spec.map_comp, hk]
      exact (Category.assoc _ _ _).trans h1
    have h3 := congrArg (fun u => u.hom w) (Spec.map_injective h2)
    change k.hom (Ideal.Quotient.mk I w) = c i w at h3
    rw [← h3, Ideal.Quotient.eq_zero_iff_mem.2 hw, map_zero]
  subst hI
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal N))) := (RingEquiv.quotientBot N).symm.toCommRingCatIso.isIso_hom
  have hi : IsIso (equalizer.ι f' g').left := by
    rw [he]
    infer_instance
  rw [← cancel_epi (equalizer.ι f' g').left]
  exact congrArg CommaMorphism.left (equalizer.condition f' g')

section descent
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] {X X' Y : Scheme.{0}} {a : X ⟶ Spec (.of K)} {a' : X' ⟶ Spec (.of L)} {pr : X' ⟶ X}

theorem cocycle_affine (H : IsPullback pr a' a (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (p : Y ⟶ Spec (.of K)) [IsSeparated p] (h : X' ⟶ Y) (hp : h ≫ p = pr ≫ a)
    (hσ : ∀ (σ : L ≃ₐ[K] L) (s : X' ⟶ X'), s ≫ pr = pr → s ≫ a' = a' ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L)) → s ≫ h = h)
    (M : Type) [CommRing M] (g₁ g₂ : Spec (.of M) ⟶ X') (hg : g₁ ≫ pr = g₂ ≫ pr) : g₁ ≫ h = g₂ ≫ h := by
  obtain ⟨j₁, hj₁⟩ := Spec.map_surjective (g₁ ≫ a')
  obtain ⟨j₂, hj₂⟩ := Spec.map_surjective (g₂ ≫ a')
  have hj : CommRingCat.ofHom (algebraMap K L) ≫ j₁ = CommRingCat.ofHom (algebraMap K L) ≫ j₂ := Spec.map_injective <| by
    rw [Spec.map_comp, Spec.map_comp, hj₁, hj₂, Category.assoc, Category.assoc, ← H.w, reassoc_of% hg]
  let : Algebra K M := (j₁.hom.comp (algebraMap K L)).toAlgebra
  let J₁ : L →ₐ[K] M := ⟨j₁.hom, fun _ => rfl⟩
  let J₂ : L →ₐ[K] M := ⟨j₂.hom, fun x => (congrArg (fun u => u.hom x) hj).symm⟩
  let inl : Spec (.of (M ⊗[K] L)) ⟶ Spec (.of M) := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[K] L))
  let inr : Spec (.of (M ⊗[K] L)) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : L →ₐ[K] M ⊗[K] L).toRingHom)
  have hw : (inl ≫ g₁ ≫ pr) ≫ a = inr ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [Category.assoc, Category.assoc, H.w, ← Category.assoc g₁, ← hj₁, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := K) (A := M) (B := L)) x
  have key : ∀ (J : L →ₐ[K] M) (g : Spec (.of M) ⟶ X'), g ≫ pr = g₁ ≫ pr → g ≫ a' = Spec.map (CommRingCat.ofHom J.toRingHom) →
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (AlgHom.id K M) J (fun _ _ => .all _ _)).toRingHom) ≫ inl = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (AlgHom.id K M) J (fun _ _ => .all _ _)).toRingHom) ≫ H.lift _ _ hw = g := fun J g e₁ e₂ => by
    have e : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (AlgHom.id K M) J (fun _ _ => .all _ _)).toRingHom) ≫ inl = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext x
      simp
    refine ⟨e, H.hom_ext ?_ ?_⟩
    · rw [Category.assoc, H.lift_fst, reassoc_of% e, e₁]
    · rw [Category.assoc, H.lift_snd, e₂, ← Spec.map_comp]
      congr 1
      ext x
      simp
  have main : inl ≫ g₁ ≫ h = H.lift _ _ hw ≫ h := by
    refine ext_of_family (fun σ : L ≃ₐ[K] L => (graph J₁ σ).toRingHom) (fun w hw => eq_zero_of_graphs J₁ w hw) p _ _ ?_ fun σ => ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, hp, H.lift_fst_assoc, Category.assoc, Category.assoc]
    · have hs : pr ≫ a = (a' ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L))) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
        rw [Category.assoc, ← Spec.map_comp, H.w]
        congr 2
        ext x
        exact (σ.commutes x).symm
      obtain ⟨e₁, e₂⟩ := key (J₁.comp (σ : L →ₐ[K] L)) (g₁ ≫ H.lift _ _ hs) (by rw [Category.assoc, H.lift_fst]) (by
        rw [Category.assoc, H.lift_snd, ← Category.assoc, ← hj₁, ← Spec.map_comp]
        rfl)
      rw [reassoc_of% e₁, reassoc_of% e₂, hσ σ _ (H.lift_fst _ _ _) (H.lift_snd _ _ _)]
  obtain ⟨e₁, e₂⟩ := key J₂ g₂ hg.symm hj₂.symm
  rw [← e₂, Category.assoc, ← main, reassoc_of% e₁]

theorem descend (H : IsPullback pr a' a (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (p : Y ⟶ Spec (.of K)) [IsSeparated p] (h : X' ⟶ Y) (hp : h ≫ p = pr ≫ a)
    (hσ : ∀ (σ : L ≃ₐ[K] L) (s : X' ⟶ X'), s ≫ pr = pr → s ≫ a' = a' ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L)) → s ≫ h = h) :
    ∃ φ : X ⟶ Y, pr ≫ φ = h ∧ φ ≫ p = a := by
  have : Flat pr := MorphismProperty.of_isPullback (P := @Flat) H.flip inferInstance
  have : Surjective pr := MorphismProperty.of_isPullback (P := @Surjective) H.flip inferInstance
  have : QuasiCompact pr := MorphismProperty.of_isPullback (P := @QuasiCompact) H.flip inferInstance
  have : Epi pr := Flat.epi_of_flat_of_surjective pr
  have hc : ∀ {Z : Scheme.{0}} (g₁ g₂ : Z ⟶ X'), g₁ ≫ pr = g₂ ≫ pr → g₁ ≫ h = g₂ ≫ h := fun {Z} g₁ g₂ hg =>
    Z.affineOpenCover.openCover.hom_ext _ _ fun i => by
      have := cocycle_affine H p h hp hσ (Z.affineOpenCover.X i) (Z.affineOpenCover.f i ≫ g₁) (Z.affineOpenCover.f i ≫ g₂) 
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans (Category.assoc _ _ _).symm))
      exact ((Category.assoc _ _ _).symm.trans this).trans (Category.assoc _ _ _)
  refine ⟨EffectiveEpi.desc pr h hc, EffectiveEpi.fac _ _ _, ?_⟩
  rw [← cancel_epi pr, EffectiveEpi.fac_assoc, hp]
end descent
end HomomorphismGaloisDescent

theorem graphs_inject : St_graphs_inject := fun _ _ _ _ _ _ w h => HomomorphismGaloisDescent.eq_zero_of_graphs _ w h

theorem descend_hom : St_descend_hom := by
  intro K _ _ A B A' B' pr qr hA hB φ' hφ' hσ
  obtain ⟨φ₀, h₁, h₂⟩ := HomomorphismGaloisDescent.descend hA.isPullback B.X.hom (φ'.left ≫ qr)
    (by rw [Category.assoc, hB.isPullback.w, Over.w_assoc, hA.isPullback.w]) (fun σ s => hσ σ s)
  let φ : A.X ⟶ B.X := Over.homMk φ₀ h₂
  refine ⟨φ, isMonHom_of_mul φ fun T x y => Over.OverMorphism.ext ?_, h₁.symm⟩
  let T' : Over (Spec (.of (AlgebraicClosure K))) := Over.mk (pullback.snd T.hom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
  let u : T'.left ⟶ T.left := pullback.fst _ _
  have hu : u ≫ T.hom = T'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := pullback.condition
  have : Flat u := inferInstanceAs (Flat (pullback.fst _ _))
  have : Surjective u := inferInstanceAs (Surjective (pullback.fst _ _))
  have : Epi u := Flat.epi_of_flat_of_surjective u
  obtain ⟨x', hx⟩ := hA.exists_up T' (u ≫ x.left) (by rw [Category.assoc, Over.w, hu])
  obtain ⟨y', hy⟩ := hA.exists_up T' (u ≫ y.left) (by rw [Category.assoc, Over.w, hu])
  have e : ∀ (z : T ⟶ A.X) (z' : T' ⟶ A'.X), u ≫ z.left = z'.left ≫ pr → u ≫ (z ≫ φ).left = (z' ≫ φ').left ≫ qr := fun z z' hz => by
    change u ≫ z.left ≫ φ₀ = (z'.left ≫ φ'.left) ≫ qr
    rw [reassoc_of% hz, h₁, Category.assoc]
  rw [← cancel_epi u, e _ _ (hA.mul_left T' T u hu x' y' x y hx.symm hy.symm),
    hB.mul_left T' T u hu _ _ _ _ (e x x' hx.symm) (e y y' hy.symm), MonObj.mul_comp]

end MainClauses.AbelianCuspForms
