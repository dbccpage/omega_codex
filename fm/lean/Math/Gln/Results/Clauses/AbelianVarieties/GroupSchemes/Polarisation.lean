import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.Frobenius
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.LineBundleAlgebraicExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsomorphismOfFramePairs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.TensorPowerSectionSmul
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicationDegreeInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FinitePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

namespace FiniteExtensionDescent

theorem exists_stage {K T L : Type} [CommRing K] [CommRing T] [CommRing L] (a : K →+* T) (v : T →+* L) (f : K →+* L) (h : v.comp a = f) {X : Scheme.{0}} (x : X ⟶ Spec (.of K)) :
    ∃ q : pullback x (Spec.map (CommRingCat.ofHom f)) ⟶ pullback x (Spec.map (CommRingCat.ofHom a)),
      q ≫ pullback.fst _ _ = pullback.fst _ _ ∧ q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom v) := by
  refine ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom v)) ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  exact pullback.condition

theorem twist_stage {K T L : Type} [CommRing K] [CommRing T] [CommRing L] (a : K →+* T) (v : T →+* L) (τ : L →+* L) (h : τ.comp v = v) {X Y : Scheme.{0}} {x : X ⟶ Spec (.of K)}
    (c : Y ⟶ pullback x (Spec.map (CommRingCat.ofHom a))) (pr : Y ⟶ X) (b : Y ⟶ Spec (.of L)) (s : Y ⟶ Y) (h1 : c ≫ pullback.fst _ _ = pr)
    (h2 : c ≫ pullback.snd _ _ = b ≫ Spec.map (CommRingCat.ofHom v)) (h3 : s ≫ pr = pr) (h4 : s ≫ b = b ≫ Spec.map (CommRingCat.ofHom τ)) : s ≫ c = c := by
  apply pullback.hom_ext
  · rw [Category.assoc, h1, h3]
  · rw [Category.assoc, h2, ← Category.assoc, h4, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem exists_fixing (K : Type) [Field K] [PerfectField K] (T : Subalgebra K (AlgebraicClosure K)) (hT : T.FG) :
    ∃ H : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), H.Normal ∧ H.FiniteIndex ∧ ∀ σ ∈ H, ∀ x ∈ T, σ x = x := by
  obtain ⟨S, rfl⟩ := hT
  have : IsGalois K (AlgebraicClosure K) := {}
  have : FiniteDimensional K (IntermediateField.adjoin K (S : Set (AlgebraicClosure K))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : (IntermediateField.adjoin K (S : Set (AlgebraicClosure K))).fixingSubgroup.FiniteIndex :=
    ⟨by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  refine ⟨(IntermediateField.adjoin K (S : Set (AlgebraicClosure K))).fixingSubgroup.normalCore, inferInstance, inferInstance, fun σ hσ x hx => ?_⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.normalCore_le _ hσ) x (IntermediateField.algebra_adjoin_le_adjoin K _ hx)

theorem pow_card_pow_finrank (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F] [FiniteDimensional k F] (x : F) : x ^ Nat.card k ^ Module.finrank k F = x := by
  have : Finite F := Module.finite_of_finite k
  let _ := Fintype.ofFinite F
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card, FiniteField.pow_card]

def compIso {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h) (M : Z.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback h).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr e).app M

def cancelIso {X Y : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 X) (M : X.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅ M :=
  compIso f g _ e M ≪≫ (Scheme.Modules.pullbackId X).app M

theorem hom_ext_affine {X Y : Scheme.{0}} (f g : X ⟶ Y) (h : ∀ (U : X.Opens) (y : Spec (.of Γ(X, U)) ⟶ X), y ≫ f = y ≫ g) : f = g := by
  refine Scheme.hom_ext_of_forall f g fun x => ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨U, hx, ?_⟩
  rw [← cancel_epi (IsAffineOpen.isoSpec hU).inv, ← Category.assoc, ← Category.assoc]
  exact h U _

theorem map_refl {X : Scheme.{0}} {M : X.Modules} {W : X.Opens} (s : Γ(M, W)) : M.presheaf.map (homOfLE (le_refl W)).op s = s := by
  simp

theorem inv_comp_inv {C : Type*} [Category C] [CartesianMonoidalCategory C] (X : C) [GrpObj X] : (𝟙 X)⁻¹ ≫ (𝟙 X)⁻¹ = 𝟙 X := by
  rw [GrpObj.comp_inv, Category.comp_id, inv_inv]

theorem exists_ringHom {R S : Type} [CommRing R] [CommRing S] (y : Spec (.of R) ⟶ Spec (.of S)) : ∃ g : S →+* R, Spec.map (CommRingCat.ofHom g) = y :=
  ⟨(Spec.preimage y).hom, Spec.map_preimage y⟩

theorem exists_card (k : Type) [Field k] [Finite k] : ∃ p n : ℕ, p.Prime ∧ (p : k) = 0 ∧ Nat.card k = p ^ n := by
  let _ := Fintype.ofFinite k
  obtain ⟨p, _, n, hp, h⟩ := FiniteField.card' k
  exact ⟨p, n, hp, CharP.cast_eq_zero k p, by rw [Nat.card_eq_fintype_card, h]⟩

theorem pow_card_pow (k : Type) [Field k] [Finite k] (r : ℕ) (x : k) : x ^ Nat.card k ^ r = x := by
  let _ := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

end FiniteExtensionDescent
open FiniteExtensionDescent

theorem morphismStabiliserFiniteIndex_holds : MorphismStabiliserFiniteIndex := by
  intro K _ _ A B A' B' pr qr hA hB φ
  have := B.smooth
  have hg : (hA.isPullback.isoPullback.inv ≫ φ.left ≫ hB.isPullback.isoPullback.hom) ≫ pullback.snd _ _ = pullback.snd _ _ := by
    rw [Category.assoc, Category.assoc, hB.isPullback.isoPullback_hom_snd, Over.w φ, hA.isPullback.isoPullback_inv_snd]
  obtain ⟨T, hT, -, g₀, -, h⟩ := exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation A.X.hom B.X.hom _ hg ∅
  obtain ⟨H, h1, h2, h3⟩ := exists_fixing K T hT
  refine ⟨H, h1, h2, fun σ hσ s hs hs' => ?_⟩
  have hv : T.val.toRingHom.comp (algebraMap K T) = algebraMap K (AlgebraicClosure K) := RingHom.ext fun _ => rfl
  obtain ⟨q₁, a1, a2⟩ := exists_stage _ _ _ hv A.X.hom
  obtain ⟨q₂, b1, b2⟩ := exists_stage _ _ _ hv B.X.hom
  have key : φ.left ≫ qr = (hA.isPullback.isoPullback.hom ≫ q₁) ≫ g₀ ≫ pullback.fst _ _ := by
    rw [Category.assoc, ← Category.assoc q₁, h q₁ q₂ a1 a2 b1 b2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, b1, IsPullback.isoPullback_hom_fst]
  have hc : s ≫ hA.isPullback.isoPullback.hom ≫ q₁ = hA.isPullback.isoPullback.hom ≫ q₁ :=
    twist_stage _ T.val.toRingHom (σ : AlgebraicClosure K →+* AlgebraicClosure K) (RingHom.ext fun x => h3 σ hσ x.1 x.2) _ pr A'.X.hom s
      (by rw [Category.assoc, a1, IsPullback.isoPullback_hom_fst]) (by rw [Category.assoc, a2, ← Category.assoc, IsPullback.isoPullback_hom_snd]) hs hs'
  rw [key, ← Category.assoc, hc]

theorem ample_fixed : St_ample_fixed := by
  intro k _ _ A₀ B pr 𝓛 hB h𝓛
  obtain ⟨F, hF, 𝓛F, -, h⟩ := Scheme.Modules.exists_intermediateField_isInvertible_nonempty_pullback_iso_of_isAlgebraic k (AlgebraicClosure k) A₀.X.hom
    ((Scheme.Modules.pullback hB.isPullback.isoPullback.inv).obj 𝓛) (h𝓛.1.pullback _)
  refine ⟨Module.finrank k F, Module.finrank_pos, fun τ s hτ hs hs' => ?_⟩
  obtain ⟨q, a1, a2⟩ := exists_stage (algebraMap k F) (algebraMap F (AlgebraicClosure k)) (algebraMap k (AlgebraicClosure k)) (RingHom.ext fun _ => rfl) A₀.X.hom
  obtain ⟨e⟩ := h q a1 a2
  have hv : τ.comp (algebraMap F (AlgebraicClosure k)) = algebraMap F (AlgebraicClosure k) := RingHom.ext fun x => by
    rw [RingHom.comp_apply, hτ, ← map_pow, pow_card_pow_finrank k F x]
  have hc : s ≫ hB.isPullback.isoPullback.hom ≫ q = hB.isPullback.isoPullback.hom ≫ q :=
    twist_stage _ _ τ hv _ pr B.X.hom s
      (by rw [Category.assoc, a1, IsPullback.isoPullback_hom_fst]) (by rw [Category.assoc, a2, ← Category.assoc, IsPullback.isoPullback_hom_snd]) hs hs'
  let j : (Scheme.Modules.pullback (hB.isPullback.isoPullback.hom ≫ q)).obj 𝓛F ≅ 𝓛 :=
    (compIso _ q _ rfl 𝓛F).symm ≪≫ (Scheme.Modules.pullback hB.isPullback.isoPullback.hom).mapIso e ≪≫ cancelIso _ _ (Iso.hom_inv_id _) 𝓛
  exact ⟨(Scheme.Modules.pullback s).mapIso j.symm ≪≫ compIso s _ _ hc 𝓛F ≪≫ j⟩

theorem frobenius_pull : St_frobenius_pull := by
  intro X p r Φ 𝓛 hp hX h𝓛 hΦ
  obtain rfl : Φ = X.frobenius p r hp hX := hom_ext_affine _ _ fun U y => by
    have hU := Scheme.natCast_eq_zero_sections hX U
    rw [hΦ _ (powCharRingHom _ p r hp hU) (fun _ => rfl) y, ← Scheme.frobenius_Spec p r hp hU, Scheme.frobenius_comp y p r hp _ hX]
  let pb : ∀ W : X.Opens, Γ(𝓛, W) → Γ((Scheme.Modules.pullback (X.frobenius p r hp hX)).obj 𝓛, W) := fun W s => Scheme.Modules.pullbackLocalSection (X.frobenius p r hp hX) s
  refine (Scheme.Modules.exists_iso_app_eq_of_isFrameOn_of_eq_smul (P := (Scheme.Modules.pullback (X.frobenius p r hp hX)).obj 𝓛) (Q := 𝓛.tensorPow (p ^ r))
    (fun W => {pq | ∃ s : Γ(𝓛, W), Scheme.Modules.IsFrameOn s W ∧ pq = (pb W s, Scheme.Modules.tensorPowSection s (p ^ r))}) ?_ ?_ ?_ ?_).elim fun e _ => ⟨e⟩
  · rintro W _ ⟨s, hs, rfl⟩
    exact ⟨hs.pullbackLocalSection (X.frobenius p r hp hX), hs.tensorPowSection _⟩
  · intro x
    obtain ⟨U, s, hx, hs⟩ := h𝓛.exists_isFrameOn x
    exact ⟨U, hx, _, s, hs, rfl⟩
  · rintro W W' h _ ⟨s, hs, rfl⟩
    exact ⟨𝓛.presheaf.map (homOfLE h).op s, (hs.map (homOfLE h)).mono h,
      Prod.ext (Scheme.Modules.map_homOfLE_pullbackLocalSection (X.frobenius p r hp hX) h s) (Scheme.Modules.map_tensorPowSection (homOfLE h) s _)⟩
  · rintro W _ _ ⟨s, hs, rfl⟩ ⟨s', -, rfl⟩
    obtain ⟨u, hu⟩ := (hs.bijective (le_refl W) (le_refl W)).2 s'
    obtain rfl : u • s = s' := (congrArg (u • ·) (map_refl s)).symm.trans hu
    exact ⟨u ^ p ^ r, Scheme.Modules.pullbackLocalSection_smul (X.frobenius p r hp hX) u s, Scheme.Modules.tensorPowSection_smul u s _⟩

theorem FiniteExtensionDescent.exists_symmetric {k : Type} [Field k] [IsAlgClosed k] (B : AbelianVariety k) : ∃ 𝓛 : B.X.left.Modules, Ample B 𝓛 ∧ Symmetric' B 𝓛 := by
  obtain ⟨𝓛, h1, h2⟩ := AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections k B.X.hom (to_bundle.1 k B).1
  have hi : ((𝟙 B.X)⁻¹ : B.X ⟶ B.X).left ≫ ((𝟙 B.X)⁻¹ : B.X ⟶ B.X).left = 𝟙 _ := congrArg (fun z : B.X ⟶ B.X => z.left) (inv_comp_inv B.X)
  have : IsIso ((𝟙 B.X)⁻¹ : B.X ⟶ B.X).left := ⟨_, hi, hi⟩
  have h3 := h2.pullback_of_isFinite ((𝟙 B.X)⁻¹ : B.X ⟶ B.X).left
  rw [Over.w] at h3
  exact ⟨𝓛 ⊗ pull (𝟙 B.X)⁻¹ 𝓛, ⟨h1.tensor (h1.pullback _), h2.tensor h3⟩,
    ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ whiskerLeftIso _ (cancelIso _ _ hi 𝓛) ≪≫ β_ _ _⟩⟩

theorem polarised (h₁ : St_frobenius_pull) (h₂ : St_ample_fixed) : St_polarised := by
  intro k _ _ A₀ B pr hB
  obtain ⟨𝓛, ha, hs⟩ := exists_symmetric B
  obtain ⟨r, hr, h⟩ := h₂ k A₀ B pr 𝓛 hB ha
  refine ⟨r, 𝓛, hr, ha, hs, fun π₀ ϖ hπ hϖ => ?_⟩
  obtain ⟨p, n, hp, hk, hn⟩ := exists_card k
  have hQ : Nat.card k ^ r = p ^ (n * r) := by rw [hn, pow_mul]
  have hL : (p : AlgebraicClosure k) = 0 := by rw [← map_natCast (algebraMap k (AlgebraicClosure k)) p, hk, map_zero]
  have hX : (p : Γ(B.X.left, ⊤)) = 0 := by rw [← map_natCast B.X.hom.appTop.hom p]; exact (congrArg _ (Scheme.natCast_eq_zero_ΓSpec hL)).trans (map_zero _)
  obtain ⟨τ, hτ⟩ : ∃ τ : AlgebraicClosure k →+* AlgebraicClosure k, ∀ x, τ x = x ^ Nat.card k ^ r := ⟨powCharRingHom _ p (n * r) hp hL, fun x => by rw [hQ]; rfl⟩
  have hv : τ.comp (algebraMap k (AlgebraicClosure k)) = algebraMap k (AlgebraicClosure k) := RingHom.ext fun x => by
    rw [RingHom.comp_apply, hτ, ← map_pow, pow_card_pow k r x]
  obtain ⟨s, s1, s2⟩ : ∃ s : B.X.left ⟶ B.X.left, s ≫ pr = pr ∧ s ≫ B.X.hom = B.X.hom ≫ Spec.map (CommRingCat.ofHom τ) :=
    ⟨hB.isPullback.lift pr (B.X.hom ≫ Spec.map (CommRingCat.ofHom τ)) (by rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hv]; exact hB.isPullback.w),
      hB.isPullback.lift_fst _ _ _, hB.isPullback.lift_snd _ _ _⟩
  obtain ⟨e⟩ := h τ s hτ s1 s2
  obtain ⟨e'⟩ := h₁ B.X.left p (n * r) (ϖ.left ≫ s) 𝓛 hp hX ha.1 fun R _ τ' hτ' y => by
    rw [← hQ] at hτ'
    apply hB.isPullback.hom_ext
    · obtain ⟨f, hf⟩ := exists_ringHom ((y ≫ pr) ≫ A₀.X.hom)
      have h4 : (y ≫ pr) ≫ π₀.left = Spec.map (CommRingCat.ofHom τ') ≫ y ≫ pr := hπ.2 R f τ' hτ' (Over.homMk (y ≫ pr) hf.symm)
      rw [Category.assoc, Category.assoc, s1, hϖ, ← Category.assoc, h4, Category.assoc]
    · obtain ⟨g, hg⟩ := exists_ringHom (y ≫ B.X.hom)
      have h4 : g.comp τ = τ'.comp g := RingHom.ext fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, hτ, hτ', map_pow]
      rw [Category.assoc, Category.assoc, s2, ← Category.assoc ϖ.left, Over.w ϖ, ← Category.assoc, Category.assoc _ y, ← hg, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h4]
  rw [hQ]
  exact ⟨(Scheme.Modules.pullback ϖ.left).mapIso e.symm ≪≫ compIso _ s _ rfl 𝓛 ≪≫ e'⟩

end MainClauses.AbelianCuspForms
