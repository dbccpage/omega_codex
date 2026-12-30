import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixIsogeny
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ForgetLevel
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.Specialisation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.GL4Generation
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
namespace GenericFibrePointData
section
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}

theorem isUnit_discriminant_of_injective (hs₀ : Function.Injective s₀) {Ω : Type} [Field Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) :
    IsUnit ((σ.comp s₀) D.dis) :=
  isUnit_iff_ne_zero.mpr fun h => IwahoriModel.SG.HeckeLevelMaps.discriminant_ne_zero₂ D ((hσ.comp hs₀) (by simpa using h))

theorem pt_data (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (S : Sh i s₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm σ) :
    ∃ (u : NaiveModuliObject i Ω) (p : InfiniteLevelPoint D (σ.comp s₀)), S.pt σ u = x ≫ S.c ∧ IsImageAtLevel i p u := by
  obtain ⟨u, hu⟩ := S.pt_surj σ (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have had : u.Adm (σ.comp s₀) := (S.adm σ u hσ).1 ⟨x, hu.symm⟩
  obtain ⟨p, hp⟩ := ((lc k D Ω (σ.comp s₀) i (isUnit_discriminant_of_injective hs₀ hσ)).1 u).1 had
  exact ⟨u, p, hu, hp⟩

theorem det_left {T V W : Type} [CommRing T] [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W] {n : ℕ}
    (F : V →ₗ[T] W) {b b' : Fin n → V} (c : Module.Basis (Fin n) T W) {M N N' : Matrix (Fin n) (Fin n) T}
    (hM : ∀ j, b j = ∑ l, M j l • b' l) (hN : ∀ j, F (b j) = ∑ l, N l j • c l)
    (hN' : ∀ j, F (b' j) = ∑ l, N' l j • c l) : N.det = M.det * N'.det := by
  have e : N.transpose = M * N'.transpose := _root_.UnitaryShimuraModels.Om.mat_eq c.linearIndependent fun j => by
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    rw [← hN, hM j, map_sum]
    simp only [map_smul, hN', Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h := congrArg Matrix.det e
  rwa [Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose] at h

theorem det_right {T V W : Type} [CommRing T] [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W] {n : ℕ}
    (F : V →ₗ[T] W) {b : Fin n → V} {c c' : Fin n → W} (hc' : LinearIndependent T c')
    {M N N' : Matrix (Fin n) (Fin n) T} (hM : ∀ j, c j = ∑ l, M j l • c' l) (hN : ∀ j, F (b j) = ∑ l, N l j • c l)
    (hN' : ∀ j, F (b j) = ∑ l, N' l j • c' l) : N'.det = N.det * M.det := by
  have e : N'.transpose = N.transpose * M := _root_.UnitaryShimuraModels.Om.mat_eq hc' fun j => by
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    rw [← hN', hN j]
    simp only [hM, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h := congrArg Matrix.det e
  rwa [Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose] at h

end
section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T]

theorem linear_inverse_of_isIso {g : ℕ} {X Y : AbS T g} {O : Type} [Ring O] {a : O →+* End X} {b : O →+* End Y} {θ : Hom X Y}
    {ι : Hom Y X} [IsIso (Hom.m θ)] (hι : Hom.m ι = inv (Hom.m θ)) (h : IsOrderLinearHom a b θ) : IsOrderLinearHom b a ι := fun c => by
  have e := congrArg Hom.m (h c)
  simp only [Hom.comp_m] at e
  apply Hom.ext'
  simp only [Hom.comp_m, hι]
  rw [← cancel_mono (Hom.m θ), Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, e,
    IsIso.inv_hom_id_assoc]

theorem isLevelImageBy_comp_inv {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {q : InfiniteLevelPoint D s} {u v : NaiveModuliObject i Ω} {θ : Hom u.X v.X}
    {ϑ : Hom q.X v.X} {ι : Hom v.X u.X} (h : (IsIso (Hom.m θ) ∧ IsOrderLinearHom u.ι v.ι θ ∧ LocallyIsomorphicOnBase u.X (pb (Hom.m θ) v.u.pol) u.u.pol ∧
      (∀ j, (u.u.P j).1 ≫ Hom.m θ = (v.u.P j).1) ∧ ∀ s, (u.Q s).1 ≫ Hom.m θ = (v.Q s).1)) [IsIso (Hom.m θ)] (hι : Hom.m ι = inv (Hom.m θ))
    (a : IsLevelImageBy i q v ϑ) : IsLevelImageBy i q u (Hom.comp ι ϑ) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  have c1 := (_root_.UnitaryShimuraModels.Cl.locIso_iff u.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).1 h2
  have c2 := (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible)
    (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).1 a2
  refine ⟨by rw [Hom.comp_m, hι]; infer_instance, _root_.UnitaryShimuraModels.HeckeRelationCalculus.oLinear_comp a1 (linear_inverse_of_isIso hι h1),
    (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).2 ?_,
    fun j => ?_, fun r => ?_⟩
  · have c3 := _root_.UnitaryShimuraModels.Cl.picPullback_mem_loc_of_mem_loc q.X.f (Hom.m ϑ ≫ Hom.m ι) (𝟙 _)
      (by rw [Category.comp_id, Category.assoc, Hom.over, Hom.over]) c1
    have c4 := sub_mem c2 c3
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ v.u.pol_isInvertible, _root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ v.u.pol_isInvertible, map_sub,
      _root_.UnitaryShimuraModels.Cl.picPullback_comp] at c4
    have hθι : Hom.m ι ≫ Hom.m θ = 𝟙 _ := by rw [hι]; exact IsIso.inv_hom_id _
    erw [Category.assoc, hθι, Category.comp_id] at c4
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ u.u.pol_isInvertible, Hom.comp_m]
    convert c4 using 1
    abel_nf
    rw [add_comm]
    congr 1
  · have hιθ : Hom.m θ ≫ Hom.m ι = 𝟙 _ := by rw [hι]; exact IsIso.hom_inv_id _
    rw [Hom.comp_m, ← Category.assoc, a3, ← h3 j]
    erw [Category.assoc, Category.assoc, hιθ, Category.comp_id]
    try rfl
  · have hιθ : Hom.m θ ≫ Hom.m ι = 𝟙 _ := by rw [hι]; exact IsIso.hom_inv_id _
    rw [Hom.comp_m, ← Category.assoc, a4, ← h4 r]
    erw [Category.assoc, Category.assoc, hιθ, Category.comp_id]
    try rfl

variable {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}

theorem exists_isLevelImageBy_chart_object (o : HodgeBundleLieFrames S ω) (a : ω.I) {Ω : Type} [Field Ω] {φ : Γ(S.X, ω.U a) →+* Ω} {v : NaiveModuliObject i Ω}
    {g : v.X.A ⟶ (o.u a).X.A} (hBC : (o.u a).IsNaiveObjectBaseChange φ v g) {s : R →+* Ω} {p : InfiniteLevelPoint D (s.comp s₀)} {u : NaiveModuliObject i Ω}
    (hu : IsImageAtLevel i p u) (hpt : spm φ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt s u) : ∃ t, IsLevelImageBy i p v t := by
  have e1 : S.pt (φ.comp (o.str a)) v = S.pt s u := by
    rw [S.pt_bc (o.str a) φ (o.u a) v g hBC, ← o.hu a, hpt]
  have e2 : φ.comp (o.str a) = s := by
    have h := congrArg (· ≫ S.π) e1
    simp only [S.pt_over] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  rw [e2] at e1
  obtain ⟨θ, hθ⟩ := (S.pt_iff s v u).1 e1
  have := hθ.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ϑ, hϑ⟩ := hu
  exact ⟨_, isLevelImageBy_comp_inv hθ hι hϑ⟩

end
section
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
open HasseMatrixBaseChange _root_.IwahoriModel.SG.Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {S' : Sh i' s₀} {ω : Coc S.X}

theorem pt_chart (a : ω.I) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ S.X) (hx : ⊤ ≤ x ⁻¹ᵁ ω.U a) :
    ∃ φ : Γ(S.X, ω.U a) →+* Ω, x = spm φ ≫ (ω.aff a).fromSpec :=
  ⟨_, UnitarySimilitudeShimura.RingValuedSectionValues.eq_spec' (ω.aff a) x hx⟩

theorem chart_at (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames S ω) (a a₁ : ω.I) {Ω : Type} [Field Ω]
    (x : Sp Ω ⟶ S.X) (h : ⊤ ≤ x ⁻¹ᵁ (ω.U a ⊓ ω.U a₁)) :
    ∃ (φ : Γ(S.X, ω.U a) →+* Ω) (φ' : Γ(S.X, ω.U a₁) →+* Ω) (v : NaiveModuliObject i Ω) (e : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
      (g' : v.X.A ⟶ (o.u a₁).X.A) (B : Module.Basis (Fin D.g) Ω e.V) (B' : Module.Basis (Fin D.g) Ω e.V)
      (M : Matrix (Fin D.g) (Fin D.g) Ω), x = spm φ ≫ (ω.aff a).fromSpec ∧ x = spm φ' ≫ (ω.aff a₁).fromSpec ∧
      (o.u a).IsNaiveObjectBaseChange φ v g ∧ (o.u a₁).IsNaiveObjectBaseChange φ' v g' ∧ IsTangentBaseChange φ (o.d a) e g (o.f a) B ∧ IsTangentBaseChange φ' (o.d a₁) e g' (o.f a₁) B' ∧
      (∀ j, B j = ∑ l, M j l • B' l) ∧ M.det = evalAt x _ h (ω.c a a₁ : Γ(S.X, ω.U a ⊓ ω.U a₁)) := by
  obtain ⟨φ, rfl⟩ := pt_chart a x (h.trans (Scheme.Hom.preimage_mono _ inf_le_left))
  obtain ⟨φ', e2⟩ := pt_chart a₁ _ (h.trans (Scheme.Hom.preimage_mono _ inf_le_right))
  obtain ⟨v, e, g, b, hI, hBC⟩ := fr_ex ob (chartOfLieFrames o a).C φ
  obtain ⟨g', b', hI'⟩ := two_charts ob (chartOfLieFrames o a) (chartOfLieFrames o a₁) e2 hI
  obtain ⟨M, hM, hdet⟩ := o.chg a a₁ Ω φ φ' v e g g' b b' h hBC (baseChange_of_levelBaseChange hI'.1) e2 hI.2 hI'.2
  have f1 := fr_of hs (chartOfLieFrames o a) hI
  have f2 := fr_of hs (chartOfLieFrames o a₁) hI'
  refine ⟨φ, φ', v, e, g, g', frameBasis f1, frameBasis f2, M, rfl, e2, hBC, baseChange_of_levelBaseChange hI'.1,
    by rw [frameBasis_coe]; exact hI.2, by rw [frameBasis_coe]; exact hI'.2,
    by rw [frameBasis_coe, frameBasis_coe]; exact hM, hdet⟩

theorem data_at (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) {δ : D.G}
    {p₁ p₂ : S'.X ⟶ S.X} (hp₁ : HeckePointDescription S S' 1 p₁) (hp₂ : HeckePointDescription S S' δ p₂) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm σ) :
    ∃ (p p' : InfiniteLevelPoint D (σ.comp s₀)) (u' : NaiveModuliObject i' Ω) (u₁ u₂ : NaiveModuliObject i Ω), IsImageAtLevel i' p u' ∧ y ≫ S'.c = S'.pt σ u' ∧
      Rel δ p p' ∧ IsImageAtLevel i p u₁ ∧ IsImageAtLevel i p' u₂ ∧ y ≫ p₁ ≫ S.c = S.pt σ u₁ ∧ y ≫ p₂ ≫ S.c = S.pt σ u₂ := by
  obtain ⟨u', p, hu', hp⟩ := GenericFibrePointData.pt_data hs₀ lc S' hσ y hy
  obtain ⟨p', hpp'⟩ := ac k D Ω _ p δ (GenericFibrePointData.isUnit_discriminant_of_injective hs₀ hσ)
  obtain ⟨u₁, hu₁⟩ := en k D Ω _ i p
  obtain ⟨u₂, hu₂⟩ := en k D Ω _ i p'
  exact ⟨p, p', u', u₁, u₂, hp, hu'.symm, hpp', hu₁, hu₂,
    hp₁.2 Ω σ p p u' u₁ y hσ ((rc k D Ω _).1 p) hp hu₁ hu'.symm, hp₂.2 Ω σ p p' u' u₂ y hσ hpp' hp hu₂ hu'.symm⟩

end
end GenericFibrePointData
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
namespace LocalRingModelLevel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG SpecMapAffineFactorization

section
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω}
instance sub_dom : IsDominant (spm 𝒪.subtype) := by
  constructor
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical 𝒪.subtype).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]; exact bot_le)

theorem sep_ext {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) (z z' : Sp 𝒪 ⟶ X.A) (h : z ≫ X.f = z' ≫ X.f)
    (e : spm 𝒪.subtype ≫ z = spm 𝒪.subtype ≫ z') : z = z' := by
  have := X.bundle.proper
  exact ext_of_isDominant_of_isSeparated X.f h (spm 𝒪.subtype) e
end

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T T' : Type} [CommRing T] [CommRing T']
theorem naive_baseChange_precomp {σ : T →+* T'} {u : NaiveModuliObject i T} {v : NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A} (h : IsBaseChangeUpToLocallyTrivial σ u v g)
    {e : v.X.A ⟶ v.X.A} (he : IsBaseChangeUpToLocallyTrivial (RingHom.id T') v v e) : IsBaseChangeUpToLocallyTrivial σ u v (e ≫ g) := by
  refine ⟨RingHom.id_comp σ ▸ h.1.comp he.1, fun b => ?_, ?_, fun j => ?_, fun s => ?_⟩
  · rw [← Category.assoc, he.2.1 b, Category.assoc, h.2.1 b, Category.assoc]
  · have h1 := UnitaryShimuraModels.ReductionValuativeLifting.lIso_pb_of_lIso e (𝟙 _) (by rw [Category.comp_id]; exact he.1.pb.w.trans (by simp [UnitaryShimuraModels.AbS.specMap_id₁₀])) h.2.2.1
    exact UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive (UnitaryShimuraModels.ReductionValuativeLifting.lIso_of_nonempty_iso ((UnitaryShimuraModels.ReductionValuativeLifting.pullback_pullback_iso e g _ rfl u.u.pol_isInvertible).map Iso.symm))
      (UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive h1 he.2.2.1)
  · have := he.2.2.2.1 j
    rw [UnitaryShimuraModels.AbS.specMap_id₁₀, Category.id_comp] at this
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ g) this).trans (h.2.2.2.1 j))
  · have := he.2.2.2.2 s
    rw [UnitaryShimuraModels.AbS.specMap_id₁₀, Category.id_comp] at this
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ g) this).trans (h.2.2.2.2 s))

theorem pt_eq {κ : Type} [Field κ] {g : ℕ} {X Y : AbS κ g} (φ : Hom X Y) (w : X.Pt (𝟙 _)) (w' : Y.Pt (𝟙 _)) (n : ℕ)
    (a : X.P κ) (b : Y.P κ) (ha : a.1 = w.1) (hb : b.1 = w'.1) (h : Hom.app φ _ a = n • b) :
    Hom.app φ _ w = n • w' := by
  have e : 𝟙 (Sp κ) ≫ 𝟙 (Sp κ) = spm (algebraMap κ κ) := by rw [UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self, Category.comp_id]
  have ea : a = Pt.res X (𝟙 _) e w := Subtype.ext (by rw [ha, Pt.res_val, Category.id_comp])
  have eb : b = Pt.res Y (𝟙 _) e w' := Subtype.ext (by rw [hb, Pt.res_val, Category.id_comp])
  rw [ea, eb, Hom.app_res, ← map_nsmul] at h
  have := congrArg Subtype.val h
  rw [Pt.res_val, Pt.res_val, Category.id_comp, Category.id_comp] at this
  exact Subtype.ext this
end

structure LocalRingModelData (c : Cy) (q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (v : NaiveModuliObject c.i c.κ) : Type 1 where
  T : Type
  [cr : CommRing T]
  [no : IsNoetherianRing T]
  [lo : IsLocalRing T]
  ρ : T →+* c.𝒪
  [hl : IsLocalHom ρ]
  inj : Function.Injective ρ
  nf : ValuedInNumberField ρ
  uT : NaiveModuliObject c.i T
  hk : KEq uT.X uT.u.pol c.i.t
  hv : KEq v.X v.u.pol c.i.t
  u₁ : NaiveModuliObject c.i c.Ω
  θ : Hom q.X u₁.X
  lv : IsLevelImageBy c.i q u₁ θ
  g₁ : u₁.X.A ⟶ uT.X.A
  n₁ : IsBaseChangeUpToLocallyTrivial (c.𝒪.subtype.comp ρ) uT u₁ g₁
  gv : v.X.A ⟶ uT.X.A
  nv : IsBaseChangeUpToLocallyTrivial ((residue c.𝒪).comp ρ) uT v gv
attribute [instance] LocalRingModelData.cr LocalRingModelData.no LocalRingModelData.lo LocalRingModelData.hl

namespace LocalRingModelData
variable {c : Cy} {q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {v : NaiveModuliObject c.i c.κ} (m : LocalRingModelData c q v)

def spc (sp : c.D.V →+ v.X.P c.κ) : Prop := ∀ y, ∃ z : Sp c.𝒪 ⟶ m.uT.X.A, z ≫ m.uT.X.f = spm m.ρ ∧
  spm c.𝒪.subtype ≫ z = (q.μ.η y).1 ≫ (Hom.m m.θ ≫ m.g₁) ∧ spm (residue c.𝒪) ≫ z = (sp y).1 ≫ m.gv

theorem bc : IsBC (c.𝒪.subtype.comp m.ρ) m.uT.X q.X (Hom.m m.θ ≫ m.g₁) := by
  have : IsIso (Hom.m m.θ) := m.lv.1
  exact RingHom.id_comp (c.𝒪.subtype.comp m.ρ) ▸ m.n₁.1.comp (UnitaryShimuraModels.Hf.isBaseChange_of_isIso m.θ)

theorem lin (b : c.D.O) : Hom.m (End.h (q.i b)) ≫ (Hom.m m.θ ≫ m.g₁) = (Hom.m m.θ ≫ m.g₁) ≫ Hom.m (End.h (m.uT.ι b)) := by
  have h2 := congrArg Hom.m (m.lv.2.1 b)
  rw [Hom.comp_m, Hom.comp_m] at h2
  rw [← Category.assoc, h2, Category.assoc, Category.assoc, m.n₁.2.1 b]

theorem pol : LocallyIsomorphicOnBase q.X (pb (Hom.m m.θ ≫ m.g₁) m.uT.u.pol) (tp q.L c.i.t) := by
  have h1 := UnitaryShimuraModels.ReductionValuativeLifting.lIso_pb_of_lIso (Hom.m m.θ) (𝟙 _) (by rw [Category.comp_id]; exact Hom.over m.θ) m.n₁.2.2.1
  exact UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive (UnitaryShimuraModels.ReductionValuativeLifting.lIso_of_nonempty_iso ((UnitaryShimuraModels.ReductionValuativeLifting.pullback_pullback_iso _ m.g₁ _ rfl m.uT.u.pol_isInvertible).map Iso.symm))
    (UnitaryShimuraModels.ReductionValuativeLifting.lIso_transitive h1 m.lv.2.2.1)

theorem bcv : (m.uT.toP m.hk).IsPolarisedBaseChange ((residue c.𝒪).comp m.ρ) (v.toP m.hv) m.gv :=
  ⟨m.nv.1, m.nv.2.1, m.nv.2.2.1⟩

def toIntegralModel (sp : c.D.V →+ v.X.P c.κ) (h : m.spc sp) : PointModel₂ m.ρ c.i.t q where
  u := m.uT.toP m.hk
  gA := Hom.m m.θ ≫ m.g₁
  bc := m.bc
  lin := m.lin
  pol := m.pol
  v := v.toP m.hv
  gv := m.gv
  bcv := m.bcv
  sp := sp
  specialisation_spec := h

theorem exists_specializationMap (hS : SpecializationMapOntoTorsion) : ∃ sp, m.spc sp :=
  ((hS c.k c.D c.Ω (c.sΩ.comp c.s₀) c.𝒪 m.T m.ρ c.i.t q).1 (m.uT.toP m.hk) (Hom.m m.θ ≫ m.g₁) (v.toP m.hv) m.gv
    m.bc m.bcv).exists

theorem specializationMap_apply_eq {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) (y : c.D.V) (P : Sp m.T ⟶ m.uT.X.A) (hP : P ≫ m.uT.X.f = 𝟙 _)
    (w : Sp c.κ ⟶ v.X.A) (hw : w ≫ v.X.f = 𝟙 _)
    (e₁ : (q.μ.η y).1 ≫ (Hom.m m.θ ≫ m.g₁) = spm (c.𝒪.subtype.comp m.ρ) ≫ P)
    (e₂ : w ≫ m.gv = spm ((residue c.𝒪).comp m.ρ) ≫ P) : (sp y).1 = w := by
  obtain ⟨z, h1, h2, h3⟩ := hs y
  have hz : z = spm m.ρ ≫ P := sep_ext m.uT.X _ _ (by rw [h1, Category.assoc, hP, Category.comp_id])
    (by rw [h2, e₁, specMap_comp₂₀, Category.assoc])
  have hpb := m.nv.1.pb
  refine hpb.hom_ext ?_ ?_
  · rw [← h3, e₂, hz, specMap_comp₂₀, Category.assoc]
  · have := (sp y).2
    rw [this, hw, UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self]

theorem specializationMap_level_basis {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) (j) : (sp ((c.i.n : ℚ)⁻¹ • c.D.e j)).1 = (v.u.P j).1 := by
  refine m.specializationMap_apply_eq hs _ (m.uT.u.P j).1 (m.uT.u.P j).2 _ (v.u.P j).2 ?_ (m.nv.2.2.2.1 j)
  have h1 : (q.μ.η ((c.i.n : ℚ)⁻¹ • c.D.e j)).1 ≫ Hom.m m.θ = (m.u₁.u.P j).1 :=
    (m.lv.2.2.2.1 j).trans (by rw [UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self, Category.id_comp])
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ m.g₁) h1).trans (m.n₁.2.2.2.1 j))

theorem specializationMap_torsion_point {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) (s) : (sp (c.i.x s)).1 = (v.Q s).1 := by
  refine m.specializationMap_apply_eq hs _ (m.uT.Q s).1 (m.uT.Q s).2 _ (v.Q s).2 ?_ (m.nv.2.2.2.2 s)
  have h1 : (q.μ.η (c.i.x s)).1 ≫ Hom.m m.θ = (m.u₁.Q s).1 :=
    (m.lv.2.2.2.2 s).trans (by rw [UnitaryShimuraModels.ReductionValuativeLifting.specMap_algebraMap_field_self, Category.id_comp])
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ m.g₁) h1).trans (m.n₁.2.2.2.2 s))

theorem kill (hS : SpecializationMapOntoTorsion) {sp : c.D.V →+ v.X.P c.κ} (hs : m.spc sp) : ∀ y ∈ c.D.Λ, sp y = 0 :=
  ((hS c.k c.D c.Ω (c.sΩ.comp c.s₀) c.𝒪 m.T m.ρ c.i.t q).2 (m.toIntegralModel sp hs)).2.1
end LocalRingModelData

variable {c : Cy} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {w : c.D.I}

theorem e_pow (j) : c.i.n • ((c.i.n : ℚ)⁻¹ • c.D.e j) ∈ c.D.Λ := by
  have hn : (c.i.n : ℚ) ≠ 0 := by have := c.i.hn; exact_mod_cast (by omega : c.i.n ≠ 0)
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  exact c.D.e_mem j

theorem lvl_of (hS : SpecializationMapOntoTorsion) {q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {u u' : NaiveModuliObject c.i c.κ} (m : LocalRingModelData c q u) (m' : LocalRingModelData c q' u')
    {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ} (hs : m.spc sp) (hs' : m'.spc sp') (lw : PELLocalDataAtPlace c.D c.L w v)
    (δ : LocalGL₃ v) (r : ℕ) (hB : HasBoundedDenominators c.L.l r δ) (φ : Hom u.X u'.X)
    (H : ∀ y, Hom.app φ _ (sp (lw.inc δ • y)) = sp' (c.L.l ^ r • y)) : Lvl (c.L.l ^ r) u u' φ := by
  have key := DoubleCosetGeneration.map_sp_eq_pow_smul lw δ r hB sp sp' (Hom.app φ _) H (m'.kill hS hs')
  refine ⟨fun j => ?_, fun s => ?_⟩
  · exact pt_eq φ _ _ _ _ _ (m.specializationMap_level_basis hs j) (m'.specializationMap_level_basis hs' j) (key _ c.hn _ (e_pow j))
  · exact pt_eq φ _ _ _ _ _ (m.specializationMap_torsion_point hs s) (m'.specializationMap_torsion_point hs' s) (key _ c.hm _ (c.i.hx s))
end LocalRingModelLevel
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
namespace LocalRingModelExistence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG SpecMapAffineFactorization LocalRingModelLevel

variable {c : Cy}

theorem one_le_two_mul_rank : 1 ≤ 2 * Rank.r := by
  have := Rank.pos
  omega

def Has (c : Cy) (q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (y : Sp c.𝒪 ⟶ c.S.X) : Prop :=
  y ≫ c.S.f = spm c.r ∧ c.toCx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y)

theorem isUnit_discriminant_valuationRingSetting (c : Cy) : IsUnit ((c.sΩ.comp c.s₀) c.D.dis) := c.ok.2.2.map c.sΩ

theorem sΩ_inj (c : Cy) : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj

theorem ofP_of_rel_of_mem_level (hL : LevelStructureCalculus) (hE : Entry) {q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {a : c.D.G} (ha : a ∈ c.i.K) (h : Rel a q q')
    {x : Sp c.Ω ⟶ c.S.X} (ho : c.toCx.IsPointOfTowerPoint c.sΩ q x) : c.toCx.IsPointOfTowerPoint c.sΩ q' x := by
  obtain ⟨u, lu, au⟩ := ho
  obtain ⟨u', lu'⟩ := hE c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i q'
  have hi := ((hL c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_valuationRingSetting c)).2.2 q q' u u' lu lu').2 ⟨a, ha, h⟩
  exact ⟨u', lu', (show x ≫ c.S.c = _ from au).trans ((c.S.pt_iff c.sΩ u u').2 hi)⟩

theorem point_of_marking_unique (hL : LevelStructureCalculus) (hR : RelCalc) {q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {x x' : Sp c.Ω ⟶ c.S.X}
    (ho : c.toCx.IsPointOfTowerPoint c.sΩ q x) (ho' : c.toCx.IsPointOfTowerPoint c.sΩ q x') : x = x' := by
  obtain ⟨u, lu, au⟩ := ho
  obtain ⟨u', lu', au'⟩ := ho'
  have hi := ((hL c.k c.D c.Ω (c.sΩ.comp c.s₀) c.i (isUnit_discriminant_valuationRingSetting c)).2.2 q q u u' lu lu').2
    ⟨1, one_mem _, (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 q⟩
  haveI := c.S.cl
  exact (cancel_mono c.S.c).1 ((show x ≫ c.S.c = _ from au).trans (((c.S.pt_iff c.sΩ u u').2 hi).trans au'.symm))

variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {w : c.D.I}

def good (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (lw : PELLocalDataAtPlace c.D c.L w v) : Subgroup (LocalGL₃ v) where
  carrier := {g | ∀ q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀), Rel (lw.inc g) q q' → ((∃ y, Has c q y) ↔ ∃ y, Has c q' y)}
  one_mem' := fun q q' h => by
    rw [map_one] at h
    have h' := (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.1 _ _ _ h
    exact ⟨fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (one_mem _) h ho⟩,
      fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (inv_mem (one_mem _)) h' ho⟩⟩
  mul_mem' := fun {a b} ha hb q q'' h => by
    obtain ⟨q', h1⟩ := hA c.k c.D c.Ω (c.sΩ.comp c.s₀) q (lw.inc a) (isUnit_discriminant_valuationRingSetting c)
    have hR' := hR c.k c.D c.Ω (c.sΩ.comp c.s₀)
    have h2 := hR'.2.1 _ _ _ _ _ (hR'.2.2.1 _ _ _ h1) h
    rw [map_mul, inv_mul_cancel_left] at h2
    exact (ha q q' h1).trans (hb q' q'' h2)
  inv_mem' := fun {a} ha q q' h => by
    have hR' := hR c.k c.D c.Ω (c.sΩ.comp c.s₀)
    have h2 := hR'.2.2.1 _ _ _ h
    rw [map_inv, inv_inv] at h2
    exact (ha q' q h2).symm

theorem good_K (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hD : IsogenyLatticeDictionary) (lw : PELLocalDataAtPlace c.D c.L w v) :
    ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r), g ∈ good hR hA hL hE lw := fun g hg q q' h => by
  have hd := (hD c.k c.D c.i c.L w E v lw c.Ω (c.sΩ.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_discriminant_valuationRingSetting c) le_rfl one_le_two_mul_rank).1
  have hK : ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r), lw.inc g ∈ c.i.K := fun g hg => (hd g).2 (Subgroup.subset_closure hg)
  have h' := (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.1 _ _ _ h
  exact ⟨fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (hK g hg) h ho⟩,
    fun ⟨y, hy, ho⟩ => ⟨y, hy, ofP_of_rel_of_mem_level hL hE (inv_mem (hK g hg)) h' ho⟩⟩
theorem good_T (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hJ : HeckeCorrespondenceExists) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints) (lw : PELLocalDataAtPlace c.D c.L w v) :
    ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) 1, g ∈ good hR hA hL hE lw := fun g hg q q' h => by
  obtain ⟨J⟩ := hJ c.toCx w 1 one_le_two_mul_rank
  have hp := hP c.toCx w 1 J E v lw c.Ω c.sΩ le_rfl one_le_two_mul_rank (sΩ_inj c) g hg
  obtain ⟨z, hz, -⟩ := hp.1 q q' h
  obtain ⟨o₂, o₁⟩ := hp.2.1 z q q' hz
  have hc := (hC c w 1 J E v lw le_rfl one_le_two_mul_rank).2.2.2 z
  constructor
  · rintro ⟨y, hy, ho⟩
    obtain ⟨z', ⟨h1, h2⟩, -⟩ := (hc y hy).1 (point_of_marking_unique hL hR o₂ ho)
    refine ⟨z' ≫ J.c₁, ?_, ?_⟩
    · rw [Category.assoc, J.ov, ← Category.assoc, h2, hy]
    · rw [← Category.assoc, h1]; exact o₁
  · rintro ⟨y, hy, ho⟩
    obtain ⟨z', ⟨h1, h2⟩, -⟩ := (hc y hy).2 (point_of_marking_unique hL hR o₁ ho)
    refine ⟨z' ≫ J.c₂, ?_, ?_⟩
    · rw [Category.assoc, ← J.ov, ← Category.assoc, h2, hy]
    · rw [← Category.assoc, h1]; exact o₂
theorem all_good (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hD : IsogenyLatticeDictionary) (hJ : HeckeCorrespondenceExists) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints)
    (lw : PELLocalDataAtPlace c.D c.L w v) (g : LocalGL₃ v) : g ∈ good hR hA hL hE lw := by
  have h0 : ((c.L.l : ℕ) : DefiniteUnitaryGroup.Ew E v) ≠ 0 := fun e => by
    have := lw.deg.2
    rw [e, map_zero] at this
    exact WithZero.zero_ne_coe this
  exact DoubleCosetGeneration.gen _ (good_K hR hA hL hE hD lw) (good_T hR hA hL hE hJ hP hC lw) (Units.mk0 _ h0) lw.deg.2 g

theorem has_lift (y : Sp c.𝒪 ⟶ c.S.X) (hy : y ≫ c.S.f = spm c.r) : ∃ y' : c.A.Lifts, y'.1 ≫ c.a = y :=
  ⟨⟨c.sq.lift y (𝟙 _) (by rw [hy, Category.id_comp]), c.sq.lift_snd _ _ _⟩, c.sq.lift_fst _ _ _⟩

theorem lift_f (y : c.A.Lifts) : (y.1 ≫ c.a) ≫ c.S.f = spm c.r := by
  rw [Category.assoc, c.sq.w, ← Category.assoc, y.2, Category.id_comp]

theorem next_ex (hR : RelCalc) (hA : Act) (hL : LevelStructureCalculus) (hE : Entry) (hD : IsogenyLatticeDictionary) (hJ : HeckeCorrespondenceExists) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints)
    (lw : PELLocalDataAtPlace c.D c.L w v) (q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (y : c.A.Lifts)
    (h : c.toCx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a)) (g : LocalGL₃ v) :
    ∃ (q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) (y' : c.A.Lifts), Rel (lw.inc g) q q' ∧ c.toCx.IsPointOfTowerPoint c.sΩ q' (spm c.𝒪.subtype ≫ y'.1 ≫ c.a) ∧
      (g = 1 → q' = q ∧ y' = y) := by
  by_cases hg : g = 1
  · subst hg
    exact ⟨q, y, by rw [map_one]; exact (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 q, h, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨q', hq⟩ := hA c.k c.D c.Ω (c.sΩ.comp c.s₀) q (lw.inc g) (isUnit_discriminant_valuationRingSetting c)
    obtain ⟨y₁, h₁, h₂⟩ := (all_good hR hA hL hE hD hJ hP hC lw g q q' hq).1 ⟨_, lift_f y, h⟩
    obtain ⟨y', rfl⟩ := has_lift y₁ h₁
    exact ⟨q', y', hq, h₂, fun e => absurd e hg⟩

theorem polarisationKernelEq_of_objectAt (hO : ObjAt) {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T} {x : Sp T ⟶ c.S.X}
    {u : NaiveModuliObject c.i T} (h : c.toCx.IsObjectAtPoint s x u) : KEq u.X u.u.pol c.i.t :=
  ((hO c.toCx).2.2.2.1 T s x u h).2.1

theorem exists_baseChange_of_at (hO : ObjAt) {T T' : Type} [CommRing T] [CommRing T'] {s : c.O₀ →+* T} {s' : c.O₀ →+* T'} (σ : T →+* T')
    {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject c.i T} {v : NaiveModuliObject c.i T'} (h : c.toCx.IsObjectAtPoint s x u) (h' : c.toCx.IsObjectAtPoint s' (spm σ ≫ x) v)
    (e : σ.comp s = s') : ∃ g, IsBaseChangeUpToLocallyTrivial σ u v g := by
  subst e
  exact ((hO c.toCx).2.2.1 T T' s σ x u v h).1 h'

theorem locallyOfFiniteType_model (c : Cy) : LocallyOfFiniteType c.S.f := by
  have := UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  have := c.S.cl
  show LocallyOfFiniteType (c.S.c ≫ c.S.π)
  infer_instance

theorem nonempty_model_at_integral_point (hO : ObjAt) {q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {y : Sp c.𝒪 ⟶ c.S.X} (hy : Has c q y) {u : NaiveModuliObject c.i c.κ}
    (hu : c.toCx.IsObjectAtPoint c.sκ (spm (residue c.𝒪) ≫ y) u) : Nonempty (LocalRingModelData c q u) := by
  have := locallyOfFiniteType_model c
  obtain ⟨T, _, _, _, ρ, _, sT, yT, hi, hn, hc, hz, hf⟩ := loc_ex c.algQ c.r c.nf c.S.f y hy.1
  obtain ⟨uT, hT⟩ := (hO c.toCx).1 T sT yT hf
  obtain ⟨u₁, ⟨θ, lv⟩, a₁⟩ := hy.2
  obtain ⟨g₁, n₁⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) hT (s' := c.sΩ) (v := u₁) (by rw [specMap_comp₂₀, Category.assoc, hz]; exact a₁)
    (by rw [RingHom.comp_assoc, hc])
  obtain ⟨gv, nv⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) hT (s' := c.sκ) (v := u) (by rw [specMap_comp₂₀, Category.assoc, hz]; exact hu)
    (by rw [RingHom.comp_assoc, hc])
  exact ⟨{ T := T, ρ := ρ, inj := hi, nf := hn, uT := uT, hk := polarisationKernelEq_of_objectAt hO hT, hv := polarisationKernelEq_of_objectAt hO hu, u₁ := u₁, θ := θ, lv := lv,
           g₁ := g₁, n₁ := n₁, gv := gv, nv := nv }⟩
end LocalRingModelExistence
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
namespace LocalRingModelReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG SpecMapAffineFactorization LocalRingModelLevel LocalRingModelExistence

variable {c : Cy} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E} {w : c.D.I}

theorem l_zero (c : Cy) : (c.L.l : c.κ) = 0 := by
  have h : ((c.L.l : ℕ) : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : ¬ IsUnit (c.r (c.L.l : c.O₀)) := fun hu => (mem_maximalIdeal _).1 h (isUnit_of_map_unit c.r _ hu)
  have := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 h2)
  simpa using this

theorem t_pos (c : Cy) : 0 < c.i.t := by have := c.i.ht; omega

theorem hasBoundedDenominators_one (l : ℕ) : HasBoundedDenominators l 0 (1 : LocalGL₃ v) := by
  have h : ∀ i j, Valued.v (((l : DefiniteUnitaryGroup.Ew E v)) ^ 0 * (1 : LocalGL₃ v).val i j) ≤ 1 := fun i j => by
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  exact ⟨h, by simpa using h⟩

theorem rel_one (hR : RelCalc) (lw : PELLocalDataAtPlace c.D c.L w v) (q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)) : Rel (lw.inc 1) q q := by
  rw [map_one]; exact (hR c.k c.D c.Ω (c.sΩ.comp c.s₀)).1 q

theorem cmp_core (hO : ObjAt) {u : NaiveModuliObject c.i c.κ} {x : Sp c.κ ⟶ c.S.X} (hx : c.toCx.IsObjectAtPoint c.sκ x u) (ε : Hom u.X u.X)
    (atPlace₃ : c.L.AtW w 0 (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u) (pcl u) (pcl u) ε) (hl : Lvl (c.L.l ^ 0) u u ε) :
    IsBaseChangeUpToLocallyTrivial (RingHom.id _) u u (Hom.m ε) := by
  obtain ⟨f', hf⟩ := atPlace₃.qi
  have hf0 : Hom.comp f' ε = Hom.id u.X := by
    have h := hf
    simp only [SplitPlaceIdempotents.mul, mul_zero, pow_zero, one_nsmul] at h
    exact h
  have hf2 := (UnitaryShimuraModels.isogOf_holds c.κ c.D.g u.X u.X ε f' 1 one_pos (hf0.trans (one_nsmul _).symm)).2
  have hf3 : Hom.comp ε f' = Hom.id u.X := hf2.trans (one_nsmul _)
  have hi : IsIso (Hom.m ε) := ⟨Hom.m f', congrArg Hom.m hf0, congrArg Hom.m hf3⟩
  have hm : Mult (pcl u) (pcl u) ε (c.L.l ^ (2 * 0)) := atPlace₃.mult
  rw [mul_zero, pow_zero] at hm
  have e : c.L.l ^ 0 • ε = ε := by rw [pow_zero, one_nsmul]
  exact ((hO c.toCx).2.2.2.2.1 c.κ c.sκ x x u u ε 0 hx hx hi atPlace₃.lin hm (e.symm ▸ hl)).2

theorem cmp (hO : ObjAt) (hS : SpecializationMapOntoTorsion) (hM : IsogenyReductionAlgebraicModels) (hR : RelCalc) (lw : PELLocalDataAtPlace c.D c.L w v) {q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)}
    {u : NaiveModuliObject c.i c.κ} (m m₀ : LocalRingModelData c q u) {sp sp₀ : c.D.V →+ u.X.P c.κ} (hs : m.spc sp) (hs₀ : m₀.spc sp₀)
    {x : Sp c.κ ⟶ c.S.X} (hx : c.toCx.IsObjectAtPoint c.sκ x u) :
    ∃ ε : Hom u.X u.X, (∀ y, Hom.app ε _ (sp y) = sp₀ y) ∧ IsBaseChangeUpToLocallyTrivial (RingHom.id _) u u (Hom.m ε) := by
  obtain ⟨ε, h1, h2⟩ := hM c.k c.D c.L w E v lw c.Ω (c.sΩ.comp c.s₀) c.𝒪 m.T m₀.T m.ρ m₀.ρ c.i.t q q (m.toIntegralModel sp hs)
    (m₀.toIntegralModel sp₀ hs₀) 1 0 c.algQ (l_zero c) m.nf m₀.nf c.ht (t_pos c) (rel_one hR lw q) (hasBoundedDenominators_one _)
  have hl : Lvl (c.L.l ^ 0) u u ε := lvl_of hS m m₀ hs hs₀ lw 1 0 (hasBoundedDenominators_one _) ε h1
  have h3 : ∀ y, Hom.app ε _ (sp y) = sp₀ y := fun y => by
    have := h1 y
    rw [map_one, one_smul, pow_zero, one_smul] at this
    exact this
  exact ⟨ε, h3, cmp_core hO hx ε h2.atPlace₃ hl⟩

@[reducible] def mk₂ {q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {u : NaiveModuliObject c.i c.κ} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
    (ρ : T →+* c.𝒪) [IsLocalHom ρ] (hi : Function.Injective ρ) (hn : ValuedInNumberField ρ) {uT : NaiveModuliObject c.i T}
    (hk : KEq uT.X uT.u.pol c.i.t) (hv : KEq u.X u.u.pol c.i.t) {u₁ : NaiveModuliObject c.i c.Ω} {θ : Hom q.X u₁.X} (lv : IsLevelImageBy c.i q u₁ θ)
    {g₁ : u₁.X.A ⟶ uT.X.A} (n₁ : IsBaseChangeUpToLocallyTrivial (c.𝒪.subtype.comp ρ) uT u₁ g₁) {gv : u.X.A ⟶ uT.X.A}
    (nv : IsBaseChangeUpToLocallyTrivial ((residue c.𝒪).comp ρ) uT u gv) : LocalRingModelData c q u :=
  ⟨T, ρ, hi, hn, uT, hk, hv, u₁, θ, lv, g₁, n₁, gv, nv⟩

theorem red_core (hT : IsogenyReductionCommonRing) {q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)} {u u' : NaiveModuliObject c.i c.κ} {T : Type} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] (ρ : T →+* c.𝒪) [IsLocalHom ρ] (hi : Function.Injective ρ) (hn : ValuedInNumberField ρ) {uT uT' : NaiveModuliObject c.i T}
    (hk : KEq uT.X uT.u.pol c.i.t) (hk' : KEq uT'.X uT'.u.pol c.i.t) (hv : KEq u.X u.u.pol c.i.t) (hv' : KEq u'.X u'.u.pol c.i.t)
    {u₁ u₁' : NaiveModuliObject c.i c.Ω} {θ : Hom q.X u₁.X} {θ' : Hom q'.X u₁'.X} (lv : IsLevelImageBy c.i q u₁ θ) (lv' : IsLevelImageBy c.i q' u₁' θ')
    {g₁ : u₁.X.A ⟶ uT.X.A} {g₁' : u₁'.X.A ⟶ uT'.X.A} (n₁ : IsBaseChangeUpToLocallyTrivial (c.𝒪.subtype.comp ρ) uT u₁ g₁)
    (n₁' : IsBaseChangeUpToLocallyTrivial (c.𝒪.subtype.comp ρ) uT' u₁' g₁') {gv : u.X.A ⟶ uT.X.A} {gv' : u'.X.A ⟶ uT'.X.A}
    (nv : IsBaseChangeUpToLocallyTrivial ((residue c.𝒪).comp ρ) uT u gv) (nv' : IsBaseChangeUpToLocallyTrivial ((residue c.𝒪).comp ρ) uT' u' gv') (φT : Hom uT.X uT'.X)
    (φ₁ : Hom u₁.X u₁'.X) (φ : Hom u.X u'.X) (h₁ : Hom.m φ₁ ≫ g₁' = g₁ ≫ Hom.m φT) (h₂ : Hom.m φ ≫ gv' = gv ≫ Hom.m φT)
    {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ} (hs : (mk₂ ρ hi hn hk hv lv n₁ nv).spc sp)
    (hs' : (mk₂ ρ hi hn hk' hv' lv' n₁' nv').spc sp') (lw : PELLocalDataAtPlace c.D c.L w v) (δ : LocalGL₃ v) (hrel : Rel (lw.inc δ) q q')
    (hB : HasBoundedDenominators c.L.l 1 δ)
    (hatt : ∀ y, Hom.app φ₁ _ (Hom.app θ _ (q.μ.η (lw.inc δ • y))) = Hom.app θ' _ (q'.μ.η (c.L.l • y))) :
    IsRed c.L w 1 δ (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl _) (pcl _) (sp.comp lw.ι₁) (sp.comp lw.ι₂) (sp'.comp lw.ι₁)
      (sp'.comp lw.ι₂) φ := by
  have : IsIso (Hom.m θ') := lv'.1
  obtain ⟨ι', hι⟩ := UnitaryShimuraModels.Lvc.exists_inv θ'
  have hback : ∀ (x : q'.X.P c.Ω), Hom.app ι' _ (Hom.app θ' _ x) = x := fun x => Subtype.ext (by
    rw [Hom.app_val, Hom.app_val, hι, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hq1 : ∀ y, Hom.app (Hom.comp ι' (Hom.comp φ₁ θ)) _ (q.μ.η (lw.inc δ • y)) = q'.μ.η (c.L.l ^ 1 • y) := fun y => by
    rw [Hom.comp_app, Hom.comp_app, hatt, hback, pow_one]
  have hq2 : Hom.m (Hom.comp ι' (Hom.comp φ₁ θ)) ≫ (Hom.m θ' ≫ g₁') = (Hom.m θ ≫ g₁) ≫ Hom.m φT := by
    rw [Hom.comp_m, Hom.comp_m, hι, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, h₁, Category.assoc]
  exact (hT c.k c.D c.L w E v lw c.Ω (c.sΩ.comp c.s₀) c.𝒪 T ρ c.i.t q q' ((mk₂ ρ hi hn hk hv lv n₁ nv).toIntegralModel sp hs)
    ((mk₂ ρ hi hn hk' hv' lv' n₁' nv').toIntegralModel sp' hs') δ 1 (Hom.comp ι' (Hom.comp φ₁ θ)) φT φ hi c.ht (t_pos c) hrel hB hq1 hq2 h₂).2.2

theorem eq_specMap_of_subtype_comp {O₀ : Type} [CommRing O₀] {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} (f : Sp 𝒪 ⟶ Sp O₀) (r : O₀ →+* 𝒪)
    (h : spm 𝒪.subtype ≫ f = spm (𝒪.subtype.comp r)) : f = spm r := by
  obtain ⟨t, rfl⟩ : ∃ t : O₀ →+* 𝒪, f = spm t := ⟨(Spec.preimage f).hom, (Spec.map_preimage f).symm⟩
  rw [← specMap_comp₂₀] at h
  have := specMap_injective_ringHom₂ h
  congr 1
  exact RingHom.ext fun a => Subtype.ext (RingHom.congr_fun this a)

theorem locallyOfFiniteType_heckeCorrespondence {j : ℕ} (J : HeckeCorrespondenceScheme c.toCx w j) : LocallyOfFiniteType (J.c₂ ≫ c.S.f) := by
  have := locallyOfFiniteType_model c
  have := J.fin
  have e : J.c₂ = pullback.lift J.c₁ J.c₂ J.ov ≫ pullback.snd c.S.f c.S.f := (pullback.lift_snd _ _ _).symm
  rw [e, Category.assoc]
  infer_instance

theorem isReduction_heckeCorrespondence_point (hO : ObjAt) (hS : SpecializationMapOntoTorsion) (hM : IsogenyReductionAlgebraicModels) (hT : IsogenyReductionCommonRing) (hR : RelCalc) {q q' : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)}
    {u u' : NaiveModuliObject c.i c.κ} (m : LocalRingModelData c q u) (m' : LocalRingModelData c q' u') {sp : c.D.V →+ u.X.P c.κ} {sp' : c.D.V →+ u'.X.P c.κ}
    (hs : m.spc sp) (hs' : m'.spc sp') (lw : PELLocalDataAtPlace c.D c.L w v) {j : ℕ} (J : HeckeCorrespondenceScheme c.toCx w j) (δ : LocalGL₃ v) (hB : HasBoundedDenominators c.L.l 1 δ)
    (z : Sp c.𝒪 ⟶ J.C) (φ : Hom u.X u'.X) (hpt : IsPt J c.sΩ (lw.inc δ) (spm c.𝒪.subtype ≫ z) q q')
    (hrep : J.Rep c.sκ (spm (residue c.𝒪) ≫ z) u u' φ) :
    IsRed c.L w 1 δ (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl _) (pcl _) (sp.comp lw.ι₁) (sp.comp lw.ι₂) (sp'.comp lw.ι₁)
      (sp'.comp lw.ι₂) φ := by
  obtain ⟨hrel, u₁, u₁', φ₁, ⟨θ, θ', lv, lv', hatt⟩, hrep₁⟩ := hpt
  have a₂ := J.at₂ hrep₁
  have a₁ := J.at₁ hrep₁
  have b₂ := J.at₂ hrep
  have b₁ := J.at₁ hrep
  have hz₀ : z ≫ J.c₂ ≫ c.S.f = spm c.r := eq_specMap_of_subtype_comp _ c.r (by
    have := (hO c.toCx).2.1 _ _ _ _ a₂
    rw [Category.assoc, Category.assoc] at this
    exact this)
  have := locallyOfFiniteType_heckeCorrespondence J
  obtain ⟨T, _, _, _, ρ, _, sT, zT, hi, hn, hc, hzT, hf⟩ := loc_ex c.algQ c.r c.nf (J.c₂ ≫ c.S.f) z hz₀
  obtain ⟨uT, aT⟩ := (hO c.toCx).1 T sT (zT ≫ J.c₂) (by rw [Category.assoc, hf])
  obtain ⟨uT', aT'⟩ := (hO c.toCx).1 T sT (zT ≫ J.c₁) (by rw [Category.assoc, J.ov, hf])
  obtain ⟨φT, hφT⟩ := J.ex sT zT uT uT' aT aT'
  have eΩ : (c.𝒪.subtype.comp ρ).comp sT = c.sΩ := by rw [RingHom.comp_assoc, hc]
  have eκ : ((residue c.𝒪).comp ρ).comp sT = c.sκ := by rw [RingHom.comp_assoc, hc]
  have zΩ : spm (c.𝒪.subtype.comp ρ) ≫ zT = spm c.𝒪.subtype ≫ z := by rw [specMap_comp₂₀, Category.assoc, hzT]
  have zκ : spm ((residue c.𝒪).comp ρ) ≫ zT = spm (residue c.𝒪) ≫ z := by rw [specMap_comp₂₀, Category.assoc, hzT]
  obtain ⟨g₁, n₁⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) aT (s' := c.sΩ) (v := u₁) (by rw [← Category.assoc, zΩ]; exact a₂) eΩ
  obtain ⟨g₁', n₁'⟩ := exists_baseChange_of_at hO (c.𝒪.subtype.comp ρ) aT' (s' := c.sΩ) (v := u₁') (by rw [← Category.assoc, zΩ]; exact a₁) eΩ
  obtain ⟨g₀, n₀⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) aT (s' := c.sκ) (v := u) (by rw [← Category.assoc, zκ]; exact b₂) eκ
  obtain ⟨g₀', n₀'⟩ := exists_baseChange_of_at hO ((residue c.𝒪).comp ρ) aT' (s' := c.sκ) (v := u') (by rw [← Category.assoc, zκ]; exact b₁) eκ
  have hk := polarisationKernelEq_of_objectAt hO aT
  have hk' := polarisationKernelEq_of_objectAt hO aT'
  have hv := polarisationKernelEq_of_objectAt hO b₂
  have hv' := polarisationKernelEq_of_objectAt hO b₁
  obtain ⟨sp₀, hs₀⟩ := (mk₂ ρ hi hn hk hv lv n₁ n₀).exists_specializationMap hS
  obtain ⟨sp₀', hs₀'⟩ := (mk₂ ρ hi hn hk' hv' lv' n₁' n₀').exists_specializationMap hS
  obtain ⟨ε, he, hne⟩ := cmp hO hS hM hR lw m _ hs hs₀ b₂
  obtain ⟨ε', he', hne'⟩ := cmp hO hS hM hR lw m' _ hs' hs₀' b₁
  have nv := naive_baseChange_precomp n₀ hne
  have nv' := naive_baseChange_precomp n₀' hne'
  have hs₁ : (mk₂ ρ hi hn hk hv lv n₁ nv).spc sp := fun y => by
    obtain ⟨x, h1, h2, h3⟩ := hs₀ y
    refine ⟨x, h1, h2, h3.trans ?_⟩
    rw [← he y, Hom.app_val, Category.assoc]
  have hs₁' : (mk₂ ρ hi hn hk' hv' lv' n₁' nv').spc sp' := fun y => by
    obtain ⟨x, h1, h2, h3⟩ := hs₀' y
    refine ⟨x, h1, h2, h3.trans ?_⟩
    rw [← he' y, Hom.app_val, Category.assoc]
  obtain ⟨φ₂, h₂⟩ := UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ n₁.1 n₁'.1 φT
  obtain ⟨φ₃, h₃⟩ := UnitaryShimuraModels.IntegralPointsContraction.exists_hom_baseChange₂ nv.1 nv'.1 φT
  have r₂ := J.bc (c.𝒪.subtype.comp ρ) u₁ u₁' φ₂ g₁ g₁' hφT n₁ n₁' h₂
  have r₃ := J.bc ((residue c.𝒪).comp ρ) u u' φ₃ _ _ hφT nv nv' h₃
  rw [eΩ, zΩ] at r₂
  rw [eκ, zκ] at r₃
  have e₂ : φ₁ = φ₂ := (J.eq_iff hrep₁ r₂).1 rfl
  have e₃ : φ = φ₃ := (J.eq_iff hrep r₃).1 rfl
  subst e₂ e₃
  exact red_core hT ρ hi hn hk hk' hv hv' lv lv' n₁ n₁' nv nv' φT φ₁ φ h₂ h₃ hs₁ hs₁' lw δ hrel hB hatt
structure IntegralTowerPoint (c : Cy) : Type 1 where
  q : InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)
  y : c.A.Lifts
  h : c.toCx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a)

theorem lifts_reduction_comp_inclusion_eq {c : Cy} (y : c.A.Lifts) : y.red.1 ≫ c.ia = spm (residue c.𝒪) ≫ y.1 ≫ c.a := by
  have := c.A.sqs.lift_fst (spm (residue c.𝒪) ≫ y.1) (𝟙 _) (by rw [Category.assoc, y.2]; simp)
  show (c.A.sqs.lift _ _ _) ≫ c.A.i ≫ c.a = _
  rw [← Category.assoc, this, Category.assoc]

theorem κ_over {c : Cy} (y : c.A.Lifts) : (spm (residue c.𝒪) ≫ y.1 ≫ c.a) ≫ c.S.f = spm c.sκ := by
  rw [Category.assoc, lift_f, specMap_comp₂₀]
end LocalRingModelReduction
open LocalRingModelReduction LocalRingModelExistence LocalRingModelLevel _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
open _root_.UnitaryShimuraModels (spm)

theorem reductionSystemExists_of_heckeCorr (hO : ObjAt) (hA : Act) (hE : Entry) (hR : RelCalc) (hL : LevelStructureCalculus) (hS : SpecializationMapOntoTorsion) (hT : IsogenyReductionCommonRing) (hM : IsogenyReductionAlgebraicModels)
    (hD : IsogenyLatticeDictionary) (hLat : LatticesOfHeckeType) (hJ : HeckeCorrespondenceExists) (hP : HeckeCorrGeometricPoints) (hC : HeckeCorrIntegralPoints) : ReductionSystemExists := by
  intro c w E _ _ v lw
  have hn := next_ex hR hA hL hE hD hJ hP hC lw
  choose tq ty h₁ h₂ h₃ using fun p : IntegralTowerPoint c × LocalGL₃ v => hn p.1.q p.1.y p.1.h p.2
  have hu : ∀ p, ∃ u : NaiveModuliObject c.i c.κ, c.toCx.IsObjectAtPoint c.sκ (spm (residue c.𝒪) ≫ (ty p).1 ≫ c.a) u :=
    fun p => (hO c.toCx).1 _ _ _ (κ_over (ty p))
  choose u hu using hu
  have hm : ∀ p, Nonempty (LocalRingModelData c (tq p) (u p)) := fun p => nonempty_model_at_integral_point hO ⟨lift_f _, h₂ p⟩ (hu p)
  let m := fun p => (hm p).some
  choose sp hs using fun p => (m p).exists_specializationMap hS
  have hR' := hR c.k c.D c.Ω (c.sΩ.comp c.s₀)
  have hrel : ∀ (p : IntegralTowerPoint c × LocalGL₃ v) δ, Rel (lw.inc δ) (tq p) (tq (p.1, p.2 * δ)) := fun p δ => by
    have := hR'.2.1 _ _ _ _ _ (hR'.2.2.1 _ _ _ (h₁ p)) (h₁ (p.1, p.2 * δ))
    rwa [map_mul, inv_mul_cancel_left] at this
  haveI : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
  exact ⟨{
    P := IntegralTowerPoint c × LocalGL₃ v
    act := fun p g => (p.1, p.2 * g)
    act_one := fun p => Prod.ext rfl (mul_one _)
    act_mul := fun p a b => Prod.ext rfl (mul_assoc _ _ _).symm
    tpt := tq
    rel := hrel
    pt := ty
    gen := h₂
    surj := fun y q h => ⟨(⟨q, y, h⟩, 1), (h₃ (⟨q, y, h⟩, 1) rfl).1, (h₃ (⟨q, y, h⟩, 1) rfl).2⟩
    u := u
    holds_at_field := fun p => by
      show c.toCx.IsObjectAtPoint c.sκ ((ty p).red.1 ≫ c.ia) (u p)
      rw [lifts_reduction_comp_inclusion_eq]; exact hu p
    pol := fun p => ((hO c.toCx).2.2.2.1 c.κ c.sκ _ _ (hu p)).2.2
    rk := fun p => (hO c.toCx).2.2.2.2.2.2 c.κ c.sκ _ _ (hu p)
    sp := sp
    sp₁ := fun p => (((hS c.k c.D c.Ω _ c.𝒪 (m p).T (m p).ρ c.i.t (tq p)).2 ((m p).toIntegralModel (sp p) (hs p))).2.2.2.2 c.L w E v lw).1
    sp₂ := fun p => (((hS c.k c.D c.Ω _ c.𝒪 (m p).T (m p).ρ c.i.t (tq p)).2 ((m p).toIntegralModel (sp p) (hs p))).2.2.2.2 c.L w E v lw).2
    isog := fun p δ r hb => by
      obtain ⟨φ, h, hred⟩ := hM c.k c.D c.L w E v lw c.Ω _ c.𝒪 (m p).T (m (p.1, p.2 * δ)).T (m p).ρ (m (p.1, p.2 * δ)).ρ c.i.t
        (tq p) (tq (p.1, p.2 * δ)) ((m p).toIntegralModel (sp p) (hs p)) ((m (p.1, p.2 * δ)).toIntegralModel (sp _) (hs _)) δ r c.algQ (l_zero c)
        (m p).nf (m _).nf c.ht (t_pos c) (hrel p δ) hb
      exact ⟨φ, hred, lvl_of hS (m p) (m _) (hs p) (hs _) lw δ r hb φ h⟩
    redJ := fun j J p _ h4 δ hδ z φ hpt hrep =>
      isReduction_heckeCorrespondence_point hO hS hM hT hR (m p) (m _) (hs p) (hs _) lw J δ ((hLat E v c.L.l lw.deg).2.1 j h4 δ hδ).1 z φ hpt hrep }⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace CocycleRulesPointwise
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {S' : Sh i' s₀} {ω : Coc S.X}

theorem evalAt_cocycle_left (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry)
    (ac : Act) (rc : RelCalc) (rg : RigidRel) {δ : D.G} {o : HodgeBundleLieFrames S ω} {p₁ p₂ : S'.X ⟶ S.X} (hp₁ : HeckePointDescription S S' 1 p₁)
    (hp₂ : HeckePointDescription S S' δ p₂) {θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ}
    (hR : ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ) (a a₁ a' : ω.I) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {σ : R →+* Ω} (hσ : Function.Injective σ) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm σ)
    (h1 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) (h2 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a₁ ⊓ p₂ ⁻¹ᵁ ω.U a'))
    (h3 : ⊤ ≤ (y ≫ p₁) ⁻¹ᵁ (ω.U a ⊓ ω.U a₁)) :
    evalAt y _ h1 (θ a a' : Γ(S'.X, _)) =
      evalAt (y ≫ p₁) _ h3 (ω.c a a₁ : Γ(S.X, _)) * evalAt y _ h2 (θ a₁ a' : Γ(S'.X, _)) := by
  obtain ⟨m, -, hR⟩ := hR
  obtain ⟨p, p', u', u₁, u₂, hp, hu', hpp', hu₁, hu₂, e₁, e₂⟩ := GenericFibrePointData.data_at hs₀ lc en ac rc hp₁ hp₂ hσ y hy
  obtain ⟨φ₁, φ₁', v₁, d₁, g₁, g₁', B₁, B₁', M, x1, x1', bc1, bc1', t1, t1', hM, hdet⟩ :=
    GenericFibrePointData.chart_at ob hs o a a₁ (y ≫ p₁) h3
  have hx2 : ⊤ ≤ (y ≫ p₂) ⁻¹ᵁ (ω.U a' ⊓ ω.U a') := fun z hz => ⟨(h1 hz).2, (h1 hz).2⟩
  obtain ⟨φ₂, -, v₂, d₂, g₂, -, B₂, -, -, x2, -, bc2, -, t2, -, -, -⟩ := GenericFibrePointData.chart_at ob hs o a' a' (y ≫ p₂) hx2
  obtain ⟨s₁, hs₁⟩ := GenericFibrePointData.exists_isLevelImageBy_chart_object o a bc1 hu₁ (by rw [← Category.assoc, ← x1]; simpa only [Category.assoc] using e₁)
  obtain ⟨s₂, hs₂⟩ := GenericFibrePointData.exists_isLevelImageBy_chart_object o a' bc2 hu₂ (by rw [← Category.assoc, ← x2]; simpa only [Category.assoc] using e₂)
  have hf : y ≫ p₁ ≫ S.f = spm σ := by rw [hp₁.1, hy]
  have hc : y ≫ (Iso.refl S'.X).hom ≫ S'.c = S'.pt σ u' := by rw [Iso.refl_hom, Category.id_comp]; exact hu'
  obtain ⟨φ, Dφ, N, hφ, hD, hN, hθ₁⟩ := hR Ω y a a' h1 φ₁ φ₂ v₁ v₂ d₁ d₂ g₁ g₂ B₁ B₂ σ p p' u' s₁ s₂ x1 x2
    bc1 bc2 t1 t2 hf hσ hp hc hpp' hs₁ hs₂
  obtain ⟨φ', Dφ', N', hφ', hD', hN', hθ₂⟩ := hR Ω y a₁ a' h2 φ₁' φ₂ v₁ v₂ d₁ d₂ g₁' g₂ B₁' B₂ σ p p' u' s₁ s₂ x1'
    x2 bc1' bc2 t1' t2 hf hσ hp hc hpp' hs₁ hs₂
  obtain rfl : φ = φ' := rg k D i Ω (σ.comp s₀) δ p v₁ v₂ s₁ φ φ' hs₁ fun x => (hφ x).trans (hφ' x).symm
  obtain rfl : Dφ = Dφ' := (lieD_holds Ω D.g D.g v₁.X v₂.X d₁ d₂ φ).unique hD hD'
  rw [hθ₁, hθ₂, ← hdet]
  exact GenericFibrePointData.det_left Dφ B₂ hM hN hN'

theorem evalAt_cocycle_right (ob : ObjectBaseChange₂) (hs : IsUnit (s₀ D.dis)) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry)
    (ac : Act) (rc : RelCalc) (rg : RigidRel) {δ : D.G} {o : HodgeBundleLieFrames S ω} {p₁ p₂ : S'.X ⟶ S.X} (hp₁ : HeckePointDescription S S' 1 p₁)
    (hp₂ : HeckePointDescription S S' δ p₂) {θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ}
    (hR : ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ) (a a' a₂ : ω.I) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {σ : R →+* Ω} (hσ : Function.Injective σ) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm σ)
    (h1 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) (h2 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a₂))
    (h3 : ⊤ ≤ (y ≫ p₂) ⁻¹ᵁ (ω.U a' ⊓ ω.U a₂)) :
    evalAt y _ h2 (θ a a₂ : Γ(S'.X, _)) =
      evalAt y _ h1 (θ a a' : Γ(S'.X, _)) * evalAt (y ≫ p₂) _ h3 (ω.c a' a₂ : Γ(S.X, _)) := by
  obtain ⟨m, -, hR⟩ := hR
  obtain ⟨p, p', u', u₁, u₂, hp, hu', hpp', hu₁, hu₂, e₁, e₂⟩ := GenericFibrePointData.data_at hs₀ lc en ac rc hp₁ hp₂ hσ y hy
  obtain ⟨φ₂, φ₂', v₂, d₂, g₂, g₂', B₂, B₂', M, x2, x2', bc2, bc2', t2, t2', hM, hdet⟩ :=
    GenericFibrePointData.chart_at ob hs o a' a₂ (y ≫ p₂) h3
  have hx1 : ⊤ ≤ (y ≫ p₁) ⁻¹ᵁ (ω.U a ⊓ ω.U a) := fun z hz => ⟨(h1 hz).1, (h1 hz).1⟩
  obtain ⟨φ₁, -, v₁, d₁, g₁, -, B₁, -, -, x1, -, bc1, -, t1, -, -, -⟩ := GenericFibrePointData.chart_at ob hs o a a (y ≫ p₁) hx1
  obtain ⟨s₁, hs₁⟩ := GenericFibrePointData.exists_isLevelImageBy_chart_object o a bc1 hu₁ (by rw [← Category.assoc, ← x1]; simpa only [Category.assoc] using e₁)
  obtain ⟨s₂, hs₂⟩ := GenericFibrePointData.exists_isLevelImageBy_chart_object o a' bc2 hu₂ (by rw [← Category.assoc, ← x2]; simpa only [Category.assoc] using e₂)
  have hf : y ≫ p₁ ≫ S.f = spm σ := by rw [hp₁.1, hy]
  have hc : y ≫ (Iso.refl S'.X).hom ≫ S'.c = S'.pt σ u' := by rw [Iso.refl_hom, Category.id_comp]; exact hu'
  obtain ⟨φ, Dφ, N, hφ, hD, hN, hθ₁⟩ := hR Ω y a a' h1 φ₁ φ₂ v₁ v₂ d₁ d₂ g₁ g₂ B₁ B₂ σ p p' u' s₁ s₂ x1 x2
    bc1 bc2 t1 t2 hf hσ hp hc hpp' hs₁ hs₂
  obtain ⟨φ', Dφ', N', hφ', hD', hN', hθ₂⟩ := hR Ω y a a₂ h2 φ₁ φ₂' v₁ v₂ d₁ d₂ g₁ g₂' B₁ B₂' σ p p' u' s₁ s₂ x1
    x2' bc1 bc2' t1 t2' hf hσ hp hc hpp' hs₁ hs₂
  obtain rfl : φ = φ' := rg k D i Ω (σ.comp s₀) δ p v₁ v₂ s₁ φ φ' hs₁ fun x => (hφ x).trans (hφ' x).symm
  obtain rfl : Dφ = Dφ' := (lieD_holds Ω D.g D.g v₁.X v₂.X d₁ d₂ φ).unique hD hD'
  rw [hθ₁, hθ₂, ← hdet]
  exact GenericFibrePointData.det_right Dφ B₂'.linearIndependent hM hN hN'


theorem ev_res {X : SmallScheme₄} {T : Type} [CommRing T] (x : Sp T ⟶ X) {U V : X.Opens} (hV : V ≤ U) (h : ⊤ ≤ x ⁻¹ᵁ V)
    (s : Γ(X, U)) : evalAt x V h (UniformisedCompactification.restrictSection₂ hV s) = evalAt x U (h.trans (Scheme.Hom.preimage_mono _ hV)) s :=
  UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res x hV h _ s

theorem ev_app {X Y : SmallScheme₄} {T : Type} [CommRing T] (x : Sp T ⟶ X) (f : X ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ (f ⁻¹ᵁ U))
    (s : Γ(Y, U)) : evalAt x _ h (f.app U s) = evalAt (x ≫ f) U (fun _ hz => h hz) s := by
  rw [UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp x f le_rfl h _ s, Scheme.Hom.app_eq_appLE]

end CocycleRulesPointwise


theorem thetaGlob_of (tl : ThetaLoc) (sp : SecPts) (rg : RigidRel) (ob : ObjectBaseChange₂) (lc : LevelStructureCalculus) (en : Entry) (ac : Act)
    (rc : RelCalc) : ThetaGlob := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' ω o p₁ p₂ hs₀ hok hok' hm hm' hsm hsm' hK hδ hp₁ hp₂ hM
  obtain ⟨θ, hD, hR⟩ := tl k D i i' δ R s₀ S S' ω o p₁ p₂ hs₀ hok hok' hm hm' hsm hsm' hK hδ hp₁ hp₂ hM
  refine ⟨θ, fun a a₁ a' => ?_, fun a a' a₂ => ?_, hD, hR⟩
  · apply sp k D i' R s₀ S' hs₀ hok' hm'
    intro Ω _ _ _ σ y h hσ hy
    rw [CocycleRulesPointwise.ev_res, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_app]
    exact CocycleRulesPointwise.evalAt_cocycle_left ob hok.2.2 hs₀ lc en ac rc rg hp₁ hp₂ hR a a₁ a' hσ y hy _ _ _
  · apply sp k D i' R s₀ S' hs₀ hok' hm'
    intro Ω _ _ _ σ y h hσ hy
    rw [CocycleRulesPointwise.ev_res, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_app]
    exact CocycleRulesPointwise.evalAt_cocycle_right ob hok.2.2 hs₀ lc en ac rc rg hp₁ hp₂ hR a a' a₂ hσ y hy _ _ _
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open scoped TensorProduct
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS)
open _root_.UnitaryShimuraModels.AbS
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
namespace TangentBasisChart
theorem lie_equiv {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (t : Hom X Y) [IsIso (Hom.m t)] (d : X.Lie)
    (e : Y.Lie) : ∃ D : d.V ≃ₗ[R] e.V, Lie.IsDifferentialOf d e t (D : d.V →ₗ[R] e.V) := by
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t
  obtain ⟨A, hA, -⟩ := _root_.UnitaryShimuraModels.lieD_holds R g g X Y d e t
  obtain ⟨B, hB, -⟩ := _root_.UnitaryShimuraModels.lieD_holds R g g Y X e d ι
  have h1 : Hom.comp ι t = 1 • Hom.id X := by
    rw [one_nsmul]
    exact Hom.ext' (by rw [Hom.comp_m, hι]; exact IsIso.hom_inv_id _)
  have h2 : Hom.comp t ι = 1 • Hom.id Y := by
    rw [one_nsmul]
    exact Hom.ext' (by rw [Hom.comp_m, hι]; exact IsIso.inv_hom_id _)
  have e1 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.dcomp_eq _root_.UnitaryShimuraModels.lieD_holds d e t ι 1 A B hA hB h1
  have e2 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.dcomp_eq _root_.UnitaryShimuraModels.lieD_holds e d ι t 1 B A hB hA h2
  rw [one_nsmul] at e1 e2
  exact ⟨LinearEquiv.ofLinearMap A B e2 e1, hA⟩
theorem tan_basis {T T' : Type} [CommRing T] [CommRing T'] {g : ℕ} {X : AbS T g} {X₁ : AbS T' g} {ψ : T →+* T'}
    {a : X₁.A ⟶ X.A} (hb : _root_.UnitaryShimuraModels.AbS.IsBC ψ X X₁ a) (d : X.Lie) (d₁ : X₁.Lie) {n : ℕ}
    (f : Module.Basis (Fin n) T d.V) : ∃ b : Module.Basis (Fin n) T' d₁.V, _root_.UnitaryShimuraModels.IsTangentBaseChange ψ d d₁ a f b := by
  let _ := ψ.toAlgebra
  obtain ⟨e, h1, -⟩ := _root_.UnitaryShimuraModels.Om.tan_e hb d d₁
  refine ⟨(Algebra.TensorProduct.basis T' f).map e, _root_.UnitaryShimuraModels.Om.tangentBaseChange_iff_forall.2 fun j => ?_⟩
  simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact h1 (f j)
theorem chart_object_isLevelImageBy {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i : IwahoriModel.SG.Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} (o : IwahoriModel.SG.HodgeBundleLieFrames S ω) (a : ω.I)
    {χ : Γ(S.X, ω.U a) →+* ℂ} {v : IwahoriModel.SG.NaiveModuliObject i ℂ} {g : v.X.A ⟶ (o.u a).X.A} (hBC : (o.u a).IsNaiveObjectBaseChange χ v g)
    {ψ : R →+* ℂ} {s : 𝓞 k →+* ℂ} {p : IwahoriModel.SG.InfiniteLevelPoint D s} {ob : IwahoriModel.SG.NaiveModuliObject i ℂ} (hl : IwahoriModel.SG.IsImageAtLevel i p ob)
    (hpt : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt ψ ob) :
    χ.comp (o.str a) = ψ ∧ ∃ t, IwahoriModel.SG.IsLevelImageBy i p v t := by
  have e1 : S.pt (χ.comp (o.str a)) v = S.pt ψ ob := by
    rw [S.pt_bc (o.str a) χ (o.u a) v g hBC, ← o.hu a, hpt]
  have e2 : χ.comp (o.str a) = ψ := by
    have h := congrArg (· ≫ S.π) e1
    simp only [S.pt_over] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  refine ⟨e2, ?_⟩
  rw [e2] at e1
  obtain ⟨θ, hθ⟩ := (S.pt_iff ψ v ob).1 e1
  have := hθ.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ϑ, hϑ⟩ := hl
  exact ⟨_, IwahoriModel.SG.GenericFibrePointData.isLevelImageBy_comp_inv hθ hι hϑ⟩
end TangentBasisChart
theorem phiData : PhiData := by
  intro F _ _ _ c i R _ s₀ ψ S ω o a y Z x p ob hy hf hl hU hc
  have hχ : y = specMapOfRingHom₂ (_root_.UnitaryShimuraModels.Om.ev y (ω.U a) hy) ≫ (ω.aff a).fromSpec :=
    (_root_.UnitaryShimuraModels.Om.ev_spec y (ω.aff a) hy).symm
  generalize _root_.UnitaryShimuraModels.Om.ev y (ω.U a) hy = χ at hχ
  obtain ⟨v, g, hbc⟩ := (IwahoriModel.SG.objectBaseChange_of_hom_baseChange _root_.UnitaryShimuraModels.bcEx_holds _root_.UnitaryShimuraModels.bcHom_holds c.k c.D _ ℂ χ).1 i (o.u a)
  have hpt : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt ψ ob := by
    rw [← hc, hχ, Category.assoc]
  obtain ⟨hcomp, t, ht⟩ := TangentBasisChart.chart_object_isLevelImageBy o a hbc hl hpt
  obtain ⟨⟨e₁⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ c.D.g v.X
  obtain ⟨⟨d⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ c.D.g p.X
  obtain ⟨bs, hbs⟩ := TangentBasisChart.tan_basis hbc.1 (o.d a) e₁ (o.f a)
  obtain ⟨Γ, e, jR, hu, hJ, hL, hG, hη⟩ := hU
  obtain ⟨ℓ, hℓ⟩ := UnitarySimilitudeShimura.un0.1 c.D.g p.X d Γ e hu
  have := ht.1
  obtain ⟨Dt, hD⟩ := TangentBasisChart.lie_equiv t d e₁
  exact ⟨χ, v, e₁, g, bs, t, Γ, e, jR, d, ℓ, Dt, hχ, hcomp, hbc, hbs, ht, hu, hJ, hL, hG, hη, hℓ, hD⟩
end IwahoriModel.UnitaryUniformisation
end
end
