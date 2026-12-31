import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.PointFromIsogenyKernel
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.FiniteAlgebraLocalisation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (AbS Inv Sp spm tp IsOrderLinearHom SmallScheme₄ orderActionOnPoints)
open _root_.IwahoriModel.SG
open _root_.IwahoriModel.SG.Lvc
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
namespace TwoMarkingsIsomorphism
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : Lev D}

theorem mid_of_two_markings {p p' : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} {θ : Hom p.X u.X} {θ₂ : Hom p'.X u.X} (h : _root_.IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p u θ)
    (h₂ : _root_.IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p' u θ₂) (ψ : Hom u.X p'.X) (k₁ : Hom.m ψ ≫ Hom.m θ₂ = 𝟙 _)
    (k₂ : Hom.m θ₂ ≫ Hom.m ψ = 𝟙 _) : _root_.IwahoriModel.SG.Lvc.Mid i p p' (_root_.UnitaryShimuraModels.AbS.Hom.comp ψ θ) := by
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  obtain ⟨hθ', hl', hp', h1', h2'⟩ := h₂
  have hL : _root_.UnitaryShimuraModels.Inv u.u.pol := u.u.pol_isInvertible
  replace hp := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p.inv _)).1 hp).trans (cl_tensorPower p.inv _ _)
  replace hp' := ((lIso_pb_iff_pbc_cl_eq hL (invertible_tensorPower p'.inv _)).1 hp').trans (cl_tensorPower p'.inv _ _)
  rw [isOrderLinearHom_iff] at hl hl'
  simp only [_root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, _root_.CategoryTheory.Category.id_comp] at h1 h2 h1' h2'
  have e : Hom.m (_root_.UnitaryShimuraModels.AbS.Hom.comp ψ θ) ≫ Hom.m θ₂ = Hom.m θ := by
    rw [Hom.comp_m, Category.assoc, k₁, _root_.CategoryTheory.Category.comp_id]
  have : IsIso (Hom.m ψ) := ⟨⟨Hom.m θ₂, k₁, k₂⟩⟩
  refine ⟨by rw [Hom.comp_m]; infer_instance, isOrderLinearHom_iff.2 fun b => ?_, ?_,
    fun j => _root_.Subtype.ext ?_, fun j => _root_.Subtype.ext ?_⟩
  · rw [← cancel_mono (Hom.m θ₂), Category.assoc, Category.assoc, hl', e, reassoc_of% e, hl]
  · rw [← hp', picPullback_comp, e, hp]
  · rw [← cancel_mono (Hom.m θ₂), Hom.app_val, Category.assoc, e, h1, h1']
  · rw [← cancel_mono (Hom.m θ₂), Hom.app_val, Category.assoc, e, h2, h2']

end TwoMarkingsIsomorphism

theorem realise_holds₂ (h : _root_.UnitaryVanishing.ModuliProblemHypotheses) (h3 : LocalGroupProperties) : TransportByRealization.Realise := by
  intro c Ω _ _ _ s u q θ k hq hk
  have hδ : c.inc k ∈ c.i.K := ((h3 c).2.2.1 k).2 hk
  have hu : IsUnit ((s.comp c.s₀) c.D.dis) := by rw [RingHom.comp_apply]; exact c.ok.2.2.map s
  obtain ⟨p, hr⟩ := h.act c.k c.D Ω (s.comp c.s₀) q (c.inc k) hu
  obtain ⟨u', θ₂, hθ₂⟩ := h.entry c.k c.D Ω (s.comp c.s₀) c.i p
  have hiso : u.Iso u' :=
    ((h.lvCalc c.k c.D Ω (s.comp c.s₀) c.i hu).2.2 q p u u' ⟨θ, hq⟩ ⟨θ₂, hθ₂⟩).2 ⟨_, hδ, hr⟩
  obtain ⟨ψ, hψ, hrest⟩ := hiso
  have := hψ
  obtain ⟨ι, hι⟩ := exists_inv ψ
  have hp : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p u (_root_.UnitaryShimuraModels.AbS.Hom.comp ι θ₂) := IwahoriModel.SG.GenericFibrePointData.isLevelImageBy_comp_inv ⟨hψ, hrest⟩ hι hθ₂
  refine ⟨p, _root_.UnitaryShimuraModels.AbS.Hom.comp ι θ₂, hp, fun y => ?_⟩
  have := hp.1
  obtain ⟨κ, hκ⟩ := exists_inv (_root_.UnitaryShimuraModels.AbS.Hom.comp ι θ₂)
  have k₁ : Hom.m κ ≫ Hom.m (_root_.UnitaryShimuraModels.AbS.Hom.comp ι θ₂) = 𝟙 _ := by simp [hκ]
  have k₂ : Hom.m (_root_.UnitaryShimuraModels.AbS.Hom.comp ι θ₂) ≫ Hom.m κ = 𝟙 _ := by simp [hκ]
  obtain ⟨a, ha, r, e⟩ := UnitaryCusps.IsogenyKernelRecognition.mid_rel' (TwoMarkingsIsomorphism.mid_of_two_markings hq hp κ k₁ k₂)
  have hrc := h.relCalc c.k c.D Ω (s.comp c.s₀)
  have a1 : a = c.inc k := by
    have r2 := hrc.2.1 a (c.inc k)⁻¹ q p q r (hrc.2.2.1 _ _ _ hr)
    exact mul_inv_eq_one.1 (hrc.2.2.2.2.2 c.i _ q (c.i.K.mul_mem ha (c.i.K.inv_mem hδ)) r2)
  subst a1
  have e1 := e y
  rw [Hom.comp_app] at e1
  have kk : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) (x : u.X.Pt t), _root_.UnitaryShimuraModels.AbS.Hom.app (_root_.UnitaryShimuraModels.AbS.Hom.comp ι θ₂) t (_root_.UnitaryShimuraModels.AbS.Hom.app κ t x) = x :=
    fun t x => _root_.Subtype.ext (by simp [hκ])
  rw [← e1, kk]

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace ConstantKernelTransport
theorem val_nsmul {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {T : SmallScheme₄} {t t' : T ⟶ Sp R} (h : t = t')
    (x : X.Pt t) (y : X.Pt t') (e : x.1 = y.1) (n : ℕ) : (n • x).1 = (n • y).1 := by
  subst h; rw [Subtype.ext e]
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ}
theorem primary_hom_app {R : Type} [CommRing R] {X Y : AbelianSchemeWithAction O R g} {φ : Hom X.X Y.X} (hφ : IsOrderLinearHom X.i Y.i φ) {u : W} {S : SmallScheme₄}
    {t : S ⟶ Sp R} {x : X.X.Pt t} (hx : L.IsPrimaryPoint X u x) : L.IsPrimaryPoint Y u (Hom.app φ t x) := by
  obtain ⟨n, h1, h2⟩ := hx
  refine ⟨n, by rw [← map_nsmul, h1, map_zero], ?_⟩
  show Hom.app (End.h (Y.i _)) t (Hom.app φ t x) = 0
  rw [← Hom.comp_app, ← hφ, Hom.comp_app]
  exact (congrArg (Hom.app φ t) h2).trans (map_zero _)
theorem tw_lin {R : Type} [CommRing R] [IsNoetherianRing R] (K : IwahoriModel.LocalIsogenyCalculus) (hl : (L.l : R) = 0) {X X' Y Y' : AbelianSchemeWithAction O R g}
    (τ : L.FrobeniusTwistData₃ 1 X X') (τ' : L.FrobeniusTwistData₃ 1 Y Y') {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f')
    (hf : IsOrderLinearHom X.i Y.i f) : IsOrderLinearHom X'.i Y'.i f' := by
  have hT := (K.tw O W L g R hl).2.2 1 X X' τ
  have hT' := (K.tw O W L g R hl).2.2 1 Y Y' τ'
  have hfm := (hT.2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm
  intro b
  have hx := (hT.2.2.2.2.2.2.2 X X' τ).2.2 _ _ (τ.lin b)
  have hy := (hT'.2.2.2.2.2.2.2 Y Y' τ').2.2 _ _ (τ'.lin b)
  refine OrderActionQuasiInverse.cancel hT.1.2 ?_
  rw [Hom.comp_assoc, ← hx.1, ← Hom.comp_assoc, ← hfm.1, Hom.comp_assoc, hf b, ← Hom.comp_assoc, hy.1,
    Hom.comp_assoc, hfm.1, Hom.comp_assoc]
section tr
variable {κ : Type} [Field κ] [IsAlgClosed κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M]
  [IsCentralScalar κ M] [Module.Finite κ M]
theorem primary_twist_of_primary_image {Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L Y) (u : W) (A : Type) [CommRing A]
    [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A] [IsScalarTower κ (TrivSqZeroExt κ M) A]
    (x : D.X'.X.P A) (x₀ : D.X₀'.X.P A) (hx : x₀.1 = x.1 ≫ D.k) (hp : L.IsPrimaryPoint D.X₀' u x₀) : L.IsPrimaryPoint D.X' u x := by
  obtain ⟨n, h1, h2⟩ := hp
  have ht : spm (algebraMap (TrivSqZeroExt κ M) A) ≫ spm (inT κ M) = spm (algebraMap κ A) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact (IsScalarTower.algebraMap_eq κ _ A).symm
  have hb := D.isBaseChange₂.bc
  refine ⟨n, UnitaryAlgebraSetting.pt_ext hb ?_, UnitaryAlgebraSetting.pt_ext hb ?_⟩
  · rw [← UnitaryAlgebraSetting.toB_val hb, ← UnitaryAlgebraSetting.toB_val hb, map_nsmul, map_zero,
      val_nsmul ht _ x₀ (by rw [UnitaryAlgebraSetting.toB_val, hx]), h1]
    exact ZeroDirectionBaseChange.zero_val _ ht.symm
  · show (x.1 ≫ Hom.m (End.h (D.X'.i _))) ≫ D.k = (0 : D.X'.X.P A).1 ≫ D.k
    rw [Category.assoc, D.isBaseChange₂.lin, ← Category.assoc, ← hx]
    have e : (orderActionOnPoints D.X₀'.i ((1 - L.e u) ^ n) x₀).1 = x₀.1 ≫ Hom.m (End.h (D.X₀'.i ((1 - L.e u) ^ n))) := rfl
    rw [← e, h2, ← UnitaryAlgebraSetting.toB_val hb, map_zero]
    exact ZeroDirectionBaseChange.zero_val _ ht.symm
theorem transport' (K : IwahoriModel.LocalIsogenyCalculus) (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    (DX : SquareZeroDeformation L X) (DY : SquareZeroDeformation L Y) (u : W) (I : Ideal (TrivSqZeroExt κ M)) (ρ : Hom Y.X X.X) (hρ : IsOrderLinearHom Y.i X.i ρ)
    (hinj : ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A]
      [IsScalarTower κ (TrivSqZeroExt κ M) A] (x : DY.X'.X.P A) (x₀ : DY.X₀'.X.P A),
      I ≤ RingHom.ker (algebraMap _ A) → x₀.1 = x.1 ≫ DY.k → L.KernelAtPlace u DY.τ₀.V A x₀ →
      Hom.app ρ _ (Hom.app DY.τ.V _ x) = 0 → Hom.app DY.τ.V _ x = 0)
    (hX : DX.KillsConstantKernel₂ u I) : DY.KillsConstantKernel₂ u I := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hS : (L.l : TrivSqZeroExt κ M) = 0 := DeformationMap.char_S hl
  intro A _ _ _ _ x x₀ hI hx hK
  obtain ⟨ρ₀, ρ₀', ρ', h1, h2, h3, h4⟩ := (hD O W L g κ M hl).2 Y X DY DX ρ
  have hT := (K.tw O W L g _ hS).2.2 1 Y DY.X' DY.τ
  have hT₀ := (K.tw O W L g κ hl).2.2 1 DY.X₀ DY.X₀' DY.τ₀
  have e1 := (hT.2.2.2.2.2.2.2 X DX.X' DX.τ).2.2 ρ ρ' h3
  have e0 := (hT₀.2.2.2.2.2.2.2 DX.X₀ DX.X₀' DX.τ₀).2.2 ρ₀ ρ₀' h2
  have hl0 : IsOrderLinearHom DY.X₀.i DX.X₀.i ρ₀ := (((K.bc O W L g _ κ (fsT κ M)).2 Y X X DY.X₀ DX.X₀ DX.X₀ DY.e₀ DX.e₀ DX.e₀
    DY.bc₀ DX.bc₀ DX.bc₀).2.2 ρ ρ₀ h1).1 hρ
  have hl0' : IsOrderLinearHom DY.X₀'.i DX.X₀'.i ρ₀' := tw_lin K hl DY.τ₀ DX.τ₀ h2 hl0
  have k1 : Hom.app DX.τ.V _ (Hom.app ρ' _ x) = 0 := by
    refine hX A _ (Hom.app ρ₀' _ x₀) hI ?_ ⟨?_, primary_hom_app hl0' hK.2⟩
    · simp only [Hom.app_val]; rw [hx, Category.assoc, Category.assoc, h4]
    · rw [← Hom.comp_app, ← e0.2.1, Hom.comp_app, hK.1, map_zero]
  have k2 : Hom.app ρ _ (Hom.app DY.τ.V _ x) = 0 := by rw [← Hom.comp_app, e1.2.1, Hom.comp_app, k1]
  exact hinj A x x₀ hI hx hK k2
theorem transport (K : IwahoriModel.LocalIsogenyCalculus) (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    (DX : SquareZeroDeformation L X) (DY : SquareZeroDeformation L Y) (u : W) (I : Ideal (TrivSqZeroExt κ M)) (ρ : Hom Y.X X.X) (hρ : IsOrderLinearHom Y.i X.i ρ)
    (hinj : ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] (z : Y.X.P A), L.IsPrimaryPoint Y u z →
      Hom.app ρ _ z = 0 → z = 0)
    (hX : DX.KillsConstantKernel₂ u I) : DY.KillsConstantKernel₂ u I := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hS : (L.l : TrivSqZeroExt κ M) = 0 := DeformationMap.char_S hl
  have hT := (K.tw O W L g _ hS).2.2 1 Y DY.X' DY.τ
  exact transport' K hD hl DX DY u I ρ hρ (fun A _ _ _ _ x x₀ _ hx hK h0 =>
    hinj A _ (primary_hom_app hT.2.1.1 (primary_twist_of_primary_image DY u A x x₀ hx hK.2)) h0) hX
theorem red_zero {Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L Y) (A : Type) [CommRing A]
    [Algebra (TrivSqZeroExt κ M) A] [Algebra κ A] [IsScalarTower κ (TrivSqZeroExt κ M) A]
    (x : D.X'.X.P A) (x₀ : D.X₀'.X.P A) (hx : x₀.1 = x.1 ≫ D.k) (h0 : Hom.app D.τ₀.V _ x₀ = 0) :
    P.map Y.X (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) (Ideal.map (algebraMap _ A) (RingHom.ker (fsT κ M))))
      (Hom.app D.τ.V _ x) = 0 := by
  set J := Ideal.map (algebraMap (TrivSqZeroExt κ M) A) (RingHom.ker (fsT κ M))
  have hal : (algebraMap κ (A ⧸ J)).comp (fsT κ M) = algebraMap (TrivSqZeroExt κ M) (A ⧸ J) := by
    refine RingHom.ext fun y => ?_
    rw [RingHom.comp_apply, ← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, IsScalarTower.algebraMap_apply κ (TrivSqZeroExt κ M) A, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, map_sub]
    have := congrArg (fun φ => φ (fsT κ M y)) (DeformationMap.fs_in (κ := κ) (M := M))
    simp only [RingHom.comp_apply, RingHom.id_apply] at this
    rw [← this]; simp
  have hspm : spm (algebraMap κ (A ⧸ J)) ≫ spm (fsT κ M) = spm (algebraMap (TrivSqZeroExt κ M) (A ⧸ J)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
  have p1 := (P.map D.X'.X (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) J) x).2
  have p0 := (P.map D.X₀'.X (Ideal.Quotient.mkₐ κ J) x₀).2
  have e1 : (P.map D.X'.X (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) J) x).1 =
      (P.map D.X₀'.X (Ideal.Quotient.mkₐ κ J) x₀).1 ≫ D.s := by
    refine D.isBaseChange₂.bc.pb.hom_ext ?_ ?_
    · rw [Category.assoc, D.sk, Category.comp_id]
      show (spm _ ≫ x.1) ≫ D.k = spm _ ≫ x₀.1
      rw [Category.assoc, hx]; rfl
    · rw [p1, Category.assoc, D.baseChangeStatement₂.bc.pb.w, ← Category.assoc, p0, hspm]
  have e2 : (P.map D.X₀'.X (Ideal.Quotient.mkₐ κ J) x₀).1 ≫ Hom.m D.τ₀.V = (0 : D.X₀.X.P (A ⧸ J)).1 := by
    have := congrArg Subtype.val (congrArg (P.map D.X₀.X (Ideal.Quotient.mkₐ κ J)) h0)
    rw [map_zero] at this
    exact (Category.assoc _ _ _).trans this
  apply Subtype.ext
  show _ ≫ x.1 ≫ Hom.m D.τ.V = _
  rw [← Category.assoc]
  change (P.map D.X'.X (Ideal.Quotient.mkₐ (TrivSqZeroExt κ M) J) x).1 ≫ _ = _
  rw [e1, Category.assoc, D.sV, ← Category.assoc, e2, ← UnitaryAlgebraSetting.toB_val D.bc₀.bc, map_zero]
  exact ZeroDirectionBaseChange.zero_val _ hspm
theorem kill_eqv (K : IwahoriModel.LocalIsogenyCalculus) (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    (f : Hom X.X Y.X) (hq : IsLinearQuasiInvertible f) (r : ℕ) (u : W) (he : L.Eqv u f (L.mul X r)) (DX : SquareZeroDeformation L X) (DY : SquareZeroDeformation L Y)
    (I : Ideal (TrivSqZeroExt κ M)) (hX : DX.KillsConstantKernel₂ u I) : DY.KillsConstantKernel₂ u I := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  obtain ⟨⟨b, ρ, hb, hρ⟩, ⟨b₂, ρ₂, hb₂, hρ₂⟩⟩ := he
  have hdv := K.dv O W L g (TrivSqZeroExt κ M)
  have hq1 : IsLinearQuasiInvertible (Hom.comp ρ f) := by
    rw [← hρ]; exact OrderActionQuasiInverse.q_comp (OrderActionQuasiInverse.q_act X ((hdv.1 u).2.2.2.2.1 b hb)) (IsogenyDegreeFrobenius.q_mul L X r)
  have hqρ : IsLinearQuasiInvertible ρ := OrderActionQuasiInverse.q_cancel hq hq1
  have hid : L.DividesAtPlace u ρ (Hom.id Y.X) := by
    refine ⟨b₂ * b, ρ₂, (hdv.1 u).2.2.1 _ _ hb₂ hb, OrderActionQuasiInverse.cancel hq.2 ?_⟩
    rw [Hom.id_comp, ← hq.1, OrderActionQuasiInverse.act_mul, ← Hom.comp_assoc, hρ₂, Hom.comp_assoc, hρ, Hom.comp_assoc]
  have hlid : IsOrderLinearHom Y.i Y.i (Hom.id _) := fun b' => by
    rw [Hom.id_comp, Hom.comp_id]
  have hle := ((hdv.2.2.2.2.2 u _ _ _ ρ (Hom.id _) hqρ hlid).1).mp hid
  refine transport K hD hl DX DY u I ρ hqρ.1 (fun A _ _ z hz h0 => ?_) hX
  have := (hle A z ⟨h0, hz⟩).1
  rwa [show Hom.app (Hom.id _) _ z = z from Subtype.ext (Category.comp_id _)] at this
theorem kill_off (K : IwahoriModel.LocalIsogenyCalculus) (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι) (DX : SquareZeroDeformation L X) (a : ℕ) (ha : a ∈ Φ.J v)
    (DY : SquareZeroDeformation L ((Φ.C v).y a).Y) (u : W) (hu : u ≠ Φ.w v) (hu' : u ≠ L.c (Φ.w v)) (I : Ideal (TrivSqZeroExt κ M))
    (hX : DX.KillsConstantKernel₂ u I) : DY.KillsConstantKernel₂ u I := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have hA := ((Φ.C v).typ a ha).2.toAtW
  have hq : IsLinearQuasiInvertible ((Φ.C v).y a).f :=
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y a).c ((Φ.C v).y a).c).2 1 _ hA).1
  exact kill_eqv K hD hl _ hq 1 u (hA.off u hu hu') DX DY I hX
theorem kill_ends (K : IwahoriModel.LocalIsogenyCalculus) (hD : DeformationDataExists) (hl : (L.l : κ) = 0) {t : ℕ} {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g}
    {c : Cl.Pic X.X.A} {ι : Type} (Φ : Fam L t X c ι) (v : ι) (DX : SquareZeroDeformation L X) (a : ℕ) (ha : a ∈ Φ.J v)
    (hae : a = 0 ∨ a = 2 * Rank.r) (DY : SquareZeroDeformation L ((Φ.C v).y a).Y) (I : Ideal (TrivSqZeroExt κ M))
    (hX : DX.KillsConstantKernel₂ (Φ.w v) I) : DY.KillsConstantKernel₂ (Φ.w v) I := by
  have := DeformationMap.noeth (κ := κ) (M := M)
  have ht := ((Φ.C v).typ a ha).2
  have hq : IsLinearQuasiInvertible ((Φ.C v).y a).f :=
    ((K.atPlace₃ O W L g _ (Φ.w v) X _ _ c ((Φ.C v).y a).c ((Φ.C v).y a).c).2 1 _ ht.toAtW).1
  have hg := K.dg O W L g (TrivSqZeroExt κ M) (Φ.w v) X _ X _ hq
  rcases hae with rfl | rfl
  · have h0 : L.HasKernelDegreeAtPlace (Φ.w v) ((Φ.C v).y 0).f 0 := by simpa using ht.dg
    have hdv := hg.2.2.2.2.1.mp h0
    refine kill_eqv K hD hl _ hq 0 _ ⟨?_, ⟨1, ((Φ.C v).y 0).f, (K.dv O W L g (TrivSqZeroExt κ M)).1 _ |>.1, ?_⟩⟩ DX DY I hX
    · show L.DividesAtPlace _ _ (L.l ^ 0 • Hom.id X.X); rw [pow_zero, one_smul]; exact hdv
    · simp [OrderActionQuasiInverse.act_one, Hom.comp_id]
  · have h2 : L.HasKernelDegreeAtPlace (Φ.w v) ((Φ.C v).y (2 * Rank.r)).f (2 * Rank.r) := by simpa using ht.dg
    have hb := (hg.2.2.2.1 (L.mul X 1) _ _ (IsogenyDegreeFrobenius.q_mul L X 1) h2 (Φ.C v).hgt ht.dv).2 rfl
    exact kill_eqv K hD hl _ hq 1 _ ⟨ht.dv, hb⟩ DX DY I hX
theorem sq_zero (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A] :
    Ideal.map (algebraMap _ A) (RingHom.ker (fsT κ M)) * Ideal.map (algebraMap _ A) (RingHom.ker (fsT κ M)) = ⊥ := by
  rw [← Ideal.map_mul]
  have h : RingHom.ker (fsT κ M) * RingHom.ker (fsT κ M) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    refine Submodule.mul_induction_on hy (fun p hp q hq => ?_) (fun p q hp hq => ?_)
    · rw [RingHom.mem_ker] at hp hq
      rw [Ideal.mem_bot]
      ext
      · simp [TrivSqZeroExt.fst_mul, show p.fst = 0 from hp]
      · simp [TrivSqZeroExt.snd_mul, show p.fst = 0 from hp, show q.fst = 0 from hq]
    · rw [Ideal.mem_bot] at hp hq ⊢; rw [hp, hq, add_zero]
  rw [h, Ideal.map_bot]
end tr
theorem mat_inj {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {n : Type} [Fintype n] [DecidableEq n]
    (m : Matrix n n R) (hm : IsUnit m.det) (t : n → N) (h : ∀ k, ∑ i, m k i • t i = 0) : t = 0 := by
  funext j
  have key : m.det • t j = ∑ k, m.adjugate j k • ∑ i, m k i • t i := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have e : ∀ i, ∑ k, m.adjugate j k * m k i = m.det * (1 : Matrix n n R) j i := fun i => by
      have := congrFun (congrFun (Matrix.adjugate_mul m) j) i
      rw [Matrix.mul_apply] at this
      rw [this, Matrix.smul_apply, smul_eq_mul]
    simp_rw [e, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [show ∑ k, m.adjugate j k • ∑ i, m k i • t i = 0 by simp [h]] at key
  exact (hm.smul_eq_zero).mp key
theorem lie_zero {R : Type} [CommRing R] {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    (N : Type) [AddCommGroup N] [Module R N] (D₁ : V →ₗ[R] V') (D₂ : V →ₗ[R] V) (Q₁ : V' →ₗ[R] V) (Q₂ : V →ₗ[R] V)
    (hQ : Q₁ ∘ₗ D₁ + Q₂ ∘ₗ D₂ = LinearMap.id) (t : N ⊗[R] V) (h1 : D₁.lTensor N t = 0)
    (h2 : D₂.lTensor N t = 0) : t = 0 := by
  have e : t = (Q₁ ∘ₗ D₁ + Q₂ ∘ₗ D₂).lTensor N t := by rw [hQ, LinearMap.lTensor_id, LinearMap.id_apply]
  rw [e, LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp, LinearMap.lTensor_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, map_zero, map_zero, add_zero]
theorem tau_app {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'} (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y)
    (D : d.V →ₗ[R] d'.V) (hD : Lie.IsDifferentialOf d d' φ D) (T : Type) [CommRing T] [Algebra R T] (I : Ideal T) (h : I * I = ⊥)
    (t : I ⊗[R] d.V) : Hom.app φ _ (d.τ T I h t) = d'.τ T I h (D.lTensor I t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [LinearMap.lTensor_tmul]; exact hD T I h a v
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
theorem chi_off {T : Type} [CommRing T] (E : PlaceEmbeddings L T) (hl : (L.l : T) = 0) {u w : W} (h : u ≠ w) :
    E.χ u (L.e w) = 0 := by
  obtain ⟨b, hb⟩ := L.e_orth u w h
  have hu : IsUnit (E.χ u (L.e u)) := E.un u _ (PlacesAboveResidueChar.unitAt_idempotent L u)
  have : E.χ u (L.e u) * E.χ u (L.e w) = 0 := by
    rw [← map_mul, hb, map_mul, map_natCast, hl, zero_mul]
  exact (hu.mul_right_eq_zero).mp this
theorem joint_inv {T : Type} [CommRing T] (hF : FrCalc) {E : PlaceEmbeddings L T} {Y Y' : AbelianSchemeWithAction O T g} (F : Frm E Y)
    (F' : Frm E Y') (w : W) (ρ : Hom Y.X Y'.X) (hρ : IsOrderLinearHom Y.i Y'.i ρ) (b : O) (hb : ∀ u, u ≠ w → E.χ u b = 1)
    (hdet : IsUnit (F.mat F' w ρ).det) : ∃ (Q₁ : F'.d.V →ₗ[T] F.d.V) (Q₂ : F.d.V →ₗ[T] F.d.V),
      Q₁ ∘ₗ dif F.d F'.d ρ + Q₂ ∘ₗ dif F.d F.d (End.h (Y.i b)) = LinearMap.id := by
  classical
  refine ⟨F'.β.constr T (fun p => if p.1 = w then ∑ j, (F.mat F' w ρ)⁻¹ j p.2 • F.β (w, j) else 0),
    F.β.constr T (fun p => if p.1 = w then 0 else F.β p), F.β.ext fun p => ?_⟩
  obtain ⟨u, i⟩ := p
  have hfr := (((hF O W L g T E u).1 Y Y' F F' ρ).2.2 hρ).1 i
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, F.eig, hfr, map_sum, map_smul,
    Module.Basis.constr_basis]
  by_cases hu : u = w
  · subst hu
    simp only [if_true, smul_zero, add_zero]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have e : ∀ j, ∑ k, F.mat F' u ρ k i * (F.mat F' u ρ)⁻¹ j k = (1 : Matrix (Fin Rank.r) (Fin Rank.r) T) j i :=
      fun j => by
        rw [← Matrix.nonsing_inv_mul _ hdet, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [e, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp [hu, hb u hu]
end ConstantKernelTransport
end UnitaryVanishing
end
end
