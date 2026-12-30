import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.TraceFormComplexStructure
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ComponentAction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.HodgeBound
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.BorelElements
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.Specialisation
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Matrix
noncomputable section
namespace IwahoriModel.TraceFormUniformisation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl _root_.UnitaryCusps _root_.IwahoriModel.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC}
  {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F} {s : ℝ}
theorem cplx_of_I {g : ℕ} (T : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (TI : ∀ z, T (I • z) = I • T z) :
    ∃ T₀ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ z, T₀ z = T z := by
  have sm : ∀ (a : ℂ) (z : Fin g → ℂ), a • z = a.re • z + a.im • I • z := fun a z => by
    ext i; simp [Complex.ext_iff]; ring
  exact ⟨⟨T.toAddHom, fun a z => by
    change T _ = a • T z
    rw [sm a z, sm a (T z), map_add, map_smul, map_smul, TI]⟩, fun z => rfl⟩
theorem frameComplexStructure_rational_equivariant {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {t : ℚ} (t0 : 0 < t) (ht : γ.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ.val = (t : F) • UnitaryLift.EvenFormMatrix Rank.r F)
    {h : UnitaryCusps.PlacewiseMatrix F} (hd : UnitaryCusps.placeDetProduct h ≠ 0) (hZ : IsNeg Z) (hZ' : Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) (v : HSp F) :
    ComplexPointsUniformised.gR γ (frameComplexStructure Z v) = frameComplexStructure Z' (ComplexPointsUniformised.gR γ v) := by
  funext w
  have hh : IsUnit (h w).det := isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 hd w (Finset.mem_univ _))
  have e := J_frame (z := Z w) (D := γ.val.map w.embedding) (h := h w) (c := (t : ℂ)) (by exact_mod_cast t0.ne')
    (sim_map ht w) (det_unit (hZ w)) hh
  subst hZ'
  change γ.val.map w.embedding *ᵥ (planeComplexStructure (Z w) *ᵥ v w) =
    planeComplexStructure (γ.val.map w.embedding * Z w * h w) *ᵥ (γ.val.map w.embedding *ᵥ v w)
  rw [mulVec_mulVec, mulVec_mulVec, e]
theorem theta_gamma {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {δ : c.D.G} (hx : x'.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1) (y) :
    thetaX c x' (γ.val *ᵥ y) = δ⁻¹ • thetaX c x y := by
  apply c.eV.injective
  rw [c.groupEquiv_smul]
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [← ComplexPointsUniformised.rat_mulVec, mulVec_mulVec, mulVec_mulVec, map_inv]
  congr 1
  have : (x'⁻¹ : GUa F).1 * rationalToAdelicGL₂ γ = ((c.eG δ)⁻¹ : GUa F).1 * (x⁻¹ : GUa F).1 := by
    simp only [Subgroup.coe_inv, hx]; group
  exact congrArg Units.val this
theorem rel_of_rational_similitude (u : PtData c p Z x s) (u' : PtData c p' Z' x' s) (hZ : IsNeg Z) {δ : c.D.G} {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F}
    (hγ : γ ∈ GUq F) {h : UnitaryCusps.PlacewiseMatrix F} (hd : UnitaryCusps.placeDetProduct h ≠ 0) (hZ' : Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h)
    (hx : x'.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1) : IwahoriModel.SG.Rel δ p p' := by
  obtain ⟨t, t0, ht⟩ := hγ
  have hJ := frameComplexStructure_rational_equivariant t0 ht hd hZ hZ'
  let TR : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) :=
    u'.jR.toLinearMap ∘ₗ (ComplexPointsUniformised.gR γ).toLinearMap ∘ₗ u.jR.symm.toLinearMap
  have TRj : ∀ v, TR (u.jR v) = u'.jR (ComplexPointsUniformised.gR γ v) := fun v => by simp [TR]
  have ivj : ∀ v, I • u.jR v = u.jR (-(frameComplexStructure Z v)) := fun v => by rw [map_neg, u.hJ, neg_neg]
  obtain ⟨T₀, h₀⟩ := cplx_of_I TR fun z => by
    obtain ⟨v, rfl⟩ := u.jR.surjective z
    rw [ivj, TRj, TRj, map_neg, hJ, map_neg, u'.hJ, neg_neg]
  have hT : ∀ v, T₀ (u.jR v) = u'.jR (ComplexPointsUniformised.gR γ v) := fun v => by rw [h₀, TRj]
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  have hth := theta_gamma (c := c) hx
  have hjT : ∀ y, (m • T₀) (u.jR (archimedeanEmbeddingVector y)) = u'.jR (archimedeanEmbeddingVector (m • (γ.val *ᵥ y))) := fun y => by
    rw [LinearMap.smul_apply, hT, ComplexPointsUniformised.realAction_archEmbedding, ← PtData.rationalPointMap_apply, ← PtData.rationalPointMap_apply, map_nsmul]
  obtain ⟨φ, i⟩ := ex_hom u.h u'.h (m • T₀) fun z hz => by
    obtain ⟨y, rfl⟩ := u.all z hz
    rw [hjT, u'.mem, map_nsmul, hth]
    exact hΛ _ ((u.mem y).1 hz)
  have hφ : ∀ w, Hom.app φ _ (p.μ.η (δ • w)) = p'.μ.η (m • w) := fun w => by
    obtain ⟨y₀, hy₀⟩ := exists_rational_sub_mem_lattice c x c.Λ_open ((m : ℚ)⁻¹ • δ • w)
    set l := (m : ℚ)⁻¹ • δ • w - thetaX c x y₀ with hl
    have e : δ • w = thetaX c x (m • y₀) + m • l := by
      rw [map_nsmul, ← smul_add, hl, add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
    have hml : m • l ∈ c.D.Λ := c.D.Λ.toAddSubgroup.nsmul_mem hy₀ m
    have e1 : p.μ.η (m • l) = 0 := (p.μ.ker _).2 hml
    have e2 : p'.μ.η (m • δ⁻¹ • m • l) = 0 := (p'.μ.ker _).2 (hΛ _ hml)
    have e3 : w = δ⁻¹ • (thetaX c x (m • y₀) + m • l) := by rw [← e, inv_smul_smul]
    rw [e, map_add, e1, _root_.add_zero, u.eta, i, hjT, ← u'.eta, map_nsmul, hth]
    conv_rhs => rw [e3, smul_add, smul_add, map_add, e2, _root_.add_zero]
  have ol : IsOrderLinearHom p.i p'.i φ := fun b => HeckeRelationCalculus.ptDet rigid_holds₂ _ _ fun y a ha hy => by
    obtain ⟨y, rfl⟩ := p.μ.surj y a ha hy
    rw [Hom.comp_app, Hom.comp_app, ← smul_inv_smul δ y]
    generalize δ⁻¹ • y = y
    have a1 := p.μ.lin b (δ • y)
    have a2 := p'.μ.lin b (m • y)
    rw [orderActionOnPoints] at a1 a2
    rw [← a1, hφ, ← a2, ← c.D.G_lin, hφ, smul_comm]
  set ρ : ℚ := u'.r * t / u.r with hρ
  have ρ0 : 0 < ρ := div_pos (mul_pos u'.r_pos t0) u.r_pos
  have r0 : (u.r : ℝ) ≠ 0 := by exact_mod_cast u.r_pos.ne'
  have hEE : ∀ v v', u'.E (u'.jR (ComplexPointsUniformised.gR γ v)) (u'.jR (ComplexPointsUniformised.gR γ v')) = ρ * u.E (u.jR v) (u.jR v') := fun v v' => by
    rw [u'.form, traceForm_similitude_apply c ht, u.form, hρ]; push_cast; field_simp
  have npos : 0 < m ^ 2 * ρ.num.toNat := mul_pos (pow_pos hm 2) (by have := Rat.num_pos.2 ρ0; omega)
  refine ⟨m, m ^ 2 * ρ.num.toNat, ρ.den, φ, hm, npos, ρ.den_pos, ol,
    cl_of_form u.h p.inv (invertible_pullback _ p'.inv) u.pe (pairing_pullback p'.inv u'.pe i) npos ρ.den_pos fun z w => ?_, hφ⟩
  obtain ⟨v, rfl⟩ := u.jR.surjective z
  obtain ⟨v', rfl⟩ := u.jR.surjective w
  change _ * u'.E ((m • T₀) (u.jR v)) ((m • T₀) (u.jR v')) = _
  have a : ((ρ.num.toNat : ℕ) : ℝ) = ρ * ρ.den := by
    have : ((ρ.num.toNat : ℕ) : ℤ) = ρ.num := Int.toNat_of_nonneg (Rat.num_pos.2 ρ0).le
    rw [← Int.cast_natCast, this]
    exact_mod_cast (Rat.mul_den_eq_num ρ).symm
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hT, hT, map_nsmul, map_nsmul, LinearMap.smul_apply, hEE, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast; rw [a]; ring
end IwahoriModel.TraceFormUniformisation
theorem IwahoriModel.unIff' (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) : IwahoriModel.UnIff := by
  intro F _ _ _ c p p' Z Z' x x' δ hZ hZ' hU hU'
  obtain ⟨s, hs, un1, -⟩ := un
  obtain ⟨u⟩ := IwahoriModel.TraceFormUniformisation.ex_data un0 hs un1 IwahoriModel.SG.Done.entry hZ hU
  obtain ⟨u'⟩ := IwahoriModel.TraceFormUniformisation.ex_data un0 hs un1 IwahoriModel.SG.Done.entry hZ' hU'
  exact ⟨IwahoriModel.TraceFormUniformisation.rel_fwd un0 hs u u' hZ', fun ⟨γ, hγ, ⟨h, hd, hZe⟩, hx⟩ => IwahoriModel.TraceFormUniformisation.rel_of_rational_similitude u u' hZ hγ hd hZe hx⟩
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS evalAt IsTangentBaseChange IsLieDifferentialOfUniformization)
open _root_.UnitaryShimuraModels.AbS
open _root_.IwahoriModel
open UnitarySimilitudeShimura.RingValuedSectionValues (evalAt_comp evalAt_spec evR)
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
namespace CoverPointsLatticeBasis
open _root_.UniformisedCompactification.CoverPointsLatticeBasis (sig hbT glob glob_apply eval_glob glob_aff glob_pull glob_comp finiteType_of_fromSpec_comp_eq rho rho_tmul sig_eq top_le)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem heckeMap_point_eq_of_marking {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i i' : IwahoriModel.SG.Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : IwahoriModel.SG.Sh i s₀} {S' : IwahoriModel.SG.Sh i' s₀} {a : S'.X ⟶ S.X} (hk : IwahoriModel.SG.HeckePointDescription S S' 1 a)
    (ψ : R →+* ℂ) (hi : Function.Injective ψ) {sC : 𝓞 k →+* ℂ} (hs : ψ.comp s₀ = sC) (p : IwahoriModel.SG.InfiniteLevelPoint D sC)
    (o' : IwahoriModel.SG.NaiveModuliObject i' ℂ) (ob : IwahoriModel.SG.NaiveModuliObject i ℂ) (x : Sp ℂ ⟶ S'.X) (h1 : IwahoriModel.SG.IsImageAtLevel i' p o') (h2 : IwahoriModel.SG.IsImageAtLevel i p ob)
    (h3 : x ≫ S'.c = S'.pt ψ o') : x ≫ a ≫ S.c = S.pt ψ ob := by
  subst hs
  exact hk.2 ℂ ψ p p o' ob x hi ((IwahoriModel.SG.Done.relCalc k D ℂ _).1 p) h1 h2 h3

section
variable (u : CoverUniformisationData F) (a : u.ω.I)

abbrev BaseChartSections : Type := Γ(u.S.X, u.ω.U a)
abbrev ChartPreimageOpen : u.XC.Opens := (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a
abbrev ChartPreimageSections : Type := Γ(u.XC, ChartPreimageOpen u a)
@[reducible] def chartSectionsAlgebra : Algebra u.R (BaseChartSections u a) := (u.o.str a).toAlgebra
attribute [local instance] chartSectionsAlgebra

def chartSectionsPullback : BaseChartSections u a →+* ChartPreimageSections u a := ((u.b' ≫ u.p).appLE (u.ω.U a) (ChartPreimageOpen u a) le_rfl).hom

theorem cmp_over : (u.b' ≫ u.p) ≫ u.S.f = u.gC ≫ specMapOfRingHom₂ (algebraMap u.R ℂ) := by
  rw [Category.assoc, u.hk.1]
  exact u.pb.w

theorem str_over : (u.ω.aff a).fromSpec ≫ u.S.f = specMapOfRingHom₂ (u.o.str a) := by
  show _ ≫ u.S.c ≫ u.S.π = _
  rw [← Category.assoc, u.o.hu a, u.S.pt_over]

theorem chartSectionsPullback_comp_algebraMap : (glob u.gC (ChartPreimageOpen u a)).comp (algebraMap u.R ℂ) = (chartSectionsPullback u a).comp (algebraMap u.R (BaseChartSections u a)) := by
  ext r
  show glob u.gC (ChartPreimageOpen u a) (algebraMap u.R ℂ r) = chartSectionsPullback u a (u.o.str a r)
  rw [← glob_comp, ← cmp_over, ← glob_aff (u.ω.aff a) u.S.f _ (str_over u a) r]
  exact (glob_pull _ _ _ r).symm

def chartSectionsTensorHom : ℂ ⊗[u.R] BaseChartSections u a →+* ChartPreimageSections u a := rho (glob u.gC (ChartPreimageOpen u a)) (chartSectionsPullback u a) (chartSectionsPullback_comp_algebraMap u a)

theorem pt_bd (pd : PhiData) (wd : ValueIndependentOfDatum) (S : Finset (ℂ ⊗[u.R] BaseChartSections u a)) (N : ℕ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ (χ : BaseChartSections u a →ₐ[u.R] ℂ) (Y : AbS ℂ u.c.D.g) (gA : Y.A ⟶ (u.o.u a).X.A) (d' : Y.Lie)
      (b' : Module.Basis (Fin u.c.D.g) ℂ d'.V) Λ e (ℓ : d'.V ≃ₗ[ℂ] (Fin u.c.D.g → ℂ)), IsBC χ.toRingHom (u.o.u a).X Y gA →
      IsTangentBaseChange χ.toRingHom (u.o.d a) d' gA (u.o.f a) b' → UnitarySimilitudeShimura.Unif Y.f Y.L u.c.D.g Λ e → IsLieDifferentialOfUniformization d' Λ e ℓ →
      ∀ v ∈ Λ, v ≠ 0 → 1 ≤ C * (1 + ∑ s ∈ S, ‖sig χ s‖) ^ N * ‖(b'.map ℓ).equivFun v‖)
    (j : u.J) (bL : Module.Basis (Fin u.c.D.g × Fin 2) ℝ (InfinitePlace F → BlockIndex₅ → ℂ))
    (hbL : ∀ (Γ : Submodule ℤ (Fin u.c.D.g → ℂ)) (jR : (InfinitePlace F → BlockIndex₅ → ℂ) ≃ₗ[ℝ] (Fin u.c.D.g → ℂ)), UnitarySimilitudeShimura.IsLat Γ →
        (∀ z, jR (archimedeanEmbeddingVector z) ∈ Γ ↔ z ∈ rationalLatticeSet u.c (u.x j)) → (∀ z ∈ Γ, ∃ z', jR (archimedeanEmbeddingVector z') = z) →
        ∀ n : Fin u.c.D.g × Fin 2 → ℤ, ∃ y ∈ rationalLatticeSet u.c (u.x j), ∑ k, (n k : ℝ) • bL k = archimedeanEmbeddingVector y)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : BdFor u.ε bL κ) (Z : InfiniteFrame F) (h : ⊤ ≤ u.π j Z ⁻¹ᵁ ChartPreimageOpen u a) (hZ : IsNeg Z) :
    ‖u.phi a j Z‖ ≤ κ * (C * (1 + ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsTensorHom u a s)‖) ^ N) ^ u.c.D.g * petF Z := by
  classical
  obtain ⟨hπ, hf', p', o', hLv', hUn, hc'⟩ := u.spec j Z hZ
  obtain ⟨ob, hob⟩ := IwahoriModel.SG.Done.entry u.c.k u.c.D ℂ u.c.sC u.i p'
  have hyc : u.pt j Z ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) ob := by
    have := heckeMap_point_eq_of_marking u.hk (algebraMap u.R ℂ) u.injC u.comp p' o' ob _ hLv' hob hc'
    simpa [CoverUniformisationData.pt, Category.assoc] using this
  have hyf : u.pt j Z ≫ u.S.f = specMapOfRingHom₂ (algebraMap u.R ℂ) := by
    show (u.π j Z ≫ u.b' ≫ u.p) ≫ u.S.f = _
    rw [Category.assoc, Category.assoc, u.hk.1, ← Category.assoc]
    exact hf'
  have htop : ⊤ ≤ u.pt j Z ⁻¹ᵁ u.ω.U a := fun x hx => h hx
  obtain ⟨χ, v, e₁, g, bs, t, Γ, e, jR, d, ℓ, Dt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    pd F u.c u.i u.R u.s₀ (algebraMap u.R ℂ) u.S u.ω u.o a (u.pt j Z) Z (u.x j) p' ob htop hyf hob hUn hyc
  let χ' : BaseChartSections u a →ₐ[u.R] ℂ := { χ with commutes' := fun r => congrFun (congrArg DFunLike.coe h2) r }
  have hI : IsIso (Hom.m t) := h5.1
  have hBC : IsBC χ'.toRingHom (u.o.u a).X p'.X (Hom.m t ≫ g) := _root_.UnitaryShimuraModels.ReductionValuativeLifting.isBaseChange_iso_comp h3.1 t hI
  let b' : Module.Basis (Fin u.c.D.g) ℂ d.V := bs.map Dt.symm
  have hDb : ∀ r, (Dt : d.V →ₗ[ℂ] e₁.V) (b' r) = bs r := fun r => by simp [b']
  have hTan : IsTangentBaseChange χ'.toRingHom (u.o.d a) d (Hom.m t ≫ g) (u.o.f a) b' := by
    intro A _ _ J hJ c r
    have e2 := h12 A J hJ c (b' r)
    rw [hDb] at e2
    have e4 := congrArg Subtype.val e2
    rw [Hom.app_val] at e4
    rw [← Category.assoc, e4]
    exact h4 A J hJ c r
  have hbv := hb χ' p'.X (Hom.m t ≫ g) d b' Γ e ℓ hBC hTan h6 h11
  have hphi := PhiValueChangeOfFrame.phiValue_spec (wd F u a j Z hZ) χ v e₁ g bs p' t Γ e jR d ℓ Dt b' h1 h3 h4 h5 h6 h7 h10 h11 h12 hDb
  have hfac : ∀ x : Sp ℂ ⟶ u.S.X, x = specMapOfRingHom₂ χ ≫ (u.ω.aff a).fromSpec → ∀ (hx : ⊤ ≤ x ⁻¹ᵁ u.ω.U a) (y : BaseChartSections u a),
      evalAt x _ hx y = χ y := by
    rintro x rfl hx y
    exact evalAt_spec (u.ω.aff a) χ hx y
  have hs : ∀ s, sig χ' s = evalAt _ _ h (chartSectionsTensorHom u a s) := sig_eq _ _ _ (evR (u.π j Z) _ h) χ'
    (fun x => eval_glob _ _ _ h (RingHom.id ℂ) (by
      rw [hπ]
      show _ = Spec.map (CommRingCat.ofHom (RingHom.id ℂ))
      rw [show CommRingCat.ofHom (RingHom.id ℂ) = 𝟙 _ from rfl, Spec.map_id]) x)
    (fun y => by
      have := evalAt_comp (u.π j Z) (u.b' ≫ u.p) (le_refl (ChartPreimageOpen u a)) h htop y
      exact this.symm.trans (hfac _ h1 htop y))
  set P : ℝ := 1 + ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsTensorHom u a s)‖ with hP
  have hP1 : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hPn : 0 < C * P ^ N := mul_pos hC (pow_pos (by linarith) _)
  have hl : ∀ n : Fin u.c.D.g × Fin 2 → ℤ, n ≠ 0 →
      (C * P ^ N)⁻¹ ≤ ‖(b'.map ℓ).equivFun (jR (∑ k, (n k : ℝ) • bL k))‖ := by
    intro n hn
    obtain ⟨y, hy, hye⟩ := hbL Γ jR h6.lat h8 h9 n
    have hm : jR (∑ k, (n k : ℝ) • bL k) ∈ Γ := by
      rw [hye]
      exact (h8 y).2 hy
    have hne : jR (∑ k, (n k : ℝ) • bL k) ≠ 0 := fun e0 =>
      nonzero_comb bL hn (jR.map_eq_zero_iff.1 e0)
    have h0 := hbv _ hm hne
    simp only [hs] at h0
    exact (inv_le_iff_one_le_mul₀' hPn).2 h0
  have hfin := det_bd u.ε bL hκ0 hκ hZ jR h7 (b'.map ℓ) (inv_pos.2 hPn) hl
  simp only [Module.Basis.map_apply, inv_inv] at hfin
  change ‖phiValue u.c u.ε u.o a (u.pt j Z) Z (u.x j)‖ ≤ _
  rw [hphi]
  exact hfin
end
end CoverPointsLatticeBasis
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS evalAt IsTangentBaseChange IsLieDifferentialOfUniformization)
open _root_.UnitaryShimuraModels.AbS
open _root_.IwahoriModel
open UnitarySimilitudeShimura.RingValuedSectionValues (evR)
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
attribute [local instance] CoverPointsLatticeBasis.chartSectionsAlgebra
open _root_.IwahoriModel.UnitaryUniformisation.CoverPointsLatticeBasis
open _root_.UniformisedCompactification.CoverPointsLatticeBasis (finiteType_of_fromSpec_comp_eq hbT)

theorem phiHb (pd : PhiData) (wd : ValueIndependentOfDatum) : PhiHodgeBound := by
  intro F _ _ _ u a
  classical
  have hft : Algebra.FiniteType u.R (BaseChartSections u a) := by
    have : LocallyOfFiniteType u.S.f := (_root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (IwahoriModel.SG.ModelQuasiProjectiveFiniteType.quasiProjective_structureMap u.S)).1
    exact finiteType_of_fromSpec_comp_eq (u.ω.aff a) u.S.f (u.o.str a) (str_over u a)
  obtain ⟨S, N, C, hC, hb⟩ := hbT (R := u.R) (A₀ := BaseChartSections u a) u.c.D.g (u.o.u a).X (u.o.d a) (u.o.f a)
  choose bL hbL using fun j => exists_real_basis_int_span_in_lattice u.c (u.x j) u.ε
  choose κ hκ0 hκ using fun j => (phiBd (F := F)) u.c.D.g u.ε (bL j)
  refine ⟨1, S.image (chartSectionsTensorHom u a), N * u.c.D.g,
    (∑ j, κ j) * C ^ u.c.D.g * (1 + (S.card : ℝ)) ^ (N * u.c.D.g), one_mem _, ?_⟩
  intro j Z h hZ
  have b := pt_bd u a pd wd S N C hC hb j (bL j) (hbL j) (hκ0 j) (hκ j) Z h hZ
  have e1 : evalAt _ _ h (1 : ChartPreimageSections u a) = 1 := map_one (evR _ _ h)
  rw [e1, norm_one, one_pow, mul_one]
  set Q : ℝ := 1 + ∑ t ∈ S.image (chartSectionsTensorHom u a), ‖evalAt _ _ h t‖ with hQ
  set P : ℝ := 1 + ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsTensorHom u a s)‖ with hP
  have hQ0 : 0 ≤ ∑ t ∈ S.image (chartSectionsTensorHom u a), ‖evalAt _ _ h t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQ1 : 1 ≤ Q := le_add_of_nonneg_right hQ0
  have hP1 : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hPQ : P ≤ (1 + (S.card : ℝ)) * Q := by
    have h1 : ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsTensorHom u a s)‖ ≤ ∑ _s ∈ S, Q := Finset.sum_le_sum fun s hs => by
      have := Finset.single_le_sum (f := fun t => ‖evalAt _ _ h t‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_image_of_mem (chartSectionsTensorHom u a) hs)
      exact this.trans (by rw [hQ]; linarith)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  have hκs : κ j ≤ ∑ j, κ j := Finset.single_le_sum (f := κ) (fun i _ => (hκ0 i).le) (Finset.mem_univ j)
  have hpet : 0 ≤ petF Z := (UnitaryCusps.HermitianBlockCoordinates.peterssonFactor_pos₃ Z hZ).le
  have hC0 : 0 ≤ C ^ u.c.D.g := pow_nonneg hC.le _
  calc ‖u.phi a j Z‖ ≤ κ j * (C * P ^ N) ^ u.c.D.g * petF Z := b
    _ = κ j * C ^ u.c.D.g * P ^ (N * u.c.D.g) * petF Z := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (∑ j, κ j) * C ^ u.c.D.g * ((1 + (S.card : ℝ)) * Q) ^ (N * u.c.D.g) * petF Z := by
      have h2 : P ^ (N * u.c.D.g) ≤ ((1 + (S.card : ℝ)) * Q) ^ (N * u.c.D.g) :=
        pow_le_pow_left₀ (by linarith) hPQ _
      have h3 : κ j * C ^ u.c.D.g ≤ (∑ j, κ j) * C ^ u.c.D.g := mul_le_mul_of_nonneg_right hκs hC0
      have h4 : 0 ≤ (∑ j, κ j) * C ^ u.c.D.g := mul_nonneg ((hκ0 j).le.trans hκs) hC0
      exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (pow_nonneg (by linarith) _) h4) hpet
    _ = _ := by rw [mul_pow]; ring
end IwahoriModel.UnitaryUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.UnitaryUniformisation
open _root_.UnitaryCusps
theorem phiHb_of (wd : IwahoriModel.ValueIndependentOfDatum) : IwahoriModel.PhiHodgeBound := phiHb phiData wd
end IwahoriModel.UnitaryUniformisation
end
end
