import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.UnramifiedKernel
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CotangentSpace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix IsLocalRing
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar intMat)
open MainClauses.AbelianCuspForms (AbelianScheme LieData specAlongRingHom IsBaseChange)
open VersalFamily (AV Fibre Unif sp toAbelianScheme E)
open VersalFamily.TateModuleReductionWeilPairing (sp_comp ext_of_injective pt_injective)
open HEtaleAux

theorem HEtaleAux.eq_one (hLie : LieAnalyticAlgebraicTangentSpace) {R O : Type} [CommRing R] [CommRing O] [IsDomain O] [IsLocalRing O] {𝒳 : AbelianScheme R} {g : ℕ}
    (hg : SmoothOfRelativeDimension g 𝒳.X.hom) {φ : R →+* O} (M : Model 𝒳 φ) (h : O →+* ℂ) (hh : Function.Injective h) {ψ : R →+* ℂ}
    (F : Fibre 𝒳 ψ) (q) (hq : M.IsProj h F q) (hb : IsBaseChange h M.A.X F.B.X q) (Ψ : M.A.X ⟶ M.A.X) (hΨ : IsMonHom Ψ) (Φ : F.B.X ⟶ F.B.X)
    (hΦ : IsMonHom Φ) (hc : Φ.left ≫ q = q ≫ Ψ.left) (u : Unif F.B g) (L : E g →ₗ[ℂ] E g) (hL : ∀ w, u.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ Φ)
    (hdet : ∀ c : O, h c = LinearMap.det L → IsUnit c) (r : (specAlongRingHom φ ⟶ 𝒳.X) →* F.B.Pt) (hr : ∀ y, F.pt (r y) = sp h ≫ y.left)
    (y : specAlongRingHom φ ⟶ 𝒳.X) (hy : r y ≫ Φ = 1) (h0 : sp (residue O) ≫ y.left = sp (residue O) ≫ (1 : specAlongRingHom φ ⟶ 𝒳.X).left) : y = 1 := by
  obtain ⟨𝔇⟩ := MainClauses.AbelianCuspForms.lie_free O M.A.X g ((smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback M.isBase.isPullback hg)
  obtain ⟨d, hd, -⟩ := (MainClauses.AbelianCuspForms.lie_add O M.A.X _ 𝔇).2 Ψ hΨ
  obtain ⟨D, rfl⟩ := Matrix.toLin'.surjective d
  obtain ⟨𝔈, h𝔈⟩ := MainClauses.AbelianCuspForms.lie_base O ℂ h M.A.X F.B.X q g 𝔇 hb
  have hp := hLie g F.B u Φ L 𝔈 _ ((smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback F.isBase.isPullback hg) hΦ hL
    (h𝔈 Ψ Φ D hc hd)
  have hD : IsUnit D.det := hdet _ (by
    let b := (EuclideanSpace.basisFun (Fin g) ℂ).toBasis
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← LinearMap.det_toMatrix b, Matrix.det_eq_sign_charpoly_coeff,
      Matrix.det_eq_sign_charpoly_coeff, hp, LinearMap.charpoly_toMatrix])
  obtain ⟨e, he⟩ : ∃ e : (specAlongRingHom (RingHom.id O) ⟶ M.A.X) ≃* (specAlongRingHom φ ⟶ 𝒳.X), ∀ x, (e x).left = x.left ≫ M.pr :=
    (MainClauses.AbelianCuspForms.base_hom _ _ φ _ _ _ _ M.pr M.pr M.isBase M.isBase).1 O (RingHom.id O)
  obtain ⟨x, rfl⟩ := e.surjective y
  have key : ∀ x, sp h ≫ x.left = (r (e x)).left ≫ q := fun x => M.isBase.isPullback.hom_ext
    (by
      have t := hr (e x)
      rw [he] at t
      exact (Category.assoc _ _ _).trans (t.symm.trans ((congrArg ((r (e x)).left ≫ ·) hq.1).symm.trans (Category.assoc _ _ _).symm)))
    (by
      have t₁ : x.left ≫ M.A.X.hom = sp (RingHom.id O) := Over.w x
      have t₂ : (r (e x)).left ≫ F.B.X.hom = sp (algebraMap ℂ ℂ) := Over.w _
      refine (Category.assoc _ _ _).trans ((congrArg (sp h ≫ ·) t₁).trans (Eq.symm ((Category.assoc _ _ _).trans
        ((congrArg ((r (e x)).left ≫ ·) hq.2).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sp h) t₂).trans ?_))))))
      exact (sp_comp _ _).trans (sp_comp (RingHom.id O) h).symm)
  refine e.map_eq_one_iff.2 (eq_one_of_surjective M.A 𝔇 Ψ _ hd
    (fun v => ⟨D⁻¹ *ᵥ v, by rw [toLin'_apply, mulVec_mulVec, mul_nonsing_inv _ hD, one_mulVec]⟩) x
    (Over.OverMorphism.ext (ext_of_injective M.A h hh _ _ ?_)) (M.isBase.isPullback.hom_ext ?_ ?_))
  · have t := key 1
    rw [map_one, map_one, ← hy] at t
    refine Eq.trans ?_ t.symm
    refine (Category.assoc _ x.left Ψ.left).symm.trans ((congrArg (· ≫ Ψ.left) (key x)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg ((r (e x)).left ≫ ·) hc).symm.trans (Category.assoc _ _ _).symm)
  · rw [← e.map_one, he, he] at h0
    exact (Category.assoc _ _ _).trans (h0.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (sp (residue O) ≫ ·) ((Over.w x).trans (Over.w _).symm)).trans (Category.assoc _ _ _).symm)

theorem hEtale (ℓ : ℕ) [Fact ℓ.Prime] (hW : VersalFamilyInputs ℓ) (hModel : LModel) (hReductionToTestCurve : LReduce) (hLie : LieAnalyticAlgebraicTangentSpace) : HEtale ℓ := by
  obtain ⟨hC, hSch, hOn, -, -, hVal, -, -, hChow, -⟩ := hW
  intro d W g r w x e V L δ a hw hx hint hV hdet hδ ha hvan
  obtain ⟨χ, rfl⟩ := (((hOn g d (W.U g)).2 Qbar).1 x).1 hx
  obtain ⟨O, hO, hm, -⟩ := hVal r w hw
  obtain ⟨φ, hφ⟩ := ((hOn g d (W.U g)).2 Qbar).2 O χ fun i => (hO _).2 (hint i)
  have hsm := fun (k : Type) [Field k] ψ F => (((hSch g _ _ (W.U g).𝒜).2.2 k ψ).2 F).1
  let F := (W.D g).fc (e.comp χ)
  let u := (W.D g).unif (e.comp χ)
  have hV' : ∀ a, L (u.period a) = u.period (intMat ℝ V *ᵥ a) := by
    rw [← (W.D g).period_spec]; exact hV
  obtain ⟨Φ, hΦ, hL⟩ := hChow g g F.B F.B u u V L.toContinuousLinearMap (hsm _ _ F) (hsm _ _ F) hV'
  obtain ⟨⟨M⟩, hM⟩ := hModel _ O (toAbelianScheme (W.U g).𝒜) φ φ
  obtain ⟨Ψ, hΨ, q, q', hq, hq', hc⟩ := hReductionToTestCurve g d _ O φ φ χ χ e F F Φ M M hφ.symm hφ.symm hΦ
  have hψ : (e.comp O.subtype).comp φ = e.comp χ := by rw [← hφ]; rfl
  obtain ⟨hu, hb⟩ := (hM M M).1 ℂ _ _ F hψ.symm
  obtain rfl := hu.unique hq hq'
  obtain ⟨y, hy⟩ := exists_lift O φ hφ e ((W.D g).fq χ) F (hsm _ _ _) (hsm _ _ F) u
  obtain ⟨ρ, hρ⟩ := exists_along φ (e.comp O.subtype) F hψ
  have hρy : ρ (y (.ofAdd a)) = rat u a := pt_injective F ((hρ _).trans (hy a).symm)
  have h0 := (vanishes_iff (W.D g) hC w O hO hm χ e a _ _ ((Over.w (y (.ofAdd a))).trans (Over.w (y (.ofAdd 0))).symm) (hy a) (hy 0)).1 hvan
  have hs := (W.U g).𝒜.bundle.smooth
  have h1 := eq_one hLie ((W.U g).𝒜.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g (W.U g).𝒜.dim_fibre) M (e.comp O.subtype)
    (fun _ _ t => Subtype.ext (e.injective t)) F q hq (hb q hq) Ψ hΨ Φ hΦ hc u L hL (fun c t => by
      have t' : (c : Qbar) = δ := e.injective (t.trans hdet)
      by_contra hn
      exact ((hm c).1 hn).ne (t' ▸ hδ)) ρ hρ (y (.ofAdd a))
    (by rw [hρy, rat_comp u u V L Φ hV' hL, rat_eq_one, ← act_cls, ha]) (by rw [← y.map_one]; exact h0)
  rw [← rat_eq_one u, ← hρy, h1, map_one]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
