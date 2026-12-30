import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.ProductGroupAlgebras
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RootGaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.BaseFieldSide
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.IntegralHeckeEigenvalues
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open NormFunctor.SphericalLevelExistence
set_option linter.unusedVariables false

noncomputable section
namespace NonPolarizableAndCovers.X
namespace IwahoriCongruenceLevel
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
set_option linter.unusedSectionVars false

section lev
variable {m : ℕ} (l p : ℕ) (S : Finset (Pl L)) (π : Cusp L (Fin m)) (hp : p.Prime)
open Classical in
def IwahoriPrincipalLevel₃ : NormFunctor.LvJ L m := fun w =>
  if w ∈ UnitaryTraceFormula.ovP L l then AutomorphicRepresentationsGL.Iw w m else if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (kk p π hp w) else SymplecticTransfer.IntegralGLSubgroup w (Fin m)
variable {l p S π hp}

theorem isLev_jS (hl : l.Prime) : IsLev (IwahoriPrincipalLevel₃ l p S π hp) := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold IwahoriPrincipalLevel₃; split_ifs
    · exact ⟨SimpleTraceFormula.Iw.I_open, SimpleTraceFormula.SpectralComparison.iwahoriSubgroup_le_integralGL w⟩
    · rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩
    · refine ⟨?_, le_rfl⟩; rw [← Km_zero_eq_integralGL, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open _
  · refine ((S : Set (Pl L)).toFinite.union (fin_over (L := L) l hl)).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Finset.mem_coe, not_or] at h
    exact hw (by simp [IwahoriPrincipalLevel₃, show w ∉ UnitaryTraceFormula.ovP L l from h.2, h.1])

theorem neat_prodGL_jS {w₀ : Pl L} (hw₀ : (p : 𝓞 L) ∈ w₀.asIdeal) (hS : w₀ ∈ S) (hl : w₀ ∉ UnitaryTraceFormula.ovP L l) :
    ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (prodGL (IwahoriPrincipalLevel₃ l p S π hp)) := by
  intro g γ hg hγ
  have hJ : IwahoriPrincipalLevel₃ l p S π hp w₀ = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ m (kk p π hp w₀) := by simp [IwahoriPrincipalLevel₃, hl, hS]
  have hmem : localComponentGL w₀ (g⁻¹ * rationalToAdelicGL₅ L m γ * g) ∈ IwahoriPrincipalLevel₃ l p S π hp w₀ := by
    simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg; exact hg w₀
  rw [hJ] at hmem
  have hx : (localComponentGL w₀ g)⁻¹ * localComponentGL w₀ (rationalToAdelicGL₅ L m γ) * localComponentGL w₀ g = localComponentGL w₀ (g⁻¹ * rationalToAdelicGL₅ L m γ * g) := by
    simp only [map_mul, map_inv]
  have hfin : IsOfFinOrder (localComponentGL w₀ (g⁻¹ * rationalToAdelicGL₅ L m γ * g)) := by
    have := MonoidHom.isOfFinOrder ((MulAut.conj (localComponentGL w₀ g)⁻¹).toMonoidHom.comp ((localComponentGL w₀).comp (rationalToAdelicGL₅ L m))) hγ
    rw [← hx]; simpa [MulAut.conj_apply] using this
  have h1 := UnitaryCusps.UnitarySymmetricSpace₂.congruenceTorsionFree_holds₃ L (Fin m) w₀ p _ hp hw₀ ((congruenceDepth_spec p π hp w₀).2 _ hmem) hfin
  rw [← hx] at h1
  have h2 : localComponentGL w₀ (rationalToAdelicGL₅ L m γ) = 1 := by
    have := congrArg (fun x => localComponentGL w₀ g * x * (localComponentGL w₀ g)⁻¹) h1
    simpa [mul_assoc] using this
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h3 := congrArg (fun x : GL (Fin m) (Fv L w₀) => x.val i j) h2
  change AdelicSymplecticBasics.toV w₀ (γ.val i j) = (1 : Matrix (Fin m) (Fin m) (Fv L w₀)) i j at h3
  apply (AdelicSymplecticBasics.toV w₀).injective
  rw [h3, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem fixJ_jS (hiw : ∀ w ∈ UnitaryTraceFormula.ovP L l, AutomorphicRepresentationsGL.Fixes (π.loc w) (AutomorphicRepresentationsGL.Iw w m)) (hsph : ∀ w ∉ S, (π.loc w).Sph) :
    NormFunctor.HasLocalFixedVectors π (IwahoriPrincipalLevel₃ l p S π hp) := by
  intro w
  by_cases h1 : w ∈ UnitaryTraceFormula.ovP L l
  · obtain ⟨y, hy, hk⟩ := hiw w h1
    exact ⟨y, hy, fun z hz => hk z (by simpa [IwahoriPrincipalLevel₃, h1] using hz)⟩
  by_cases h2 : w ∈ S
  · obtain ⟨y, hy, hk⟩ := (congruenceDepth_spec p π hp w).1
    exact ⟨y, hy, fun z hz => hk z (by simpa [IwahoriPrincipalLevel₃, h1, h2] using hz)⟩
  · obtain ⟨y, hy, hk⟩ := hsph w h2
    exact ⟨y, hy, fun z hz => hk z (by simpa [IwahoriPrincipalLevel₃, h1, h2] using hz)⟩

end lev
open Classical ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation in
theorem fld_ex {l : ℕ} [Fact l.Prime] (hl : l.Prime) {m : ℕ} (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l))
    (hr : IsRep (Gal L) r) (f : AdelicSymplecticBasics.Pl L → Fin m → Ql l) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ (∀ (σ : L →+* Ql l) x, σ x ∈ E) ∧
      (∀ g ∈ Gal L, ∀ i j, (gen r g).val i j ∈ E) ∧ ∀ w ∈ UnitaryTraceFormula.ovP L l, ∀ i : Fin m, f w i ∈ E := by
  obtain ⟨E1, f1, h1⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := L) (ρ := gen r) ⟨NonPolarizableAndCovers.GenericFibreOfIntegralRep.gen_mul hr, hr.2⟩
  obtain ⟨E2, f2, h2⟩ := AutomorphicRepresentationsGL.LB.large (l := l) L
  obtain ⟨E3, f3, h3⟩ := NormFunctor.PwA.fin_ext (l := l)
    (((fin_over (L := L) l hl).toFinset ×ˢ Finset.univ).image fun q : AdelicSymplecticBasics.Pl L × Fin m => f q.1 q.2)
  refine ⟨E1 ⊔ E2 ⊔ E3, inferInstance, fun σ x => ?_, fun g hg i j => ?_, fun w hw i => ?_⟩
  · exact (le_sup_left : E2 ≤ E2 ⊔ E3).trans (le_sup_right.trans (sup_assoc _ _ _).ge) (h2 σ x)
  · exact (le_sup_left : E1 ≤ E1 ⊔ E2).trans le_sup_left (h1 g hg i j)
  · refine (le_sup_right : E3 ≤ E1 ⊔ E2 ⊔ E3) (h3 _ ?_)
    exact Finset.mem_image.2 ⟨(w, i), by simpa using (show (l : 𝓞 L) ∈ w.asIdeal from hw), rfl⟩

theorem fixes_iwahori_of_hasIwahoriEigenvector₂ {m : ℕ} {w : Pl L} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)} {α : Fin m → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw w m) := by
  obtain ⟨-, y, hy, hf, -⟩ := h
  exact ⟨y, hy, fun k hk => hf ⟨k, hk⟩⟩

theorem levelAndCoefficientFieldExist₂ : NonPolarizableAndCovers.X.T.LevelAndCoefficientFieldExist := by
  intro L _ _ l _ ι E₀ m P wt S α r hD
  have hl : l.Prime := Fact.out
  obtain ⟨w₀, hw₀S, hw₀l⟩ := hD.oth
  obtain ⟨p, hp, hpw⟩ := TotallyRealModularity.IntegralHeckeEigenvalues₂.HeckeEigenvalueIntegrality₃.ex_prime w₀
  obtain ⟨E, fE, h1, h2, h3⟩ := fld_ex hl ι r hD.rep fun w i => ι.symm ((SymplecticTransfer.qv w : ℂ) ^ (((m : ℂ) - 1) / 2) * α w i)
  refine ⟨IwahoriPrincipalLevel₃ l p S P hp, E, ⟨isLev_jS hl, neat_prodGL_jS hpw hw₀S hw₀l, fun w hw => ?_, fun w hw => hD.ov hw⟩,
    fixJ_jS (fun w hw => fixes_iwahori_of_hasIwahoriEigenvector₂ (hD.hasIwahoriEigenvector₃ w hw)) (fun w hw => (hD.off w hw).1), fun w hw => by simp [IwahoriPrincipalLevel₃, hw],
    fE, h1, h2, h3⟩
  have : w ∉ UnitaryTraceFormula.ovP L l := fun h => hw (hD.ov h)
  simp [IwahoriPrincipalLevel₃, this, hw]

end IwahoriCongruenceLevel
end NonPolarizableAndCovers.X
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial
open IwahoriModel (Rank)
set_option linter.unusedVariables false

noncomputable section
namespace NonPolarizableAndCovers.X

theorem clsEx_of (hA2 : AutomorphicCohomology.A2i) : NonPolarizableAndCovers.X.T.ClsEx := by
  intro _ l _ E _ _ L _ _ J S b ι n₀ hb P wt α d ρC hPw hwt hfix hiw hsph
  refine ⟨ClassicalClassExistence.cU b ι α, ClassicalClassExistence.cls_main b hA2 hb ι P wt α d ρC hPw hwt hfix hiw hsph, fun t a ht ha => ?_⟩
  have e : a = PullbackOperatorSystem.TorusExponents b t := IwahoriEigenvalueFormula.tor_inj b.W.loc (ht.symm.trans (PullbackOperatorSystem.Ab_spec b t).2)
  subst e
  rw [ClassicalClassExistence.cU, RingEquiv.apply_symm_apply]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [IwahoriEigenvalueFormula.iwahoriEigenvalue_eq_prod]
  rfl

theorem levelAndCoefficientFieldExist_holds : NonPolarizableAndCovers.X.T.LevelAndCoefficientFieldExist := IwahoriCongruenceLevel.levelAndCoefficientFieldExist₂

end NonPolarizableAndCovers.X
end
end
