import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPRadical
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PairSeparation
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Congruences.IntegralEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SegmentTwistSupports
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.StringConvexity
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
import Gln.Functoriality.SmallRank.PadicGroups.Steinberg.JacquetFiltration
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL AutomorphicTensorProduct.ParahoricSubgroups
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting.ProPIwahoriInParahoric
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
open WeightedShifting.ParahoricRadical
theorem exists_proPIwahori_of_radical {m : ℕ} (X : Matrix (Fin m) (Fin m) (Fv F v)) (h : IsParahoricRadicalMatrix (m0 m) (X - 1)) : ∃ A ∈ ParahoricProPRadical₂ v (m0 m), A.val = X := by
  let U : Matrix (Fin m) (Fin m) (Fv F v) := of fun a b => if a < b then X a b else (1 : Matrix (Fin m) (Fin m) (Fv F v)) a b
  have Ut : U.BlockTriangular id := fun i j l => by
    have l' : j < i := l
    simp only [U, of_apply]; rw [if_neg (not_lt.2 l'.le), one_apply_ne l'.ne']
  have dU : U.det = 1 := by rw [det_of_isUpperTriangular Ut]; simp [U]
  let Ug := GeneralLinearGroup.mkOfDetNeZero U (by simp [dU])
  have eU : Ug.val = U := rfl
  have hX : ∀ a b, ‖X a b‖ ≤ 1 := fun a b => by simpa using (h.1.add IsIntegralMatrix₃.one) a b
  have UK : Ug ∈ IntegralGLSubgroup v _ := mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    rw [eU]; simp only [U, of_apply]; split_ifs
    exacts [hX a b, IsIntegralMatrix₃.one a b], by rw [eU, dU]; simp⟩
  have E : ∀ a b, ‖(X - U) a b‖ ≤ (qv v)⁻¹ := fun a b => by
    simp only [Matrix.sub_apply, U, of_apply]; split_ifs with l
    · simpa using (inv_residueCard_pos₂ v).le
    · have := h.2 a b (by simp [AutomorphicTensorProduct.ParahoricSubgroups.m0]; omega)
      exact (SymplecticTransfer.norm_lt_one_iff _).1 this
  have ui : (Ug⁻¹).val * U = 1 := by rw [← eU]; exact Ug.inv_mul
  obtain ⟨k, hk, ek⟩ := Cong.exists_gl (v := v) one_pos (g := (Ug⁻¹).val * X) fun a b => by
    rw [show (Ug⁻¹).val * X - 1 = (Ug⁻¹).val * (X - U) by rw [Matrix.mul_sub, ui], pow_one, ← one_mul (qv v)⁻¹]
    exact norm_mul_entry_le_nonarchimedean zero_le_one (inv_residueCard_pos₂ v).le (mem_integralGLSubgroup.1 UK).2 E a b
  refine ⟨Ug * k, mul_mem (mem_parahoricProPRadical.2 ⟨UK, fun a b l => ?_⟩) (c_le' hk), ?_⟩
  · have : ¬ a < b := by simp [AutomorphicTensorProduct.ParahoricSubgroups.m0] at l; omega
    rw [eU]; simp [Matrix.sub_apply, U, this]
  · rw [Units.val_mul, ek, ← Matrix.mul_assoc, show Ug.val * (Ug⁻¹).val = 1 from Ug.mul_inv, Matrix.one_mul]
theorem iwahori_eq_parahoric_m0₂ (K : Type) [Field K] [NumberField K] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    TameTaylorWilesSystems.IwahoriSubgroup₃ w m = AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 m) := by
  ext x
  rw [(TameTaylorWilesSystems.finIdx K w m (fun i => i.val) (fun i => i.val) 1).2.1 x, AutomorphicTensorProduct.ParahoricSubgroups.mem_parahoricSubgroup₂, SymplecticTransfer.mem_integralGLSubgroup]
  simp only [SymplecticTransfer.IsIntegralMatrix₃, AutomorphicTensorProduct.ParahoricSubgroups.m0, neg_lt_neg_iff, Nat.cast_lt, Fin.val_fin_lt]
  refine ⟨fun h => ⟨⟨fun i j => (Valued.toNormedField.norm_le_one_iff).2 (h.1 i j).1,
    fun i j => (Valued.toNormedField.norm_le_one_iff).2 (h.1 i j).2⟩,
    fun a b e => (Valued.toNormedField.norm_lt_one_iff).2 (h.2 a b e)⟩, fun h =>
    ⟨fun i j => ⟨(Valued.toNormedField.norm_le_one_iff).1 (h.1.1 i j),
      (Valued.toNormedField.norm_le_one_iff).1 (h.1.2 i j)⟩,
    fun i j e => (Valued.toNormedField.norm_lt_one_iff).1 (h.2 i j e)⟩⟩
theorem inParQ_of_mem_proPIwahori (m M : ℕ) {g : GLv (Fin (m + m)) v} (h : g ∈ ParahoricProPRadical₂ v (m0 (m + m))) : WeightedShifting.InParQ v m M g := by
  have sb : ∀ a b : Fin m, (g.val.submatrix (Fin.castAdd m) (Fin.castAdd m) - 1) a b =
      (g.val - 1) (Fin.castAdd m a) (Fin.castAdd m b) := fun a b => by
    simp [Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff]
  refine ⟨h.1, fun i j => ?_, ?_⟩
  · have := (parahoricProPRadical_le_parahoric h).2 (Fin.natAdd m i) (Fin.castAdd m j) (by simp [AutomorphicTensorProduct.ParahoricSubgroups.m0]; omega)
    exact (Valued.toNormedField.norm_lt_one_iff).1 this
  obtain ⟨A, hA, eA⟩ := exists_proPIwahori_of_radical (v := v) (g.val.submatrix (Fin.castAdd m) (Fin.castAdd m))
    ⟨fun a b => by rw [sb]; exact h.2.1 _ _, fun a b l => by rw [sb]; exact h.2.2 _ _ (by simpa [AutomorphicTensorProduct.ParahoricSubgroups.m0] using l)⟩
  have iA : A ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m := by rw [iwahori_eq_parahoric_m0₂ F v m]; exact parahoricProPRadical_le_parahoric hA
  refine ⟨A, ⟨iA, Subgroup.subset_closure ⟨iA, fun i => ⟨1, by simp, ?_⟩⟩⟩, fun i j => by rw [eA]; rfl⟩
  rw [one_pow]
  exact (Valued.toNormedField.norm_lt_one_iff).1 (norm_diag_sub_one_lt_of_mem_proPRadical hA i)
end WeightedShifting.ProPIwahoriInParahoric
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
namespace WeightedShifting.ParahoricDimensionStatement
def ParahoricDimension : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (w : Pl E) (m M : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (m + m)) w)),
  0 < m → ρ.Good → ∀ (n : ℕ) (y : Fin n → ρ.Y), (∀ i g, InParQ w m M g → ρ.π g (y i) = y i) → LinearIndependent ℂ y →
  n ≤ (m + m).factorial
end WeightedShifting.ParahoricDimensionStatement
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.ParahoricDimensionBound
open WeightedShifting.ParahoricRadical WeightedShifting.ProPIwahoriInParahoric WeightedShifting.ProPIwahoriFixedInjection

theorem parahoricDimension_aux : WeightedShifting.ParahoricDimensionStatement.ParahoricDimension := by
  intro E _ w m M ρ hm g n y hy li
  have fy : ∀ i, y i ∈ SymplecticTransfer.LB.fx ρ.π (ParahoricProPRadical₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 (m + m))) := fun i j hj => hy i j (inParQ_of_mem_proPIwahori m M hj)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have f : AutomorphicRepresentationsGL.Fixes ρ (ParahoricProPRadical₂ w (AutomorphicTensorProduct.ParahoricSubgroups.m0 (m + m))) := ⟨y ⟨0, hn⟩, li.ne_zero _, fy ⟨0, hn⟩⟩
  obtain ⟨q, q0, hq⟩ := borel_aux (x := WeilDeligneTheory.ptV E w) (by omega) g f
  let Φ : ρ.Y →ₗ[ℂ] (Equiv.Perm (Fin (m + m)) → ℂ) := LinearMap.pi fun s => q ∘ₗ ρ.π (AutomorphicTensorProduct.ParahoricSubgroups.pw w s)
  have dj : Disjoint (Submodule.span ℂ (Set.range y)) (LinearMap.ker Φ) := Submodule.disjoint_def.2 fun z hz hk =>
    eq_zero_of_perm_values_eq_zero (x := WeilDeligneTheory.ptV E w) g.2 q0 hq (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact fy i) hz)
      fun s => congrFun (LinearMap.mem_ker.1 hk) s
  have := (li.map dj).fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin] at this

end WeightedShifting.ParahoricDimensionBound

theorem WeightedShifting.parahoricDimension_holds : WeightedShifting.ParahoricDimensionStatement.ParahoricDimension := WeightedShifting.ParahoricDimensionBound.parahoricDimension_aux

end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
section defs
variable {F : Fld} [NumberField F] [IsCMField F]
def ShapeAt (p : ℕ) [Fact p.Prime] {N m : ℕ} (w : Pl F) (φ τ : G) (r : Rep N (Ol p)) (t δ : Fin m → Ol p)
    (b2 : Fin (m + 1) → Ol p) : Prop := ∃ β : Fin (N - m) → Ol p,
    (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly = (∏ s, (Polynomial.X - Polynomial.C ((t s : Ol p) : Ql p))) *
      ∏ s, (Polynomial.X - Polynomial.C ((β s : Ol p) : Ql p)) ∧
    (∀ j : ℕ, ((AutomorphyLiftingStatement.gen r τ).val * (AutomorphyLiftingStatement.gen r φ⁻¹).val ^ j).trace =
      ∑ s, ((δ s * t s ^ j : Ol p) : Ql p) + ∑ s, ((β s ^ j : Ol p) : Ql p)) ∧
    (∀ c : G, AutomorphicRepresentationsGL.IsCx c → Polynomial.C (∏ s, ((t s : Ol p) : Ql p)) * (AutomorphyLiftingStatement.gen r (c * φ⁻¹ * c)).val.charpoly =
      (∏ s, (Polynomial.C ((t s : Ol p) : Ql p) * Polynomial.X - Polynomial.C ((Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1)))) *
      ∑ k : Fin (m + 1), Polynomial.C ((-1 : Ql p) ^ (k : ℕ) * (Ideal.absNorm w.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
        ((b2 k : Ol p) : Ql p)) * Polynomial.X ^ (m - k)) ∧
    (∀ P : Ideal Zb, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → ∀ h ∈ Ine P ⊓ Gal F,
      ((AutomorphyLiftingStatement.gen r h).val - 1) * Polynomial.aeval (AutomorphyLiftingStatement.gen r φ⁻¹).val
        (∏ s, (Polynomial.X - Polynomial.C ((t s : Ol p) : Ql p))) = 0) ∧
    ∀ P : Ideal Zb, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → ∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ h ∈ Ine P ⊓ Gal F,
      ((AutomorphyLiftingStatement.gen r (c * h * c)).val - 1) * Polynomial.aeval (AutomorphyLiftingStatement.gen r (c * φ⁻¹ * c)).val
        (∏ s, (Polynomial.C ((t s : Ol p) : Ql p) * Polynomial.X - Polynomial.C ((Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1)))) = 0
theorem TaylorWilesGaloisPoint.shapeAt {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {N q m E : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F}
    {φ τ : Fin q → G} (x : TaylorWilesGaloisPoint p ι E₀ N q m E S w φ τ) (i : Fin q)
    (h : xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) x.t i ≠ 0) (h' : crossQ E (fun i => qu p (w i)) x.t x.b2 i ≠ 0) :
    ShapeAt p (w i) (φ i) (τ i) x.r (fun s => x.t (i, s)) (fun s => x.δ (i, s)) (fun k => x.b2 (i, k)) := x.shape i h h'
def uOperatorEigenvalue {m : ℕ} (cU : Fin m → ℂ) (k : ℕ) : ℂ := if k = 0 then 1 else if h : k - 1 < m then cU ⟨k - 1, h⟩ else 0
def localFactorComplex (q : ℂ) (m E : ℕ) (cU : Fin m → ℂ) (cB : Fin (m + 1) → ℂ) : ℂ :=
  (∏ s : Fin m, uOperatorEigenvalue cU (s + 1)) *
    (∏ s : Fin m, ∏ s' : Fin m, if s = s' then 1 else
      q ^ (s' : ℕ) * uOperatorEigenvalue cU (s' + 1) * uOperatorEigenvalue cU s - q ^ ((s : ℕ) + 1) * uOperatorEigenvalue cU (s + 1) * uOperatorEigenvalue cU s') *
    ∏ s : Fin m, ∏ e ∈ Finset.range (2 * E + 1), ∑ k : Fin (m + 1),
      ((-1) ^ (k : ℕ) * q ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * (q ^ ((e : ℤ) - E)) ^ (m - k)) * cB k *
        (q ^ (s : ℕ) * uOperatorEigenvalue cU (s + 1)) ^ (k : ℕ) * uOperatorEigenvalue cU s ^ (m - k)
structure IsParahoricEigenvector [IwahoriModel.Rank] (w : Pl F) (K : Subgroup (AutomorphicComparison.GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (ϖ u : (Fv F w)ˣ)
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (y : ρ.Y) (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ) : Prop where
  ne : y ≠ 0
  fix : ∀ g ∈ K, ρ.π g y = y
  diagonalEigenvalue : ∀ s, ρ.π (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1))) y = cδ s • y
  up : ∀ s : Fin IwahoriModel.Rank.r, ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) K
    (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r ((s : ℕ) + 1)), 1)))) y = cU s • y
  two : ∀ k : Fin (IwahoriModel.Rank.r + 1), ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) K
    (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (1, (UnitaryTraceFormula.tk w IwahoriModel.Rank.r k)⁻¹)))) y = cB k • y
end defs
def ParahoricEigenvectorLocalData : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (Pi : AutomorphicRepresentationsGL.Cusp F (Fin (2 * IwahoriModel.Rank.r))) (r : Rep (2 * IwahoriModel.Rank.r) (Ol p)) (w : Pl F) (P : Ideal Zb) (φ τ : G) (M E : ℕ)
  (ϖ u : (Fv F w)ˣ) (K : Subgroup (AutomorphicComparison.GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (y : (Pi.loc w).Y) (cδ cU : Fin IwahoriModel.Rank.r → ℂ)
  (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ), UnitaryLift.Unr F → Pi.IsRegularAlgebraicConjSelfDual → IsRep (Gal F) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (AutomorphyLiftingStatement.gen r) → UnitarySimilitudeShimura.IsConjugateSelfDual F r →
  (∀ (v : Pl F) (o : UnitarySimilitudeShimura.Over F v), v ∉ UnitaryTraceFormula.ovP F p → (Pi.loc v).Sph →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F o.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (2 * IwahoriModel.Rank.r) v (AutomorphicTensorProduct.sat (Pi.loc v)))) →
  cP w ≠ w → w ∉ UnitaryTraceFormula.ovP F p → 0 < M → NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u → TameTaylorWilesSystems.Ov w P → IsFrob F P φ → τ ∈ Ine P ⊓ Gal F →
  (ϖ : Fv F w) = TameTaylorWilesSystems.rc w P φ⁻¹ → (u : Fv F w) = TameTaylorWilesSystems.rc w P τ → (∀ g, g ∈ K ↔ InParQ w IwahoriModel.Rank.r M (reFin g)) →
  2 * IwahoriModel.Rank.r ≤ E → IsParahoricEigenvector w K ϖ u (Pi.loc w) y cδ cU cB →
  localFactorComplex (Ideal.absNorm w.asIdeal : ℂ) IwahoriModel.Rank.r E cU cB ≠ 0 →
  ∃ (t δ : Fin IwahoriModel.Rank.r → Ol p) (b2 : Fin (IwahoriModel.Rank.r + 1) → Ol p), (∀ s, IsUnit (t s)) ∧
    (∀ s, AutomorphicCohomology.toC ι (δ s) = cδ s) ∧ (∀ k, AutomorphicCohomology.toC ι (b2 k) = cB k) ∧
    (∀ s : Fin IwahoriModel.Rank.r, AutomorphicCohomology.toC ι ((((qu p w)⁻¹ ^ (((s : ℕ) + 1) * (s : ℕ) / 2) : (Ol p)ˣ) : Ol p) *
      ∏ a ∈ (Finset.univ : Finset (Fin IwahoriModel.Rank.r)).filter (fun a => a ≤ s), t a) = cU s) ∧
    ShapeAt p w φ τ r t δ b2
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def QPt : Prop := UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → ∀ [IwahoriModel.Rank] (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (E₀ : Fld) (S : Finset (Pl E)) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (2 * IwahoriModel.Rank.r))), UnitaryTraceFormula.ovP E p ⊆ S → UnitaryTraceFormula.Coh 0 Pi →
  (∀ w ∉ S, (Pi.loc w).Sph) →
  ∃ x : GPt p ι E₀ (2 * IwahoriModel.Rank.r) S, (∀ (i : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S) (y : (Pi.loc i.1.1).Y),
    (∀ z ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * IwahoriModel.Rank.r)), (Pi.loc i.1.1).π z y = y) →
    (Pi.loc i.1.1).π.asAlgebraHom (AutomorphicCohomology.zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * IwahoriModel.Rank.r)))
      (UnitaryTraceFormula.tk i.1.1 (2 * IwahoriModel.Rank.r) i.2))) y = AutomorphicCohomology.toC ι (x.b i) • y) ∧
    Pi.IsRegularAlgebraicConjSelfDual ∧ IsRep (Gal E) x.r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E) (AutomorphyLiftingStatement.gen x.r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual E x.r ∧
    (∀ (v : Pl E) (o : UnitarySimilitudeShimura.Over E v), v ∉ UnitaryTraceFormula.ovP E p → (Pi.loc v).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι E o.P x.r (UnitaryTraceFormula.NormalizedHeckePolynomial (2 * IwahoriModel.Rank.r) v (AutomorphicTensorProduct.sat (Pi.loc v)))) ∧ UnrOffQ S x.r
def GenericElementAndOperatorSupport₂ : Prop := ∀ [IwahoriModel.Rank] (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)),
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → ∀ (S₀ : Finset (Pl E)) (q : ℕ) (w : Fin q → Pl E)
    (ϖ u : ∀ i, (Fv E (w i))ˣ) (J : AutomorphicCohomology.LocalLevelFamily E) (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w))),
    MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo E → S = addTaylorWilesPlaces S₀ w → (∀ i, w i ∉ S₀) → (∀ v, cP v ∈ S₀ ↔ v ∈ S₀) → IsHeckeActionUnitaryTaylorWiles p w ϖ u a →
    AutomorphicCohomology.IsGen a ℓ (genericElementTaylorWiles p (addTaylorWilesPlaces S₀ w) q ℓ) ∧ AutomorphicCohomology.IsSupportedAwayFrom a S₀
def ParahoricLiftOfInputs : Prop := ParahoricFixedDimensionBound → ParahoricEigenvectorLocalData → QPt → GenericElementAndOperatorSupport₂ → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.DecompositionForSubsetOfPlaces) → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IsotypicVectorsLevelFixed) →
  (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.SphericalVectorsAtMostLine) → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → IntegralDuality.UnitarySPartExists → ∀ [IwahoriModel.Rank], IwahoriModel.VH.LocalUnitaryEmbeddingUnique → AutomorphicCohomology.CommutingOperatorsNilpotent.EigensystemLiftSplitPlaces → ParahoricGaloisLift
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def InRad {A : Type} [CommRing A] {N : ℕ} (m : ℕ) (g : GL (Fin N) A) : Prop :=
  ∀ i j : Fin N, ¬ (i.val < m ∧ m ≤ j.val) → g.val i j = (1 : Matrix (Fin N) (Fin N) A) i j
def firstDiagonalBlock [IwahoriModel.Rank] {A : Type} [CommRing A] : GL (Fin IwahoriModel.Rank.r) A →* GL (Fin (2 * IwahoriModel.Rank.r)) A :=
  (reFin.symm.toMonoidHom.comp (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r)).comp (MonoidHom.inl _ _)
def secondDiagonalBlock [IwahoriModel.Rank] {A : Type} [CommRing A] : GL (Fin IwahoriModel.Rank.r) A →* GL (Fin (2 * IwahoriModel.Rank.r)) A :=
  (reFin.symm.toMonoidHom.comp (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r)).comp (MonoidHom.inr _ _)
def torC {x : Pt} {a : ℕ} (ξ : Fin a → BaseChangeAndInduction.Chr x) (d : Fin a → (TameTaylorWilesSystems.Fv x.v)ˣ) : ℂ :=
  ((∏ i, (ξ i * TameTaylorWilesSystems.ParahoricBlocks.nh x.v (SymplecticTransfer.Blocks.rho (AutomorphicRepresentationsGL.borel a) i)) (d i) : ℂˣ) : ℂ)
def SiegelJacquetEigenvector : Prop := LocSatQ → LocSatQ2 → ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ)
  (K U : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y)
  (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ), SymplecticTransfer.Smooth ρ.π → TameTaylorWilesSystems.Unif ϖ →
  (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) → (∀ g, g ∈ U ↔ InRad IwahoriModel.Rank.r g) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB → (∀ s, cU s ≠ 0) → y ∉ cv ρ.π U ∧
    (∀ s : Fin IwahoriModel.Rank.r, cU s • y - ((Ideal.absNorm x.v.asIdeal : ℂ) ^ (((s : ℕ) + 1) * IwahoriModel.Rank.r)) •
      ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ firstDiagonalBlock (NormFunctor.IwahoriPowerSubgroup (v := x.v) IwahoriModel.Rank.r M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r ((s : ℕ) + 1)))) y ∈ cv ρ.π U) ∧
    ∀ k : Fin (IwahoriModel.Rank.r + 1), cB k • y - ((Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r)) •
      ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ secondDiagonalBlock (SymplecticTransfer.IntegralGLSubgroup x.v (Fin IwahoriModel.Rank.r)) (UnitaryTraceFormula.tk x.v IwahoriModel.Rank.r k)⁻¹) y ∈ cv ρ.π U
def DiamondTameCharacters : Prop := ∀ (x : Pt) (m M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (c : Fin m → ℂ), 0 < M → NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u → (∀ s, c s ^ M = 1) →
  ∃ χ : Fin m → TameTaylorWilesSystems.Fv x.v → ℂ, (∀ s, TameTaylorWilesSystems.IsTameChar x.v (χ s) ∧ χ s u = c s) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (TameTaylorWilesSystems.Gv x.v m) V) (y : V),
      (∀ g ∈ NormFunctor.IwahoriPowerSubgroup (v := x.v) m M, σ g y = y) → (∀ s, σ (TameTaylorWilesSystems.diagonalPowerOnSet u {s}) y = c s • y) →
      y ∈ TameTaylorWilesSystems.Iso σ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) ∧ ∀ j ≤ m,
        σ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (NormFunctor.IwahoriPowerSubgroup (v := x.v) m M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))) y =
          TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y
def BlkOne : Prop := ∀ (x : Pt) (m : ℕ) (χ : Fin m → TameTaylorWilesSystems.Fv x.v → ℂ) (ϖ : (TameTaylorWilesSystems.Fv x.v)ˣ) (e : ℕ → ℂ),
  (∀ j, TameTaylorWilesSystems.IsTameChar x.v (χ j)) → TameTaylorWilesSystems.Unif ϖ → (∀ j ≤ m, e j ≠ 0) → ∃ ξ : Fin m → BaseChangeAndInduction.Chr x, (∀ i, Continuous (ξ i)) ∧
    (∀ i (t : x.Kˣ), Valued.v (t : x.K) = 1 → (ξ i t : ℂ) = χ i t) ∧
    (∀ i, (ξ i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((m : ℂ) - 1) / 2) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val * e (i + 1) / e i) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (TameTaylorWilesSystems.Gv x.v m) V) (y : V), SymplecticTransfer.Smooth σ →
      y ∈ TameTaylorWilesSystems.Iso σ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) →
      (∀ j ≤ m, TameTaylorWilesSystems.hkR σ (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.IwahoriSubgroup₃ x.v m) (TameTaylorWilesSystems.chB x.v (fun i => i.val) χ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)) y = e j • y) →
      (y ∈ cv σ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m) → y = 0) ∧ ∀ d, σ (TameTaylorWilesSystems.ParahoricBlocks.dgU d) y - torC ξ d • y ∈ cv σ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m)
def BlkTwo : Prop := ∀ (x : Pt) (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (TameTaylorWilesSystems.Gv x.v m) V) (y : V)
  (b : Fin (m + 1) → ℂ), 0 < m → SymplecticTransfer.Smooth σ → y ≠ 0 → Submodule.span ℂ (Set.range fun g => σ g y) = ⊤ →
  (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin m), σ g y = y) →
  (∀ k : Fin (m + 1), σ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.v (Fin m)) (UnitaryTraceFormula.tk x.v m k)⁻¹) y = b k • y) →
  ∃ (z : Fin m → ℂ) (l : V →ₗ[ℂ] ℂ), l ≠ 0 ∧ (Monotone fun i => (z i).re) ∧ (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m, ∀ v, l (σ g v) = l v) ∧
    (∀ d v, l (σ (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = torC (fun i => BaseChangeAndInduction.nu x (z i)) d * l v) ∧
    ∀ k : Fin (m + 1), b k = (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((k : ℕ) : ℂ) * ((m : ℂ) - (k : ℕ))) / 2) *
      (Finset.univ.val.map fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ z i).esymm k
def EigenvaluePrincipalSeriesEmbedding : Prop := ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (K : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v))
  (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y) (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ),
  ρ.Good → 0 < M → NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u → (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB → (∀ s, cU s ≠ 0) →
  ∃ ξ : Fin (2 * IwahoriModel.Rank.r) → BaseChangeAndInduction.Chr x, (∀ i, Continuous (ξ i)) ∧
    AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel (2 * IwahoriModel.Rank.r)) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (ξ i)) 0) ρ ∧
    (∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ i t = 1) ∧
    (∀ (i : Fin (2 * IwahoriModel.Rank.r)) (h : i.val < IwahoriModel.Rank.r), (ξ i u : ℂ) = cδ ⟨i, h⟩ ∧ cδ ⟨i, h⟩ ^ M = 1 ∧
      (ξ i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val * uOperatorEigenvalue cU (i + 1) / uOperatorEigenvalue cU i) ∧
    (∀ i : Fin (2 * IwahoriModel.Rank.r), IwahoriModel.Rank.r ≤ i.val → ∀ t : x.Kˣ, Valued.v (t : x.K) = 1 → ξ i t = 1) ∧
    (∀ i j : Fin (2 * IwahoriModel.Rank.r), IwahoriModel.Rank.r ≤ i.val → i < j → ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1) ∧
    ∀ k : Fin (IwahoriModel.Rank.r + 1), (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * cB k =
      ((Finset.univ.filter fun i : Fin (2 * IwahoriModel.Rank.r) => IwahoriModel.Rank.r ≤ i.val).val.map fun i =>
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) / (ξ i ϖ : ℂ)).esymm k
def ExpQOf : Prop := SiegelJacquetEigenvector → LocSatQ → LocSatQ2 → DiamondTameCharacters → BlkOne → BlkTwo → EigenvaluePrincipalSeriesEmbedding
def GenericUnlinkedSupport : Prop := ∀ (x : Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) ψ (ξ : Fin a → BaseChangeAndInduction.Chr x), WeilDeligneTheory.GoodPsi x ψ → ρ.Good →
  AutomorphicRepresentationsGL.Generic ρ ψ → (∀ i, Continuous (ξ i)) → AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel a) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (ξ i)) 0) ρ →
  (∀ i j, i < j → ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1) → ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1
def GaloisShapeOfTraces : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (r : Rep N (Ol p)) (w : Pl F)
  (P : Ideal Zb) (φ τ : G) (ϖ u : (Fv F w)ˣ) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p) (hm : N = 2 * m),
  0 < m → IsRep (Gal F) r → UnitarySimilitudeShimura.IsConjugateSelfDual F r → w ∉ UnitaryTraceFormula.ovP F p → TameTaylorWilesSystems.Ov w P → IsFrob F P φ → τ ∈ Ine P ⊓ Gal F → TameTaylorWilesSystems.Unif ϖ →
  (ϖ : Fv F w) = TameTaylorWilesSystems.rc w P φ⁻¹ → (u : Fv F w) = TameTaylorWilesSystems.rc w P τ →
  (∀ i (t : (Fv F w)ˣ), Valued.v ((t : Fv F w) - 1) < 1 → ξ i t = 1) →
  (∀ i : Fin N, m ≤ i.val → ∀ t : (Fv F w)ˣ, Valued.v (t : Fv F w) = 1 → ξ i t = 1) →
  (∀ P', TameTaylorWilesSystems.Ov w P' → (∃ e : ℕ, 0 < e ∧ ∀ g ∈ Ine P' ⊓ Gal F, r g ^ e = 1) ∧
    ∀ g ∈ loc F P', ∀ t : (Fv F w)ˣ, TameTaylorWilesSystems.rc w P' g = t → (AutomorphyLiftingStatement.gen r g).val.trace = ∑ i, (ξ i t : Ql p)) →
  (∀ k : Fin (m + 1), (Ideal.absNorm w.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * B k =
    ((Finset.univ.filter fun i : Fin N => m ≤ i.val).val.map fun i =>
      (Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1) / (ξ i ϖ : Ql p)).esymm k) →
  ∃ (t δ : Fin m → Ol p) (b2 : Fin (m + 1) → Ol p), (∀ s, IsUnit (t s)) ∧
    (∀ s : Fin m, ((t s : Ol p) : Ql p) = ξ ⟨s, by omega⟩ ϖ ∧ ((δ s : Ol p) : Ql p) = ξ ⟨s, by omega⟩ u) ∧
    (∀ k, ((b2 k : Ol p) : Ql p) = B k) ∧ ShapeAt p w φ τ r t δ b2
def LocQOf : Prop := EigenvaluePrincipalSeriesEmbedding → GenericUnlinkedSupport → GaloisShapeOfTraces → UnitaryTraceFormula.GaloisPrincipalSeriesSplit → BaseChangeAndInduction.Glob → ParahoricEigenvectorLocalData
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PrincipalSeriesShape
def ShHyp (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (r : Rep N (Ol p)) (w : Pl F)
  (P : Ideal Zb) (φ τ : G) (ϖ u : (Fv F w)ˣ) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p) : Prop :=
  0 < m ∧ IsRep (Gal F) r ∧ UnitarySimilitudeShimura.IsConjugateSelfDual F r ∧ w ∉ UnitaryTraceFormula.ovP F p ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ τ ∈ Ine P ⊓ Gal F ∧ TameTaylorWilesSystems.Unif ϖ ∧
  (ϖ : Fv F w) = TameTaylorWilesSystems.rc w P φ⁻¹ ∧ (u : Fv F w) = TameTaylorWilesSystems.rc w P τ ∧
  (∀ i (t : (Fv F w)ˣ), Valued.v ((t : Fv F w) - 1) < 1 → ξ i t = 1) ∧
  (∀ i : Fin N, m ≤ i.val → ∀ t : (Fv F w)ˣ, Valued.v (t : Fv F w) = 1 → ξ i t = 1) ∧
  (∀ P', TameTaylorWilesSystems.Ov w P' → (∃ e : ℕ, 0 < e ∧ ∀ g ∈ Ine P' ⊓ Gal F, r g ^ e = 1) ∧
    ∀ g ∈ loc F P', ∀ t : (Fv F w)ˣ, TameTaylorWilesSystems.rc w P' g = t → (AutomorphyLiftingStatement.gen r g).val.trace = ∑ i, (ξ i t : Ql p)) ∧
  (∀ k : Fin (m + 1), (Ideal.absNorm w.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * B k =
    ((Finset.univ.filter fun i : Fin N => m ≤ i.val).val.map fun i =>
      (Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1) / (ξ i ϖ : Ql p)).esymm k)
def ShInt : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (r : Rep N (Ol p)) (w : Pl F)
  (P : Ideal Zb) (φ τ : G) (ϖ u : (Fv F w)ˣ) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p) (hm : N = 2 * m),
  ShHyp F p N m r w P φ τ ϖ u ξ B →
  ∃ (t δ : Fin m → Ol p) (b2 : Fin (m + 1) → Ol p) (β : Fin (N - m) → Ol p), (∀ s, IsUnit (t s)) ∧ (∀ s, IsUnit (β s)) ∧
    (∀ s : Fin m, ((t s : Ol p) : Ql p) = ξ ⟨s, by omega⟩ ϖ ∧ ((δ s : Ol p) : Ql p) = ξ ⟨s, by omega⟩ u) ∧
    (∀ j : Fin (N - m), ((β j : Ol p) : Ql p) = ξ ⟨m + j, by omega⟩ ϖ) ∧
    (∀ k, ((b2 k : Ol p) : Ql p) = B k) ∧
    (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly = (∏ s, (Polynomial.X - Polynomial.C ((t s : Ol p) : Ql p))) *
      ∏ s, (Polynomial.X - Polynomial.C ((β s : Ol p) : Ql p)) ∧
    (∀ j : ℕ, ((AutomorphyLiftingStatement.gen r τ).val * (AutomorphyLiftingStatement.gen r φ⁻¹).val ^ j).trace =
      ∑ s, ((δ s * t s ^ j : Ol p) : Ql p) + ∑ s, ((β s ^ j : Ol p) : Ql p))
def ShapeConditionOne : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (r : Rep N (Ol p)) (w : Pl F)
  (P : Ideal Zb) (φ τ : G) (ϖ u : (Fv F w)ˣ) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p) (hm : N = 2 * m),
  ShHyp F p N m r w P φ τ ϖ u ξ B → ∀ t : Fin m → Ol p, (∀ s : Fin m, ((t s : Ol p) : Ql p) = ξ ⟨s, by omega⟩ ϖ) →
  ∀ P' : Ideal Zb, TameTaylorWilesSystems.Ov w P' → IsFrob F P' φ → ∀ h ∈ Ine P' ⊓ Gal F,
    ((AutomorphyLiftingStatement.gen r h).val - 1) * Polynomial.aeval (AutomorphyLiftingStatement.gen r φ⁻¹).val
      (∏ s, (Polynomial.X - Polynomial.C ((t s : Ol p) : Ql p))) = 0 ∧
    Polynomial.aeval (AutomorphyLiftingStatement.gen r φ⁻¹).val (∏ s, (Polynomial.X - Polynomial.C ((t s : Ol p) : Ql p))) *
      ((AutomorphyLiftingStatement.gen r h).val - 1) = 0
def ShapeConditionTwo : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (r : Rep N (Ol p)) (w : Pl F)
  (P : Ideal Zb) (φ τ : G) (ϖ u : (Fv F w)ˣ) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p) (hm : N = 2 * m),
  ShHyp F p N m r w P φ τ ϖ u ξ B → ∀ t : Fin m → Ol p,
  (∀ P' : Ideal Zb, TameTaylorWilesSystems.Ov w P' → IsFrob F P' φ → ∀ h ∈ Ine P' ⊓ Gal F,
    Polynomial.aeval (AutomorphyLiftingStatement.gen r φ⁻¹).val (∏ s, (Polynomial.X - Polynomial.C ((t s : Ol p) : Ql p))) *
      ((AutomorphyLiftingStatement.gen r h).val - 1) = 0) →
  ∀ P' : Ideal Zb, TameTaylorWilesSystems.Ov w P' → IsFrob F P' φ → ∀ c : G, AutomorphicRepresentationsGL.IsCx c → ∀ h ∈ Ine P' ⊓ Gal F,
      ((AutomorphyLiftingStatement.gen r (c * h * c)).val - 1) * Polynomial.aeval (AutomorphyLiftingStatement.gen r (c * φ⁻¹ * c)).val
        (∏ s, (Polynomial.C ((t s : Ol p) : Ql p) * Polynomial.X - Polynomial.C ((Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1)))) = 0
def ShapeConditionThree : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (r : Rep N (Ol p)) (w : Pl F)
  (P : Ideal Zb) (φ τ : G) (ϖ u : (Fv F w)ˣ) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p) (hm : N = 2 * m),
  ShHyp F p N m r w P φ τ ϖ u ξ B → ∀ (t : Fin m → Ol p) (b2 : Fin (m + 1) → Ol p) (β : Fin (N - m) → Ol p),
  (∀ s, IsUnit (t s)) → (∀ s, IsUnit (β s)) → (∀ j : Fin (N - m), ((β j : Ol p) : Ql p) = ξ ⟨m + j, by omega⟩ ϖ) →
  (∀ k, ((b2 k : Ol p) : Ql p) = B k) →
  (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly = (∏ s, (Polynomial.X - Polynomial.C ((t s : Ol p) : Ql p))) *
      ∏ s, (Polynomial.X - Polynomial.C ((β s : Ol p) : Ql p)) →
  ∀ c : G, AutomorphicRepresentationsGL.IsCx c → Polynomial.C (∏ s, ((t s : Ol p) : Ql p)) * (AutomorphyLiftingStatement.gen r (c * φ⁻¹ * c)).val.charpoly =
      (∏ s, (Polynomial.C ((t s : Ol p) : Ql p) * Polynomial.X - Polynomial.C ((Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1)))) *
      ∑ k : Fin (m + 1), Polynomial.C ((-1 : Ql p) ^ (k : ℕ) * (Ideal.absNorm w.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
        ((b2 k : Ol p) : Ql p)) * Polynomial.X ^ (m - k)
theorem galoisShapeOfTraces_of_shapeConditions (h1 : ShInt) (h2 : ShapeConditionOne) (h3 : ShapeConditionTwo) (h4 : ShapeConditionThree) : GaloisShapeOfTraces := by
  intro F _ _ p _ N m r w P φ τ ϖ u ξ B hm h0 hR hC hw hOv hF hτ hϖ hϖr hur hξ1 hξu hloc hB
  have H : ShHyp F p N m r w P φ τ ϖ u ξ B := ⟨h0, hR, hC, hw, hOv, hF, hτ, hϖ, hϖr, hur, hξ1, hξu, hloc, hB⟩
  obtain ⟨t, δ, b2, β, ht, hβ, hv, hβv, hb, hcp, htr⟩ := h1 F p N m r w P φ τ ϖ u ξ B hm H
  have M1 := h2 F p N m r w P φ τ ϖ u ξ B hm H t fun s => (hv s).1
  exact ⟨t, δ, b2, ht, hv, hb, β, hcp, htr, h4 F p N m r w P φ τ ϖ u ξ B hm H t b2 β ht hβ hβv hb hcp,
    fun P' hP' hF' h hh => (M1 P' hP' hF' h hh).1,
    h3 F p N m r w P φ τ ϖ u ξ B hm H t fun P' hP' hF' h hh => (M1 P' hP' hF' h hh).2⟩
end PrincipalSeriesShape
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ShapeTameCharacter
variable {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] {N : ℕ} {w : Pl F}

def chi (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (i : Fin N) (y : Fv F w) : Ql p :=
  if hy : y = 0 then 0 else (ξ i (Units.mk0 y hy) : Ql p)

theorem chi_unit (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (i : Fin N) (t : (Fv F w)ˣ) : chi ξ i t = ξ i t := by
  rw [chi, dif_neg t.ne_zero, Units.mk0_val]

theorem chi_tame (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ)
    (hξ1 : ∀ i (t : (Fv F w)ˣ), Valued.v ((t : Fv F w) - 1) < 1 → ξ i t = 1) (i : Fin N) : TameTaylorWilesSystems.IsTameChar w (chi ξ i) := by
  refine ⟨?_, ?_, ?_⟩
  · have := chi_unit ξ i 1
    rw [map_one, Units.val_one] at this
    simpa using this
  · intro x y hx hy
    have hx0 : x ≠ 0 := fun e => by rw [e, map_zero] at hx; exact zero_ne_one hx
    have hy0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    rw [chi, chi, chi, dif_neg (mul_ne_zero hx0 hy0), dif_neg hx0, dif_neg hy0, ← Units.val_mul, ← map_mul]
    congr 3; ext; simp
  · intro x hx
    have hx0 : x ≠ 0 := fun e => by
      rw [e, zero_sub, Valuation.map_neg, Valuation.map_one] at hx; exact lt_irrefl _ hx
    rw [chi, dif_neg hx0, hξ1 i _ (by simpa using hx), Units.val_one]

theorem exists_uniformiser_principalSeries (r : Rep N (Ol p)) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (P' : Ideal Zb) (φ : G) (hR : IsRep (Gal F) r)
    (hξ1 : ∀ i (t : (Fv F w)ˣ), Valued.v ((t : Fv F w) - 1) < 1 → ξ i t = 1)
    (hl : (∃ e : ℕ, 0 < e ∧ ∀ g ∈ Ine P' ⊓ Gal F, r g ^ e = 1) ∧
      ∀ g ∈ loc F P', ∀ t : (Fv F w)ˣ, TameTaylorWilesSystems.rc w P' g = t → (AutomorphyLiftingStatement.gen r g).val.trace = ∑ i, (ξ i t : Ql p))
    (hOv : TameTaylorWilesSystems.Ov w P') (hF : IsFrob F P' φ) :
    ∃ ϖ' : (Fv F w)ˣ, (ϖ' : Fv F w) = TameTaylorWilesSystems.rc w P' φ⁻¹ ∧ TameTaylorWilesSystems.Unif ϖ' ∧
      TameTaylorWilesSystems.PSg w P' r ϖ' (chi ξ) (fun i => (ξ i ϖ' : Ql p)) := by
  have hv := (TameTaylorWilesSystems.T.rc F w P' hOv).2.2.2 φ hF
  have h0 : TameTaylorWilesSystems.rc w P' φ⁻¹ ≠ 0 := fun e => by rw [e, map_zero] at hv; exact WithZero.zero_ne_coe hv
  refine ⟨Units.mk0 _ h0, rfl, hv, ?_⟩
  exact TameTaylorWilesSystems.T.principalSeriesOfTraces_holds p N F w P' r (Units.mk0 _ h0) ξ (chi ξ) hOv (TameTaylorWilesSystems.S1.isRep_mono hR inf_le_right) hv
    (chi_tame ξ hξ1) (fun i t _ => (chi_unit ξ i t).symm) hl.1 hl.2

end ShapeTameCharacter
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ShapeTriangularCharpoly
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem gen_eq (r : Rep N (Ol p)) (X : GL (Fin N) (Ql p)) (g : G) :
    (AutomorphyLiftingStatement.gen r g).val = (X⁻¹ : GL (Fin N) (Ql p)).val * (LocalLiftingRing.cj X (AutomorphyLiftingStatement.gen r) g).val * X.val := by
  rw [← Units.val_mul, ← Units.val_mul]; congr 1; simp [LocalLiftingRing.cj, mul_assoc]

theorem charpoly_eq_prod_of_blockTriangular (r : Rep N (Ol p)) (Y : GL (Fin N) (Ql p)) (g : G) (c : Fin N → Ql p)
    (hT : (LocalLiftingRing.cj Y (AutomorphyLiftingStatement.gen r) g).val.BlockTriangular id) (hd : ∀ i, (LocalLiftingRing.cj Y (AutomorphyLiftingStatement.gen r) g).val i i = c i) :
    (AutomorphyLiftingStatement.gen r g).val.charpoly = ∏ i, (X - C (c i)) := by
  rw [gen_eq r Y g, Matrix.coe_units_inv, Matrix.charpoly_units_conj', Matrix.charpoly_of_isUpperTriangular _ hT]
  exact Finset.prod_congr rfl fun i _ => by rw [hd i]

theorem transport (U : GL (Fin N) (Ql p)) (D A : Matrix (Fin N) (Fin N) (Ql p)) (q : (Ql p)[X])
    (h1 : (D - 1) * aeval A q = 0) (h2 : aeval A q * (D - 1) = 0) :
    ((U⁻¹ : GL (Fin N) (Ql p)).val * D * U.val - 1) * aeval ((U⁻¹ : GL (Fin N) (Ql p)).val * A * U.val) q = 0 ∧
    aeval ((U⁻¹ : GL (Fin N) (Ql p)).val * A * U.val) q * ((U⁻¹ : GL (Fin N) (Ql p)).val * D * U.val - 1) = 0 := by
  have e : (U⁻¹ : GL (Fin N) (Ql p)).val * D * U.val - 1 = (U⁻¹ : GL (Fin N) (Ql p)).val * (D - 1) * U.val := by
    rw [mul_sub, sub_mul, mul_one, U.inv_mul]
  have hu : U.val * (U⁻¹ : GL (Fin N) (Ql p)).val = 1 := U.mul_inv
  rw [IntegralEigenvalues.aeval_conj U A q, e]
  constructor
  · calc (U⁻¹ : GL (Fin N) (Ql p)).val * (D - 1) * U.val * ((U⁻¹ : GL (Fin N) (Ql p)).val * aeval A q * U.val)
        = (U⁻¹ : GL (Fin N) (Ql p)).val * (D - 1) * (U.val * (U⁻¹ : GL (Fin N) (Ql p)).val) * aeval A q * U.val := by
          simp only [mul_assoc]
      _ = 0 := by rw [hu, mul_one, mul_assoc _ (D - 1), h1]; simp
  · calc (U⁻¹ : GL (Fin N) (Ql p)).val * aeval A q * U.val * ((U⁻¹ : GL (Fin N) (Ql p)).val * (D - 1) * U.val)
        = (U⁻¹ : GL (Fin N) (Ql p)).val * aeval A q * (U.val * (U⁻¹ : GL (Fin N) (Ql p)).val) * (D - 1) * U.val := by
          simp only [mul_assoc]
      _ = 0 := by rw [hu, mul_one, mul_assoc _ (aeval A q), h2]; simp

end ShapeTriangularCharpoly
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ShapeRamification
variable {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] {N : ℕ} {w : Pl F}

def Ram (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (i : Fin N) : Prop :=
  ∃ y : Fv F w, Valued.v y = 1 ∧ ShapeTameCharacter.chi ξ i y ≠ 1

theorem ram_lt {m : ℕ} (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ)
    (hξu : ∀ i : Fin N, m ≤ i.val → ∀ t : (Fv F w)ˣ, Valued.v (t : Fv F w) = 1 → ξ i t = 1) (i : Fin N)
    (h : Ram ξ i) : i.val < m := by
  by_contra hge
  obtain ⟨y, hy, hne⟩ := h
  have hy0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
  apply hne
  rw [ShapeTameCharacter.chi, dif_neg hy0, hξu i (not_lt.1 hge) _ (by simpa using hy), Units.val_one]

theorem not_ram {ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ} {i : Fin N} (h : ¬ Ram ξ i) :
    ∀ y : Fv F w, Valued.v y = 1 → ShapeTameCharacter.chi ξ i y = 1 := by
  intro y hy; by_contra hne; exact h ⟨y, hy, hne⟩

theorem same_unif {m : ℕ} (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ)
    (hξu : ∀ i : Fin N, m ≤ i.val → ∀ t : (Fv F w)ˣ, Valued.v (t : Fv F w) = 1 → ξ i t = 1) (i : Fin N)
    (hi : m ≤ i.val) (a b : (Fv F w)ˣ) (ha : TameTaylorWilesSystems.Unif a) (hb : TameTaylorWilesSystems.Unif b) : ξ i a = ξ i b := by
  have hv : Valued.v ((a⁻¹ * b : (Fv F w)ˣ) : Fv F w) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    unfold TameTaylorWilesSystems.Unif at ha hb
    rw [ha, hb]; exact inv_mul_cancel₀ (by simp)
  have e : b = a * (a⁻¹ * b) := by group
  rw [e, map_mul, hξu i hi _ hv, mul_one]

theorem shapeConditionOne_holds : PrincipalSeriesShape.ShapeConditionOne := by
  intro F _ _ p _ N m r w P φ τ ϖ u ξ B hm H t ht P' hOv' hF' h hh
  obtain ⟨h0, hR, hC, hw, hOv, hF, hτ, hϖ, hϖr, hur, hξ1, hξu, hloc, hB⟩ := H
  obtain ⟨ϖ', hϖ', hU', X', hI', hL'⟩ := ShapeTameCharacter.exists_uniformiser_principalSeries r ξ P' φ hR hξ1 (hloc P' hOv') hOv' hF'
  obtain ⟨ϖ0, hϖ0, hU0, X0, hI0, hL0⟩ := ShapeTameCharacter.exists_uniformiser_principalSeries r ξ P φ hR hξ1 (hloc P hOv) hOv hF
  have e0 : ϖ0 = ϖ := Units.ext (hϖ0.trans hϖr.symm)
  have hφl : ∀ Q, TameTaylorWilesSystems.Ov w Q → IsFrob F Q φ → φ⁻¹ ∈ loc F Q := fun Q hQ hFQ =>
    inv_mem (TameTaylorWilesSystems.TameInertiaGenerator.W_loc hQ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.frob_mem hQ hFQ))
  obtain ⟨hT', hd', hz'⟩ := hL' φ⁻¹ (hφl P' hOv' hF') hϖ'.symm
  obtain ⟨hT0, hd0, -⟩ := hL0 φ⁻¹ (hφl P hOv hF) hϖ0.symm
  have hd0' : ∀ i, (LocalLiftingRing.cj X0 (AutomorphyLiftingStatement.gen r) φ⁻¹).val i i = ((ξ i ϖ : (Ql p)ˣ) : Ql p) := fun i => by
    rw [hd0 i, e0]
  have cp' := ShapeTriangularCharpoly.charpoly_eq_prod_of_blockTriangular r X' φ⁻¹ _ hT' hd'
  have cp0 := ShapeTriangularCharpoly.charpoly_eq_prod_of_blockTriangular r X0 φ⁻¹ _ hT0 hd0'
  set f' : Fin N → (Ql p)[X] := fun i => X - C ((ξ i ϖ' : (Ql p)ˣ) : Ql p) with hf'
  set f0 : Fin N → (Ql p)[X] := fun i => X - C ((ξ i ϖ : (Ql p)ˣ) : Ql p) with hf0
  have hge : ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < m), f' i =
      ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < m), f0 i :=
    Finset.prod_congr rfl fun i hi => by
      simp only [hf', hf0, same_unif ξ hξu i (not_lt.1 (Finset.mem_filter.1 hi).2) ϖ' ϖ hU' hϖ]
  have hne : ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < m), f0 i ≠ 0 :=
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
  have hlt : ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < m), f' i =
      ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < m), f0 i := by
    have e : (∏ i, f' i) = ∏ i, f0 i := cp'.symm.trans cp0
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.val < m) f',
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.val < m) f0, hge] at e
    exact mul_right_cancel₀ hne e
  have hQt : ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < m), f0 i =
      ∏ s : Fin m, (X - C ((t s : Ol p) : Ql p)) := by
    rw [IntegralEigenvalues.prod_lt f0 (fun s => by omega)]
    exact Finset.prod_congr rfl fun s _ => by simp only [hf0, ht s]
  have hsub : ∏ i ∈ Finset.univ.filter (Ram ξ), (X - C ((LocalLiftingRing.cj X' (AutomorphyLiftingStatement.gen r) φ⁻¹).val i i)) =
      ∏ i ∈ Finset.univ.filter (Ram ξ), f' i := Finset.prod_congr rfl fun i _ => by simp only [hf', hd' i]
  have hQ : (∏ i : {i // Ram ξ i}, (X - C ((LocalLiftingRing.cj X' (AutomorphyLiftingStatement.gen r) φ⁻¹).val i i))) ∣
      ∏ s : Fin m, (X - C ((t s : Ol p) : Ql p)) := by
    rw [← hQt, ← hlt, ← Finset.prod_subtype (Finset.univ.filter (Ram ξ)) (fun i => by simp)
      (fun i => X - C ((LocalLiftingRing.cj X' (AutomorphyLiftingStatement.gen r) φ⁻¹).val i i)), hsub]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ram_lt ξ hξu i (Finset.mem_filter.1 hi).2⟩
  have hΦ : ∀ i j, (Ram ξ i ↔ ¬ Ram ξ j) → (LocalLiftingRing.cj X' (AutomorphyLiftingStatement.gen r) φ⁻¹).val i j = 0 := by
    intro i j hij
    apply hz' i j
    by_cases hi : Ram ξ i
    · obtain ⟨y, hy, hne⟩ := hi
      exact ⟨y, hy, by rw [not_ram (hij.1 ⟨y, hy, hne⟩) y hy]; exact hne⟩
    · have hj : Ram ξ j := by by_contra hj; exact hi (hij.2 hj)
      obtain ⟨y, hy, hne⟩ := hj
      exact ⟨y, hy, by rw [not_ram hi y hy]; exact fun e => hne e.symm⟩
  have hD := hI' h hh
  have hv1 : Valued.v (TameTaylorWilesSystems.rc w P' h) = 1 := (TameTaylorWilesSystems.T.rc F w P' hOv').1 h hh
  obtain ⟨k1, k2⟩ := BlockPowerVanishing.blk_kill _ (Ram ξ) hΦ hT' (fun i => ShapeTameCharacter.chi ξ i (TameTaylorWilesSystems.rc w P' h))
    (fun i hi => not_ram hi _ hv1) _ hQ
  rw [← hD] at k1 k2
  have k := ShapeTriangularCharpoly.transport X' _ _ _ k1 k2
  rw [← ShapeTriangularCharpoly.gen_eq, ← ShapeTriangularCharpoly.gen_eq] at k
  exact k

end ShapeRamification
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace EigenvalueUnits
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem eig_int (r : Rep N (Ol p)) (g : G) (c : Fin N → Ql p)
    (h : (AutomorphyLiftingStatement.gen r g).val.charpoly = ∏ i, (X - C (c i))) (i : Fin N) : c i ∈ Ol p := by
  refine IntegralEigenvalues.eig_mem (r g).val (c i) ?_
  change ((AutomorphyLiftingStatement.gen r g).val.charpoly).eval (c i) = 0
  rw [h, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem det_val (r : Rep N (Ol p)) (g : G) :
    (Valued.v : Valuation (Ql p) NNReal) (AutomorphyLiftingStatement.gen r g).val.det = 1 := by
  have hu : IsUnit (r g).val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  have e : (AutomorphyLiftingStatement.gen r g).val.det = algebraMap (Ol p) (Ql p) (r g).val.det := by
    rw [RingHom.map_det]; rfl
  rw [e]
  exact (Valuation.integer.integers (Valued.v : Valuation (Ql p) NNReal)).isUnit_iff_valuation_eq_one.1 hu

theorem val_one_of_prod {ι : Type} [Fintype ι] (f : ι → NNReal) (h1 : ∀ i, f i ≤ 1) (h : ∏ i, f i = 1) (i : ι) :
    f i = 1 := by
  refine le_antisymm (h1 i) ?_
  rw [← h, ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => h1 j)

theorem eig_unit (r : Rep N (Ol p)) (g : G) (c : Fin N → Ql p)
    (h : (AutomorphyLiftingStatement.gen r g).val.charpoly = ∏ i, (X - C (c i))) (hd : (AutomorphyLiftingStatement.gen r g).val.det = ∏ i, c i) (i : Fin N) :
    (Valued.v : Valuation (Ql p) NNReal) (c i) = 1 := by
  refine val_one_of_prod (fun j => (Valued.v : Valuation (Ql p) NNReal) (c j))
    (fun j => (Valuation.mem_valuationSubring_iff _ _).1 (eig_int r g c h j)) ?_ i
  rw [← map_prod, ← hd, det_val]

end EigenvalueUnits
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ShapeIntegralityFacts

theorem facts (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (r : Rep N (Ol p)) (w : Pl F)
    (P : Ideal Zb) (φ τ : G) (ϖ u : (Fv F w)ˣ) (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p)
    (H : PrincipalSeriesShape.ShHyp F p N m r w P φ τ ϖ u ξ B) :
    (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly = ∏ i, (X - C (ξ i ϖ : Ql p)) ∧
    (AutomorphyLiftingStatement.gen r φ⁻¹).val.det = ∏ i, (ξ i ϖ : Ql p) ∧
    (AutomorphyLiftingStatement.gen r τ).val.charpoly = ∏ i, (X - C (ξ i u : Ql p)) ∧
    (∀ i : Fin N, m ≤ i.val → ξ i u = 1) ∧
    ∀ j : ℕ, ((AutomorphyLiftingStatement.gen r τ).val * (AutomorphyLiftingStatement.gen r φ⁻¹).val ^ j).trace = ∑ i, (ξ i u : Ql p) * (ξ i ϖ : Ql p) ^ j := by
  obtain ⟨h0, hR, hC, hw, hOv, hF, hτ, hϖ, hϖr, hur, hξ1, hξu, hloc, hB⟩ := H
  obtain ⟨ϖ', hϖ', -, X, hI, hW⟩ := ShapeTameCharacter.exists_uniformiser_principalSeries r ξ P φ hR hξ1 (hloc P hOv) hOv hF
  have e : ϖ' = ϖ := Units.ext (hϖ'.trans hϖr.symm)
  subst e
  have hφW : φ⁻¹ ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hOv).W := TameTaylorWilesSystems.ParahoricReciprocityLemmas.mem_of_ne hOv (by rw [← hϖ']; exact ϖ'.ne_zero)
  have hφl := TameTaylorWilesSystems.TameInertiaGenerator.W_loc hOv hφW
  obtain ⟨hT, hd, -⟩ := hW φ⁻¹ hφl hϖ'.symm
  have huv : Valued.v (u : Fv F w) = 1 := by rw [hur]; exact (TameTaylorWilesSystems.T.rc F w P hOv).1 τ hτ
  have hτd := hI τ hτ
  have hτc : ∀ i, ShapeTameCharacter.chi ξ i (TameTaylorWilesSystems.rc w P τ) = ξ i u := fun i => by rw [← hur, ShapeTameCharacter.chi_unit]
  refine ⟨ShapeTriangularCharpoly.charpoly_eq_prod_of_blockTriangular r X φ⁻¹ _ hT hd, ConjugateDeterminantSplit.det_eq_prod_of_conj_blockTriangular X _ _ hT hd,
    ShapeTriangularCharpoly.charpoly_eq_prod_of_blockTriangular r X τ (fun i => (ξ i u : Ql p)) (by rw [hτd]; exact Matrix.blockTriangular_diagonal _)
      (fun i => by rw [hτd, Matrix.diagonal_apply_eq, hτc]),
    fun i hi => hξu i hi u huv, fun j => ?_⟩
  have hτW := TameTaylorWilesSystems.TameInertiaGenerator.I_W hOv hτ
  have hgW : τ * φ⁻¹ ^ j ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hOv).W := mul_mem hτW (pow_mem hφW j)
  have hrc : TameTaylorWilesSystems.rc w P (τ * φ⁻¹ ^ j) = ((u * ϖ' ^ j : (Fv F w)ˣ) : Fv F w) := by
    rw [TameTaylorWilesSystems.TameInertiaGenerator.rc_mul hOv hτW (pow_mem hφW j), TameTaylorWilesSystems.TameInertiaGenerator.rc_pow hOv hφW, ← hϖ', ← hur, Units.val_mul,
      Units.val_pow_eq_pow_val]
  have htr := (hloc P hOv).2 _ (TameTaylorWilesSystems.TameInertiaGenerator.W_loc hOv hgW) _ hrc
  have hτG : τ ∈ Gal F := (Subgroup.mem_inf.1 hτ).2
  have hφG : φ⁻¹ ∈ Gal F := (Subgroup.mem_inf.1 hφl).2
  rw [TameTaylorWilesSystems.TameInertiaGenerator.gen_mul hR.1 hτG (pow_mem hφG j), TameTaylorWilesSystems.TameInertiaGenerator.gen_pow hR.1 hφG] at htr
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]

end ShapeIntegralityFacts
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ShapeIntegrality

theorem b_mem (F : Fld) [NumberField F] (p : ℕ) [Fact p.Prime] (N m : ℕ) (w : Pl F) (ϖ : (Fv F w)ˣ)
    (ξ : Fin N → (Fv F w)ˣ →* (Ql p)ˣ) (B : Fin (m + 1) → Ql p)
    (hq : (Valued.v : Valuation (Ql p) NNReal) (Ideal.absNorm w.asIdeal : Ql p) = 1)
    (hv : ∀ i, (Valued.v : Valuation (Ql p) NNReal) (ξ i ϖ : Ql p) = 1)
    (hB : ∀ k : Fin (m + 1), (Ideal.absNorm w.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * B k =
      ((Finset.univ.filter fun i : Fin N => m ≤ i.val).val.map fun i =>
        (Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1) / (ξ i ϖ : Ql p)).esymm k) (k : Fin (m + 1)) : B k ∈ Ol p := by
  have hqe : (Valued.v : Valuation (Ql p) NNReal) ((Ideal.absNorm w.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2)) = 1 := by
    rw [map_pow, hq, one_pow]
  have hq0 : (Ideal.absNorm w.asIdeal : Ql p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) ≠ 0 := fun h => by
    rw [h, map_zero] at hqe; exact zero_ne_one hqe
  rw [← inv_mul_cancel_left₀ hq0 (B k), hB k]
  refine mul_mem (ConjugateDeterminantSplit.inv_mem_of_val _ hqe) (ConjugateDeterminantSplit.esymm_mem _ (fun x hx => ?_) k)
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  rw [div_eq_mul_inv]
  exact mul_mem (pow_mem (ConjugateDeterminantSplit.mem_of_val _ hq) _) (ConjugateDeterminantSplit.inv_mem_of_val _ (hv i))

end ShapeIntegrality

theorem ShapeIntegrality.shInt_holds : PrincipalSeriesShape.ShInt := by
  intro F _ _ p _ N m r w P φ τ ϖ u ξ B hm H
  obtain ⟨hcp, hdet, hcpτ, hu1, htr⟩ := ShapeIntegralityFacts.facts F p N m r w P φ τ ϖ u ξ B H
  have hw := H.2.2.2.1
  have hB := H.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmϖ := EigenvalueUnits.eig_int r φ⁻¹ _ hcp
  have hv := EigenvalueUnits.eig_unit r φ⁻¹ _ hcp hdet
  have hmu := EigenvalueUnits.eig_int r τ _ hcpτ
  have hq := ConjugateDeterminantSplit.nat_val (p := p) _ (ConjugateDeterminantSplit.not_dvd w hw)
  have hBm := ShapeIntegrality.b_mem F p N m w ϖ ξ B hq hv hB
  have hI := Valuation.integer.integers (Valued.v : Valuation (Ql p) NNReal)
  refine ⟨fun s => ⟨_, hmϖ ⟨s, by omega⟩⟩, fun s => ⟨_, hmu ⟨s, by omega⟩⟩, fun k => ⟨B k, hBm k⟩,
    fun j => ⟨_, hmϖ ⟨m + j, by omega⟩⟩, fun s => hI.isUnit_iff_valuation_eq_one.2 (hv _),
    fun s => hI.isUnit_iff_valuation_eq_one.2 (hv _), fun s => ⟨rfl, rfl⟩, fun j => rfl, fun k => rfl, ?_, ?_⟩
  · rw [hcp, ConjugateDeterminantSplit.prod_split hm]
  · intro j
    rw [htr j, ConjugateDeterminantSplit.sum_split hm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hu1 _ (by simp), Units.val_one, one_mul]
    rfl

end WeightedShifting

end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix
set_option linter.unusedSectionVars false
namespace WeightedShifting
namespace ConjugateSelfDualRelation

variable {p N : ℕ} [Fact p.Prime]

theorem mul_self_eq_one_of_isCx {c : G} (h : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨φ, h⟩ := h
  exact AlgEquiv.ext fun x => φ.injective (by simp [h])

theorem gen_mul {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsRep H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    AutomorphyLiftingStatement.gen r (a * b) = AutomorphyLiftingStatement.gen r a * AutomorphyLiftingStatement.gen r b := by
  simp only [AutomorphyLiftingStatement.gen, hr.1 a ha b hb, map_mul]

theorem gen_inv {H : Subgroup G} {r : Rep N (Ol p)} (hr : IsRep H r) {a : G} (ha : a ∈ H) :
    AutomorphyLiftingStatement.gen r a⁻¹ = (AutomorphyLiftingStatement.gen r a)⁻¹ := by
  have e1 : AutomorphyLiftingStatement.gen r 1 = 1 := by
    have := gen_mul hr (one_mem H) (one_mem H)
    rw [one_mul] at this
    exact left_eq_mul.1 this
  have := gen_mul hr ha (inv_mem ha)
  rw [mul_inv_cancel, e1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem notin {F : Fld} [NumberField F] {w : Pl F} {P' : Ideal Zb} (hw : w ∉ UnitaryTraceFormula.ovP F p) (hOv : TameTaylorWilesSystems.Ov w P') :
    (p : Zb) ∉ P' := fun h => hw (by
  show (p : 𝓞 F) ∈ w.asIdeal
  rw [← hOv.2]
  exact Ideal.mem_comap.2 (by rw [map_natCast]; exact h))

theorem conjugateSelfDual_relation {F : Fld} [NumberField F] {r : Rep N (Ol p)} {w : Pl F} {P' : Ideal Zb} {φ c : G}
    (hC : UnitarySimilitudeShimura.IsConjugateSelfDual F r) (hw : w ∉ UnitaryTraceFormula.ovP F p) (hOv : TameTaylorWilesSystems.Ov w P') (hF : IsFrob F P' φ) (hc : AutomorphicRepresentationsGL.IsCx c) :
    ∃ X : GL (Fin N) (Ql p),
      (AutomorphyLiftingStatement.gen r (c * φ⁻¹ * c)).val * X.val * (AutomorphyLiftingStatement.gen r φ⁻¹).valᵀ = ((Ideal.absNorm w.asIdeal : Ql p) ^ (N - 1)) • X.val ∧
      ∀ h ∈ Ine P' ⊓ Gal F, (AutomorphyLiftingStatement.gen r (c * h * c)).val * X.val * (AutomorphyLiftingStatement.gen r h).valᵀ = X.val := by
  obtain ⟨X, hX⟩ := hC c hc
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (mul_self_eq_one_of_isCx hc)
  have hl := notin hw hOv
  refine ⟨X, ?_, fun h hh => ?_⟩
  · have e := hX φ⁻¹ (inv_mem hF.1)
    rw [hci] at e
    have he : eps p φ = (Ideal.absNorm w.asIdeal : Ql p) := by
      rw [LocalLiftingRing.B.eps_frob hOv.1 hl hF, ClassFieldsTheory.R.residueCard_eq_absNorm₄ hOv.2]
    have h1 : eps p φ * eps p φ⁻¹ = 1 := by rw [← LocalLiftingRing.B.eps_mul, mul_inv_cancel, LocalLiftingRing.B.eps_one]
    rw [← he]
    conv_rhs => rw [← e]
    rw [smul_smul, ← mul_pow, h1, one_pow, one_smul]
  · have e := hX h hh.2
    rw [hci, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hOv.1 hl hh.1, one_pow, one_smul] at e
    exact e

section
variable {K : Type} [Field K] {n m : ℕ}

theorem core (A R Y Yi Φ Ψ H Hi : Matrix (Fin n) (Fin n) K) (Q : K) (t : Fin m → K)
    (hY : Y * Yi = 1) (h1 : Φ * Ψ = 1) (h2 : Ψ * Φ = 1) (hA : A * Y * Φᵀ = Q • Y) (hR : R * Y * Hᵀ = Y)
    (hH : H * Hi = 1) (hyp : aeval Φ (∏ s, (X - C (t s))) * (Hi - 1) = 0) :
    (R - 1) * aeval A (∏ s, (C (t s) * X - C Q)) = 0 := by
  have hH' : Hi * H = 1 := mul_eq_one_comm.1 hH
  have hAY : A * Y = Y * (Q • Ψᵀ) := by
    have e : Φᵀ * Ψᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
    calc A * Y = A * Y * Φᵀ * Ψᵀ := by rw [mul_assoc (A * Y), e, mul_one]
      _ = Y * (Q • Ψᵀ) := by rw [hA, Matrix.smul_mul, Matrix.mul_smul]
  have hRY : R * Y = Y * Hiᵀ := by
    have e : Hᵀ * Hiᵀ = 1 := by rw [← Matrix.transpose_mul, hH', Matrix.transpose_one]
    calc R * Y = R * Y * Hᵀ * Hiᵀ := by rw [mul_assoc (R * Y), e, mul_one]
      _ = Y * Hiᵀ := by rw [hR]
  have hg : aeval (Q • Ψ) (∏ s, (C (t s) * X - C Q)) * (Hi - 1) = 0 := by
    have e := LinearFactorProducts.pw Φ Ψ h1 h2 Q t Finset.univ
    have hp : Ψ ^ (Finset.univ : Finset (Fin m)).card * Φ ^ (Finset.univ : Finset (Fin m)).card = 1 := by
      rw [← (show Commute Ψ Φ from h2.trans h1.symm).mul_pow, h2, one_pow]
    calc aeval (Q • Ψ) (∏ s, (C (t s) * X - C Q)) * (Hi - 1)
        = Ψ ^ (Finset.univ : Finset (Fin m)).card * (Φ ^ (Finset.univ : Finset (Fin m)).card *
            aeval (Q • Ψ) (∏ s, (C (t s) * X - C Q))) * (Hi - 1) := by rw [← mul_assoc, hp, one_mul]
      _ = 0 := by rw [e, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, hyp, mul_zero, smul_zero]
  have ht : (Hiᵀ - 1) * aeval (Q • Ψᵀ) (∏ s, (C (t s) * X - C Q)) = 0 := by
    have e := congrArg Matrix.transpose hg
    rwa [Matrix.transpose_mul, LinearFactorProducts.tr_aeval, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_zero] at e
  calc (R - 1) * aeval A (∏ s, (C (t s) * X - C Q))
      = (R - 1) * aeval A (∏ s, (C (t s) * X - C Q)) * Y * Yi := by rw [mul_assoc _ Y, hY, mul_one]
    _ = Y * ((Hiᵀ - 1) * aeval (Q • Ψᵀ) (∏ s, (C (t s) * X - C Q))) * Yi := by
        rw [mul_assoc (R - 1), LinearFactorProducts.semi_aeval hAY, ← mul_assoc, Matrix.sub_mul, hRY, Matrix.one_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = 0 := by rw [ht, mul_zero, zero_mul]

end
end ConjugateSelfDualRelation
end WeightedShifting
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix
namespace WeightedShifting
namespace ShapeConjugateSelfDual

theorem shapeConditionTwo_holds : WeightedShifting.PrincipalSeriesShape.ShapeConditionTwo := by
  intro F _ _ p _ N m r w P φ τ ϖ u ξ B hm H t hM1 P' hP' hF' c hc h hh
  obtain ⟨h0, hR, hC, hw, -⟩ := H
  obtain ⟨X, hA, hRel⟩ := ConjugateSelfDualRelation.conjugateSelfDual_relation hC hw hP' hF' hc
  have hH : (AutomorphyLiftingStatement.gen r h).val * (AutomorphyLiftingStatement.gen r h⁻¹).val = 1 := by
    rw [ConjugateSelfDualRelation.gen_inv hR hh.2]; exact Units.mul_inv _
  exact ConjugateSelfDualRelation.core _ _ X.val (X⁻¹ : GL (Fin N) (Ql p)).val (AutomorphyLiftingStatement.gen r φ⁻¹).val
    ((AutomorphyLiftingStatement.gen r φ⁻¹)⁻¹ : GL (Fin N) (Ql p)).val _ _ _ _ (Units.mul_inv X) (Units.mul_inv _) (Units.inv_mul _)
    hA (hRel h hh) hH (hM1 P' hP' hF' h⁻¹ (inv_mem hh))

theorem shapeConditionThree_holds : WeightedShifting.PrincipalSeriesShape.ShapeConditionThree := by
  intro F _ _ p _ N m r w P φ τ ϖ u ξ B hm H t b2 β ht hβ hβv hb hcp c hc
  obtain ⟨h0, hR, hC, hw, hOv, hF, -, -, -, -, -, -, -, hB⟩ := H
  obtain ⟨Y0, hA, -⟩ := ConjugateSelfDualRelation.conjugateSelfDual_relation hC hw hOv hF hc
  set q : Ql p := (Ideal.absNorm w.asIdeal : Ql p) with hq
  set Q : Ql p := q ^ (N - 1) with hQ
  have hΦ : IsUnit (AutomorphyLiftingStatement.gen r φ⁻¹).val := (AutomorphyLiftingStatement.gen r φ⁻¹).isUnit
  have hcpA := LinearFactorProducts.charpoly_eq_charpoly_smul_inv _ _ Y0 Q hΦ hA
  have hs : (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly =
      ((Finset.univ.val.map (fun s => ((t s : Ol p) : Ql p)) + Finset.univ.val.map (fun s => ((β s : Ol p) : Ql p))).map
        fun a => X - C a).prod := by
    rw [hcp, Multiset.map_add, Multiset.prod_add, LinearFactorProducts.prod_fin, LinearFactorProducts.prod_fin]
  obtain ⟨hdet, hmain⟩ := LinearFactorProducts.det_eq_prod_and_charpoly_smul_inv _ hΦ Q _ hs
  rw [Multiset.map_add, Multiset.prod_add, LinearFactorProducts.prod_fin2, LinearFactorProducts.prod_fin2] at hmain
  rw [Multiset.prod_add] at hdet
  have hβ0 : ∀ j, ((β j : Ol p) : Ql p) ≠ 0 := fun j => ((hβ j).map (algebraMap (Ol p) (Ql p))).ne_zero
  have hesym := LinearFactorProducts.esym_part m (N - m) (by omega) (fun j => ((β j : Ol p) : Ql p)) hβ0 Q
    (fun k => q ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * ((b2 k : Ol p) : Ql p)) (fun k => by
      rw [hb k, hB k, LinearFactorProducts.filt hm]
      congr 3
      funext j
      rw [hβv j])
  have hsum : (∑ k : Fin (m + 1), C ((-1 : Ql p) ^ (k : ℕ) * (q ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
      ((b2 k : Ol p) : Ql p))) * X ^ (m - k)) = ∑ k : Fin (m + 1), C ((-1 : Ql p) ^ (k : ℕ) *
      q ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * ((b2 k : Ol p) : Ql p)) * X ^ (m - k) :=
    Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
  have hC0 : C (∏ j, ((β j : Ol p) : Ql p)) ≠ 0 :=
    Polynomial.C_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => hβ0 j)
  apply mul_left_cancel₀ hC0
  rw [hcpA]
  calc C (∏ j, ((β j : Ol p) : Ql p)) * (C (∏ s, ((t s : Ol p) : Ql p)) * (Q • (AutomorphyLiftingStatement.gen r φ⁻¹).val⁻¹).charpoly)
      = C (AutomorphyLiftingStatement.gen r φ⁻¹).val.det * (Q • (AutomorphyLiftingStatement.gen r φ⁻¹).val⁻¹).charpoly := by
        rw [hdet, ← Finset.prod_eq_multiset_prod, ← Finset.prod_eq_multiset_prod, map_mul]; ring
    _ = _ := hmain
    _ = _ := by rw [hesym, hsum]; ring

end ShapeConjugateSelfDual
end WeightedShifting

end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def SphericalEmbedsInPrincipalSeries : Prop := ∀ (x : Pt) (m : ℕ) (ρ : Rp (GLv (Fin m) x.v)), 0 < m → ρ.Good → ρ.Sph →
  ∃ z : Fin m → ℂ, (Monotone fun i => (z i).re) ∧
    AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel m) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (BaseChangeAndInduction.nu x (z i))) 0) ρ
def PrincipalSeriesBlockEigenvalue : Prop := ∀ (x : Pt) (m : ℕ) (ρ : Rp (GLv (Fin m) x.v)) (z : Fin m → ℂ), 0 < m → ρ.Good →
  AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel m) (fun i => TameTaylorWilesSystems.ParahoricBlocks.pc (BaseChangeAndInduction.nu x (z i))) 0) ρ →
  (∃ l : ρ.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m, ∀ v, l (ρ.π g v) = l v) ∧
    ∀ d v, l (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = torC (fun i => BaseChangeAndInduction.nu x (z i)) d * l v) ∧
  ∀ y : ρ.Y, (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin m), ρ.π g y = y) → ∀ k : Fin (m + 1),
    ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.v (Fin m)) (UnitaryTraceFormula.tk x.v m k)⁻¹) y =
      ((Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((k : ℕ) : ℂ) * ((m : ℂ) - (k : ℕ))) / 2) *
        (Finset.univ.val.map fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ z i).esymm k) • y
end WeightedShifting
end
end
section
open scoped Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnramifiedCharacterSupport
variable {x : Pt}

theorem ex_ch_nu₂ (z : ℂ) : LocalHarmonicAnalysis.LinkedSegments.ex (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) = z.re := by
  have h1 : Fintype.card (Fin 1) = 1 := by simp
  rw [← BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw h1 z]
  have g : ((AutomorphicRepresentationsGL.triv (GLv (Fin 1) x.v)).tw z).Good := AutomorphicRepresentationsGL.Lc.good_tw AutomorphicRepresentationsGL.Lc.good_triv z
  have := LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.1 (UnitaryBaseChange.PartialSumConvexity.CE_trivial_twist_of_card_eq_one (x := x) h1 z)
  simpa using LocalHarmonicAnalysis.LinkedSegments.ex_eq g this

theorem sl_ch_nu (z : ℂ) : LocalHarmonicAnalysis.LinkedSegments.sl (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) = z.re := by
  rw [LocalHarmonicAnalysis.LinkedSegments.sl, ex_ch_nu₂, BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont z)]; simp

theorem val_det {ι : Type} [Fintype ι] [DecidableEq ι] {g : GLv ι x.v} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup x.v ι) :
    Valued.v ((Matrix.GeneralLinearGroup.det g : x.Kˣ) : x.K) = 1 := by
  have hn := SymplecticTransfer.norm_det_integralGLSubgroup hg
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  exact le_antisymm ((TameTaylorWilesSystems.ParahoricBlockCharacter.nle _).1 hn.le) (not_lt.1 fun h' => by rw [← TameTaylorWilesSystems.ParahoricBlockCharacter.nlt] at h'; linarith)

theorem cl_of_supp {φ c : LocalHarmonicAnalysis.LinkedSegments.Cl x} (hc : LocalHarmonicAnalysis.LinkedSegments.Cu c) (hp : 0 < LocalHarmonicAnalysis.LinkedSegments.dm φ) (h : LocalHarmonicAnalysis.LinkedSegments.supp φ = {c}) : φ = c := by
  obtain ⟨M, cM, eM⟩ := LocalHarmonicAnalysis.LinkedSegments.cs hp
  have e1 := eM.sq.supp_eq_of_subquotient_supercuspidal cM
  rw [h] at e1
  have : M = [c] := by
    have := (Multiset.coe_eq_coe.1 ((Multiset.coe_singleton c).trans e1)).symm
    exact List.Perm.eq_singleton this
  subst this
  exact (LocalHarmonicAnalysis.LinkedSegments.self_aux hc.pos).2 φ eM.sq
end UnramifiedCharacterSupport
end WeightedShifting
end
end
section
open scoped Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SegmentCharacter
open UnramifiedCharacterSupport
variable {x : Pt}

theorem seg_chr {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Rp (GLv ι x.v)} (g : τ.Good) (n0 : 0 < Fintype.card ι)
    {Δ : AutomorphicRepresentationsGL.Sg x.v} (hΔ : AutomorphicRepresentationsGL.IsSeg Δ.σ Δ.k (AutomorphicRepresentationsGL.reindexToFin τ)) (hs : τ.Sph)
    (hsupp : ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl τ), ∃ w : ℂ, c = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x w)) :
    ∃ w : ℂ, LocalHarmonicAnalysis.LinkedSegments.cl τ = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x w) := by
  have hS : LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl τ) = LocalHarmonicAnalysis.LinkedSegments.pts Δ := by
    have := LocalHarmonicAnalysis.LinkedSegments.seg_supp hΔ
    rwa [AutomorphicRepresentationsGL.reindexToFin, LocalHarmonicAnalysis.LinkedSegments.class_reindex _ g] at this
  have m0 : LocalHarmonicAnalysis.LinkedSegments.cl (Δ.σ.tw ((((0 : Fin (Δ.k + 1)) : ℕ) : ℂ) - (Δ.k : ℂ) / 2)) ∈ LocalHarmonicAnalysis.LinkedSegments.pts Δ :=
    List.mem_ofFn.2 ⟨0, rfl⟩
  obtain ⟨w0, hj⟩ := hsupp _ (by rw [hS]; exact Multiset.mem_coe.2 m0)
  set η : BaseChangeAndInduction.Chr x := BaseChangeAndInduction.nu x ((Δ.k : ℂ) / 2) * BaseChangeAndInduction.nu x w0 with hη
  have hc : Continuous η := ((BaseChangeAndInduction.nu_cont _).mul (BaseChangeAndInduction.nu_cont w0)).congr fun _ => rfl
  have hcl : LocalHarmonicAnalysis.LinkedSegments.cl Δ.σ = BaseChangeAndInduction.ch η := by
    have z0 : ((Δ.k : ℂ) / 2 + ((((0 : Fin (Δ.k + 1)) : ℕ) : ℂ) - (Δ.k : ℂ) / 2)) = 0 := by simp
    rw [hη, ← BaseChangeAndInduction.twist_charClass, ← hj, ← BaseChangeAndInduction.tw_nu, AutomorphicTensorProduct.tw_nu_nu, z0, AutomorphicTensorProduct.tw_nu_zero]
  have h0 : TameTaylorWilesSystems.ParahoricMackey.HasIsotypicVector τ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v fun _ : ι => (0 : ℤ)) (fun _ => 1) := by
    rw [TameTaylorWilesSystems.ParahoricBlockCharacter.PJ_const_eq_integralGL]
    obtain ⟨y, y0, hy⟩ := hs
    exact ⟨y, y0, fun k hk => by rw [hy k hk, one_smul]⟩
  have h1 := TameTaylorWilesSystems.ParahoricBlockCharacter.fx_reindex (Fintype.equivFin ι).symm h0
  have F3 : TameTaylorWilesSystems.ParahoricMackey.HasIsotypicVector (AutomorphicRepresentationsGL.reindexToFin τ) (SymplecticTransfer.IntegralGLSubgroup x.v (Fin (Fintype.card ι)))
      (fun g => (η (Matrix.GeneralLinearGroup.det g) : ℂ)) := by
    change TameTaylorWilesSystems.ParahoricMackey.HasIsotypicVector (AutomorphicRepresentationsGL.reidx (Fintype.equivFin ι).symm τ) _ _
    obtain ⟨y, y0, hy⟩ := h1
    refine ⟨y, y0, fun k hk => ?_⟩
    have e : η (Matrix.GeneralLinearGroup.det k) = 1 := by
      simp only [hη, MonoidHom.mul_apply, BaseChangeAndInduction.nu, WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ (val_det hk), mul_one]
    show _ = ((η (Matrix.GeneralLinearGroup.det k) : ℂˣ) : ℂ) • y
    rw [e, Units.val_one]
    exact hy k (by rw [show ((fun _ : ι => (0 : ℤ)) ∘ (Fintype.equivFin ι).symm) = fun _ => (0 : ℤ) from rfl,
      TameTaylorWilesSystems.ParahoricBlockCharacter.PJ_const_eq_integralGL]; exact hk)
  have k0 : Δ.k = 0 := TameTaylorWilesSystems.PrincipalSeriesSupport.segTw x _ _ _ _ _ η hΔ hc hcl F3
  have hl : (LocalHarmonicAnalysis.LinkedSegments.pts Δ).length = 1 := by rw [LocalHarmonicAnalysis.LinkedSegments.pts_len, k0]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
  have hm := m0
  rw [ha, List.mem_singleton] at hm
  refine ⟨w0, cl_of_supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont w0)) (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; exact n0) ?_⟩
  rw [hS, ha, ← hm, hj]; rfl
end SegmentCharacter
end WeightedShifting
end
end
section
open scoped Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SphericalEmbedding
open UnramifiedCharacterSupport SegmentCharacter

theorem emb : SphericalEmbedsInPrincipalSeries := by
  intro x m ρ m0 g hs
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨z0, hH⟩ := TameTaylorWilesSystems.ParahoricBlocks.exists_hecke g ⟨y, y0, hy⟩
  obtain ⟨-, zz, hsub, -⟩ := hH
  have hsp := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel g hsub
  obtain ⟨L, a, b, c⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_emb (φ := LocalHarmonicAnalysis.LinkedSegments.cl ρ) (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simpa)
  obtain ⟨β, d, D⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat a.dim.2 (a.dim.1.symm.trans ((LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g).trans (Fintype.card_fin m)))
  have E : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β d 0) ρ := a.any g D
  have mono : Monotone fun i => LocalHarmonicAnalysis.LinkedSegments.sl (LocalHarmonicAnalysis.LinkedSegments.cl (d i)) := monotone_iff_forall_lt.2 fun i j l => by
    rw [← D.2] at c; exact List.pairwise_ofFn.1 c l
  have inD : ∀ i, AutomorphicRepresentationsGL.InD (d i) (LocalHarmonicAnalysis.LinkedSegments.sl (LocalHarmonicAnalysis.LinkedSegments.cl (d i))) := fun i => (b _ (D.mem i)).any
  choose Δ hΔ using fun i => (LocalHarmonicAnalysis.zelevinsky_classification.2.2.1 x _ (d i) (AutomorphicRepresentationsGL.Lc.ne_B β i) (D.1 i)).1 ⟨_, inD i⟩
  have F : TameTaylorWilesSystems.ParahoricMackey.HasIsotypicVector (AutomorphicTensorProduct.ParahoricSubgroups.IR β d 0) (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v fun _ : Fin m => (0 : ℤ)) (fun _ => 1) := by
    rw [TameTaylorWilesSystems.ParahoricBlockCharacter.PJ_const_eq_integralGL]
    obtain ⟨f, f0, hf⟩ := AutomorphicTensorProduct.ParahoricSubgroups.fix_emb E ⟨y, y0, hy⟩
    exact ⟨f, f0, fun k hk => by rw [hf k hk, one_smul]⟩
  obtain ⟨s, hs'⟩ := TameTaylorWilesSystems.ParahoricMackey.mackey_isotypic_levi F
  have sph : ∀ i, (d i).Sph := fun i => by
    obtain ⟨u, u0, hu⟩ := hs' i
    rw [show (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v fun a : β.B i => (fun _ : Fin m => (0 : ℤ)) (s a.1)) = SymplecticTransfer.IntegralGLSubgroup x.v (β.B i) from
      TameTaylorWilesSystems.ParahoricBlockCharacter.PJ_const_eq_integralGL 0] at hu
    exact ⟨u, u0, fun k hk => by rw [hu k hk, one_smul]⟩
  have hsq := a.sq.supp
  have hsu : ∀ i, ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (d i)), ∃ w : ℂ, c = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x w) := fun i c hc => by
    have : c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl ρ) := by
      rw [hsq]
      exact Multiset.mem_of_le (List.single_le_sum (fun _ _ => Multiset.zero_le _) _
        (List.mem_map_of_mem (D.mem i))) hc
    rw [hsp, Multiset.mem_map] at this
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, hw.symm⟩
  choose w hw using fun i => seg_chr (D.1 i) (Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B β i)) (hΔ i) (sph i) (hsu i)
  have card1 : ∀ i, Fintype.card (β.B i) = 1 := fun i => by
    rw [← LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (D.1 i), hw i, BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont _)]
  have hr : β.r = m := by
    have := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card β
    simpa [card1] using this
  have hre : ∀ i, (w i).re = LocalHarmonicAnalysis.LinkedSegments.sl (LocalHarmonicAnalysis.LinkedSegments.cl (d i)) := fun i => by rw [hw i, sl_ch_nu]
  refine ⟨fun j => w (Fin.cast hr.symm j), fun i j l => ?_, ?_⟩
  · simp only [hre]; exact mono (Fin.cast_le_cast _ |>.2 l)
  · refine LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.any g ⟨fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (TameTaylorWilesSystems.ParahoricBlocks.class_character_of_card_eq_one (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) _).symm
      (BaseChangeAndInduction.good_chr (BaseChangeAndInduction.nu_cont _)), ?_⟩ ⟨m, ρ, β, d, g, rfl, D, E⟩
    rw [← D.2]
    simp only [TameTaylorWilesSystems.ParahoricBlocks.class_character_of_card_eq_one (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel _), hw]
    exact (List.ofFn_congr hr fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x (w i))).symm
end SphericalEmbedding
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SecondBlockStatement
def BlkTwoI : Prop := ∀ (x : Pt) (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (TameTaylorWilesSystems.Gv x.v m) V) (y : V)
  (b : Fin (m + 1) → ℂ), 0 < m → SymplecticTransfer.Smooth σ → SymplecticTransfer.Irred σ → y ≠ 0 →
  (∀ g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin m), σ g y = y) →
  (∀ k : Fin (m + 1), σ.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.v (Fin m)) (UnitaryTraceFormula.tk x.v m k)⁻¹) y = b k • y) →
  ∃ (z : Fin m → ℂ) (l : V →ₗ[ℂ] ℂ), l ≠ 0 ∧ (Monotone fun i => (z i).re) ∧ (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v m, ∀ v, l (σ g v) = l v) ∧
    (∀ d v, l (σ (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = torC (fun i => BaseChangeAndInduction.nu x (z i)) d * l v) ∧
    ∀ k : Fin (m + 1), b k = (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((k : ℕ) : ℂ) * ((m : ℂ) - (k : ℕ))) / 2) *
      (Finset.univ.val.map fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ z i).esymm k
end SecondBlockStatement
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SecondBlockReduction
theorem alg_map {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G V) (τ : Representation ℂ G W) (f : V →ₗ[ℂ] W)
    (he : ∀ g v, f (σ g v) = τ g (f v)) (a : MonoidAlgebra ℂ G) (v : V) :
    f (σ.asAlgebraHom a v) = τ.asAlgebraHom a (f v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp [he]
  | add a b ha hb => simp [map_add, ha, hb]
  | smul c a ha => simp [map_smul, ha]
theorem red (h : SecondBlockStatement.BlkTwoI) : BlkTwo := by
  intro x m V _ _ σ y b hm hs hy hsp hK hb
  obtain ⟨ρ, p, ⟨hρs, hρi⟩, hp, he⟩ := AutomorphicComparison.irr_quot (H := TameTaylorWilesSystems.Gv x.v m) ⟨V, σ⟩ hs y hy fun W hW hyW => by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨g, rfl⟩; exact hW g y hyW
  have hpy : p y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := hρi.1.exists_pair_ne
    have hz : ∀ v, p v = 0 := by
      have : Submodule.span ℂ (Set.range fun g => σ g y) ≤ LinearMap.ker p := by
        rw [Submodule.span_le]; rintro _ ⟨g, rfl⟩
        show p (σ g y) = 0
        rw [he g y, h0, map_zero]
      intro v; exact this (hsp ▸ Submodule.mem_top)
    obtain ⟨a', rfl⟩ := hp a; obtain ⟨c', rfl⟩ := hp c
    exact hac (by rw [hz a', hz c'])
  obtain ⟨z, l, hl, hmo, hU, hT, hB⟩ := h x m ρ.Y ρ.π (p y) b hm hρs hρi hpy
    (fun g hg => by
      show ρ.π g (p y) = p y
      rw [← he g y, hK g hg])
    (fun k => by rw [← alg_map σ ρ.π p he, hb k, map_smul])
  refine ⟨z, l.comp p, fun h0 => hl ?_, hmo, fun g hg v => ?_, fun d v => ?_, hB⟩
  · ext w; obtain ⟨v, rfl⟩ := hp w
    exact LinearMap.congr_fun h0 v
  · simp only [LinearMap.comp_apply]; rw [he g v]; exact hU g hg (p v)
  · simp only [LinearMap.comp_apply]; rw [he]; exact hT d (p v)
end SecondBlockReduction
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem blkTwo_holds (h : SecondBlockStatement.BlkTwoI) : BlkTwo := SecondBlockReduction.red h
end WeightedShifting
end
section
open scoped Classical NumberField
set_option linter.unusedVariables false
namespace WeightedShifting
namespace SecondBlockEigenvalues

theorem blkTwoI (h1 : SphericalEmbedsInPrincipalSeries) (h2 : PrincipalSeriesBlockEigenvalue) : SecondBlockStatement.BlkTwoI := by
  intro x m V _ _ σ y b m0 hsm hir y0 hy hb
  let ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) x.v) := ⟨V, σ⟩
  have g : ρ.Good := ⟨hsm, hir⟩
  obtain ⟨z, hz, E⟩ := h1 x m ρ m0 g ⟨y, y0, hy⟩
  obtain ⟨⟨l, l0, lu, ld⟩, hk⟩ := h2 x m ρ z m0 g E
  refine ⟨z, l, l0, hz, lu, ld, fun k => ?_⟩
  have e := (hb k).symm.trans (hk y hy k)
  exact smul_left_injective ℂ y0 e
end SecondBlockEigenvalues

theorem sphericalEmbedsInPrincipalSeries_holds : SphericalEmbedsInPrincipalSeries := SphericalEmbedding.emb

theorem blkTwo_of (h1 : SphericalEmbedsInPrincipalSeries) (h2 : PrincipalSeriesBlockEigenvalue) : BlkTwo := blkTwo_holds (SecondBlockEigenvalues.blkTwoI h1 h2)
end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer.LB (cv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def ExpFnQ : Prop := SiegelJacquetEigenvector → LocSatQ → LocSatQ2 → DiamondTameCharacters → BlkOne → BlkTwo →
  ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (K : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v))
  (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y) (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ),
  ρ.Good → 0 < M → NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u → (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB → (∀ s, cU s ≠ 0) →
  ∃ ξ : Fin (2 * IwahoriModel.Rank.r) → BaseChangeAndInduction.Chr x, (∀ i, Continuous (ξ i)) ∧
    (∃ l : ρ.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r), ∀ z, l (ρ.π g z) = l z) ∧
      ∀ d z, l (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) z) = torC ξ d * l z) ∧
    (∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ i t = 1) ∧
    (∀ (i : Fin (2 * IwahoriModel.Rank.r)) (h : i.val < IwahoriModel.Rank.r), (ξ i u : ℂ) = cδ ⟨i, h⟩ ∧ cδ ⟨i, h⟩ ^ M = 1 ∧
      (ξ i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val * uOperatorEigenvalue cU (i + 1) / uOperatorEigenvalue cU i) ∧
    (∀ i : Fin (2 * IwahoriModel.Rank.r), IwahoriModel.Rank.r ≤ i.val → ∀ t : x.Kˣ, Valued.v (t : x.K) = 1 → ξ i t = 1) ∧
    (∀ i j : Fin (2 * IwahoriModel.Rank.r), IwahoriModel.Rank.r ≤ i.val → i < j → ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1) ∧
    ∀ k : Fin (IwahoriModel.Rank.r + 1), (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) * cB k =
      ((Finset.univ.filter fun i : Fin (2 * IwahoriModel.Rank.r) => IwahoriModel.Rank.r ≤ i.val).val.map fun i =>
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((2 * IwahoriModel.Rank.r : ℕ) : ℂ) - 1) / 2) / (ξ i ϖ : ℂ)).esymm k
namespace JacquetExponentCharacter
def xiOf {x : Pt} {r : ℕ} (ξ' : Fin r → BaseChangeAndInduction.Chr x) (z : Fin r → ℂ) (i : Fin (2 * r)) : BaseChangeAndInduction.Chr x :=
  if h : i.val < r then ξ' ⟨i, h⟩ * BaseChangeAndInduction.nu x (-((r : ℂ) / 2)) else BaseChangeAndInduction.nu x (z ⟨i.val - r, by omega⟩) * BaseChangeAndInduction.nu x ((r : ℂ) / 2)
end JacquetExponentCharacter
def ExpCoreQ : Prop := SiegelJacquetEigenvector → LocSatQ → LocSatQ2 → DiamondTameCharacters → BlkOne → BlkTwo →
  ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (K : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v))
  (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y) (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ),
  ρ.Good → 0 < M → NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u → (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB → (∀ s, cU s ≠ 0) →
  ∃ (ξ' : Fin IwahoriModel.Rank.r → BaseChangeAndInduction.Chr x) (z : Fin IwahoriModel.Rank.r → ℂ), (∀ i, Continuous (ξ' i)) ∧
    (∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ' i t = 1) ∧
    (∀ i : Fin IwahoriModel.Rank.r, (ξ' i u : ℂ) = cδ i ∧ cδ i ^ M = 1 ∧
      (ξ' i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((IwahoriModel.Rank.r : ℂ) - 1) / 2) =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val *
          (uOperatorEigenvalue cU (i.val + 1) / (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((i.val + 1) * IwahoriModel.Rank.r)) /
          (uOperatorEigenvalue cU i.val / (Ideal.absNorm x.v.asIdeal : ℂ) ^ (i.val * IwahoriModel.Rank.r))) ∧
    (Monotone fun i => (z i).re) ∧
    (∀ k : Fin (IwahoriModel.Rank.r + 1), cB k / (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((k : ℕ) : ℂ) * ((IwahoriModel.Rank.r : ℂ) - (k : ℕ))) / 2) *
        (Finset.univ.val.map fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ z i).esymm k) ∧
    ∃ l : ρ.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r), ∀ v, l (ρ.π g v) = l v) ∧
      ∀ d v, l (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = torC (JacquetExponentCharacter.xiOf ξ' z) d * l v
def BorelRadicalGeneration : Prop := ∀ [IwahoriModel.Rank] (x : Pt) (g : GLv (Fin (2 * IwahoriModel.Rank.r)) x.v), g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r) →
  ∃ a b c, InRad IwahoriModel.Rank.r a ∧ b ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r ∧ c ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r ∧ g = a * firstDiagonalBlock b * secondDiagonalBlock c
def GExJacEx : Prop := ∀ (x : Pt) (a : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (TameTaylorWilesSystems.Gv x.v a) V)
  (W : Submodule ℂ V), SymplecticTransfer.Smooth σ → (∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a, ∀ w ∈ W, σ g w ∈ W) → ∀ w ∈ W, w ∈ cv σ (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a) →
    w ∈ Submodule.span ℂ {v | ∃ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a, ∃ w' ∈ W, v = σ g w' - w'}
def DiamondEigenvaluesRootsOfUnity : Prop := ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (K : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v))
  (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y) (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ),
  0 < M → NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u → (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB → ∀ s, cδ s ^ M = 1
def GExVecS : Prop := SiegelJacquetEigenvector → LocSatQ → LocSatQ2 → DiamondTameCharacters → BlkOne → BlkTwo →
  ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (K : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v))
  (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)) (y : ρ.Y) (cδ cU : Fin IwahoriModel.Rank.r → ℂ) (cB : Fin (IwahoriModel.Rank.r + 1) → ℂ),
  ρ.Good → 0 < M → NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u → (∀ g, g ∈ K ↔ InParQ x.v IwahoriModel.Rank.r M (reFin g)) →
  IsParahoricEigenvector x.v K ϖ u ρ y cδ cU cB → (∀ s, cU s ≠ 0) →
  ∃ (ξ' : Fin IwahoriModel.Rank.r → BaseChangeAndInduction.Chr x) (z : Fin IwahoriModel.Rank.r → ℂ), (∀ i, Continuous (ξ' i)) ∧
    (∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ' i t = 1) ∧
    (∀ i : Fin IwahoriModel.Rank.r, (ξ' i u : ℂ) = cδ i ∧ cδ i ^ M = 1 ∧
      (ξ' i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((IwahoriModel.Rank.r : ℂ) - 1) / 2) =
        (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val *
          (uOperatorEigenvalue cU (i.val + 1) / (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((i.val + 1) * IwahoriModel.Rank.r)) /
          (uOperatorEigenvalue cU i.val / (Ideal.absNorm x.v.asIdeal : ℂ) ^ (i.val * IwahoriModel.Rank.r))) ∧
    (Monotone fun i => (z i).re) ∧
    (∀ k : Fin (IwahoriModel.Rank.r + 1), cB k / (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((k : ℕ) * IwahoriModel.Rank.r) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ ((((k : ℕ) : ℂ) * ((IwahoriModel.Rank.r : ℂ) - (k : ℕ))) / 2) *
        (Finset.univ.val.map fun i => (Ideal.absNorm x.v.asIdeal : ℂ) ^ z i).esymm k) ∧
    (∀ d : Fin (2 * IwahoriModel.Rank.r) → (TameTaylorWilesSystems.Fv x.v)ˣ, (∀ i, Valued.v ((d i : TameTaylorWilesSystems.Fv x.v) - 1) < 1) →
      torC (JacquetExponentCharacter.xiOf ξ' z) d = 1) ∧
    ∃ (S : Submodule ℂ ρ.Y) (l₀ : ρ.Y →ₗ[ℂ] ℂ),
      (∀ d, ∀ v ∈ S, ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v ∈ S ⊔ cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r))) ∧
      (∃ v ∈ S, l₀ v ≠ 0) ∧ (∀ v ∈ cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r)), l₀ v = 0) ∧
      ∀ d, ∀ v ∈ S, l₀ (ρ.π (TameTaylorWilesSystems.ParahoricBlocks.dgU d) v) = torC (JacquetExponentCharacter.xiOf ξ' z) d * l₀ v
def GExRad : Prop := ∀ [IwahoriModel.Rank] (x : Pt), ∃ U : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) x.v), ∀ g, g ∈ U ↔ InRad IwahoriModel.Rank.r g
def GExPar : Prop := ∀ [IwahoriModel.Rank] (x : Pt) (M : ℕ), 0 < M →
  (∀ k ∈ NormFunctor.IwahoriPowerSubgroup (v := x.v) IwahoriModel.Rank.r M, InParQ x.v IwahoriModel.Rank.r M (reFin (firstDiagonalBlock k))) ∧
  ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin IwahoriModel.Rank.r), InParQ x.v IwahoriModel.Rank.r M (reFin (secondDiagonalBlock k))
def GExBlk : Prop := ∀ [IwahoriModel.Rank] (x : Pt),
  (∀ (g : GLv (Fin IwahoriModel.Rank.r) x.v) (n : GLv (Fin (2 * IwahoriModel.Rank.r)) x.v), InRad IwahoriModel.Rank.r n →
    InRad IwahoriModel.Rank.r (firstDiagonalBlock g * n * (firstDiagonalBlock g)⁻¹) ∧ InRad IwahoriModel.Rank.r (secondDiagonalBlock g * n * (secondDiagonalBlock g)⁻¹)) ∧
  (∀ g h : GLv (Fin IwahoriModel.Rank.r) x.v, firstDiagonalBlock g * secondDiagonalBlock h = secondDiagonalBlock h * firstDiagonalBlock g) ∧
  (∀ n : GLv (Fin (2 * IwahoriModel.Rank.r)) x.v, InRad IwahoriModel.Rank.r n → n ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r)) ∧
  ∀ g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v IwahoriModel.Rank.r, firstDiagonalBlock g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r) ∧ secondDiagonalBlock g ∈ TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v (2 * IwahoriModel.Rank.r)
def GExTorSplit : Prop := ∀ [IwahoriModel.Rank] (x : Pt) (d : Fin (2 * IwahoriModel.Rank.r) → (TameTaylorWilesSystems.Fv x.v)ˣ),
  TameTaylorWilesSystems.ParahoricBlocks.dgU d = firstDiagonalBlock (TameTaylorWilesSystems.ParahoricBlocks.dgU fun i : Fin IwahoriModel.Rank.r => d ⟨i, by omega⟩) *
    secondDiagonalBlock (TameTaylorWilesSystems.ParahoricBlocks.dgU fun i : Fin IwahoriModel.Rank.r => d ⟨IwahoriModel.Rank.r + i, by omega⟩)
def GExTorC : Prop := ∀ [IwahoriModel.Rank] (x : Pt) (ξ' : Fin IwahoriModel.Rank.r → BaseChangeAndInduction.Chr x) (z : Fin IwahoriModel.Rank.r → ℂ)
  (d : Fin (2 * IwahoriModel.Rank.r) → (TameTaylorWilesSystems.Fv x.v)ˣ), torC (JacquetExponentCharacter.xiOf ξ' z) d =
    torC ξ' (fun i => d ⟨i, by omega⟩) * torC (fun i => BaseChangeAndInduction.nu x (z i)) (fun i => d ⟨IwahoriModel.Rank.r + i, by omega⟩)
def GExCont : Prop := ∀ [IwahoriModel.Rank] (x : Pt),
  Continuous (firstDiagonalBlock : GLv (Fin IwahoriModel.Rank.r) x.v →* GLv (Fin (2 * IwahoriModel.Rank.r)) x.v) ∧
  Continuous (secondDiagonalBlock : GLv (Fin IwahoriModel.Rank.r) x.v →* GLv (Fin (2 * IwahoriModel.Rank.r)) x.v)
def GExTorT : Prop := ∀ (x : Pt) (a : ℕ) (ξ : Fin a → BaseChangeAndInduction.Chr x) (d : Fin a → (TameTaylorWilesSystems.Fv x.v)ˣ),
  (∀ i (t : x.Kˣ), Valued.v ((t : x.K) - 1) < 1 → ξ i t = 1) → (∀ i, Valued.v ((d i : TameTaylorWilesSystems.Fv x.v) - 1) < 1) → torC ξ d = 1
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open SymplecticTransfer.LB (cv action_sub_mem_coinvariantsKer coinvariantsKer_le₂)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnipotentExhaustion
theorem core {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ G V} (hs : SymplecticTransfer.Smooth σ) {U : Subgroup G} (hU : LocalHarmonicAnalysis.Jac.IsExhaustedByCompactSubgroups U) (W : Submodule ℂ V)
    (hW : ∀ g ∈ U, ∀ w ∈ W, σ g w ∈ W) {w : V} (hw : w ∈ W) (hc : w ∈ cv σ U) :
    w ∈ Submodule.span ℂ {v | ∃ g ∈ U, ∃ w' ∈ W, v = σ g w' - w'} := by
  obtain ⟨J, hJU, hJ, hcJ⟩ := hU.cv hc
  let π' : Representation ℂ J V := σ.comp J.subtype
  have hA : LocalHarmonicAnalysis.Jac.Inv π' W := fun j y hy => hW j.1 (hJU j.2) y hy
  have hs' : SymplecticTransfer.Smooth π' := LocalHarmonicAnalysis.Jac.smooth_comp hs J.subtype continuous_subtype_val
  have hE : LocalHarmonicAnalysis.Jac.IsExhaustedByCompactSubgroups (⊤ : Subgroup J) := fun S _ => by
    have := isCompact_iff_compactSpace.1 hJ
    exact ⟨⊤, le_rfl, by simpa using isCompact_univ, by simp⟩
  have hc' : w ∈ cv π' ⊤ :=
    coinvariantsKer_le₂ (π := σ) (A := J) (S := cv π' ⊤) (fun b hb ξ => action_sub_mem_coinvariantsKer (π := π') (A := ⊤) (a := ⟨b, hb⟩) (Subgroup.mem_top _) ξ) hcJ
  have h2 := LocalHarmonicAnalysis.Jac.IsExhaustedByCompactSubgroups.inter hs' hE hA (x := ⟨w, hw⟩) hc'
  have h3 := coinvariantsKer_le₂ (π := LocalHarmonicAnalysis.Jac.sub π' W hA) (A := ⊤)
    (S := (Submodule.span ℂ {v | ∃ g ∈ U, ∃ w' ∈ W, v = σ g w' - w'}).comap W.subtype)
    (fun b _ ξ => Submodule.mem_comap.2 (Submodule.subset_span ⟨b.1, hJU b.2, ξ.1, ξ.2, by simp [π']⟩)) h2
  simpa using h3
theorem unipotent_exhausted (x : Pt) (a : ℕ) : LocalHarmonicAnalysis.Jac.IsExhaustedByCompactSubgroups (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ x.v a) := LocalCoefficients.SteinbergJacquetFiltration.exh _
end UnipotentExhaustion
theorem gExJacEx_holds : GExJacEx := by
  intro x a V _ _ σ W hs hW w hw hc
  have := (LocalHarmonicAnalysis.Jac.glD x.v (Fin a)).tg
  exact UnipotentExhaustion.core hs (UnipotentExhaustion.unipotent_exhausted x a) W hW hw hc
end WeightedShifting
end
end
section
open SymplecticTransfer.LB (cv action_sub_mem_coinvariantsKer coinvariantsKer_le₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace SmoothSubrepExtension
theorem alg_map {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G V) (τ : Representation ℂ G W) (f : V →ₗ[ℂ] W)
    (he : ∀ g v, f (σ g v) = τ g (f v)) (a : MonoidAlgebra ℂ G) (v : V) :
    f (σ.asAlgebraHom a v) = τ.asAlgebraHom a (f v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp [he]
  | add a b ha hb => simp [map_add, ha, hb]
  | smul c a ha => simp [map_smul, ha]
theorem exists_extension_vanishing_on {R : Type} [AddCommGroup R] [Module ℂ R] (W C : Submodule ℂ R) (l : W →ₗ[ℂ] ℂ)
    (h : ∀ w : W, w.1 ∈ C → l w = 0) : ∃ l₀ : R →ₗ[ℂ] ℂ, (∀ w : W, l₀ w.1 = l w) ∧ ∀ y ∈ C, l₀ y = 0 := by
  have h1 : l ∈ (LinearMap.ker (C.mkQ.comp W.subtype)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    exact h w ((Submodule.Quotient.mk_eq_zero C).1 hw)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h1
  obtain ⟨φ, hφ⟩ := h1
  refine ⟨φ.comp C.mkQ, fun w => LinearMap.congr_fun hφ w, fun y hy => ?_⟩
  have : C.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero C).2 hy
  rw [LinearMap.comp_apply, this, map_zero]
variable {G R : Type} [Group G] [AddCommGroup R] [Module ℂ R]
theorem comm_ap {σ₁ σ₂ : Representation ℂ G R} (hc : ∀ g h, σ₁ g * σ₂ h = σ₂ h * σ₁ g) (g h : G) (y : R) :
    σ₁ g (σ₂ h y) = σ₂ h (σ₁ g y) := LinearMap.congr_fun (hc g h) y
theorem cv_le_comap_of_commute {σ₁ σ₂ : Representation ℂ G R} (hc : ∀ g h, σ₁ g * σ₂ h = σ₂ h * σ₁ g) (U : Subgroup G) (h : G) :
    cv σ₁ U ≤ (cv σ₁ U).comap (σ₂ h) := coinvariantsKer_le₂ fun a ha ξ => by
  rw [Submodule.mem_comap, map_sub, ← comm_ap hc]
  exact action_sub_mem_coinvariantsKer ha _
def orbitSpan₂ (σ : Representation ℂ G R) (v : R) : Submodule ℂ R := Submodule.span ℂ (Set.range fun g => σ g v)
theorem orb_mem (σ : Representation ℂ G R) (v : R) (g : G) : σ g v ∈ orbitSpan₂ σ v := Submodule.subset_span ⟨g, rfl⟩
theorem self_mem (σ : Representation ℂ G R) (v : R) : v ∈ orbitSpan₂ σ v := by simpa using orb_mem σ v 1
theorem orb_le {σ : Representation ℂ G R} {v : R} {S : Submodule ℂ R} (h : ∀ g, σ g v ∈ S) : orbitSpan₂ σ v ≤ S :=
  Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact h g)
theorem orb_stab (σ : Representation ℂ G R) (v : R) (h : G) : orbitSpan₂ σ v ≤ (orbitSpan₂ σ v).comap (σ h) :=
  orb_le fun g => by
    rw [Submodule.mem_comap, ← SymplecticTransfer.LB.pi_mul]; exact orb_mem σ v _
theorem orb_gen (σ : Representation ℂ G R) (v : R) :
    Submodule.span ℂ (Set.range fun g => σ.subrepresentation _ (orb_stab σ v) g ⟨v, self_mem σ v⟩) = ⊤ := by
  apply Submodule.map_injective_of_injective (orbitSpan₂ σ v).injective_subtype
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
  rfl
theorem orb_eig {σ : Representation ℂ G R} {v : R} {T : Module.End ℂ R} {c : ℂ} (hT : ∀ h, T * σ h = σ h * T)
    (hv : T v = c • v) {w : R} (hw : w ∈ orbitSpan₂ σ v) : T w = c • w := by
  have : orbitSpan₂ σ v ≤ LinearMap.ker (T - c • 1) := orb_le fun g => by
    have e : T (σ g v) = σ g (T v) := LinearMap.congr_fun (hT g) v
    simp [LinearMap.mem_ker, e, hv]
  simpa [LinearMap.mem_ker, sub_eq_zero] using this hw
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem smooth_sub {σ : Representation ℂ G R} (hs : SymplecticTransfer.Smooth σ) (W : Submodule ℂ R) (hW : ∀ g, W ≤ W.comap (σ g)) :
    SymplecticTransfer.Smooth (σ.subrepresentation W hW) := fun w => by
  have := hs w.1
  convert this using 1
  ext g
  exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
theorem key {σ₁ σ₂ : Representation ℂ G R} (hc : ∀ g h, σ₁ g * σ₂ h = σ₂ h * σ₁ g) (hs : SymplecticTransfer.Smooth σ₂)
    {U : Subgroup G} (hU : LocalHarmonicAnalysis.Jac.IsExhaustedByCompactSubgroups U) (W : Submodule ℂ R) (hW : ∀ g, W ≤ W.comap (σ₂ g))
    (hWC : ∀ w ∈ W, w ∈ cv σ₁ U → w = 0) (l : W →ₗ[ℂ] ℂ)
    (hl : ∀ g ∈ U, ∀ w, l (σ₂.subrepresentation W hW g w) = l w) (w : W) (hw : w.1 ∈ cv σ₁ U ⊔ cv σ₂ U) :
    l w = 0 := by
  let σ' := σ₂.quotient (cv σ₁ U) (cv_le_comap_of_commute hc U)
  let p := (cv σ₁ U).mkQ
  have he : ∀ g y, p (σ₂ g y) = σ' g (p y) := fun _ _ => rfl
  have hs' : SymplecticTransfer.Smooth σ' :=
    AutomorphicComparison.smooth_quo (τ := ⟨R, σ₂⟩) (ρ := ⟨_, σ'⟩) hs p (Submodule.mkQ_surjective _) he
  have h1 : p w.1 ∈ cv σ' U := by
    have : cv σ₁ U ⊔ cv σ₂ U ≤ (cv σ' U).comap p := sup_le
      (fun y hy => by
        have : p y = 0 := (Submodule.Quotient.mk_eq_zero _).2 hy
        rw [Submodule.mem_comap, this]; exact zero_mem _)
      (coinvariantsKer_le₂ fun a ha ξ => by
        rw [Submodule.mem_comap, map_sub, he]; exact action_sub_mem_coinvariantsKer ha _)
    exact this hw
  have h2 := UnipotentExhaustion.core hs' hU (W.map p)
    (by rintro g _ _ ⟨y, hy, rfl⟩; exact ⟨σ₂ g y, hW g hy, he g y⟩) ⟨w.1, w.2, rfl⟩ h1
  have h3 : Submodule.span ℂ {v | ∃ g ∈ U, ∃ w' ∈ W.map p, v = σ' g w' - w'} ≤
      (LinearMap.ker l).map (p.comp W.subtype) := Submodule.span_le.2 (by
    rintro _ ⟨g, hg, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨σ₂.subrepresentation W hW g ⟨y, hy⟩ - ⟨y, hy⟩, ?_, ?_⟩
    · show l _ = 0
      rw [map_sub, hl g hg, sub_self]
    · rw [map_sub, ← he]; rfl)
  obtain ⟨u, hu, hup⟩ := h3 h2
  have h4 : (u - w).1 ∈ cv σ₁ U := (Submodule.Quotient.eq _).1 hup
  have h5 : u - w = 0 := Subtype.ext (hWC _ (u - w).2 h4)
  rw [← sub_eq_zero.1 h5]; exact hu
end SmoothSubrepExtension
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace DiamondCharacterStatements
def ExistsResidueCharacter : Prop := ∀ (x : Pt) (M : ℕ) (ϖ u : (Fv x.k x.v)ˣ) (c : ℂ), 0 < M → NormFunctor.TaylorWilesLocalData₂ (v := x.v) M ϖ u → c ^ M = 1 →
  ∃ χ : TameTaylorWilesSystems.Fv x.v → ℂ, TameTaylorWilesSystems.IsTameChar x.v χ ∧ χ u = c ∧ ∀ (t y : TameTaylorWilesSystems.Fv x.v) (a : ℕ), Valued.v t = 1 → Valued.v y = 1 →
    Valued.v (t - (u : TameTaylorWilesSystems.Fv x.v) ^ a * y ^ M) < 1 → χ t = c ^ a
def KOneDiagonalPowers : Prop := ∀ (x : Pt) (m M : ℕ) (g : TameTaylorWilesSystems.Gv x.v m), g ∈ NormFunctor.IwahoriPowerSubgroup (v := x.v) m M → ∀ i,
  ∃ y : TameTaylorWilesSystems.Fv x.v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1
end DiamondCharacterStatements
end WeightedShifting
end
end
