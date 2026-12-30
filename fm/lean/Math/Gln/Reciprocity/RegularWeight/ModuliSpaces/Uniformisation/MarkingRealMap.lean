import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.AnalyticData
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.IntegralAdelesLattice
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodFibres
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabilityTheorem
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.BoundedHolomorphicLimits
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.IsogenyTransport
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationsInFamilies
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.GenericSmoothness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.AdmissibleClopen
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.RestrictionTheorem
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.FrameCoordinates
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.HolomorphicSections
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.ComplexTorusLattice
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ExponentialNaturality
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.RationalForm
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.Presentation
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.FiniteCoverings
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.IsogenyOnPoints
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.TraceDual
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.Main
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Main
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CoframeAction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.RationalSimilitude
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.TorusHomomorphismLift
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.TowerPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GaloisAction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CMPointFrame
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.ComplexPoints
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.LocalVectors
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.ComplexSimilitudes
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
namespace MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm DifferentialInducesHom)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» (embVNsmul embXNsmul)
open _root_.UnitaryShimuraModels.Un (pt pt_zero pt_eq_iff pt_surj add_zero lat_span Ind ex_ind)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev ArchimedeanVectorSpace (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ
def archEmbeddingHom : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ ArchimedeanVectorSpace F where
  toFun := archimedeanEmbeddingVector
  map_zero' := by ext w j; simp [archimedeanEmbeddingVector]
  map_add' a b := by ext w j; simp [archimedeanEmbeddingVector]
def adelicEmbeddingHom : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) where
  toFun := rationalToAdelicVector
  map_zero' := by ext j; simp [rationalToAdelicVector]
  map_add' a b := by ext j; simp [rationalToAdelicVector]
variable (c : UnitaryPELSetting F)
def twistedAdelicEmbeddingHom (x : GUa F) : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ c.D.V where
  toFun := twistedAdelicEmbedding c x
  map_zero' := by
    show c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ adelicEmbeddingHom 0) = 0
    simp
  map_add' a b := by
    show c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ adelicEmbeddingHom (a + b)) = c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ adelicEmbeddingHom a) +
      c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ adelicEmbeddingHom b)
    rw [map_add, mulVec_add, map_add]
variable {c}
theorem twistedAdelicEmbedding_mul (x : GUa F) (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    twistedAdelicEmbedding c x (fun j => (c.eO b : F) * y j) = b • twistedAdelicEmbedding c x y := by
  apply c.eV.injective
  rw [c.eV_lin]
  simp only [twistedAdelicEmbedding, AddEquiv.apply_symm_apply]
  rw [← mulVec_smul]
  congr 1
  ext j
  simp [rationalToAdelicVector]
structure MarkingRealPresentation (c : UnitaryPELSetting F) (x : GUa F) {X : AbS ℂ c.D.g} (η : c.D.V →+ X.P ℂ) {Γ : Submodule ℤ (Fin c.D.g → ℂ)} {e}
    (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e) (jR : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)) : Prop where
  mem : ∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ twistedAdelicEmbedding c x y ∈ c.D.Λ
  onto : ∀ w ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector y) = w
  eta : ∀ y, η (twistedAdelicEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector y))
variable {x x₀ x₁ : GUa F} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {Γ Γ₁ : Submodule ℤ (Fin c.D.g → ℂ)} {e e₁}
  {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e} {h₁ : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ₁ e₁} {jR jR₁ : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
theorem nsmul_inv_natCast_smul₃ (n : ℕ) (hn : 0 < n) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : n • ((n : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem MarkingRealPresentation.dens (r : MarkingRealPresentation c x η h jR) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ) (v : c.D.V) : ∃ y, twistedAdelicEmbedding c x y - v ∈ c.D.Λ := by
  obtain ⟨w, hw⟩ := pt_surj h (η v)
  obtain ⟨n, hn, hv⟩ := c.D.tors v
  have h1 : n • w ∈ Γ := by
    rw [← pt_zero h, map_nsmul, hw, ← map_nsmul, (hk _).2 hv]
  obtain ⟨y, hy⟩ := r.onto _ h1
  refine ⟨(n : ℚ)⁻¹ • y, ?_⟩
  have h2 : jR (archimedeanEmbeddingVector ((n : ℚ)⁻¹ • y)) = w := by
    have : n • jR (archimedeanEmbeddingVector ((n : ℚ)⁻¹ • y)) = n • w := by
      rw [← hy, ← map_nsmul, ← embVNsmul, nsmul_inv_natCast_smul₃ n hn]
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hn.ne' : (n : ℂ) ≠ 0) (by
      simpa [Nat.cast_smul_eq_nsmul] using this)
  rw [← hk, map_sub, r.eta, h2, hw, sub_self]
theorem MarkingRealPresentation.span (r : MarkingRealPresentation c x η h jR) (u : ArchimedeanVectorSpace F) : u ∈ Submodule.span ℝ (Set.range (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ArchimedeanVectorSpace F)) := by
  have := lat_span h.lat (S := (Submodule.span ℝ (Set.range (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ArchimedeanVectorSpace F))).map jR.toLinearMap)
    (fun z hz => by
      obtain ⟨y, rfl⟩ := r.onto z hz
      exact ⟨_, Submodule.subset_span ⟨y, rfl⟩, rfl⟩) (jR u)
  obtain ⟨u', h1, h2⟩ := this
  rwa [jR.injective h2] at h1
theorem ext_real {G : Type} [AddCommGroup G] [Module ℝ G] (r : MarkingRealPresentation c x η h jR) {f f' : ArchimedeanVectorSpace F →ₗ[ℝ] G}
    (hf : ∀ y, f (archimedeanEmbeddingVector y) = f' (archimedeanEmbeddingVector y)) (u : ArchimedeanVectorSpace F) : f u = f' u := by
  have : f = f' := LinearMap.ext_on_range (v := (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ArchimedeanVectorSpace F)) (by
    refine top_unique fun u _ => r.span u) hf
  rw [this]
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm DifferentialInducesHom)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» (embVNsmul embXNsmul)
open _root_.UnitaryShimuraModels.Un (pt pt_zero pt_eq_iff pt_surj add_zero lat_span Ind ex_ind)
open IntegralAdeleLattice
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem int_div_zero {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : ∀ n : ℕ, 0 < n → ∃ b ∈ intAd F, n • b = a) : a = 0 := by
  have key : ∀ p, AutomorphicRepresentationsGL.ev p a = 0 := fun p => by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn, hs⟩ := exists_small (F := F) {p} (fun _ => ε) fun _ => hε
    obtain ⟨b, hb, rfl⟩ := h n hn
    rw [zero_add, nsmul_eq_mul, map_mul, ev_nat, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_intAd.1 hb p)).trans (hs p (by simp))
  exact Subtype.ext (funext key)
variable {c : UnitaryPELSetting F}
theorem lam_add_zero {M : Type} [AddCommGroup M] [Module ℚ M] (f : M →+ c.D.V) (h : ∀ y, f y ∈ c.D.Λ) (y : M) :
    f y = 0 := by
  obtain ⟨a, ha, h1, -⟩ := lattice_cmp c
  apply c.eV.injective
  rw [map_zero]
  funext j
  refine int_div_zero fun n hn => ?_
  have hn' : ((n * a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hn ha).ne'
  have e : (n * a) • f ((((n * a : ℕ) : ℚ)⁻¹) • y) = f y := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have h2 : inStd (a • c.eV (f ((((n * a : ℕ) : ℚ)⁻¹) • y))) := h1 _ (by
    rw [inLat, c.eV.symm_apply_apply]; exact h _)
  refine ⟨_, h2 j, ?_⟩
  rw [← e, map_nsmul, mul_smul]; rfl
theorem archEmbedding_injective : Function.Injective (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ArchimedeanVectorSpace F) := fun a b h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  funext j
  exact w.embedding.injective (congrFun (congrFun h w) j)
def rationalMatrixAction (γ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) : ArchimedeanVectorSpace F →ₗ[ℝ] ArchimedeanVectorSpace F where
  toFun u := fun w => γ.map w.embedding *ᵥ u w
  map_add' a b := by funext w; simp [mulVec_add]
  map_smul' r a := by funext w; simp [mulVec_smul]
theorem rationalMatrixAction_archEmbedding (γ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalMatrixAction γ (archimedeanEmbeddingVector y) = archimedeanEmbeddingVector (γ *ᵥ y) := by
  funext w j
  exact (RingHom.map_mulVec w.embedding γ y j).symm
variable {x₀ x₁ : GUa F} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {Γ Γ₁ : Submodule ℤ (Fin c.D.g → ℂ)} {e e₁}
  {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e} {h₁ : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ₁ e₁} {jR jR₁ : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
theorem exists_matching_rational_vector (r : MarkingRealPresentation c x₀ η h jR) (r₁ : MarkingRealPresentation c x₁ η h₁ jR₁) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ)
    {C : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)} (hC : ∀ z, pt h₁ z = pt h (C z)) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    ∃ y', jR (archimedeanEmbeddingVector y') = C (jR₁ (archimedeanEmbeddingVector y)) ∧ twistedAdelicEmbedding c x₀ y' - twistedAdelicEmbedding c x₁ y ∈ c.D.Λ := by
  obtain ⟨a, ha⟩ := r.dens hk (twistedAdelicEmbedding c x₁ y)
  have h1 : jR (archimedeanEmbeddingVector a) - C (jR₁ (archimedeanEmbeddingVector y)) ∈ Γ := by
    rw [← pt_eq_iff h, ← r.eta, ← hC, ← r₁.eta, ← sub_eq_zero, ← map_sub, hk]; exact ha
  obtain ⟨b, hb⟩ := r.onto _ h1
  have hb' := (r.mem b).1 (hb ▸ h1)
  refine ⟨a - b, ?_, ?_⟩
  · have : archimedeanEmbeddingVector (a - b) = archimedeanEmbeddingVector a - archimedeanEmbeddingVector b := map_sub archEmbeddingHom a b
    rw [this, map_sub, hb, sub_sub_cancel]
  · have : twistedAdelicEmbedding c x₀ (a - b) = twistedAdelicEmbedding c x₀ a - twistedAdelicEmbedding c x₀ b := map_sub (twistedAdelicEmbeddingHom c x₀) a b
    rw [this, sub_right_comm]
    exact c.D.Λ.sub_mem ha hb'
theorem cmpMaps (un0 : DifferentialInducesHom) (r : MarkingRealPresentation c x₀ η h jR) (r₁ : MarkingRealPresentation c x₁ η h₁ jR₁) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ) :
    ∃ (γ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (C : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)),
      (x₀ * x₁⁻¹ : GUa F).1.val = γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) ∧ ∀ u, jR (rationalMatrixAction γ u) = C (jR₁ u) := by
  obtain ⟨C, hC⟩ := ex_ind h₁ h un0 (Hom.id X)
  have hC' : ∀ z, pt h₁ z = pt h (C z) := fun z => (Subtype.ext (by
    rw [Hom.app_val]; exact (Category.comp_id _).symm)).trans (hC z)
  choose G hG hG' using exists_matching_rational_vector r r₁ hk hC'
  have inj : ∀ {a b : UnitaryLift.EvenUnitaryIndex Rank.r → F}, jR (archimedeanEmbeddingVector a) = jR (archimedeanEmbeddingVector b) → a = b := fun e => archEmbedding_injective (jR.injective e)
  have eA : ∀ a b : UnitaryLift.EvenUnitaryIndex Rank.r → F, archimedeanEmbeddingVector (a + b) = archimedeanEmbeddingVector a + archimedeanEmbeddingVector b := map_add archEmbeddingHom
  have gadd : ∀ a b, G (a + b) = G a + G b := fun a b => inj (by
    rw [hG, eA, eA, map_add, map_add, map_add, hG, hG])
  let Gh : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F) := AddMonoidHom.mk' G gadd
  have hO : ∀ (b : c.D.O) y, G (fun j => (c.eO b : F) * y j) = fun j => (c.eO b : F) * G y j := fun b y => by
    let B : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F) := AddMonoidHom.mulLeft ((c.eO b : F) : F) |>.compLeft _
    let D : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F) := Gh.comp B - B.comp Gh
    let f : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ) := (jR.toLinearMap.toAddMonoidHom.comp archEmbeddingHom).comp D
    have hf : ∀ y, f y ∈ Γ := fun y => (r.mem _).2 (by
      have e1 : twistedAdelicEmbedding c x₀ (D y) = twistedAdelicEmbedding c x₀ (G (B y)) - twistedAdelicEmbedding c x₀ (B (G y)) := map_sub (twistedAdelicEmbeddingHom c x₀) _ _
      have e2 : twistedAdelicEmbedding c x₀ (B (G y)) = b • twistedAdelicEmbedding c x₀ (G y) := twistedAdelicEmbedding_mul _ _ _
      have e3 : twistedAdelicEmbedding c x₁ (B y) = b • twistedAdelicEmbedding c x₁ y := twistedAdelicEmbedding_mul _ _ _
      rw [e1, e2]
      have := c.D.Λ.sub_mem (hG' (B y)) (c.D.Λ.smul_mem b (hG' y))
      rwa [e3, smul_sub, sub_sub_sub_cancel_right] at this)
    have h0 := add_zero h.lat f hf y
    have : D y = 0 := archEmbedding_injective (jR.injective (by
      have e0 : archimedeanEmbeddingVector (0 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = 0 := map_zero archEmbeddingHom
      rw [e0, map_zero]; exact h0))
    exact sub_eq_zero.1 this
  have hF : ∀ (a : F) y, G (fun j => a * y j) = fun j => a * G y j := fun a y => by
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hq' : ((q : 𝓞 F) : F) ≠ 0 := by
      simpa using nonZeroDivisors.ne_zero hq
    have e1 := hO (c.eO.symm q) (fun j => (algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) * y j)
    have e2 := hO (c.eO.symm p) y
    simp only [RingEquiv.apply_symm_apply] at e1 e2
    have e3 : (fun j => (q : F) * ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) * y j)) = fun j => (p : F) * y j := by
      funext j
      show (q : F) * (((p : F) / (q : F)) * y j) = _
      field_simp
    rw [e3, e2] at e1
    funext j
    show G (fun j => ((p : F) / (q : F)) * y j) j = ((p : F) / (q : F)) * G y j
    have h5 : (q : F) * G (fun j => ((p : F) / (q : F)) * y j) j = (p : F) * G y j := (congrFun e1 j).symm
    rw [div_mul_eq_mul_div, eq_div_iff hq', mul_comm]
    exact h5
  let GF : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →ₗ[F] (UnitaryLift.EvenUnitaryIndex Rank.r → F) := { toFun := G, map_add' := gadd, map_smul' := fun a y => hF a y }
  have hγ : ∀ y, LinearMap.toMatrix' GF *ᵥ y = G y := fun y => LinearMap.toMatrix'_mulVec GF y
  refine ⟨LinearMap.toMatrix' GF, C, ?_, fun u => ?_⟩
  · set γ := LinearMap.toMatrix' GF
    let P := (x₀⁻¹ : GUa F).1.val * γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) - (x₁⁻¹ : GUa F).1.val
    have rv : ∀ y, rationalToAdelicVector (γ *ᵥ y) = γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ rationalToAdelicVector y := fun y => by
      funext j; exact RingHom.map_mulVec (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ y j
    have hz : ∀ y, P *ᵥ rationalToAdelicVector y = 0 := fun y => by
      let f : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ c.D.V := (twistedAdelicEmbeddingHom c x₀).comp Gh - twistedAdelicEmbeddingHom c x₁
      have h0 := lam_add_zero f (fun y => hG' y) y
      have e : f y = c.eV.symm (P *ᵥ rationalToAdelicVector y) := by
        show twistedAdelicEmbedding c x₀ (G y) - twistedAdelicEmbedding c x₁ y = _
        simp only [twistedAdelicEmbedding]
        rw [← hγ, rv, ← map_sub]
        simp only [P, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      rw [e] at h0
      simpa using h0
    have hP : P = 0 := by
      refine Matrix.ext fun a b => ?_
      have := congrFun (hz (Pi.single b 1)) a
      have e : rationalToAdelicVector (Pi.single b 1 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = Pi.single b 1 := by
        funext j; by_cases hj : j = b
        · subst hj; simp [rationalToAdelicVector]
        · simp [rationalToAdelicVector, hj]
      rw [e, mulVec_single_one] at this
      exact this
    have h1 : (x₀⁻¹ : GUa F).1.val * γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (x₁⁻¹ : GUa F).1.val := sub_eq_zero.1 hP
    have h2 : x₀.1.val * (x₀⁻¹ : GUa F).1.val = 1 := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    show x₀.1.val * (x₁⁻¹ : GUa F).1.val = _
    rw [← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · refine ext_real r₁ (f := jR.toLinearMap ∘ₗ rationalMatrixAction _) (f' := (C.restrictScalars ℝ) ∘ₗ jR₁.toLinearMap) (fun y => ?_) u
    show jR (rationalMatrixAction _ (archimedeanEmbeddingVector y)) = C (jR₁ (archimedeanEmbeddingVector y))
    rw [rationalMatrixAction_archEmbedding, hγ, hG]
end
end MarkingRealMap
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
namespace MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open scoped ComplexOrder Classical
open _root_.UnitaryShimuraModels (AbS Sp spm DifferentialInducesHom)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» (mapConjTranspose map_standard_form frameComplexStructure_changeFrame)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
instance finiteAdeleRingNontrivial : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨𝔭, h𝔭⟩ := Ideal.exists_maximal (𝓞 F)
  exact (AutomorphicRepresentationsGL.ev (⟨𝔭, h𝔭.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h𝔭 (RingOfIntegers.not_isField F)⟩ :
    AdelicSymplecticBasics.Pl F)).domain_nontrivial
theorem sim_of {x : GUa F} {γ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} (h : x.1.val = γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) :
    ∃ a : F, a ≠ 0 ∧ γᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ = a • UnitaryLift.EvenFormMatrix Rank.r F ∧ γ.det ≠ 0 := by
  obtain ⟨ν, hν⟩ := x.2
  have inj := (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).injective
  have s : (UnitaryLift.EvenFormMatrix Rank.r F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := UnitaryLift.evenFormMatrix_map _
  rw [h, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), ← s, ← Matrix.map_mul, ← Matrix.map_mul] at hν
  let i₀ : UnitaryLift.EvenUnitaryIndex Rank.r := Sum.inl ⟨0, Rank.pos⟩
  let j₀ : UnitaryLift.EvenUnitaryIndex Rank.r := Sum.inr ⟨0, Rank.pos⟩
  have h1 : UnitaryLift.EvenFormMatrix Rank.r F i₀ j₀ = 1 := by simp [UnitaryLift.EvenFormMatrix, i₀, j₀]
  set M := γᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ
  have e0 : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (M i₀ j₀) = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    have := congrFun (congrFun hν i₀) j₀
    simpa [h1] using this
  refine ⟨M i₀ j₀, fun h0 => ?_, Matrix.ext fun a b => inj ?_, fun h0 => ?_⟩
  · rw [h0, map_zero] at e0
    have := congrArg (fun t : UnitarySimilitudeShimura.RationalFiniteAdeles F => (t : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) ν.inv_mul
    simp only [Subring.coe_mul, ← e0, mul_zero, Subring.coe_one] at this
    exact zero_ne_one this
  · have := congrFun (congrFun hν a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← e0, ← map_mul] at this
    simpa using this
  · have hu := Matrix.isUnits_det_units x.1
    rw [h, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at hu
    exact not_isUnit_zero hu
theorem form_map (φ : F →+* ℂ) {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} {a : F} (ha : gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g = a • UnitaryLift.EvenFormMatrix Rank.r F) :
    (g.map φ)ᴴ * UnitaryCusps.Sfm ℂ * g.map φ = φ a • UnitaryCusps.Sfm ℂ := by
  rw [mapConjTranspose, ← map_standard_form φ, ← Matrix.map_mul, ← Matrix.map_mul]
  change (gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g).map φ = _
  rw [ha]; ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]; rfl
theorem frameComplexStructure_similitude_conj (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) {g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} {a : F} (ha0 : a ≠ 0)
    (ha : gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g = a • UnitaryLift.EvenFormMatrix Rank.r F) (hg : IsUnit (g.map w.embedding).det)
    (hM : IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) :
    FrameComplexStructure₂ (UnitaryCusps.actF g Z) w = g.map w.embedding * FrameComplexStructure₂ Z w * (g.map w.embedding)⁻¹ := by
  simp only [FrameComplexStructure₂, UnitaryCusps.actF]
  set G := g.map w.embedding
  set A := Z w
  set S := UnitaryCusps.Sfm ℂ
  set M := Aᴴ * S * A
  set c : ℂ := w.embedding a with hcd
  have hc' : c ≠ 0 := (map_ne_zero _).2 ha0
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hg
  have e1 : (G * A)ᴴ * S * (G * A) = c • M := by
    rw [conjTranspose_mul, show Aᴴ * Gᴴ * S * (G * A) = Aᴴ * (Gᴴ * S * G) * A by simp only [Matrix.mul_assoc],
      form_map _ ha, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : Gᴴ * S = c • (S * G⁻¹) := by
    calc Gᴴ * S = (Gᴴ * S * G) * G⁻¹ := by rw [Matrix.mul_assoc _ G, hGG, Matrix.mul_one]
      _ = _ := by rw [form_map _ ha, Matrix.smul_mul]
  have e3 : (c • M)⁻¹ = c⁻¹ • M⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul, Matrix.nonsing_inv_mul _ hM])
  have key : G * A * (c • M)⁻¹ * (G * A)ᴴ * S = G * (A * M⁻¹ * Aᴴ * S) * G⁻¹ := by
    rw [e3, conjTranspose_mul]
    calc _ = c⁻¹ • (G * A * M⁻¹ * Aᴴ * (Gᴴ * S)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul]; simp only [Matrix.mul_assoc]
  rw [e1, key]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hGG]
variable {c : UnitaryPELSetting F} {x₀ x₁ : GUa F} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {Γ Γ₁ : Submodule ℤ (Fin c.D.g → ℂ)} {e e₁}
  {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e} {h₁ : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ₁ e₁} {jR jR₁ : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
def complexStructureAction (Z : UnitaryCusps.InfiniteFrame F) (v : ArchimedeanVectorSpace F) : ArchimedeanVectorSpace F := fun w => FrameComplexStructure₂ Z w *ᵥ v w
theorem jform (un0 : DifferentialInducesHom) (r : MarkingRealPresentation c x₀ η h jR) (r₁ : MarkingRealPresentation c x₁ η h₁ jR₁) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ)
    {Z₁ : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z₁) (hJ : ∀ v, jR₁ (complexStructureAction Z₁ v) = -(I • jR₁ v)) :
    ∃ Z : UnitaryCusps.InfiniteFrame F, (∀ w, IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) ∧ ∀ v, jR (complexStructureAction Z v) = -(I • jR v) := by
  obtain ⟨γ, C, h1, h2⟩ := cmpMaps un0 r r₁ hk
  obtain ⟨a, ha0, ha, hd⟩ := sim_of (x := x₀ * x₁⁻¹) h1
  have hu : ∀ w : InfinitePlace F, IsUnit (γ.map w.embedding).det := fun w => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((map_ne_zero _).2 hd).isUnit
  have hM := fun w => «un-hol».isUnitForm hZ w
  refine ⟨UnitaryCusps.actF γ Z₁, fun w => ?_, fun v => ?_⟩
  · have e : ((UnitaryCusps.actF γ Z₁) w)ᴴ * UnitaryCusps.Sfm ℂ * (UnitaryCusps.actF γ Z₁) w =
        w.embedding a • ((Z₁ w)ᴴ * UnitaryCusps.Sfm ℂ * Z₁ w) := by
      simp only [UnitaryCusps.actF]
      rw [conjTranspose_mul, show (Z₁ w)ᴴ * (γ.map w.embedding)ᴴ * UnitaryCusps.Sfm ℂ * (γ.map w.embedding * Z₁ w) =
        (Z₁ w)ᴴ * ((γ.map w.embedding)ᴴ * UnitaryCusps.Sfm ℂ * γ.map w.embedding) * Z₁ w by simp only [Matrix.mul_assoc],
        form_map _ ha, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, det_smul]
    exact (IsUnit.pow _ ((map_ne_zero _).2 ha0).isUnit).mul (hM w)
  · let u : ArchimedeanVectorSpace F := fun w => (γ.map w.embedding)⁻¹ *ᵥ v w
    have hv : rationalMatrixAction γ u = v := by
      funext w
      show γ.map w.embedding *ᵥ ((γ.map w.embedding)⁻¹ *ᵥ v w) = v w
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (hu w), one_mulVec]
    have hj : complexStructureAction (UnitaryCusps.actF γ Z₁) v = rationalMatrixAction γ (complexStructureAction Z₁ u) := by
      funext w
      show FrameComplexStructure₂ (UnitaryCusps.actF γ Z₁) w *ᵥ v w = γ.map w.embedding *ᵥ (FrameComplexStructure₂ Z₁ w *ᵥ ((γ.map w.embedding)⁻¹ *ᵥ v w))
      rw [frameComplexStructure_similitude_conj Z₁ w ha0 ha (hu w) (hM w)]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hj, h2, hJ, map_neg, map_smul, ← h2, hv]
def frProj (Q : ArchimedeanVectorSpace F → ArchimedeanVectorSpace F) (Z₀ : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.InfiniteFrame F := fun w => Matrix.of fun a b =>
  (1 / 2 : ℂ) * (Z₀ w a b - I * Q (Pi.single w fun a' => Z₀ w a' b) w a)
theorem complexStructureAction_single (Z : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) (u : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    complexStructureAction Z (Pi.single w u) w = FrameComplexStructure₂ Z w *ᵥ u := by simp [complexStructureAction]
theorem frameProjection_complexStructureAction (Z Z₀ : UnitaryCusps.InfiniteFrame F) (w : InfinitePlace F) :
    frProj (complexStructureAction Z) Z₀ w = Z w * (((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z₀ w)) := by
  refine Matrix.ext fun a b => ?_
  have e : FrameComplexStructure₂ Z w *ᵥ (fun a' => Z₀ w a' b) = fun a' => (FrameComplexStructure₂ Z w * Z₀ w) a' b := by
    funext a'; rfl
  simp only [frProj, Matrix.of_apply]
  rw [complexStructureAction_single, e]
  set P := Z w * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ with hP
  have e2 : FrameComplexStructure₂ Z w * Z₀ w = I • ((2 : ℂ) • (P * Z₀ w) - Z₀ w) := by
    simp only [FrameComplexStructure₂]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have e3 : Z w * (((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z₀ w)) = P * Z₀ w := by
    simp only [hP, Matrix.mul_assoc]
  rw [e2, e3]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination (-(P * Z₀ w) a b + (1 / 2 : ℂ) * Z₀ w a b) * I_sq
theorem fr_self (Z₀ : UnitaryCusps.InfiniteFrame F) (hM : ∀ w, IsUnit ((Z₀ w)ᴴ * UnitaryCusps.Sfm ℂ * Z₀ w).det) : frProj (complexStructureAction Z₀) Z₀ = Z₀ := by
  funext w
  rw [frameProjection_complexStructureAction, Matrix.nonsing_inv_mul _ (hM w), Matrix.mul_one]
theorem complexStructureAction_frameProjection {Z Z₀ : UnitaryCusps.InfiniteFrame F} (hM : ∀ w, IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) (hn : UnitaryCusps.IsNeg (frProj (complexStructureAction Z) Z₀)) :
    complexStructureAction (frProj (complexStructureAction Z) Z₀) = complexStructureAction Z := by
  let k : UnitaryCusps.PlacewiseMatrix F := fun w => ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z₀ w)
  have e : frProj (complexStructureAction Z) Z₀ = UnitaryCusps.changeFrame₂ Z k := funext fun w => frameProjection_complexStructureAction Z Z₀ w
  have hk : ∀ w, IsUnit (k w).det := fun w => by
    have h1 := «un-hol».isUnitForm hn w
    rw [e] at h1
    simp only [UnitaryCusps.changeFrame₂] at h1
    rw [conjTranspose_mul, show (k w)ᴴ * (Z w)ᴴ * UnitaryCusps.Sfm ℂ * (Z w * k w) =
      (k w)ᴴ * ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w) * k w by simp only [Matrix.mul_assoc], det_mul] at h1
    exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at h1
  funext v w
  simp only [complexStructureAction]
  rw [e, frameComplexStructure_changeFrame Z k w (hk w)]
end
section
open NumberField Matrix Complex Topology Filter
open scoped Classical ComplexOrder
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n g : ℕ}
theorem hermitian_splitFormMatrix_conjTranspose : (UnitaryCusps.Sfm ℂ)ᴴ = UnitaryCusps.Sfm ℂ := by simp [UnitaryCusps.Sfm, fromBlocks_conjTranspose]
theorem frame_ex {lam : Fin (2 * g) → (Fin n → ℂ) → Fin g → ℂ} {R₀ : ℝ} (hR : 0 < R₀)
    (hc : ∀ j, ContinuousOn (lam j) (Metric.ball 0 R₀)) (cr : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) {Z₀ : UnitaryCusps.InfiniteFrame F}
    (hZ₀ : UnitaryCusps.IsNeg Z₀) (hind : ∀ z ∈ Metric.ball 0 R₀, LinearIndependent ℝ fun j => lam j z)
    (hJ : ∀ z ∈ Metric.ball 0 R₀, ∃ Z : UnitaryCusps.InfiniteFrame F, (∀ w, IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) ∧
      ∀ v, LL (fun j => lam j z) (cr (complexStructureAction Z v)) = -(I • LL (fun j => lam j z) (cr v)))
    (h0 : ∀ v, LL (fun j => lam j 0) (cr (complexStructureAction Z₀ v)) = -(I • LL (fun j => lam j 0) (cr v))) :
    ∃ (r : ℝ) (w : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F), 0 < r ∧ r ≤ R₀ ∧ ContinuousOn w (Metric.ball 0 r) ∧ w 0 = Z₀ ∧
      ∀ z ∈ Metric.ball 0 r, UnitaryCusps.IsNeg (w z) ∧
        ∀ v, LL (fun j => lam j z) (cr (complexStructureAction (w z) v)) = -(I • LL (fun j => lam j z) (cr v)) := by
  have b0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) hR
  let K₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent (hind 0 b0))
  let M : (Fin n → ℂ) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ := fun z => Matrix.of fun a j => K₀.symm (lam j z) a
  have hMv : ∀ z t, K₀ (M z *ᵥ t) = LL (fun j => lam j z) t := fun z t => by
    have : M z *ᵥ t = K₀.symm (LL (fun j => lam j z) t) := by
      funext a
      simp [M, mulVec, dotProduct, LL, Fintype.linearCombination_apply, map_sum, mul_comm]
    rw [this, K₀.apply_symm_apply]
  let Dl : (Fin (2 * g) → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) :=
    K₀.symm.toLinearMap ∘ₗ ((-I : ℂ) • (LinearMap.id : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ))) ∘ₗ K₀.toLinearMap
  have hD : ∀ t, K₀ (LinearMap.toMatrix' Dl *ᵥ t) = -(I • K₀ t) := fun t => by
    rw [LinearMap.toMatrix'_mulVec]
    show K₀ (K₀.symm ((-I : ℂ) • K₀ t)) = _
    rw [K₀.apply_symm_apply, neg_smul]
  set Dm := LinearMap.toMatrix' Dl
  let Qf : (Fin n → ℂ) → ArchimedeanVectorSpace F → ArchimedeanVectorSpace F := fun z v => cr.symm (((M z)⁻¹ * Dm * M z) *ᵥ cr v)
  have hu : ∀ z ∈ Metric.ball 0 R₀, IsUnit (M z).det := fun z hz => by
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 fun a b e => ?_)
    apply (LL_bijective_of_linearIndependent (hind z hz)).1
    rw [← hMv, ← hMv, e]
  have hQ : ∀ z ∈ Metric.ball 0 R₀, ∀ v, LL (fun j => lam j z) (cr (Qf z v)) = -(I • LL (fun j => lam j z) (cr v)) :=
    fun z hz v => by
      simp only [Qf, LinearEquiv.apply_symm_apply]
      rw [← hMv, ← hMv, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu z hz),
        Matrix.one_mul, ← mulVec_mulVec, hD]
  have hQe : ∀ z ∈ Metric.ball 0 R₀, ∀ Z : UnitaryCusps.InfiniteFrame F,
      (∀ v, LL (fun j => lam j z) (cr (complexStructureAction Z v)) = -(I • LL (fun j => lam j z) (cr v))) → Qf z = complexStructureAction Z := fun z hz Z h =>
    funext fun v => cr.injective ((LL_bijective_of_linearIndependent (hind z hz)).1 ((hQ z hz v).trans (h v).symm))
  let W : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F := fun z => frProj (Qf z) Z₀
  let B := Metric.ball (0 : Fin n → ℂ) R₀
  have cM : Continuous fun z : B => M z.1 := continuous_matrix fun a j =>
    (continuous_apply a).comp ((LinearMap.continuous_of_finiteDimensional K₀.symm.toLinearMap).comp
      ((hc j).comp_continuous continuous_subtype_val fun z => z.2))
  have cI : Continuous fun z : B => (M z.1)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((cM.matrix_det).inv₀ fun z => (hu z.1 z.2).ne_zero).smul cM.matrix_adjugate
  have cN : Continuous fun z : B => (M z.1)⁻¹ * Dm * M z.1 := (cI.matrix_mul continuous_const).matrix_mul cM
  have cQ : ∀ v, Continuous fun z : B => Qf z.1 v := fun v =>
    (LinearMap.continuous_of_finiteDimensional cr.symm.toLinearMap).comp (cN.matrix_mulVec continuous_const)
  have cW : Continuous fun z : B => W z.1 := continuous_pi fun w' => continuous_matrix fun a b => by
    simp only [W, frProj, Matrix.of_apply]
    exact continuous_const.mul (continuous_const.sub (continuous_const.mul
      ((continuous_apply a).comp ((continuous_apply w').comp (cQ _)))))
  have e0 : W 0 = Z₀ := by
    have h1 := hQe 0 b0 Z₀ h0
    simp only [W, h1]
    exact fr_self Z₀ fun w => «un-hol».isUnitForm hZ₀ w
  have ev : ∀ w', ∀ᶠ z in 𝓝 (⟨0, b0⟩ : B), (-((W z.1 w')ᴴ * UnitaryCusps.Sfm ℂ * W z.1 w')).PosDef := fun w' => by
    refine UnitaryCusps.StabiliserUnitReal.posDef_ev (fun z : B => -((W z.1 w')ᴴ * UnitaryCusps.Sfm ℂ * W z.1 w')) ?_ (fun z => ?_) _ (by
      show (-((W 0 w')ᴴ * UnitaryCusps.Sfm ℂ * W 0 w')).PosDef
      rw [e0]; exact hZ₀ w')
    · have c1 : Continuous fun z : B => W z.1 w' := (continuous_apply w').comp cW
      exact ((c1.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul c1).neg
    · exact Matrix.IsHermitian.neg (by
        show _ = _
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hermitian_splitFormMatrix_conjTranspose, Matrix.mul_assoc])
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 ev)
  refine ⟨min ε R₀, W, lt_min hε hR, min_le_right _ _, ?_, e0, fun z hz => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.2 cW).mono (Metric.ball_subset_ball (min_le_right _ _))
  · have hz' : z ∈ Metric.ball 0 R₀ := Metric.ball_subset_ball (min_le_right _ _) hz
    have hn : UnitaryCusps.IsNeg (W z) := hb ⟨z, hz'⟩ (by
      have : dist z 0 < ε := (Metric.mem_ball.1 hz).trans_le (min_le_left _ _)
      exact this)
    obtain ⟨Z, hM, hZ⟩ := hJ z hz'
    have e1 : W z = frProj (complexStructureAction Z) Z₀ := by simp only [W, hQe z hz' Z hZ]
    refine ⟨hn, fun v => ?_⟩
    rw [e1] at hn ⊢
    rw [complexStructureAction_frameProjection hM hn]
    exact hZ v
end
end MarkingRealMap
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
namespace MarkingRealMap
open _root_.MiddleDegreeVanishing.MarkingRealMap (FamilyPeriodData IsRat sc_const sc_hom secAt weil_mv)
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff)
open _root_.UnitaryShimuraModels.Lvc (exists_inv app_inj app_orderActionOnPoints isOrderLinearHom_iff)
open _root_.IwahoriModel.SG.Lvc (eta_eq)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_eq_iff pt_surj add_zero ex_ind)
open «un-hol» (embVNsmul embXNsmul)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
  {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} {ch : Chart T n σ₀}
structure CentralFibrePeriodData (x : GUa F) {u : IwahoriModel.SG.NaiveModuliObject i T} (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A))
    (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ) (cr : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ))
    (p₀ : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (v₀ : IwahoriModel.SG.NaiveModuliObject i ℂ) (θ₀ : Hom p₀.X v₀.X) (g₀ : v₀.X.A ⟶ u.X.A) : Prop where
  mem : ∀ y, (∃ a : Fin (2 * c.D.g) → ℤ, cr (archimedeanEmbeddingVector y) = fun r => (a r : ℝ)) ↔ twistedAdelicEmbedding c x y ∈ c.D.Λ
  onto : ∀ a : Fin (2 * c.D.g) → ℤ, ∃ y, cr (archimedeanEmbeddingVector y) = fun r => (a r : ℝ)
  val : ∀ y, secAt exz lam (cr (archimedeanEmbeddingVector y)) 0 = (Hom.app θ₀ _ (p₀.μ.η (twistedAdelicEmbedding c x y))).1 ≫ g₀
  dens : ∀ v, ∃ y, twistedAdelicEmbedding c x y - v ∈ c.D.Λ
variable {x : GUa F} {u : IwahoriModel.SG.NaiveModuliObject i T} {exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)}
  {lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ} {cr : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC}
  {v₀ : IwahoriModel.SG.NaiveModuliObject i ℂ} {θ₀ : Hom p₀.X v₀.X} {g₀ : v₀.X.A ⟶ u.X.A}
theorem cen_ex (un0 : DifferentialInducesHom) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam) (hn : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u v₀ g₀)
    (hθ : IsogenyCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {Z₀ : UnitaryCusps.InfiniteFrame F} (hu : IsUniformisedBy c p₀ Z₀ x) : ∃ cr, CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀ ∧
      ∃ A : (Fin c.D.g → ℂ) ≃ₗ[ℂ] (Fin c.D.g → ℂ), ∃ jR : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ),
        (∀ v, LL (fun j => lam j 0) (cr v) = A (jR v)) ∧ ∀ v, jR (complexStructureAction Z₀ v) = -(I • jR v) := by
  obtain ⟨Γ₀, e₀, jR₀, U₀, hJ, hm, ho, he⟩ := hu
  have r₀ : MarkingRealPresentation c x p₀.μ.η U₀ jR₀ := ⟨hm, ho, fun y => Subtype.ext ((he y).trans (pt_val U₀ _).symm)⟩
  have h0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  have bc : IsBC (ch.σ 0).toRingHom u.X v₀.X g₀ := by rw [ch.ctr]; exact hn.1
  obtain ⟨e₁, h₁, hl, hv⟩ := hF.fib 0 h0 v₀.X g₀ bc
  have := hθ.1
  obtain ⟨A, hA⟩ := ex_ind U₀ h₁ un0 θ₀
  obtain ⟨ψ, hψ⟩ := exists_inv θ₀
  have : IsIso (Hom.m ψ) := by rw [hψ]; infer_instance
  obtain ⟨B, hB⟩ := ex_ind h₁ U₀ un0 ψ
  have hψθ : ∀ a : p₀.X.P ℂ, Hom.app ψ _ (Hom.app θ₀ _ a) = a := fun a => Subtype.ext (by simp [Hom.app_val, hψ])
  have hθψ : ∀ a : v₀.X.P ℂ, Hom.app θ₀ _ (Hom.app ψ _ a) = a := fun a => Subtype.ext (by simp [Hom.app_val, hψ])
  have hBA : B ∘ₗ A = LinearMap.id := by
    rw [← sub_eq_zero]
    refine LinearMap.ext (add_zero U₀.lat (B ∘ₗ A - LinearMap.id).toAddMonoidHom fun a => ?_)
    show B (A a) - a ∈ Γ₀
    rw [← pt_eq_iff U₀, ← hB, ← hA, hψθ]
  have hAB : A ∘ₗ B = LinearMap.id := by
    rw [← sub_eq_zero]
    refine LinearMap.ext (add_zero h₁.lat (A ∘ₗ B - LinearMap.id).toAddMonoidHom fun a => ?_)
    show A (B a) - a ∈ _
    rw [← pt_eq_iff h₁, ← hA, ← hB, hθψ]
  let Ae : (Fin c.D.g → ℂ) ≃ₗ[ℂ] (Fin c.D.g → ℂ) := LinearEquiv.ofLinearMap A B hAB hBA
  let L₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent hl)
  let cr := (jR₀.trans (Ae.restrictScalars ℝ)).trans L₀.symm
  have hc : ∀ v, LL (fun j => lam j 0) (cr v) = A (jR₀ v) := fun v => L₀.apply_symm_apply _
  have hiff : ∀ v, LL (fun j => lam j 0) (cr v) ∈ Submodule.span ℤ (Set.range fun j => lam j 0) ↔ jR₀ v ∈ Γ₀ := fun v => by
    rw [hc, ← pt_zero h₁, ← hA, ← pt_zero U₀]
    exact map_eq_zero_iff _ (app_inj θ₀ _)
  refine ⟨cr, ⟨fun y => ?_, fun a => ?_, fun y => ?_, r₀.dens p₀.μ.ker⟩, Ae, jR₀, hc, hJ⟩
  · rw [← linearCombination_mem_span_iff hl, hiff, hm]
    rfl
  · have h1 := (linearCombination_mem_span_iff hl fun r => (a r : ℝ)).2 ⟨a, rfl⟩
    obtain ⟨t, ht⟩ : ∃ v, cr v = fun r => (a r : ℝ) := ⟨cr.symm _, cr.apply_symm_apply _⟩
    rw [← ht, hiff] at h1
    obtain ⟨y, hy⟩ := ho _ h1
    exact ⟨y, by rw [jR₀.injective hy, ht]⟩
  · show exz 0 (LL (fun j => lam j 0) (cr (archimedeanEmbeddingVector y))) = _
    rw [hc, ← hv, ← hA, ← r₀.eta, Hom.app_val]
theorem CentralFibrePeriodData.isRat (cn : CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : ∃ N, 0 < N ∧ IsRat N (cr (archimedeanEmbeddingVector y)) ∧ N • twistedAdelicEmbedding c x y ∈ c.D.Λ := by
  obtain ⟨N, hN, hy⟩ := c.D.tors (twistedAdelicEmbedding c x y)
  refine ⟨N, hN, ?_, hy⟩
  rw [← embXNsmul] at hy
  obtain ⟨a, ha⟩ := (cn.mem _).2 hy
  exact ⟨a, by rw [← ha, embVNsmul, map_nsmul]⟩
theorem CentralFibrePeriodData.linAct (cn : CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam) (hn : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u v₀ g₀)
    (hθ : IsogenyCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) {z} (hz : z ∈ Metric.ball 0 ch.r) :
    secAt exz lam (cr (archimedeanEmbeddingVector y)) z ≫ Hom.m (End.h (u.ι b)) = secAt exz lam (cr (archimedeanEmbeddingVector fun j => (c.eO b : F) * y j)) z := by
  obtain ⟨N, hN, h1, -⟩ := cn.isRat y
  obtain ⟨N', hN', h2, -⟩ := cn.isRat fun j => (c.eO b : F) * y j
  refine sc_hom hF hF _ hN hN' h1 h2 ?_ hz
  rw [cn.val, cn.val, twistedAdelicEmbedding_mul, p₀.μ.lin, app_orderActionOnPoints hθ.2.1, Category.assoc, ← hn.2.1 b, Hom.app_val (End.h (v₀.ι b)),
    Category.assoc]
theorem CentralFibrePeriodData.pt_const (cn : CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam) {y : UnitaryLift.EvenUnitaryIndex Rank.r → F} {v : c.D.V}
    (he : twistedAdelicEmbedding c x y - v ∈ c.D.Λ) {N' : ℕ} (hN' : 0 < N') (P : u.X.Pt (𝟙 _)) (hP : N' • P = 0) (P' : Sp ℂ ⟶ v₀.X.A)
    (h1 : (p₀.μ.η v).1 ≫ Hom.m θ₀ = spm (algebraMap ℂ ℂ) ≫ P') (h2 : P' ≫ g₀ = spm σ₀.toRingHom ≫ P.1) {z}
    (hz : z ∈ Metric.ball 0 ch.r) : secAt exz lam (cr (archimedeanEmbeddingVector y)) z = spm (ch.σ z).toRingHom ≫ P.1 := by
  obtain ⟨N, hN, ht, -⟩ := cn.isRat y
  refine sc_const hF hN hN' ht P hP ?_ hz
  rw [cn.val, eta_eq p₀.μ he, Hom.app_val, h1, _root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp, h2]
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open _root_.IwahoriModel.SG.Lvc (eta_eq)
open _root_.IwahoriModel.SG.Lvc.PolarizationRootMarking (exists_marking_of_isLevelImageBy)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_surj)
open «un-hol» (embVNsmul embXNsmul)
theorem desc {M V P : Type} [AddCommGroup M] [AddCommGroup V] [AddCommGroup P] (f : M →+ V) (E : M →+ P)
    (Λ : AddSubgroup V) (hd : ∀ v, ∃ a, f a - v ∈ Λ) (hk : ∀ a, E a = 0 ↔ f a ∈ Λ) :
    ∃ η : V →+ P, (∀ a, η (f a) = E a) ∧ ∀ v, η v = 0 ↔ v ∈ Λ := by
  choose s hs using hd
  have h0 : ∀ a b, f a - f b ∈ Λ → E a = E b := fun a b h => sub_eq_zero.1 (by rw [← map_sub, hk, map_sub]; exact h)
  refine ⟨AddMonoidHom.mk' (fun v => E (s v)) fun v v' => ?_, fun a => h0 _ _ (hs _), fun v => ?_⟩
  · rw [← map_add]
    refine h0 _ _ ?_
    have e : f (s (v + v')) - f (s v + s v') = (f (s (v + v')) - (v + v')) - (f (s v) - v) - (f (s v') - v') := by
      rw [map_add]; abel
    rw [e]
    exact Λ.sub_mem (Λ.sub_mem (hs _) (hs _)) (hs _)
  · show E (s v) = 0 ↔ v ∈ Λ
    rw [hk]
    have e : v = f (s v) - (f (s v) - v) := by abel
    constructor
    · intro h; rw [e]; exact Λ.sub_mem h (hs v)
    · intro h
      have := Λ.add_mem (hs v) h
      rwa [sub_add_cancel] at this
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
  {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} {ch : Chart T n σ₀}
  {x : GUa F} {u : IwahoriModel.SG.NaiveModuliObject i T} {exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)}
  {lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ} {cr : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC}
  {v₀ : IwahoriModel.SG.NaiveModuliObject i ℂ} {θ₀ : Hom p₀.X v₀.X} {g₀ : v₀.X.A ⟶ u.X.A}
theorem mark_ex [IsNoetherianRing T] (cn : CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam)
    (hn₀ : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u v₀ g₀) (hθ : IsogenyCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {z} (hz : z ∈ Metric.ball 0 ch.r) {v : IwahoriModel.SG.NaiveModuliObject i ℂ}
    {g : v.X.A ⟶ u.X.A} (hn : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial (ch.σ z).toRingHom u v g) :
    ∃ (e : _) (h : UnitarySimilitudeShimura.Unif v.X.f v.X.L c.D.g (Submodule.span ℤ (Set.range fun j => lam j z)) e)
      (μ : IwahoriModel.SG.Mark c.D v.X v.ι v.u.pol i.t), LinearIndependent ℝ (fun j => lam j z) ∧ (∀ w, (pt h w).1 ≫ g = exz z w) ∧
      (∀ y, μ.η (twistedAdelicEmbedding c x y) = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector y)))) ∧
      (∀ j, (μ.η ((i.n : ℚ)⁻¹ • c.D.e j)).1 = spm (algebraMap ℂ ℂ) ≫ (v.u.P j).1) ∧
      ∀ r, (μ.η (i.x r)).1 = spm (algebraMap ℂ ℂ) ≫ (v.Q r).1 := by
  obtain ⟨e, h, hl, hv⟩ := hF.fib z hz v.X g hn.1
  obtain ⟨μ₀, hμ₀⟩ := exists_marking_of_isLevelImageBy hθ
  have h0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  let jz : ArchimedeanVectorSpace F →ₗ[ℝ] (Fin c.D.g → ℂ) := LL (fun j => lam j z) ∘ₗ cr.toLinearMap
  let E : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ v.X.P ℂ := (pt h).comp (jz.toAddMonoidHom.comp archEmbeddingHom)
  have hE : ∀ a, E a = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector a))) := fun _ => rfl
  have hk : ∀ a, E a = 0 ↔ twistedAdelicEmbeddingHom c x a ∈ c.D.Λ.toAddSubgroup := fun a => by
    rw [hE, pt_zero, linearCombination_mem_span_iff hl]; exact cn.mem a
  obtain ⟨η, h1, h2⟩ := desc (twistedAdelicEmbeddingHom c x) E c.D.Λ.toAddSubgroup cn.dens hk
  have hv' : ∀ a, (E a).1 ≫ g = secAt exz lam (cr (archimedeanEmbeddingVector a)) z := fun a => hv _
  have hη : ∀ {a v'}, twistedAdelicEmbedding c x a - v' ∈ c.D.Λ → η v' = E a := fun {a v'} ha => by
    rw [← h1 a]
    exact sub_eq_zero.1 (by rw [← map_sub, h2, ← neg_sub]; exact c.D.Λ.neg_mem ha)
  have fe : ∀ {P Q : v.X.P ℂ}, P.1 ≫ g = Q.1 ≫ g → P = Q := fun e =>
    Subtype.ext (fib_ext hn.1 (P_over _) (P_over _) e)
  have hm' : ∀ {m : ℕ} {y : c.D.V} {a}, m • y ∈ c.D.Λ → twistedAdelicEmbedding c x a - y ∈ c.D.Λ → IsRat m (cr (archimedeanEmbeddingVector a)) := fun {m y a} hy ha => by
    have h3 : twistedAdelicEmbedding c x (m • a) ∈ c.D.Λ := by
      rw [embXNsmul]
      have := c.D.Λ.add_mem (c.D.Λ.smul_of_tower_mem m ha) hy
      rwa [smul_sub, sub_add_cancel] at this
    obtain ⟨b, hb⟩ := (cn.mem _).2 h3
    exact ⟨b, by rw [← hb, embVNsmul, map_nsmul]⟩
  refine ⟨e, h, ⟨η, fun b y => ?_, h2, fun P N hN hP => ?_, ?_⟩, hl, hv, fun y => h1 y, fun j => ?_, fun r => ?_⟩
  · obtain ⟨a, ha⟩ := cn.dens y
    have hb : twistedAdelicEmbedding c x (fun j => (c.eO b : F) * a j) - b • y ∈ c.D.Λ := by
      rw [twistedAdelicEmbedding_mul, ← smul_sub]; exact c.D.Λ.smul_mem b ha
    rw [hη ha, hη hb]
    apply fe
    rw [hv', orderActionOnPoints, Hom.app_val, Category.assoc, hn.2.1 b, ← Category.assoc, hv', cn.linAct hF hn₀ hθ b a hz]
  · obtain ⟨w, hw⟩ := pt_surj h P
    obtain ⟨t, rfl⟩ := (LL_bijective_of_linearIndependent hl).2 w
    have h3 : N • LL (fun j => lam j z) t ∈ Submodule.span ℤ (Set.range fun j => lam j z) := by
      rw [← pt_zero h, map_nsmul, hw, hP]
    rw [← map_nsmul, linearCombination_mem_span_iff hl] at h3
    obtain ⟨a, ha⟩ := h3
    obtain ⟨y, hy⟩ := cn.onto a
    have h4 : cr (archimedeanEmbeddingVector ((N : ℚ)⁻¹ • y)) = t := by
      have : N • cr (archimedeanEmbeddingVector ((N : ℚ)⁻¹ • y)) = N • t := by
        rw [ha, ← hy, ← map_nsmul, ← embVNsmul, nsmul_inv_natCast_smul₃ N hN]
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hN.ne' : (N : ℝ) ≠ 0) (by
        simpa [Nat.cast_smul_eq_nsmul] using this)
    exact ⟨twistedAdelicEmbedding c x ((N : ℚ)⁻¹ • y), (h1 _).trans (by rw [hE, h4, hw])⟩
  · obtain ⟨ζ, hζ, hw⟩ := μ₀.weil
    refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
    obtain ⟨a, ha⟩ := cn.dens y
    obtain ⟨a', ha'⟩ := cn.dens y'
    have bc₀ : IsBC (ch.σ 0).toRingHom u.X v₀.X g₀ := by rw [ch.ctr]; exact hn₀.1
    have iso₀ : Nonempty (pb g₀ u.u.pol ≅ v₀.u.pol) :=
      (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 hn₀.2.2.1
    have iso₁ : Nonempty (pb g u.u.pol ≅ v.u.pol) :=
      (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 hn.2.2.1
    have e₀ : ∀ {a y}, twistedAdelicEmbedding c x a - y ∈ c.D.Λ → (μ₀.η y).1 ≫ g₀ = secAt exz lam (cr (archimedeanEmbeddingVector a)) 0 := fun {a y} ha => by
      rw [hμ₀, cn.val, eta_eq p₀.μ ha]
    exact weil_mv hF u.u.pol u.u.pol_isInvertible hm (hm' hy ha) (hm' hy' ha') h0 hz
      ⟨v₀.X, g₀, _, bc₀, iso₀, μ₀.η y, μ₀.η y', e₀ ha, e₀ ha'⟩
      ⟨v.X, g, _, hn.1, iso₁, η y, η y', by rw [hη ha]; exact hv' a, by rw [hη ha']; exact hv' a'⟩ (hw m y y' hm hy hy')
  · obtain ⟨a, ha⟩ := cn.dens ((i.n : ℚ)⁻¹ • c.D.e j)
    have hn' : 0 < i.n := by have := i.hn; omega
    have h3 := cn.pt_const hF ha hn' (u.u.P j) (u.u.P_torsion j) (v₀.u.P j).1 (hθ.2.2.2.1 j) (hn₀.2.2.2.1 j) hz
    have e1 : spm (algebraMap ℂ ℂ) ≫ (v.u.P j).1 = (v.u.P j).1 := by rw [_root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp]
    rw [hη ha, e1]
    exact fib_ext hn.1 (P_over _) (v.u.P j).2 ((hv' a).trans (h3.trans (hn.2.2.2.1 j).symm))
  · obtain ⟨a, ha⟩ := cn.dens (i.x r)
    have h3 := cn.pt_const hF ha i.hm (u.Q r) (u.Q_tors r) (v₀.Q r).1 (hθ.2.2.2.2 r) (hn₀.2.2.2.2 r) hz
    have e1 : spm (algebraMap ℂ ℂ) ≫ (v.Q r).1 = (v.Q r).1 := by rw [_root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp]
    rw [hη ha, e1]
    exact fib_ext hn.1 (P_over _) (v.Q r).2 ((hv' a).trans (h3.trans (hn.2.2.2.2 r).symm))
end
end MarkingRealMap
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
namespace MarkingRealMap
open _root_.MiddleDegreeVanishing.MarkingRealMap (FamilyPeriodData continuous_chart_eval pair sc_hom secAt)
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex Topology
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open _root_.IwahoriModel.SG.Lvc.PolarizationRootMarking (PolarizationRootDatum nonempty_polarizationRootDatum PolarizationRootDatum.toInfiniteLevelPoint PolarizationRootDatum.isLevelImageBy_toInfiniteLevelPoint_id)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_surj)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
  {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} {ch : Chart T n σ₀}
  {x : GUa F} {u : IwahoriModel.SG.NaiveModuliObject i T} {exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)}
  {lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ} {cr : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC}
  {v₀ : IwahoriModel.SG.NaiveModuliObject i ℂ} {θ₀ : Hom p₀.X v₀.X} {g₀ : v₀.X.A ⟶ u.X.A}
theorem isUnit_discriminant_complex₂ (c : UnitaryPELSetting F) : IsUnit (c.sC c.D.dis) := by
  refine Ne.isUnit fun h0 => ?_
  have h1 : c.D.dis = 0 := c.sC_inj (by rw [h0, map_zero])
  rw [IwahoriModel.SG.Dat.dis, mul_eq_zero, Finset.prod_eq_zero_iff] at h1
  rcases h1 with h1 | ⟨j, -, h1⟩
  · exact c.D.dZ_ne_zero (by exact_mod_cast h1)
  · rw [Finset.prod_eq_zero_iff] at h1
    obtain ⟨j', hj, h1⟩ := h1
    exact (Finset.mem_erase.1 hj).1 (c.D.sep (sub_eq_zero.1 h1)).symm
theorem isBaseChange_of_levelBaseChange {σ : T →+* ℂ} {v : IwahoriModel.SG.NaiveModuliObject i ℂ} {g : v.X.A ⟶ u.X.A} (hn : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ u v g) : u.IsNaiveObjectBaseChange σ v g :=
  ⟨hn.1, hn.2.1, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2⟩
theorem kottwitz_of_baseChange_on_chart [IsNoetherianRing T] (h0 : v₀.Adm c.sC) (hn₀ : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u v₀ g₀) {z} (hz : z ∈ Metric.ball 0 ch.r)
    {v : IwahoriModel.SG.NaiveModuliObject i ℂ} {g : v.X.A ⟶ u.X.A} (hn : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial (ch.σ z).toRingHom u v g) : IwahoriModel.SG.KottwitzCondition c.D c.sC v.X v.ι := by
  let _ : Algebra ℚ T := ((algebraMap ℂ T).comp (algebraMap ℚ ℂ)).toAlgebra
  let s : 𝓞 c.k →+* T := (algebraMap ℂ T).comp c.sC
  obtain ⟨C, hC, hA⟩ := IwahoriModel.SG.admissible_clopen_holds c.k c.D i T s u ((isUnit_discriminant_complex₂ c).map (algebraMap ℂ T))
  have hs : ∀ σ : T →ₐ[ℂ] ℂ, σ.toRingHom.comp s = c.sC := fun σ => RingHom.ext fun a => σ.commutes _
  let f : Metric.ball (0 : Fin n → ℂ) ch.r → PrimeSpectrum T := fun z =>
    PrimeSpectrum.comap (ch.σ z.1).toRingHom (IsLocalRing.closedPoint ℂ)
  have hf : Continuous f := PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 (by
    rintro _ ⟨t, rfl⟩
    have : f ⁻¹' (PrimeSpectrum.basicOpen t : Set _) = (fun z => ch.σ z.1 t) ⁻¹' {0}ᶜ := by
      ext z
      simp [f, IsLocalRing.closedPoint]
    rw [this]
    exact isOpen_compl_singleton.preimage (continuous_chart_eval ch t))
  have hb := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  have e0 : f ⟨0, hb⟩ ∈ C := by
    have := (hA ℂ σ₀.toRingHom v₀ g₀ (isBaseChange_of_levelBaseChange hn₀)).1 (by rw [hs]; exact h0)
    simpa only [f, ch.ctr] using this
  have e1 := (hC.preimage hf).eq_univ ⟨_, e0⟩
  have e2 : f ⟨z, hz⟩ ∈ C := by
    have : (⟨z, hz⟩ : Metric.ball (0 : Fin n → ℂ) ch.r) ∈ f ⁻¹' C := e1 ▸ Set.mem_univ _
    exact this
  have h3 : IwahoriModel.SG.NaiveModuliObject.Adm ((ch.σ z).toRingHom.comp s) v := (hA ℂ (ch.σ z).toRingHom v g (isBaseChange_of_levelBaseChange hn)).2 e2
  rw [hs] at h3
  exact h3.1
theorem fib_pt [IsNoetherianRing T] (cn : CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam)
    (hn₀ : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u v₀ g₀) (hθ : IsogenyCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {z} (hz : z ∈ Metric.ball 0 ch.r) {v : IwahoriModel.SG.NaiveModuliObject i ℂ}
    {g : v.X.A ⟶ u.X.A} (hn : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial (ch.σ z).toRingHom u v g) :
    ∃ (e : _) (h : UnitarySimilitudeShimura.Unif v.X.f v.X.L c.D.g (Submodule.span ℤ (Set.range fun j => lam j z)) e)
      (μ : IwahoriModel.SG.Mark c.D v.X v.ι v.u.pol i.t) (r : PolarizationRootDatum v μ) (hk : IwahoriModel.SG.KottwitzCondition c.D c.sC v.X v.ι),
      LinearIndependent ℝ (fun j => lam j z) ∧ (∀ w, (pt h w).1 ≫ g = exz z w) ∧
      (∀ y, μ.η (twistedAdelicEmbedding c x y) = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector y)))) ∧ IsogenyCorrespondence.IsLevelImageBy i (r.toInfiniteLevelPoint hk) v (Hom.id v.X) := by
  obtain ⟨e, h, μ, hl, hv, hη, h1, h2⟩ := mark_ex cn hF hn₀ hθ hz hn
  have hA : v₀.Adm c.sC := ((IwahoriModel.SG.Done.levelStructureCalculus_holds c.k c.D ℂ c.sC i (isUnit_discriminant_complex₂ c)).1 v₀).2 ⟨p₀, θ₀, hθ⟩
  have hk := kottwitz_of_baseChange_on_chart hA hn₀ hz hn
  obtain ⟨r⟩ := nonempty_polarizationRootDatum (s := c.sC) _root_.UnitaryShimuraModels.bcEx_holds v hk μ h1 h2
  exact ⟨e, h, μ, r, hk, hl, hv, hη, r.isLevelImageBy_toInfiniteLevelPoint_id hk h1 h2⟩
def fibreRealEquiv (cr : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)) {lam' : Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : LinearIndependent ℝ lam') :
    ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ) := cr.trans (LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent hl))
theorem fibreRealEquiv_apply {lam' : Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : LinearIndependent ℝ lam') (v : ArchimedeanVectorSpace F) :
    fibreRealEquiv cr hl v = LL lam' (cr v) := rfl
theorem markingRealPresentation_fibreRealEquiv (cn : CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀) {z} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {e}
    {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g (Submodule.span ℤ (Set.range fun j => lam j z)) e} (hl : LinearIndependent ℝ (fun j => lam j z))
    (hη : ∀ y, η (twistedAdelicEmbedding c x y) = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector y)))) : MarkingRealPresentation c x η h (fibreRealEquiv cr hl) := by
  refine ⟨fun y => ?_, fun w hw => ?_, hη⟩
  · rw [fibreRealEquiv_apply, linearCombination_mem_span_iff hl]; exact cn.mem y
  · obtain ⟨t, rfl⟩ := (LL_bijective_of_linearIndependent hl).2 w
    obtain ⟨a, rfl⟩ := (linearCombination_mem_span_iff hl t).1 hw
    obtain ⟨y, hy⟩ := cn.onto a
    exact ⟨y, by rw [fibreRealEquiv_apply, hy]⟩
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open _root_.IwahoriModel.SG.Lvc (eta_eq)
open _root_.IwahoriModel.SG.Lvc.PolarizationRootMarking (PolarizationRootDatum PolarizationRootDatum.toInfiniteLevelPoint)
open _root_.UnitaryShimuraModels.Lvc (app_inj)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_eq_iff add_zero ex_ind)
open «un-hol» (embVNsmul embXNsmul)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F}
theorem smul_twistedAdelicEmbedding_mul (x : GUa F) (δ : c.D.G) (a : UnitaryLift.EvenUnitaryIndex Rank.r → F) : δ • twistedAdelicEmbedding c (x * c.eG δ) a = twistedAdelicEmbedding c x a := by
  apply c.eV.injective
  rw [c.groupEquiv_smul]
  simp only [twistedAdelicEmbedding, AddEquiv.apply_symm_apply]
  rw [mulVec_mulVec, _root_.mul_inv_rev]
  have e : (c.eG δ).1.val * ((c.eG δ)⁻¹ * x⁻¹ : GUa F).1.val = (x⁻¹ : GUa F).1.val := by
    show (c.eG δ).1.val * (((c.eG δ)⁻¹ : GUa F).1.val * (x⁻¹ : GUa F).1.val) = _
    rw [← Matrix.mul_assoc, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact Matrix.one_mul _
  rw [e]
theorem uniformisationRelation_of_realPresentation {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F} {Γ : Submodule ℤ (Fin c.D.g → ℂ)} {e}
    {h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e} {jR : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)} (r : MarkingRealPresentation c x p.μ.η h jR)
    (hJ : ∀ v, jR (complexStructureAction Z v) = -(I • jR v)) : IsUniformisedBy c p Z x :=
  ⟨Γ, e, jR, h, hJ, r.mem, r.onto, fun y => (congrArg Subtype.val (r.eta y)).trans (pt_val h _)⟩
theorem app_id {X : AbS ℂ c.D.g} (x : X.P ℂ) : Hom.app (Hom.id X) _ x = x :=
  Subtype.ext (by rw [Hom.app_val]; exact Category.comp_id _)
theorem exists_complex_levelBaseChange {i : IwahoriModel.SG.Lev c.D} {T : Type} [CommRing T] (σ : T →+* ℂ) (u : IwahoriModel.SG.NaiveModuliObject i T) :
    ∃ (v : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : v.X.A ⟶ u.X.A), IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ u v g := by
  obtain ⟨v, g, bc⟩ := (IwahoriModel.SG.Done.object_baseChange_holds c.k c.D T ℂ σ).1 i u
  exact ⟨v, g, bc.1, bc.2.1, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).2 bc.2.2.1, bc.2.2.2.1, bc.2.2.2.2⟩
theorem smul_cancel {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ} (hm : 0 < m) {a b : V} (h : m • a = m • b) : a = b :=
  smul_right_injective _ (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0) (by simpa [Nat.cast_smul_eq_nsmul] using h)
variable {i : IwahoriModel.SG.Lev c.D} {T : Type} [CommRing T] [Algebra ℂ T] {e : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} 
theorem period_complexStructure_eq_frame (ue : ComplexPointsUniformised) (hU : UnitaryLift.Unr F) {ch : Chart T e σ₀} {x : GUa F} {u : IwahoriModel.SG.NaiveModuliObject i T} [IsNoetherianRing T]
    {exz : (Fin e → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)} {lam : Fin (2 * c.D.g) → (Fin e → ℂ) → Fin c.D.g → ℂ}
    {cr : ArchimedeanVectorSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {v₀ : IwahoriModel.SG.NaiveModuliObject i ℂ} {θ₀ : Hom p₀.X v₀.X}
    {g₀ : v₀.X.A ⟶ u.X.A} (cn : CentralFibrePeriodData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam)
    (hn₀ : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ₀.toRingHom u v₀ g₀) (hθ : IsogenyCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {z} (hz : z ∈ Metric.ball 0 ch.r) :
    ∃ Z : UnitaryCusps.InfiniteFrame F, (∀ w, IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det) ∧
      ∀ v, LL (fun j => lam j z) (cr (complexStructureAction Z v)) = -(I • LL (fun j => lam j z) (cr v)) := by
  obtain ⟨v, g, nb⟩ := exists_complex_levelBaseChange (ch.σ z).toRingHom u
  obtain ⟨e₁, h, μ, r, hk, hl, hv, hη, hlv⟩ := fib_pt cn hF hn₀ hθ hz nb
  have rp := markingRealPresentation_fibreRealEquiv cn (η := r.ν.η) (h := h) hl fun y => (r.hν _).trans (hη y)
  obtain ⟨Z₁, x₁, hZ₁, Γ₁, e₂, jR₁, U₁, hJ₁, hm₁, ho₁, he₁⟩ := ue F c (r.toInfiniteLevelPoint hk) hU
  have r₁ : MarkingRealPresentation c x₁ r.ν.η (X := v.X) U₁ jR₁ := ⟨hm₁, ho₁, fun y => Subtype.ext ((he₁ y).trans (pt_val U₁ _).symm)⟩
  exact jform UnitarySimilitudeShimura.un0 rp r₁ r.ν.ker hZ₁ hJ₁
end
end MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open _root_.IwahoriModel.SG.Lvc (eta_eq)
open _root_.IwahoriModel.SG.Lvc.PolarizationRootMarking (PolarizationRootDatum PolarizationRootDatum.toInfiniteLevelPoint)
open _root_.UnitaryShimuraModels.Lvc (app_inj)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_eq_iff add_zero ex_ind)
open «un-hol» (embVNsmul embXNsmul)
open _root_.MiddleDegreeVanishing.MarkingRealMap (FamilyPeriodData continuous_chart_eval pair sc_hom secAt)
open MarkingRealMap
theorem holomorphicIsogenySpreading_of_uniformised (ue : ComplexPointsUniformised) : HolomorphicIsogenySpreading := by
  intro F _ _ _ c i T _ _ _ e _ σ₀ u u' φ m δ Z₀ x₀ p₀ p₀' v₀ v₀' g₀ g₀' φ₀ hU hm hZ hu hu' hb hb' hc hA
  have un0 := UnitarySimilitudeShimura.un0
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch₁, exz, lam, exz', lam', hF, hF'⟩ := pair (n := e) _root_.UnitaryShimuraModels.Done.per u.X u'.X σ₀
  obtain ⟨θ₀, θ₀', hL, hL', hA'⟩ := hA
  obtain ⟨cr, cn, A, jR₀, hc₁, hJ⟩ := cen_ex un0 hF hb hL hu
  obtain ⟨cr', cn', -, -, -, -⟩ := cen_ex un0 hF' hb' hL' hu'
  have hT : ∀ a, ∀ z ∈ Metric.ball 0 ch₁.r, secAt exz lam (cr (archimedeanEmbeddingVector a)) z ≫ Hom.m φ = secAt exz' lam' (cr' (archimedeanEmbeddingVector (m • a))) z :=
    fun a z hz => by
      obtain ⟨N, hN, h1, -⟩ := cn.isRat a
      obtain ⟨N', hN', h2, -⟩ := cn'.isRat (m • a)
      refine sc_hom hF hF' φ hN hN' h1 h2 ?_ hz
      have e1 := hA' (twistedAdelicEmbedding c (x₀ * c.eG δ) a)
      rw [smul_twistedAdelicEmbedding_mul] at e1
      rw [cn.val, cn'.val, embXNsmul, ← e1, Hom.app_val φ₀, Category.assoc, Category.assoc, hc]
  have hLam : ∀ l ∈ c.D.Λ, m • δ⁻¹ • l ∈ c.D.Λ := fun l hl => by
    have h1 := hA' (δ⁻¹ • l)
    have := hL'.1
    rw [smul_inv_smul, (p₀.μ.ker _).2 hl, map_zero, map_zero] at h1
    exact (p₀'.μ.ker _).1 ((map_eq_zero_iff _ (app_inj θ₀' _)).1 h1.symm)
  have hind : ∀ z ∈ Metric.ball 0 ch₁.r, LinearIndependent ℝ fun j => lam j z := fun z hz => by
    obtain ⟨Y, gA, hY⟩ := _root_.UnitaryShimuraModels.bcEx_holds T ℂ (ch₁.σ z).toRingHom c.D.g u.X
    obtain ⟨-, -, hl, -⟩ := hF.fib z hz Y gA hY
    exact hl
  obtain ⟨r, w, hr, hrR, hwc, hw0, hw⟩ := frame_ex ch₁.pos hF.cont cr hZ hind
    (fun z hz => period_complexStructure_eq_frame ue hU cn hF hb hL hz) (fun v => by rw [hc₁, hc₁, hJ, map_neg, map_smul])
  obtain ⟨ch, e1, e2⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds T e σ₀ ch₁ r hr hrR
  refine ⟨ch, w, by rwa [e1], ⟨fun _ => 1, by simp [UnitaryCusps.placeDetProduct], ?_⟩, fun z hz => ?_⟩
  · rw [hw0]; funext w'; simp [UnitaryCusps.changeFrame₂]
  rw [e1] at hz
  have hz₁ : z ∈ Metric.ball 0 ch₁.r := Metric.ball_subset_ball hrR hz
  obtain ⟨hneg, hJz⟩ := hw z hz
  refine ⟨hneg, fun v v' g g' φ' hn hn' hcm => ?_⟩
  rw [e2] at hn hn'
  obtain ⟨eh, h, μ, rt, hk, hl, hv, hη, hlv⟩ := fib_pt cn hF hb hL hz₁ hn
  obtain ⟨eh', h', μ', rt', hk', hl', hv', hη', hlv'⟩ := fib_pt cn' hF' hb' hL' hz₁ hn'
  have rp := markingRealPresentation_fibreRealEquiv cn (η := rt.ν.η) (h := h) hl fun y => (rt.hν _).trans (hη y)
  have rp' := markingRealPresentation_fibreRealEquiv cn' (η := rt'.ν.η) (h := h') hl' fun y => (rt'.hν _).trans (hη' y)
  obtain ⟨Tm, hTm⟩ := ex_ind h h' un0 φ'
  have hTa : ∀ a, Tm (fibreRealEquiv cr hl (archimedeanEmbeddingVector a)) - m • fibreRealEquiv cr' hl' (archimedeanEmbeddingVector a) = 0 := fun a => by
    let f : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ) := (Tm.toAddMonoidHom.comp ((fibreRealEquiv cr hl).toLinearMap.toAddMonoidHom.comp archEmbeddingHom)) -
      m • ((fibreRealEquiv cr' hl').toLinearMap.toAddMonoidHom.comp archEmbeddingHom)
    refine add_zero h'.lat f (fun a => ?_) a
    show Tm (fibreRealEquiv cr hl (archimedeanEmbeddingVector a)) - m • fibreRealEquiv cr' hl' (archimedeanEmbeddingVector a) ∈ _
    rw [← pt_eq_iff h', ← hTm, ← map_nsmul, ← embVNsmul]
    refine Subtype.ext (fib_ext hn'.1 (P_over _) (P_over _) ?_)
    rw [Hom.app_val, Category.assoc, hcm, ← Category.assoc, hv, hv']
    exact hT a z hz₁
  have hTu : ∀ t, Tm (fibreRealEquiv cr hl t) = m • fibreRealEquiv cr' hl' t := fun t =>
    ext_real rp (f := (Tm.restrictScalars ℝ) ∘ₗ (fibreRealEquiv cr hl).toLinearMap) (f' := m • (fibreRealEquiv cr' hl').toLinearMap)
      (fun a => sub_eq_zero.1 (hTa a)) t
  have hJ' : ∀ t, fibreRealEquiv cr' hl' (complexStructureAction (w z) t) = -(I • fibreRealEquiv cr' hl' t) := fun t => smul_cancel hm (by
    rw [← hTu]
    show Tm (LL _ (cr (complexStructureAction (w z) t))) = _
    rw [hJz, map_neg, map_smul]
    show -(I • Tm (fibreRealEquiv cr hl t)) = _
    rw [hTu, smul_neg, smul_comm])
  refine ⟨rt.toInfiniteLevelPoint hk, rt'.toInfiniteLevelPoint hk', uniformisationRelation_of_realPresentation (p := rt.toInfiniteLevelPoint hk) rp hJz, uniformisationRelation_of_realPresentation (p := rt'.toInfiniteLevelPoint hk') rp' hJ', Hom.id _, Hom.id _, hlv, hlv',
    fun y => ?_⟩
  obtain ⟨a, ha⟩ := cn.dens (δ • y)
  have h1 : twistedAdelicEmbedding c (x₀ * c.eG δ) (m • a) - m • y ∈ c.D.Λ := by
    have h2 := hLam _ ha
    rw [← smul_twistedAdelicEmbedding_mul x₀ δ a, ← smul_sub, inv_smul_smul, smul_sub] at h2
    rwa [embXNsmul]
  have e3 : rt.ν.η (δ • y) = rt.ν.η (twistedAdelicEmbedding c x₀ a) := by
    refine sub_eq_zero.1 ?_
    rw [← map_sub, rt.ν.ker, ← neg_sub]
    exact c.D.Λ.neg_mem ha
  have e4 : rt'.ν.η (m • y) = rt'.ν.η (twistedAdelicEmbedding c (x₀ * c.eG δ) (m • a)) := by
    refine sub_eq_zero.1 ?_
    rw [← map_sub, rt'.ν.ker, ← neg_sub]
    exact c.D.Λ.neg_mem h1
  show Hom.app φ' _ (Hom.app (Hom.id v.X) _ (rt.ν.η (δ • y))) = Hom.app (Hom.id v'.X) _ (rt'.ν.η (m • y))
  rw [app_id, app_id, e3, e4, rp.eta, rp'.eta, hTm, embVNsmul, map_nsmul, ← sub_eq_zero.1 (hTa a)]
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace DomainPointsClopen
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem dom_pre : PreconnectedSpace (IwahoriModel.HermitianDomain F) := by
  obtain ⟨h⟩ := IwahoriModel.NegativeRealPartHermitian.dom_cell F
  refine ⟨?_⟩
  have e := (isPreconnected_univ (α := Fin (2 * (Rank.r ^ 2 * Fintype.card (InfinitePlace F))) → ℝ)).image h.symm h.symm.continuous.continuousOn
  rwa [Set.image_univ, h.symm.surjective.range_eq] at e

theorem pts_open {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ Sp ℂ} {U : Set X} (hU : IsOpen U) :
    IsOpen {x : UniformisedCohomology.Pts f | x.pt ∈ U} := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨U, hU⟩, 1, Set.univ, isOpen_univ, ?_⟩
  ext x
  constructor
  · intro hx
    have h : ⊤ ≤ x.1 ⁻¹ᵁ (⟨U, hU⟩ : X.Opens) := by
      intro a _
      have : a = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      subst this
      exact hx
    exact ⟨_, trivial, h, rfl⟩
  · rintro ⟨c, -, h, -⟩
    exact h (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Sp ℂ).Opens) from trivial)

theorem exists_pt {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ Sp ℂ) [LocallyOfFiniteType f] {U : Set X} (hU : IsOpen U)
    (hn : U.Nonempty) : ∃ y : UniformisedCohomology.Pts f, y.pt ∈ U := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨c, hc1, hc2⟩ := nonempty_inter_closedPoints hn hU.isLocallyClosed
  let y : UniformisedCohomology.Pts f := ⟨pointOfClosedPoint f c hc2, pointOfClosedPoint_comp f c hc2⟩
  have hy : y.1 (IsLocalRing.closedPoint ℂ) = c := pointOfClosedPoint_apply f c hc2 _
  refine ⟨y, ?_⟩
  show y.1 (IsLocalRing.closedPoint ℂ) ∈ U
  rw [hy]; exact hc1

theorem pts_clopen {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ Sp ℂ} {U : Set X} (hU : IsClopen U) :
    IsClopen {x : UniformisedCohomology.Pts f | x.pt ∈ U} :=
  ⟨by
    have e := pts_open (f := f) hU.isClosed.isOpen_compl
    rw [← isOpen_compl_iff]; exact e, pts_open hU.isOpen⟩

theorem frame_one {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) : ∃ h : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct h ≠ 0 ∧
    UnitaryCusps.standardFrame (UnitaryCusps.SectionsAsForms.stdCoord Z) = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF (1 : Matrix UnitaryCusps.BlockIndex₅ UnitaryCusps.BlockIndex₅ F) Z) h := by
  obtain ⟨e, -, hd⟩ := UnitaryCusps.SectionsAsForms.splitFrame hZ
  have hw : ∀ w, IsUnit (UnitaryCusps.SectionsAsForms.lowBlock Z w).det := fun w =>
    isUnit_iff_ne_zero.2 ((Finset.prod_ne_zero_iff.1 hd) w (Finset.mem_univ _))
  refine ⟨fun w => (UnitaryCusps.SectionsAsForms.lowBlock Z w)⁻¹, Finset.prod_ne_zero_iff.2 fun w _ => ?_, funext fun w => ?_⟩
  · rw [Matrix.det_nonsing_inv]
    exact ((hw w).ringInverse).ne_zero
  · have e' : Z w = UnitaryCusps.standardFrame (UnitaryCusps.SectionsAsForms.stdCoord Z) w * UnitaryCusps.SectionsAsForms.lowBlock Z w := congrFun e w
    simp only [UnitaryCusps.changeFrame₂, UnitaryCusps.actF, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    conv_rhs => rw [e']
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hw w), Matrix.mul_one]
end DomainPointsClopen
end IwahoriModel.AdelicLattices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
open _root_.IwahoriModel.AdelicLattices.DomainPointsClopen in
theorem orb (vbu : UniformisationQuotientInputs) (uiff : UnIff) (uex : ComplexPointsUniformised) : Orb := by
  intro F _ _ _ c i S p U hunr hU hne
  obtain ⟨_, _, u, hu, -, -, -, hpt⟩ := vbu F c i S hunr
  obtain ⟨Z₀, x₀, hZ₀, hun⟩ := uex F c p hunr
  haveI := S.cl
  haveI := UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj S.π S.qp
  haveI : LocallyOfFiniteType S.f := by show LocallyOfFiniteType (S.c ≫ S.π); infer_instance
  obtain ⟨y, hy⟩ := exists_pt S.f hU.isOpen hne
  obtain ⟨ζ₁, s, rfl⟩ := hu.srj y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s
  have hc : Continuous fun ζ => u ζ (x : GUa F ⧸ Kof c i) := (hu.loc _).continuous
  have hA : IsClopen ((fun ζ => u ζ (x : GUa F ⧸ Kof c i)) ⁻¹' {y : UniformisedCohomology.Pts S.f | y.pt ∈ U}) :=
    (pts_clopen hU).preimage hc
  haveI := dom_pre (F := F)
  have huniv := hA.eq_univ ⟨ζ₁, hy⟩
  obtain ⟨-, hD, -⟩ := UnitaryCusps.SectionsAsForms.splitFrame hZ₀
  obtain ⟨h, hh, hf⟩ := frame_one hZ₀
  let ζ₀ : HermitianDomain F := ⟨UnitaryCusps.SectionsAsForms.stdCoord Z₀, hD⟩
  obtain ⟨hs, p', o, hlv, hun', hc'⟩ := hpt ζ₀ x
  refine ⟨c.eG.symm (x₀⁻¹ * x), p', o, (u ζ₀ x).1, ?_, hlv, hs, hc', ?_⟩
  · refine (uiff F c p p' Z₀ (UnitaryCusps.standardFrame ζ₀.1) x₀ x _ hZ₀ (NegativeFrameRationalAction.neg_std ζ₀) hun hun').2
      ⟨1, one_mem _, ⟨h, hh, hf⟩, ?_⟩
    simp [rationalToAdelicGL₂]
  · have e : ζ₀ ∈ (fun ζ => u ζ (x : GUa F ⧸ Kof c i)) ⁻¹' {y : UniformisedCohomology.Pts S.f | y.pt ∈ U} := huniv ▸ Set.mem_univ _
    exact e
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped Real
noncomputable section
namespace IwahoriModel
namespace Pres
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {o : IwahoriModel.SG.NaiveModuliObject i ℂ}
  {d : o.X.Lie} {ex : d.V →+ o.X.P ℂ} {x x' : GUa F} {K K' : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d.V} {q q' : ℚ}
theorem injective_archEmbedding : Function.Injective (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) := fun a b h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  funext j
  exact w.embedding.injective (congrFun (congrFun h w) j)
def kEmb (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d.V) : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ d.V := K.toAddMonoidHom.comp UnIff.archEmbeddingAddHom
theorem kEmb_apply (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : kEmb K y = K (archimedeanEmbeddingVector y) := rfl
theorem k_nsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : K (archimedeanEmbeddingVector (n • y)) = n • K (archimedeanEmbeddingVector y) := map_nsmul (kEmb K) n y
theorem k_add (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : K (archimedeanEmbeddingVector (y + y')) = K (archimedeanEmbeddingVector y) + K (archimedeanEmbeddingVector y') := map_add (kEmb K) y y'
theorem k_sub (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : K (archimedeanEmbeddingVector (y - y')) = K (archimedeanEmbeddingVector y) - K (archimedeanEmbeddingVector y') := map_sub (kEmb K) y y'
theorem k_inj (hP : Pres c o d ex x K q) {a b : UnitaryLift.EvenUnitaryIndex Rank.r → F} (h : K (archimedeanEmbeddingVector a) = K (archimedeanEmbeddingVector b)) : a = b :=
  injective_archEmbedding (hP.bij.1 h)
theorem div_nat {n : ℕ} (hn : 0 < n) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : n • ((n : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem cancel_nat {n : ℕ} (hn : 0 < n) {a b : UnitaryLift.EvenUnitaryIndex Rank.r → F} (h : n • a = n • b) : a = b := by
  have e : ∀ z : UnitaryLift.EvenUnitaryIndex Rank.r → F, (n : ℚ)⁻¹ • n • z = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [← e a, h, e]
theorem exLift (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    ∃ y₂, K (archimedeanEmbeddingVector y₂) = K' (archimedeanEmbeddingVector y) := by
  obtain ⟨n, hn, h⟩ := UnIff.torsion_exists_nsmul_mem_adelicPullbackLattice c x' y
  obtain ⟨y₁, h1⟩ := hP.onto _ ((hP'.ker _).2 h)
  refine ⟨(n : ℚ)⁻¹ • y₁, ?_⟩
  have e : n • K (archimedeanEmbeddingVector ((n : ℚ)⁻¹ • y₁)) = n • K' (archimedeanEmbeddingVector y) := by rw [← k_nsmul, div_nat hn, h1, k_nsmul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at e
  exact smul_right_injective _ hn' e
theorem vanish (hP : Pres c o d ex x K q) (φ : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F)) (h : ∀ y, ex (K (archimedeanEmbeddingVector (φ y))) = 0)
    (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : φ y = 0 := by
  have := UnitaryShimuraModels.PeriodMap₃.exp_zero hP.exp (v := K (archimedeanEmbeddingVector (φ y))) fun n hn => by
    have e : φ y = n • φ ((n : ℚ)⁻¹ • y) := by rw [← map_nsmul, div_nat hn]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [e, k_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    exact h _
  refine injective_archEmbedding (hP.bij.1 ?_)
  rw [this, show archimedeanEmbeddingVector (0 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = UnIff.archEmbeddingAddHom 0 from rfl, map_zero, map_zero]
theorem exG (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') :
    ∃ G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F, ∀ y, K (archimedeanEmbeddingVector (G *ᵥ y)) = K' (archimedeanEmbeddingVector y) := by
  choose g hg using exLift hP hP'
  have gadd : ∀ a b, g (a + b) = g a + g b := fun a b => k_inj hP (by rw [hg, k_add, k_add, hg, hg])
  let gA : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F) := AddMonoidHom.mk' g gadd
  have lin : ∀ (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F), ex (K (archimedeanEmbeddingVector (((c.eO b : 𝓞 F) : F) • y))) =
    UnitaryShimuraModels.orderActionOnPoints o.ι b (ex (K (archimedeanEmbeddingVector y))) := hP.lin
  have lin' : ∀ (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F), ex (K' (archimedeanEmbeddingVector (((c.eO b : 𝓞 F) : F) • y))) =
    UnitaryShimuraModels.orderActionOnPoints o.ι b (ex (K' (archimedeanEmbeddingVector y))) := hP'.lin
  have hO : ∀ (b : c.D.O) y, g (((c.eO b : 𝓞 F) : F) • y) = ((c.eO b : 𝓞 F) : F) • g y := fun b y => by
    let m : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F) := DistribSMul.toAddMonoidHom _ (((c.eO b : 𝓞 F) : F))
    have := vanish hP (gA.comp m - m.comp gA) (fun y => by
      change ex (K (archimedeanEmbeddingVector (g (((c.eO b : 𝓞 F) : F) • y) - ((c.eO b : 𝓞 F) : F) • g y))) = 0
      rw [k_sub, map_sub, hg, lin', lin, hg, sub_self]) y
    exact sub_eq_zero.1 this
  have hF : ∀ (a : F) y, g (a • y) = a • g y := fun a y => by
    obtain ⟨n, o', hn, ho⟩ := ComplexPointsUniformised.int_mult a
    have hs : ∀ (z : UnitaryLift.EvenUnitaryIndex Rank.r → F), n • a • z = ((c.eO (c.eO.symm o') : 𝓞 F) : F) • z := fun z => by
      rw [RingEquiv.apply_symm_apply, ← ho, smul_assoc]
    refine cancel_nat hn ?_
    rw [show n • g (a • y) = gA (n • a • y) by rw [map_nsmul]; rfl, hs, hs]
    exact hO _ y
  let gL : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →ₗ[F] (UnitaryLift.EvenUnitaryIndex Rank.r → F) := { toFun := g, map_add' := gadd, map_smul' := hF }
  exact ⟨LinearMap.toMatrix' gL, fun y => by rw [LinearMap.toMatrix'_mulVec]; exact hg y⟩
end Pres
namespace Pres
open _root_.UnitaryShimuraModels.Lvc
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {o : IwahoriModel.SG.NaiveModuliObject i ℂ}
  {d : o.X.Lie} {ex : d.V →+ o.X.P ℂ} {x x' : GUa F} {K K' : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d.V} {q q' : ℚ}
theorem traceForm_cast_eq_archRiemannForm (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : ((trS c y y' : ℚ) : ℝ) = UnIff.archRiemannForm c (archimedeanEmbeddingVector y) (archimedeanEmbeddingVector y') :=
  (UnIff.archRiemannForm_archEmbedding c y y').symm
theorem traceForm_rat_smul_smul (r r' : ℚ) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : trS c (r • y) (r' • y') = r * r' * trS c y y' := by
  have : ((trS c (r • y) (r' • y') : ℚ) : ℝ) = ((r * r' * trS c y y' : ℚ) : ℝ) := by
    rw [traceForm_cast_eq_archRiemannForm, UnIff.archEmbedding_rat_smul_real, UnIff.archEmbedding_rat_smul_real, map_smul, map_smul]
    push_cast
    rw [traceForm_cast_eq_archRiemannForm, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  exact_mod_cast this
theorem twistedAdelicEmbedding_nsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : twistedAdelicEmbedding c x (n • y) = n • twistedAdelicEmbedding c x y := map_nsmul (UnIff.thetaX c x) n y
theorem rat_zero {r : ℚ} (h : ∀ k : ℕ, 0 < k → ∃ z : ℤ, r / k = z) : r = 0 := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  simp only [Nat.cast_one, div_one] at hN
  subst hN
  obtain ⟨z, hz⟩ := h (N.natAbs + 1) (Nat.succ_pos _)
  have hk : ((N.natAbs + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have e : N = z * ((N.natAbs + 1 : ℕ) : ℤ) := by
    have : (N : ℚ) = ((z * ((N.natAbs + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_natCast]; exact (div_eq_iff hk).1 hz
    exact Int.cast_injective this
  have : N = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left z e.symm) (by rw [Int.abs_eq_natAbs]; omega)
  simp [this]
theorem pairStep (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') {G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F}
    (hG : ∀ y, K (archimedeanEmbeddingVector (G *ᵥ y)) = K' (archimedeanEmbeddingVector y)) {m : ℕ} (hm : 0 < m) {y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F}
    (h : m • twistedAdelicEmbedding c x' y ∈ c.D.Λ) (h' : m • twistedAdelicEmbedding c x' y' ∈ c.D.Λ) :
    ∃ z : ℤ, (m : ℚ) * (q * trS c (G *ᵥ y) (G *ᵥ y') - q' * trS c y y') = z := by
  have mem : ∀ {t : UnitaryLift.EvenUnitaryIndex Rank.r → F}, m • twistedAdelicEmbedding c x' t ∈ c.D.Λ → m • twistedAdelicEmbedding c x (G *ᵥ t) ∈ c.D.Λ := fun {t} ht => by
    rw [← twistedAdelicEmbedding_nsmul] at ht ⊢
    have e : m • (G *ᵥ t) = G *ᵥ (m • t) := (mulVec_smul G m t).symm
    rw [e]
    exact (hP.ker _).1 (by rw [hG]; exact (hP'.ker _).2 ht)
  have tor : ∀ {t : UnitaryLift.EvenUnitaryIndex Rank.r → F}, m • twistedAdelicEmbedding c x' t ∈ c.D.Λ → m • ex (K' (archimedeanEmbeddingVector t)) = 0 := fun {t} ht => by
    rw [← twistedAdelicEmbedding_nsmul] at ht
    rw [← map_nsmul, ← k_nsmul]; exact (hP'.ker _).2 ht
  have w1 := hP.weil m _ _ hm (mem h) (mem h')
  have w2 := hP'.weil m _ _ hm h h'
  rw [hG, hG] at w1
  have := (W.existsUnique_weilPairing_value o.u.pol_isInvertible hm (tor h) (tor h')).unique w1 w2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
  refine ⟨n, ?_⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : (((m * (q * trS c (G *ᵥ y) (G *ᵥ y')) : ℚ) : ℂ)) = ((m * (q' * trS c y y') : ℚ) : ℂ) + n := by
    apply mul_left_cancel₀ h2
    rw [hn]; ring
  have e' : (m * (q * trS c (G *ᵥ y) (G *ᵥ y')) : ℚ) = (m * (q' * trS c y y') : ℚ) + n := by exact_mod_cast e
  rw [mul_sub, e']; ring
theorem simStep (hP : Pres c o d ex x K q) (hP' : Pres c o d ex x' K' q') {G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F}
    (hG : ∀ y, K (archimedeanEmbeddingVector (G *ᵥ y)) = K' (archimedeanEmbeddingVector y)) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    q * trS c (G *ᵥ y) (G *ᵥ y') = q' * trS c y y' := by
  obtain ⟨n, hn, h⟩ := UnIff.torsion_exists_nsmul_mem_adelicPullbackLattice c x' y
  obtain ⟨n', hn', h'⟩ := UnIff.torsion_exists_nsmul_mem_adelicPullbackLattice c x' y'
  have hm := Nat.mul_pos hn hn'
  have key := rat_zero (r := ((n * n' : ℕ) : ℚ) * (q * trS c (G *ᵥ y) (G *ᵥ y') - q' * trS c y y')) fun k hk => by
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have sc : ∀ t : UnitaryLift.EvenUnitaryIndex Rank.r → F, (n * n' * k) • twistedAdelicEmbedding c x' ((k : ℚ)⁻¹ • t) = (n * n') • twistedAdelicEmbedding c x' t := fun t => by
      rw [mul_smul, ← twistedAdelicEmbedding_nsmul k, div_nat hk]
    obtain ⟨z, hz⟩ := pairStep hP hP' hG (Nat.mul_pos hm hk) (y := (k : ℚ)⁻¹ • y) (y' := (k : ℚ)⁻¹ • y')
      (by rw [sc, mul_comm n, mul_smul, ← twistedAdelicEmbedding_nsmul]; exact c.D.Λ.nsmul_mem h _)
      (by rw [sc, mul_smul, ← twistedAdelicEmbedding_nsmul]; exact c.D.Λ.nsmul_mem h' _)
    refine ⟨z, ?_⟩
    rw [← hz, mulVec_smul, mulVec_smul, traceForm_rat_smul_smul, traceForm_rat_smul_smul]
    push_cast
    field_simp
  have hn0 : ((n * n' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hn0)
theorem xi_ne : c.ξ ≠ 0 := fun h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := c.ξ_im w
  simp [h] at this
theorem form_zero {N : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F}
    (h : ∀ y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F, Algebra.trace ℚ F (c.ξ * (star y ⬝ᵥ (N *ᵥ y'))) = 0) : N = 0 := by
  ext a b
  by_contra hab
  have h1 := h (Pi.single a 1) (Pi.single b (c.ξ * N a b)⁻¹)
  have e : star (Pi.single a 1 : UnitaryLift.EvenUnitaryIndex Rank.r → F) ⬝ᵥ (N *ᵥ Pi.single b (c.ξ * N a b)⁻¹) = N a b * (c.ξ * N a b)⁻¹ := by
    have hs : star (Pi.single a 1 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = Pi.single a 1 := by
      funext j; by_cases hj : j = a
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    rw [hs, single_one_dotProduct]
    simp [mulVec, dotProduct, Pi.single_apply]
  have hN : N a b ≠ 0 := hab
  rw [e, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero xi_ne hN), ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap] at h1
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  simp at h1
  omega
theorem simMat {G : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hq : q ≠ 0)
    (h : ∀ y y', q * trS c (G *ᵥ y) (G *ᵥ y') = q' * trS c y y') :
    Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G = ((q' / q : ℚ) : F) • UnitaryLift.EvenFormMatrix Rank.r F := by
  have e0 : ∀ y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F, star (G *ᵥ y) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ (G *ᵥ y')) =
      star y ⬝ᵥ ((Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G) *ᵥ y') := fun y y' => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have key := form_zero (c := c) (N := q • (Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G) - q' • UnitaryLift.EvenFormMatrix Rank.r F) fun y y' => by
    have := h y y'
    simp only [trS, e0] at this
    rw [sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, mul_sub,
      mul_smul_comm, mul_smul_comm, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, this, sub_self]
  have hq' : (q : F) ≠ 0 := by exact_mod_cast hq
  have e1 : q • (Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G) = q' • UnitaryLift.EvenFormMatrix Rank.r F := sub_eq_zero.1 key
  calc _ = q⁻¹ • (q • (Gᴴ * UnitaryLift.EvenFormMatrix Rank.r F * G)) := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
    _ = _ := by
      rw [e1, smul_smul, show q⁻¹ * q' = q' / q by ring]; ext a b
      simp only [Matrix.smul_apply, Rat.smul_def, smul_eq_mul]
end Pres
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped Real
noncomputable section
namespace IwahoriModel
namespace Pres
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F}
theorem twistedAdelicEmbedding_sub (x : GUa F) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : twistedAdelicEmbedding c x (y - y') = twistedAdelicEmbedding c x y - twistedAdelicEmbedding c x y' :=
  map_sub (UnIff.thetaX c x) y y'
theorem dense1 (x : GUa F) (v : c.D.V) : ∃ y, v - twistedAdelicEmbedding c x y ∈ c.D.Λ := UnIff.exists_rational_sub_mem_lattice c x c.Λ_open v
theorem dense2 (x : GUa F) (v : c.D.V) {n : ℕ} (hn : 0 < n) : ∃ y, ∃ l ∈ c.D.Λ, v = twistedAdelicEmbedding c x y + n • l := by
  obtain ⟨y, h⟩ := dense1 (c := c) x ((n : ℚ)⁻¹ • v)
  refine ⟨n • y, _, h, ?_⟩
  rw [twistedAdelicEmbedding_nsmul, smul_sub, sub_eq_add_neg, add_comm (n • _), add_assoc, neg_add_cancel, _root_.add_zero,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem smul_nat (δ : c.D.G) (n : ℕ) (l : c.D.V) : δ • (n • l) = n • δ • l :=
  map_nsmul (DistribSMul.toAddMonoidHom c.D.V δ) n l
theorem lamPres (δ : c.D.G) (A B : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → c.D.V)
    (dn : ∀ (v : c.D.V) (n : ℕ), 0 < n → ∃ y, ∃ l ∈ c.D.Λ, v = A y + n • l)
    (h1 : ∀ y, δ • A y = B y) (h2 : ∀ y, A y ∈ c.D.Λ → B y ∈ c.D.Λ) {l : c.D.V} (hl : l ∈ c.D.Λ) : δ • l ∈ c.D.Λ := by
  obtain ⟨n, hn, hδ⟩ := c.D.G_commensurable δ
  obtain ⟨y, l', hl', e⟩ := dn l n hn
  have hA : A y ∈ c.D.Λ := by
    have : A y = l - n • l' := by rw [e]; abel
    rw [this]; exact c.D.Λ.sub_mem hl (c.D.Λ.nsmul_mem hl' _)
  rw [e, smul_add, h1, smul_nat]
  exact c.D.Λ.add_mem (h2 y hA) (hδ _ hl')
theorem keyAd (x x' a : GUa F) (v : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    (x'⁻¹ * a⁻¹ * x : GUa F).1.val *ᵥ ((x⁻¹ : GUa F).1.val *ᵥ (a.1.val *ᵥ v)) = (x'⁻¹ : GUa F).1.val *ᵥ v := by
  have g : (x'⁻¹ * a⁻¹ * x) * (x⁻¹ * a) = x'⁻¹ := by group
  have := congrArg (fun t : GUa F => t.1.val *ᵥ v) g
  simpa only [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec, Matrix.mul_assoc] using this
end Pres
theorem presCmp : PresCmp := by
  intro F _ _ _ c i o d ex x x' K K' q q' hP hP' hq
  obtain ⟨G, hG⟩ := Pres.exG hP hP'
  obtain ⟨G', hG'⟩ := Pres.exG hP' hP
  have e1 : ∀ y, G *ᵥ (G' *ᵥ y) = y := fun y => Pres.k_inj hP (by rw [hG, hG'])
  have m1 : G * G' = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_one, ← mulVec_mulVec, e1]; rfl
  obtain ⟨γ, hγv⟩ : ∃ γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F, γ.val = G := ⟨⟨G, G', m1, mul_eq_one_comm.1 m1⟩, rfl⟩
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hq.ne'
  have hS := Pres.simMat hq0 (Pres.simStep hP hP' hG)
  have hγ : γ ∈ GUq F := ⟨q' / q, by
    rw [show q' / q = q * q' / (q * q) by field_simp]; exact div_pos hq (mul_self_pos.2 hq0), by rw [hγv]; exact hS⟩
  obtain ⟨a, ha⟩ : ∃ a : GUa F, a.1 = rationalToAdelicGL₂ γ := ⟨⟨_, NegativeFrameRationalAction.rat_mem ⟨γ, hγ⟩⟩, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, c.eG δ = x'⁻¹ * a⁻¹ * x := c.eG.surjective _
  have key : ∀ y, δ • twistedAdelicEmbedding c x (G *ᵥ y) = twistedAdelicEmbedding c x' y := fun y => by
    apply c.eV.injective
    rw [c.groupEquiv_smul, hδ]
    simp only [twistedAdelicEmbedding, AddEquiv.apply_symm_apply]
    have r : rationalToAdelicVector (G *ᵥ y) = a.1.val *ᵥ rationalToAdelicVector y := by rw [ha, ComplexPointsUniformised.rat_mulVec, hγv]
    rw [r]; exact Pres.keyAd x x' a _
  have key' : ∀ y, δ⁻¹ • twistedAdelicEmbedding c x' y = twistedAdelicEmbedding c x (G *ᵥ y) := fun y => by rw [← key, inv_smul_smul]
  have memI : ∀ y, twistedAdelicEmbedding c x (G *ᵥ y) ∈ c.D.Λ ↔ twistedAdelicEmbedding c x' y ∈ c.D.Λ := fun y => by
    rw [← hP.ker, hG, hP'.ker]
  have l1 : ∀ l ∈ c.D.Λ, δ • l ∈ c.D.Λ := fun l hl => Pres.lamPres δ (fun y => twistedAdelicEmbedding c x (G *ᵥ y)) (twistedAdelicEmbedding c x')
    (fun v n hn => by
      obtain ⟨y, l', hl', e⟩ := Pres.dense2 (c := c) x v hn
      exact ⟨G' *ᵥ y, l', hl', by rw [e1]; exact e⟩) key (fun y => (memI y).1) hl
  have l2 : ∀ l ∈ c.D.Λ, δ⁻¹ • l ∈ c.D.Λ := fun l hl => Pres.lamPres δ⁻¹ (twistedAdelicEmbedding c x') (fun y => twistedAdelicEmbedding c x (G *ᵥ y))
    (fun v n hn => Pres.dense2 (c := c) x' v hn) key' (fun y => (memI y).2) hl
  have pres : ∀ v, δ • v ∈ c.D.Λ ↔ v ∈ c.D.Λ := fun v =>
    ⟨fun h => by simpa using l2 _ h, l1 v⟩
  have lev : ∀ v, (∀ y₂ y, twistedAdelicEmbedding c x y₂ - v ∈ c.D.Λ → twistedAdelicEmbedding c x' y - v ∈ c.D.Λ →
      (ex (K (archimedeanEmbeddingVector y₂))).1 = (ex (K' (archimedeanEmbeddingVector y))).1) → δ • v - v ∈ c.D.Λ := fun v hv => by
    obtain ⟨y, hy⟩ := Pres.dense1 (c := c) x' v
    obtain ⟨y₂, hy₂⟩ := Pres.dense1 (c := c) x v
    have neg : ∀ {a b : c.D.V}, a - b ∈ c.D.Λ → b - a ∈ c.D.Λ := fun {a b} h => by
      rw [← neg_sub]; exact c.D.Λ.neg_mem h
    have ha := hv y₂ y (neg hy₂) (neg hy)
    have hz : ex (K (archimedeanEmbeddingVector (y₂ - G *ᵥ y))) = 0 := by
      rw [Pres.k_sub, map_sub, hG, Subtype.ext ha, sub_self]
    have m := (hP.ker _).1 hz
    rw [Pres.twistedAdelicEmbedding_sub] at m
    have b : v - twistedAdelicEmbedding c x (G *ᵥ y) ∈ c.D.Λ := by
      have := c.D.Λ.add_mem hy₂ m
      rwa [sub_add_sub_cancel] at this
    have b2 := l1 _ b
    rw [smul_sub, key] at b2
    have := c.D.Λ.sub_mem b2 hy
    rwa [sub_sub_sub_cancel_right] at this
  refine ⟨γ, hγ, δ, ⟨pres, fun j => lev _ fun y₂ y h h' => (hP.P j y₂ h).trans (hP'.P j y h').symm,
    fun s => lev _ fun y₂ y h h' => (hP.Q s y₂ h).trans (hP'.Q s y h').symm⟩, ?_, fun u => ?_⟩
  · have g : a * x' * (x'⁻¹ * a⁻¹ * x) = x := by group
    rw [hδ, ← ha]
    exact (congrArg Subtype.val g).symm
  · have : K ∘ₗ (ComplexPointsUniformised.gR γ).toLinearMap = K' := LinearMap.ext_on UnIff.span_range_archEmbedding_eq_top (by
      rintro _ ⟨y, rfl⟩
      show K (ComplexPointsUniformised.gR γ (archimedeanEmbeddingVector y)) = _
      rw [ComplexPointsUniformised.realAction_archEmbedding, hγv]; exact hG y)
    exact LinearMap.congr_fun this u
namespace Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Un
theorem sq_add {A : Type} [AddCommGroup A] (f g : A →+ ℝ) (h : ∀ v, f v ^ 2 = g v ^ 2) : f = g ∨ f = -g := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ g a := by
    by_contra hh; exact h1 (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  obtain ⟨b, hb⟩ : ∃ b, f b ≠ -g b := by
    by_contra hh; exact h2 (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  have ea : f a = -g a := by
    have : (f a - g a) * (f a + g a) = 0 := by linear_combination h a
    rcases mul_eq_zero.1 this with e | e
    · exact absurd (sub_eq_zero.1 e) ha
    · linarith
  have eb : f b = g b := by
    have : (f b - g b) * (f b + g b) = 0 := by linear_combination h b
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · exact absurd (by linarith) hb
  have a0 : f a ≠ 0 := fun e => ha (by linarith)
  have b0 : f b ≠ 0 := fun e => hb (by linarith)
  have := h (a + b)
  rw [map_add, map_add] at this
  have e : 4 * (f a * f b) = 0 := by
    rw [show g a = -f a by linarith, show g b = f b by linarith] at this
    linear_combination this
  exact mul_ne_zero a0 b0 (by linarith)
theorem sq_bil {A : Type} [AddCommGroup A] (B T : A →+ A →+ ℝ) (h : ∀ a b, B a b ^ 2 = T a b ^ 2) : B = T ∨ B = -T := by
  by_cases hBT : B = T
  · exact Or.inl hBT
  right
  obtain ⟨a₁, ha⟩ : ∃ a, B a ≠ T a := by
    by_contra hh; exact hBT (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  have e₁ : B a₁ = -T a₁ := (sq_add _ _ (h a₁)).resolve_left ha
  obtain ⟨b₁, hb⟩ : ∃ b, B a₁ b ≠ T a₁ b := by
    by_contra hh; exact ha (AddMonoidHom.ext fun a => not_not.1 fun e => hh ⟨a, e⟩)
  have t0 : T a₁ b₁ ≠ 0 := fun e => hb (by rw [e₁]; simp [e])
  have fl : ∀ a, B a b₁ = -T a b₁ := by
    have := sq_add (B.flip b₁) (T.flip b₁) fun a => h a b₁
    rcases this with e | e
    · exact absurd (by simpa using DFunLike.congr_fun e a₁) hb
    · exact fun a => by simpa using DFunLike.congr_fun e a
  have nz : ∀ a, T a b₁ ≠ 0 → B a = -T a := fun a ha => (sq_add _ _ (h a)).resolve_left fun e => ha (by
    have e1 := fl a
    rw [e] at e1
    linarith)
  refine AddMonoidHom.ext fun a => ?_
  by_cases h0 : T a b₁ = 0
  · have := nz (a + a₁) (by simpa [h0] using t0)
    rw [map_add, map_add, e₁, neg_add] at this
    exact add_right_cancel this
  · exact nz a h0
theorem sq_form {H A : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup A] (e : A → H)
    (he : ∀ a b, e (a + b) = e a + e b)
    (hs : Submodule.span ℝ (Set.range e) = ⊤) (B T : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (h : ∀ a b, B (e a) (e b) ^ 2 = T (e a) (e b) ^ 2) : B = T ∨ B = -T := by
  let eA : A →+ H := AddMonoidHom.mk' e he
  let ad : (H →ₗ[ℝ] H →ₗ[ℝ] ℝ) → (A →+ A →+ ℝ) := fun C =>
    AddMonoidHom.mk' (fun a => (C (e a)).toAddMonoidHom.comp eA) fun a b => by ext t; simp [he]
  have ext2 : ∀ C D : H →ₗ[ℝ] H →ₗ[ℝ] ℝ, ad C = ad D → C = D := fun C D hCD =>
    LinearMap.ext_on hs (by
      rintro _ ⟨a, rfl⟩
      exact LinearMap.ext_on hs (by
        rintro _ ⟨b, rfl⟩
        exact DFunLike.congr_fun (DFunLike.congr_fun hCD a) b))
  rcases sq_bil (ad B) (ad T) h with e1 | e1
  · exact Or.inl (ext2 _ _ e1)
  · exact Or.inr (ext2 _ _ (by rw [e1]; ext a b; simp [ad]))
theorem sq_emb {F : Type} [Field F] [NumberField F] [IsCMField F]
    (B T : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] ℝ)
    (h : ∀ a b : UnitaryLift.EvenUnitaryIndex Rank.r → F, B (archimedeanEmbeddingVector a) (archimedeanEmbeddingVector b) ^ 2 = T (archimedeanEmbeddingVector a) (archimedeanEmbeddingVector b) ^ 2) : B = T ∨ B = -T :=
  sq_form archimedeanEmbeddingVector UnIff.archEmbedding_add UnIff.span_range_archEmbedding_eq_top B T h
theorem nat_eq {a b : ℕ} (h : ∀ m, 0 < m → (m ∣ a ↔ m ∣ b)) : a = b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have := (h (b + 1) (Nat.succ_pos _)).1 (dvd_zero _)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact hb.symm
    · have := Nat.le_of_dvd hb this; omega
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := (h (a + 1) (Nat.succ_pos _)).2 (dvd_zero _)
    have := Nat.le_of_dvd ha this; omega
  exact Nat.dvd_antisymm ((h a ha).1 dvd_rfl) ((h b hb).2 dvd_rfl)
theorem int_sq {M : ℚ} {N : ℤ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : ∀ m : ℕ, 0 < m → (((M / m : ℚ) : RatModInt) = 0 ↔ Complex.exp (2 * π * I * ((s * (N / m) : ℝ) : ℂ)) = 1)) :
    (N : ℝ) ^ 2 = (M : ℝ) ^ 2 := by
  have ee : ∀ m : ℕ, 0 < m → (Complex.exp (2 * π * I * ((s * (N / m) : ℝ) : ℂ)) = 1 ↔ (m : ℤ) ∣ N) := fun m hm => by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      have e1 : ((s * (N / m) : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2; rw [hn]; ring
      have e2 : s * (N / m) = n := by exact_mod_cast e1
      have e3 : (N : ℝ) = (s * n) * m := by
        rcases hs with rfl | rfl <;> field_simp at e2 ⊢ <;> linarith
      rcases hs with rfl | rfl
      · exact ⟨n, by rw [one_mul] at e3; rw [mul_comm]; exact_mod_cast e3⟩
      · exact ⟨-n, by
          have : (N : ℝ) = m * (-n : ℤ) := by rw [e3]; push_cast; ring
          exact_mod_cast this⟩
    · rintro ⟨k, rfl⟩
      refine ⟨(if s = 1 then k else -k), ?_⟩
      rcases hs with rfl | rfl
      · simp; field_simp
      · have : ((-1 : ℝ) = 1) = False := by norm_num
        simp [this]; field_simp
  have dz : ∀ m : ℕ, 0 < m → (((M / m : ℚ) : RatModInt) = 0 ↔ ∃ n : ℤ, M = n * m) := fun m hm => by
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have := hn.symm
      rw [div_eq_iff hm'] at this
      simpa using this
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hn]; field_simp; simp
  obtain ⟨M', rfl⟩ : ∃ M' : ℤ, M = M' := by
    obtain ⟨n, hn⟩ := (dz 1 one_pos).1 ((h 1 one_pos).2 ((ee 1 one_pos).2 (by simp)))
    exact ⟨n, by simpa using hn⟩
  have dv : ∀ m : ℕ, 0 < m → (m ∣ M'.natAbs ↔ m ∣ N.natAbs) := fun m hm => by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, ← ee m hm, ← h m hm, dz m hm]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
    · rintro ⟨k, hk⟩
      have : (M' : ℚ) = ((k * m : ℤ) : ℚ) := by rw [← Int.cast_natCast m, ← Int.cast_mul] at hk; exact hk
      exact ⟨k, by rw [mul_comm]; exact_mod_cast this⟩
  have e := nat_eq dv
  have : M' ^ 2 = N ^ 2 := by rw [← Int.natAbs_sq M', ← Int.natAbs_sq N, e]
  have : (M' : ℝ) ^ 2 = (N : ℝ) ^ 2 := by exact_mod_cast this
  simpa using this.symm
end Pres
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix Complex CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped Real
noncomputable section
namespace IwahoriModel
namespace Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Un
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {x : GUa F}
  {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
  {jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
theorem archEmbedding_nsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanEmbeddingVector (n • y) = (n : ℝ) • archimedeanEmbeddingVector y := by
  rw [Nat.cast_smul_eq_nsmul]; exact map_nsmul UnIff.archEmbeddingAddHom n y
theorem j_nat (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : jR (archimedeanEmbeddingVector (n • y)) = n • jR (archimedeanEmbeddingVector y) := by
  rw [archEmbedding_nsmul, map_smul, Nat.cast_smul_eq_nsmul]
theorem latSq (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e)
    (eta : ∀ y, p.μ.η (twistedAdelicEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector y))) {s : ℝ} (hs : s = 1 ∨ s = -1) {E}
    (rf : UnitarySimilitudeShimura.RForm Γ E) {q₀ : ℚ} {u : RatModInt ≃+ RatModInt}
    (hu : ∀ y y', c.D.ψ (twistedAdelicEmbedding c x y) (twistedAdelicEmbedding c x y') = u (((q₀ * trS c y y' : ℚ) : ℚ) : RatModInt))
    {ζ : Multiplicative RatModInt →* ℂˣ} (hζ : Function.Injective ζ)
    (hz : ∀ (a a' : c.D.V) (z z' : Fin c.D.g → ℂ), p.μ.η a = pt h z → p.μ.η a' = pt h z' →
      ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (Multiplicative.ofAdd (c.D.ψ (n • a) a')) : ℂ) = Complex.exp (2 * Real.pi * I * (s * (n * E z z') : ℝ)))
    {a b : UnitaryLift.EvenUnitaryIndex Rank.r → F} (ha : jR (archimedeanEmbeddingVector a) ∈ Γ) (hb : jR (archimedeanEmbeddingVector b) ∈ Γ) :
    E (jR (archimedeanEmbeddingVector a)) (jR (archimedeanEmbeddingVector b)) ^ 2 = ((q₀ * trS c a b : ℚ) : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := rf.1.int _ ha _ hb
  rw [hN]
  refine int_sq hs fun m hm => ?_
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have ja : ∀ t : UnitaryLift.EvenUnitaryIndex Rank.r → F, m • jR (archimedeanEmbeddingVector ((m : ℚ)⁻¹ • t)) = jR (archimedeanEmbeddingVector t) := fun t => by
    rw [← j_nat, div_nat hm]
  have w := hz _ _ _ _ (eta ((m : ℚ)⁻¹ • a)) (eta ((m : ℚ)⁻¹ • b)) m hm (by rwa [ja]) (by rwa [ja])
  have e1 : c.D.ψ (m • twistedAdelicEmbedding c x ((m : ℚ)⁻¹ • a)) (twistedAdelicEmbedding c x ((m : ℚ)⁻¹ • b)) =
      u (((q₀ * trS c a b / m : ℚ) : ℚ) : RatModInt) := by
    rw [← twistedAdelicEmbedding_nsmul, div_nat hm, hu]
    have := traceForm_rat_smul_smul (c := c) 1 (m : ℚ)⁻¹ a b
    rw [one_smul] at this
    rw [this]; congr 2; field_simp
  have e2 : (m : ℝ) * E (jR (archimedeanEmbeddingVector ((m : ℚ)⁻¹ • a))) (jR (archimedeanEmbeddingVector ((m : ℚ)⁻¹ • b))) = (N : ℝ) / m := by
    have e0 : ∀ A B : Fin c.D.g → ℂ, E (m • A) (m • B) = (m : ℝ) * m * E A B := fun A B => by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]; ring
    rw [← ja a, ← ja b, e0] at hN
    rw [eq_div_iff hmR, ← hN]; ring
  rw [e1, e2] at w
  have eq1 : ∀ r : RatModInt, (ζ (Multiplicative.ofAdd (u r)) : ℂ) = 1 ↔ r = 0 := fun r => by
    rw [Units.val_eq_one, ← map_one ζ, hζ.eq_iff, ofAdd_eq_one, u.map_eq_zero_iff]
  rw [← eq1, w]
theorem formEq (hZ' : UnitaryCusps.IsNeg Z) (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e)
    (hJ : ∀ v, jR (fun w => FrameComplexStructure₂ Z w *ᵥ v w) = -(I • jR v))
    (mem : ∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ twistedAdelicEmbedding c x y ∈ c.D.Λ)
    (eta : ∀ y, p.μ.η (twistedAdelicEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector y))) {s : ℝ} (hs : s = 1 ∨ s = -1) {E}
    (rf : UnitarySimilitudeShimura.RForm Γ E) (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E) :
    ∃ q₀ : ℚ, 0 < q₀ ∧ ∀ y y', E (jR (archimedeanEmbeddingVector y)) (jR (archimedeanEmbeddingVector y')) = ((q₀ * trS c y y' : ℚ) : ℝ) := by
  obtain ⟨ζ, hζ, hz⟩ := ComplexPointsUniformised.exists_weilPairing_eq_exp_riemannForm c p h pe
  obtain ⟨q₀, u, hq, hu⟩ := UnIff.form_split c x
  obtain ⟨B, hB⟩ : ∃ B : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] ℝ,
    ∀ a b, B a b = E (jR a) (jR b) := ⟨E.compl₁₂ jR.toLinearMap jR.toLinearMap, fun _ _ => rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] ℝ,
    ∀ a b, T a b = q₀ * UnIff.archRiemannForm c a b := ⟨(q₀ : ℝ) • UnIff.archRiemannForm c, fun _ _ => rfl⟩
  have hT : ∀ y y', T (archimedeanEmbeddingVector y) (archimedeanEmbeddingVector y') = ((q₀ * trS c y y' : ℚ) : ℝ) := fun y y' => by
    rw [hT', ← traceForm_cast_eq_archRiemannForm]; push_cast; ring
  have sq : ∀ a b : UnitaryLift.EvenUnitaryIndex Rank.r → F, B (archimedeanEmbeddingVector a) (archimedeanEmbeddingVector b) ^ 2 = T (archimedeanEmbeddingVector a) (archimedeanEmbeddingVector b) ^ 2 := fun a b => by
    obtain ⟨n, hn, ha⟩ := UnIff.torsion_exists_nsmul_mem_adelicPullbackLattice c x a
    obtain ⟨n', hn', hb⟩ := UnIff.torsion_exists_nsmul_mem_adelicPullbackLattice c x b
    have := latSq h eta hs rf (u := u) hu hζ hz ((mem _).2 ha) ((mem _).2 hb)
    rw [← hT, ← hB, archEmbedding_nsmul, archEmbedding_nsmul] at this
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_pow] at this
    have h0 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')
    have h1 : (n' : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn'.ne')
    exact mul_left_cancel₀ h0 (mul_left_cancel₀ h1 this)
  have fin : B = T := by
    refine (sq_emb B T sq).resolve_right fun e1 => ?_
    have hY : (fun _ _ => 1 : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≠ 0 := by
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      intro h0
      exact one_ne_zero (congrFun (congrFun h0 w) (Sum.inl ⟨0, Rank.pos⟩))
    have pos := UnIff.archRiemannForm_neg_complexStructure_pos hZ' c hY
    have pos2 := rf.2 _ ((map_ne_zero_iff _ jR.injective).2 hY)
    have e3 : I • jR (fun _ _ => 1) = jR (-(UnIff.frameComplexStructure Z (fun _ _ => 1))) := by
      rw [map_neg]; exact (neg_eq_iff_eq_neg.2 (hJ _)).symm
    rw [e3, ← hB, e1, LinearMap.neg_apply, LinearMap.neg_apply, hT'] at pos2
    have : (0 : ℝ) < q₀ := by exact_mod_cast hq
    have := mul_pos this pos
    linarith
  exact ⟨q₀, hq, fun y y' => by rw [← hB, fin, hT]⟩
end Pres
namespace Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.PeriodMap₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D} {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC}
  {o : IwahoriModel.SG.NaiveModuliObject i ℂ} {θ : Hom p.X o.X} {x : GUa F} {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
  {jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)} {d : o.X.Lie} {ex : d.V →+ o.X.P ℂ}
  {K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d.V}
theorem twistedAdelicEmbedding_order_smul (x : GUa F) (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    twistedAdelicEmbedding c x (((c.eO b : 𝓞 F) : F) • y) = b • twistedAdelicEmbedding c x y := by
  apply c.eV.injective
  rw [c.eV_lin]
  simp only [twistedAdelicEmbedding, AddEquiv.apply_symm_apply, UnIff.adelicEmbedding_smul, mulVec_smul]
theorem weilField (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e) (mem : ∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ twistedAdelicEmbedding c x y ∈ c.D.Λ)
    (hη : ∀ y, p.μ.η (twistedAdelicEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector y))) {s : ℝ} {t₀ : ℚ} (ht₀ : (t₀ : ℝ) = s) {E}
    (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E) {q₀ : ℚ}
    (hEq : ∀ y y', E (jR (archimedeanEmbeddingVector y)) (jR (archimedeanEmbeddingVector y')) = ((q₀ * trS c y y' : ℚ) : ℝ))
    (h3 : LocallyIsomorphicOnBase p.X (pb (Hom.m θ) o.u.pol) (tp p.L i.t))
    (hK : ∀ y, ex (K (archimedeanEmbeddingVector y)) = Hom.app θ _ (p.μ.η (twistedAdelicEmbedding c x y))) (m : ℕ) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) (hm : 0 < m)
    (hy : m • twistedAdelicEmbedding c x y ∈ c.D.Λ) (hy' : m • twistedAdelicEmbedding c x y' ∈ c.D.Λ) :
    UnitaryShimuraModels.Lvc.W o.X o.u.pol m (ex (K (archimedeanEmbeddingVector y))) (ex (K (archimedeanEmbeddingVector y')))
      (Complex.exp (2 * π * I * ((m * (t₀ * i.t * q₀ * trS c y y') : ℚ) : ℂ))) := by
  have ht : 0 < i.t := by have := i.ht; omega
  have mm : ∀ {y : UnitaryLift.EvenUnitaryIndex Rank.r → F}, m • twistedAdelicEmbedding c x y ∈ c.D.Λ → jR (archimedeanEmbeddingVector (m • y)) ∈ Γ := fun {y} e0 =>
    (mem _).2 (by rw [twistedAdelicEmbedding_nsmul]; exact e0)
  have W0 := weilPairing_tensorPower₂ h p.inv pe hm ht (mm hy) (mm hy')
  have e1 : ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, pt h ((m : ℂ)⁻¹ • jR (archimedeanEmbeddingVector (m • y))) = p.μ.η (twistedAdelicEmbedding c x y) := fun y => by
    rw [j_nat, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul, hη]
  rw [e1, e1] at W0
  have tor : ∀ {y : UnitaryLift.EvenUnitaryIndex Rank.r → F}, m • twistedAdelicEmbedding c x y ∈ c.D.Λ → m • p.μ.η (twistedAdelicEmbedding c x y) = 0 := fun e0 => by
    rw [← map_nsmul]; exact (p.μ.ker _).2 e0
  have W1 := W_tr θ (invertible_tensorPower p.inv _) o.u.pol_isInvertible h3 hm (tor hy) (tor hy') W0
  have e2 : s * (i.t * E (jR (archimedeanEmbeddingVector (m • y))) (jR (archimedeanEmbeddingVector (m • y')))) / m =
      ((m * (t₀ * i.t * q₀ * trS c y y') : ℚ) : ℝ) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have a1 : ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, m • y = (m : ℚ) • y := fun y => (Nat.cast_smul_eq_nsmul ℚ m y).symm
    rw [hEq, a1, a1, traceForm_rat_smul_smul, ← ht₀]
    push_cast
    field_simp
  rw [e2, Complex.ofReal_ratCast] at W1
  rw [hK, hK]
  exact W1
set_option maxHeartbeats 1000000 in
theorem differential_bijective_and_exp_eq {dp : p.X.Lie} {ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)} {Dt : dp.V →ₗ[ℂ] d.V} (h1 : IsIso (Hom.m θ))
    (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e) (l : IsLieDifferentialOfUniformization dp Γ e ℓ) (hD : Lie.IsDifferentialOf dp d θ Dt) (hE : IsExp o.X d ex) :
    Function.Bijective Dt ∧ ∀ v, ex (Dt v) = Hom.app θ _ (pt h (ℓ v)) := by
  have hexp : IsExp p.X dp ((pt h).comp ℓ.toLinearMap.toAddMonoidHom) := ⟨Γ, e, ℓ, h, l, fun v => pt_val h _⟩
  have hT : ∀ v, ex (Dt v) = Hom.app θ _ (pt h (ℓ v)) := exp_app hexp hE hD
  have hinj : Function.Injective Dt := (injective_iff_map_eq_zero Dt).2 fun v hv => exp_zero hexp fun n hn =>
    app_inj θ h1 (by
      have := hT ((n : ℂ)⁻¹ • v)
      rw [map_smul, hv, smul_zero, map_zero] at this
      exact this.symm)
  refine ⟨⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩, hT⟩
  obtain ⟨_, _, ℓ', _⟩ := hE
  rw [ℓ.finrank_eq, ℓ'.finrank_eq]
end Pres
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.PeriodMap₃ in
set_option maxHeartbeats 1000000 in
theorem fibrePresentation_of_uniformisation (un0 : DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : IwahoriModel.SG.Entry) : UniformisedPointPresentation := by
  obtain ⟨s, hs, un1, -⟩ := un
  obtain ⟨t₀, ht₀, ht₁⟩ : ∃ t : ℚ, (t : ℝ) = s ∧ t ≠ 0 := by
    rcases hs with rfl | rfl
    · exact ⟨1, by simp, one_ne_zero⟩
    · exact ⟨-1, by simp, by simp⟩
  refine ⟨t₀, ht₁, ?_⟩
  intro F _ _ _ c i p o θ Z x Γ e jR dp ℓ d Dt ex hZ hv h hJ mem all heta l hD hE
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  obtain ⟨⟨hinj, hsurj⟩, hT⟩ := Pres.differential_bijective_and_exp_eq h1 h l hD hE
  have hη : ∀ y, p.μ.η (twistedAdelicEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector y)) := fun y => Subtype.ext ((heta y).trans (pt_val h _).symm)
  obtain ⟨K, hKd⟩ : ∃ K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d.V, ∀ u, K u = Dt (ℓ.symm (jR u)) :=
    ⟨(Dt.restrictScalars ℝ) ∘ₗ (ℓ.symm.toLinearMap.restrictScalars ℝ) ∘ₗ jR.toLinearMap, fun _ => rfl⟩
  have hK : ∀ y, ex (K (archimedeanEmbeddingVector y)) = Hom.app θ _ (p.μ.η (twistedAdelicEmbedding c x y)) := fun y => by
    rw [hKd, hT, hη, ℓ.apply_symm_apply]
  have hker : ∀ y, ex (K (archimedeanEmbeddingVector y)) = 0 ↔ twistedAdelicEmbedding c x y ∈ c.D.Λ := fun y => by
    rw [hK]
    exact ⟨fun e0 => (p.μ.ker _).1 (app_inj θ h1 e0), fun e0 => by rw [(p.μ.ker _).2 e0, map_zero]⟩
  have hpt : ∀ {y} {v : c.D.V}, twistedAdelicEmbedding c x y - v ∈ c.D.Λ → p.μ.η (twistedAdelicEmbedding c x y) = p.μ.η v := fun {y v} e0 =>
    sub_eq_zero.1 (by rw [← map_sub]; exact (p.μ.ker _).2 e0)
  have sp : spm (algebraMap ℂ ℂ) = 𝟙 (Sp ℂ) := id_comp_id_eq_specMap_algebraMap.symm.trans (Category.id_comp _)
  obtain ⟨E, rf, pe⟩ := ComplexPointsUniformised.exists_riemannForm_pairing c p h un0 hs un1 ent
  obtain ⟨q₀, hq, hEq⟩ := Pres.formEq hZ h hJ mem hη hs rf pe
  have ht : 0 < i.t := by have := i.ht; omega
  refine ⟨K, t₀ * i.t * q₀, ?_, ⟨hE, ⟨fun a b e0 => ?_, fun v => ?_⟩, hker, fun v hv => ?_, fun b y => ?_, fun j y e0 => ?_,
    fun s y e0 => ?_, fun m y y' hm hy hy' => ?_⟩, hKd⟩
  · rw [show t₀ * i.t * q₀ * t₀ = t₀ * t₀ * (i.t * q₀) by ring]
    exact mul_pos (mul_self_pos.2 ht₁) (mul_pos (by exact_mod_cast ht) hq)
  · rw [hKd, hKd] at e0
    exact jR.injective (ℓ.symm.injective (hinj e0))
  · obtain ⟨w, rfl⟩ := hsurj v
    exact ⟨jR.symm (ℓ w), by rw [hKd]; simp⟩
  · obtain ⟨w, rfl⟩ := hsurj v
    rw [hT] at hv
    obtain ⟨y, hy⟩ := all _ ((pt_zero h).1 (app_inj θ h1 hv))
    exact ⟨y, by rw [hKd, hy, ℓ.symm_apply_apply]⟩
  · show ex (K (archimedeanEmbeddingVector (((c.eO b : 𝓞 F) : F) • y))) = _
    rw [hK, hK, Pres.twistedAdelicEmbedding_order_smul, p.μ.lin, orderActionOnPoints, orderActionOnPoints, ← Hom.comp_app, ← Hom.comp_app, h2 b]
  · rw [hK, Hom.app_val, hpt e0, h4 j, sp, Category.id_comp]
  · rw [hK, Hom.app_val, hpt e0, h5 s, sp, Category.id_comp]
  · exact Pres.weilField h mem hη ht₀ pe hEq h3 hK m y y' hm hy hy'
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS in
theorem presOf_of (un0 : DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : IwahoriModel.SG.Entry) : PresOf := by
  obtain ⟨s, hs, H⟩ := fibrePresentation_of_uniformisation un0 un ent
  refine ⟨s, hs, ?_⟩
  intro F _ _ _ c i p o Z x d ex hZ hU hv hE
  obtain ⟨Γ, e, jR, h, hJ, mem, all, heta⟩ := hU
  obtain ⟨θ, hθ⟩ := hv
  obtain ⟨dp, -, -, -⟩ := p.kott
  obtain ⟨ℓ, l⟩ := un0.1 _ p.X dp Γ e h
  obtain ⟨Dt, hD, -⟩ := lieD_holds ℂ _ _ p.X o.X dp d θ
  obtain ⟨K, q, h0, hP, hK⟩ := H F c i p o θ Z x Γ e jR dp ℓ d Dt ex hZ hθ h hJ mem all heta l hD hE
  refine ⟨K, q, h0, hP, fun u => ?_⟩
  rw [hK, hK, hJ, map_neg, map_neg, map_smul, map_smul]
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
theorem fibrePresentation_holds : UniformisedPointPresentation := fibrePresentation_of_uniformisation UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un SG.Done.entry
theorem presOf : PresOf := presOf_of UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un SG.Done.entry
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel.SG
namespace LatticeDenominatorBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem bound (c : IwahoriModel.UnitaryPELSetting F) (x : IwahoriModel.GUa F) (Λ : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex Rank.r → F))
    (hΛ : (Λ : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F)) = IwahoriModel.rationalLatticeSet c x)
    (hdn : ∀ y ∈ c.D.Λ, ∀ N : ℕ, 0 < N → ∃ v ∈ Λ, ∃ z ∈ c.D.Λ,
      y = c.eV.symm ((x⁻¹ : IwahoriModel.GUa F).1.val *ᵥ IwahoriModel.rationalToAdelicVector v) + N • z)
    (b : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (d : c.D.G) (hd : (c.eG d).1 = (x.1)⁻¹ * IwahoriModel.rationalToAdelicGL₂ b * x.1) (N : ℕ)
    (hN : ∀ v ∈ Λ, N • (b.val *ᵥ v) ∈ Λ) (y : c.D.V) (hy : y ∈ c.D.Λ) : N • d • y ∈ c.D.Λ := by
  obtain ⟨K, hK, hKΛ⟩ := c.D.G_commensurable d
  obtain ⟨v, hv, z, hz, e⟩ := hdn y hy K hK
  have hmem : c.eV.symm ((x⁻¹ : IwahoriModel.GUa F).1.val *ᵥ IwahoriModel.rationalToAdelicVector (N • (b.val *ᵥ v))) ∈ c.D.Λ := by
    have : N • (b.val *ᵥ v) ∈ (Λ : Set (UnitaryLift.EvenUnitaryIndex Rank.r → F)) := hN v hv
    rw [hΛ] at this
    exact this
  have e1 : N • d • c.eV.symm ((x⁻¹ : IwahoriModel.GUa F).1.val *ᵥ IwahoriModel.rationalToAdelicVector v) =
      c.eV.symm ((x⁻¹ : IwahoriModel.GUa F).1.val *ᵥ IwahoriModel.rationalToAdelicVector (N • (b.val *ᵥ v))) := by
    apply c.eV.injective
    have hr : IwahoriModel.rationalToAdelicVector (N • (b.val *ᵥ v)) = N • ((IwahoriModel.rationalToAdelicGL₂ b).val *ᵥ IwahoriModel.rationalToAdelicVector v) := by
      rw [IwahoriModel.ComplexPointsUniformised.rat_mulVec]; funext i; simp [IwahoriModel.rationalToAdelicVector]
    have hx : x.1.val * (x.1)⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [map_nsmul, c.groupEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hd, hr, mulVec_smul]
    congr 1
    rw [Units.val_mul, Units.val_mul, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
    show _ = (x.1)⁻¹.val *ᵥ _
    rw [show (x⁻¹ : IwahoriModel.GUa F).1 = (x.1)⁻¹ from rfl, hx, Matrix.mul_one, mulVec_mulVec]
  rw [e, smul_add, smul_add, e1, smul_comm d K z]
  exact c.D.Λ.add_mem hmem (nsmul_mem (hKΛ z hz) _)
end LatticeDenominatorBound
open LatticeDenominatorBound in
theorem latLev_of (hA : RationalLatticeProperties) (hB : BoundedTranslateLevelPropertiesLattice) : LatLev := by
  intro F _ _ _ c p _ hp
  obtain ⟨q₀, hq₀⟩ := hA F c
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (q₀ + p + 6)
  refine ⟨q, by omega, hq, by omega, fun n hn hqn x => ?_⟩
  obtain ⟨Λ, hΛ, hfg, hsp, hun, hdn⟩ := hq₀ x
  refine ⟨Λ, hΛ, hfg, hsp, hun q hq (by omega), fun a r ha hb => ?_⟩
  have hU : a⁻¹ ∈ IwahoriModel.GUq F := (IwahoriModel.GUq F).inv_mem ⟨1, one_pos, by rw [Rat.cast_one, one_smul]; exact ha⟩
  have hm : (x.1)⁻¹ * IwahoriModel.rationalToAdelicGL₂ a⁻¹ * x.1 ∈ IwahoriModel.GUa F :=
    (IwahoriModel.GUa F).mul_mem ((IwahoriModel.GUa F).mul_mem ((IwahoriModel.GUa F).inv_mem x.2) (IwahoriModel.NegativeFrameRationalAction.rat_mem ⟨a⁻¹, hU⟩)) x.2
  obtain ⟨δ, hd⟩ : ∃ δ : c.D.G, (c.eG δ).1 = (x.1)⁻¹ * IwahoriModel.rationalToAdelicGL₂ a⁻¹ * x.1 :=
    ⟨c.eG.symm ⟨_, hm⟩, by rw [MulEquiv.apply_symm_apply]⟩
  have hd' : (c.eG δ⁻¹).1 = (x.1)⁻¹ * IwahoriModel.rationalToAdelicGL₂ a * x.1 := by
    have hr : IwahoriModel.rationalToAdelicGL₂ a⁻¹ = (IwahoriModel.rationalToAdelicGL₂ a)⁻¹ := map_inv _ _
    rw [map_inv, Subgroup.coe_inv, hd, hr]; group
  have hbd : ∀ y ∈ c.D.Λ, q ^ r • δ • y ∈ c.D.Λ ∧ q ^ r • δ⁻¹ • y ∈ c.D.Λ := fun y hy =>
    ⟨bound c x Λ hΛ hdn a⁻¹ δ hd _ (fun v hv => (hb v hv).2) y hy,
      bound c x Λ hΛ hdn a δ⁻¹ hd' _ (fun v hv => (hb v hv).1) y hy⟩
  obtain ⟨M₁, M₂, e, h₁, h₂, hdiv, c1, c2, c3, c4, c5, c6, c7⟩ :=
    hB c.k c.D p q n r (by omega) (by omega) δ hp hq (by omega) hqn hbd
  exact ⟨δ, q ^ r, M₁, M₂, e, h₁, h₂, hd, pow_pos hq.pos r, hdiv, hbd, c1, c2, c3, c4, c5, c6, c7⟩
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
theorem IwahoriModel.SG.latticeLevel_holds : IwahoriModel.SG.LatLev := IwahoriModel.SG.latLev_of IwahoriModel.SG.rational_inter_adelicLattice_isLattice IwahoriModel.SG.boundedTranslateLevelPropertiesLattice_holds
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]

noncomputable section
namespace IwahoriModel
namespace CoverUniformization
open _root_.IwahoriModel.SG.Done

theorem uniIff : UnIff := unIff' UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un
theorem uniSurj : UniformisationSurjective := unSurj UnitarySimilitudeShimura.un
theorem uniEx : ComplexPointsUniformised := complexPointsUniformised_of_landherr landherrSplitUnitary₂ UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un entry
theorem uniHol : UniformisationHolomorphicLift :=
  unHol _root_.UnitaryShimuraModels.Done.per object_baseChange_holds uniEx uniSurj uniIff entry levelStructureCalculus_holds presOf presCmp

theorem smoothUniformisation_holds : SmU :=
  complexShimuraVariety_smooth_of_orbit_dense ⟨shEx, heckeMapEtale_of IwahoriModel.SG.main_heckeMapsOverField, levelStructureCalculus_holds, entry, relCalc, uniEx, uniSurj, uniIff, uniHol⟩
    orbDense UniformisedCohomology.invDom

theorem phiIn_of (wd : ValueIndependentOfDatum) (ne : PhiNe) (hl : PhiHol) : PhiIn :=
  phiIn wd ne phiInvM (phiChgM wd ne) hl (IwahoriModel.UnitaryUniformisation.phiHb_of wd)

theorem coverUniformisation_of_phiIn (ph : PhiIn) : CoverUniformisation := coverUniformisation_of_levelStructure uniIff uniSurj uniEx entry levelStructureCalculus_holds arith_stabiliser_at_level ph

theorem adaptU_of (ph : PhiIn) : AdaptU :=
  IwahoriModel.UnitaryUniformisation.adaptU uniIff uniSurj entry levelStructureCalculus_holds (coverUniformisation_of_phiIn ph)

end CoverUniformization
end IwahoriModel

namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem main_v4All_phi (hHS : HomSpread) (hPh : IwahoriModel.PhiIn) (hFR : IwahoriModel.FinRed) : V4All :=
  have h := main_hasse
  v4All_of UnitaryCusps.mainAbs UnitaryCusps.siegAll IwahoriModel.CoverUniformization.smoothUniformisation_holds
    (IwahoriModel.uniformisationWithRepresentatives_of_finiteReduction IwahoriModel.CoverUniformization.uniIff IwahoriModel.CoverUniformization.uniSurj IwahoriModel.CoverUniformization.uniEx IwahoriModel.arith_stabiliser_at_level hPh hFR)
    (main_corEx_open hHS) (IwahoriModel.CoverUniformization.adaptU_of hPh) etale_forget_level_holds latticeLevel_holds
    h.2.2.2.1 h.2.1 h.2.2.1 shimuraField_holds

theorem main_v4All (hHS : HomSpread) (hWD : IwahoriModel.ValueIndependentOfDatum) (hNe : IwahoriModel.PhiNe) (hHol : IwahoriModel.PhiHol)
    (hFR : IwahoriModel.FinRed) : V4All :=
  main_v4All_phi hHS (IwahoriModel.CoverUniformization.phiIn_of hWD hNe hHol) hFR

end IwahoriModel.SG

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.SG
theorem mod_heckeR : HeckeR := main_heckeR_open homSpread_holds
theorem mod_corEx : CorEx := main_corEx_open homSpread_holds
theorem mod_v4All (hWD : IwahoriModel.ValueIndependentOfDatum) (hNe : IwahoriModel.PhiNe) (hHol : IwahoriModel.PhiHol) (hFR : IwahoriModel.FinRed) : V4All :=
  main_v4All homSpread_holds hWD hNe hHol hFR
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
theorem uniformisationTheorem_holds : UniEnd := uniEnd_of_presOf_presCmp presOf presCmp
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
open _root_.IwahoriModel.SG.Done
theorem complexPointsUniformised_holds : ComplexPointsUniformised := complexPointsUniformised_of_landherr landherrSplitUnitary₂ UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un entry
theorem uniformisationSurjective_holds : UniformisationSurjective := unSurj UnitarySimilitudeShimura.un
theorem uniformisationRelationIff_holds : UnIff := unIff' UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un
theorem cmPoint_holds : CMPointExistence := cmPt uniformisationSurjective_holds UnitarySimilitudeShimura.un0
theorem localTheorem_holds : LocEnd := locEnd
theorem isCorrU_of (ob : IwahoriModel.IsogenyCorrespondence.ObjAt) : IsHeckeCorrespondenceComplex := isCorrU (holomorphicIsogenySpreading_of_uniformised complexPointsUniformised_holds) uniformisationRelationIff_holds uniformisationSurjective_holds complexPointsUniformised_holds ob
theorem uniformisationHolomorphicLift_holds : UniformisationHolomorphicLift := unHol _root_.UnitaryShimuraModels.Done.per object_baseChange_holds complexPointsUniformised_holds uniformisationSurjective_holds uniformisationRelationIff_holds entry levelStructureCalculus_holds presOf presCmp
theorem smoothUniformisation_of_majorant : SmU := complexShimuraVariety_smooth_of_orbit_dense ⟨shEx, heckeMapEtale_of IwahoriModel.SG.main_heckeMapsOverField, levelStructureCalculus_holds, entry, relCalc, complexPointsUniformised_holds, uniformisationSurjective_holds, uniformisationRelationIff_holds,
  uniformisationHolomorphicLift_holds⟩ orbDense UniformisedCohomology.invDom
theorem uniformisationQuotientInputs_holds : UniformisationQuotientInputs := vbU uniformisationRelationIff_holds uniformisationSurjective_holds complexPointsUniformised_holds entry levelStructureCalculus_holds relCalc (locU_of_holomorphicLift uniformisationHolomorphicLift_holds uniformisationRelationIff_holds smoothUniformisation_of_majorant)
theorem orbitStatement_holds₂ : Orb := orb uniformisationQuotientInputs_holds uniformisationRelationIff_holds complexPointsUniformised_holds
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
open _root_.IwahoriModel.SG.Done
theorem valueIndependentOfDatum_holds : ValueIndependentOfDatum := valueIndependentOfDatum_of_relationIff uniformisationRelationIff_holds relCalc UnitarySimilitudeShimura.un0
theorem phi_nonvanishing_holds : PhiNe := phiNe uniformisationRelationIff_holds relCalc UnitarySimilitudeShimura.un0 entry
theorem coverUniformisation_of_holomorphic (ph : PhiHol) : CoverUniformisation :=
  coverUniformisation_of_levelStructure uniformisationRelationIff_holds uniformisationSurjective_holds complexPointsUniformised_holds entry levelStructureCalculus_holds (fun F _ _ _ c i x hU hn => arith_stabiliser_at_level F c i x hU hn)
    (phiIn valueIndependentOfDatum_holds phi_nonvanishing_holds phiInvM (phiChgM valueIndependentOfDatum_holds phi_nonvanishing_holds) ph (IwahoriModel.UnitaryUniformisation.phiHb_of valueIndependentOfDatum_holds))
end IwahoriModel
end
end
