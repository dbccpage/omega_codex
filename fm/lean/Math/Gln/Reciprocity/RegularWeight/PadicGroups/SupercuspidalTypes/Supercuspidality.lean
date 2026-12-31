import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.HarmonicModules
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ConjugateStar
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃ ix4)
open ArithmeticGroupCohomology (IsLev)
open LocallySymmetricDeRham
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryLatticeDatum
variable [Rank]
section sc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem sc_of {w : Pl E} {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {j : GLv (Fin (2 * Rank.r)) w →* UUa E}
    (hj : ∀ (z : GLv (Fin (2 * Rank.r)) w) (c : Fin (2 * Rank.r)), (∃ b, c < b) →
      ∃ (x : GLv (Fin (2 * Rank.r)) w) (h : j x ∈ L.K), z⁻¹ * x * z ∈ MaximalUnipotentRadical w c ∧ L.χ ⟨j x, h⟩ ≠ 1)
    (ρ : Rp (GLv (Fin (2 * Rank.r)) w)) (hg : ρ.Good) (y : ρ.Y) (y0 : y ≠ 0)
    (hy : ∀ x (h : j x ∈ L.K), ρ.π x y = (L.χ ⟨j x, h⟩ : ℂ) • y) : AutomorphicRepresentationsGL.SC ρ := by
  refine ⟨by have := Rank.pos; omega, hg, fun c hc y' => ?_⟩
  set V := Submodule.span ℂ {x | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a => if a ≤ c then 1 else 0) (Fv E w), ∃ y', x = ρ.π u y' - y'} with hV
  have key : ∀ g, ρ.π g y ∈ V := fun g => by
    obtain ⟨x, h, hx, hne⟩ := hj g⁻¹ c hc
    rw [inv_inv] at hx
    have e : ρ.π (g * x * g⁻¹) (ρ.π g y) - ρ.π g y = ((L.χ ⟨j x, h⟩ : ℂ) - 1) • ρ.π g y := by
      have c1 : ρ.π g⁻¹ (ρ.π g y) = y := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [map_mul, map_mul]
      simp only [Module.End.mul_apply]
      rw [c1, hy x h, map_smul, sub_smul, one_smul]
    have m : ρ.π (g * x * g⁻¹) (ρ.π g y) - ρ.π g y ∈ V := Submodule.subset_span ⟨_, hx, _, rfl⟩
    rw [e] at m
    have ne : (L.χ ⟨j x, h⟩ : ℂ) - 1 ≠ 0 := fun e0 => hne (Units.ext (by simpa [sub_eq_zero] using e0))
    exact (V.smul_mem_iff ne).1 m
  have top : Submodule.span ℂ (Set.range fun g => ρ.π g y) = ⊤ := by
    rcases hg.2.2 (Submodule.span ℂ (Set.range fun g => ρ.π g y)) (fun h ξ hξ => by
      induction hξ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        refine Submodule.subset_span ⟨h * g, ?_⟩
        simp [map_mul]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb) with e | e
    · exfalso
      have : ρ.π 1 y ∈ Submodule.span ℂ (Set.range fun g => ρ.π g y) := Submodule.subset_span ⟨1, rfl⟩
      rw [e] at this
      simp at this
      exact y0 this
    · exact e
  have le : Submodule.span ℂ (Set.range fun g => ρ.π g y) ≤ V := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact key g)
  rw [top] at le
  exact le (Submodule.mem_top)
end sc
section top
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem continuous_reindex_generalLinear₂ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (reindexGL₃ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A → GL (Fin (2 * Rank.r)) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_matrix fun i j => (Units.continuous_val.matrix_elem _ _)
  · exact continuous_matrix fun i j => (Units.continuous_coe_inv.matrix_elem _ _)
theorem continuous_reindex_generalLinear_symm {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous ((reindexGL₃ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A ≃* GL (Fin (2 * Rank.r)) A).symm) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_matrix fun i j => (Units.continuous_val.matrix_elem _ _)
  · exact continuous_matrix fun i j => (Units.continuous_coe_inv.matrix_elem _ _)
def rU : UUa E →* GL (Fin (2 * Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := reindexGL₃.toMonoidHom.comp (Subgroup.subtype _)
theorem localComponent_unitaryEmbedding (w : Pl E) (x : UUa E) : AutomorphicRepresentationsGL.Loc.cp w (rU x) = unitaryLocalComponent w x := Units.ext (Matrix.ext fun _ _ => rfl)
theorem isClosedEmbedding_unitaryEmbedding : Topology.IsClosedEmbedding (rU (E := E)) := by
  have c : IsClosed ((UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Subgroup _) : Set (GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
    have : ((UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Subgroup _) : Set (GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) =
        {g | g.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} := rfl
    rw [this]
    exact isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_conjTranspose)
      continuous_const
  let H : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ≃ₜ GL (Fin (2 * Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨reindexGL₃.toEquiv, continuous_reindex_generalLinear₂, continuous_reindex_generalLinear_symm⟩
  exact H.isClosedEmbedding.comp c.isClosedEmbedding_subtypeVal
theorem cmp_cont (w : Pl E) : Continuous (unitaryLocalComponent (E := E) w) := by
  have : (unitaryLocalComponent (E := E) w : UUa E → _) = AutomorphicRepresentationsGL.Loc.cp w ∘ rU := funext fun x => (localComponent_unitaryEmbedding w x).symm
  rw [this]
  exact (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w).comp isClosedEmbedding_unitaryEmbedding.continuous
variable {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))}
theorem mem_prod {x : UUa E} : x ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w x ∈ J w := Subgroup.mem_iInf
theorem prod_sub (hJ : IsLev J) : (unitaryProductLevel₂ J : Set (UUa E)) ⊆ rU ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin (2 * Rank.r)) : Set _) := fun x hx =>
  AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => by rw [localComponent_unitaryEmbedding]; exact (hJ.1 w).2 (mem_prod.1 hx w)
theorem prod_closed (hJ : IsLev J) : IsClosed (unitaryProductLevel₂ J : Set (UUa E)) := by
  have : (unitaryProductLevel₂ J : Set (UUa E)) = ⋂ w, unitaryLocalComponent w ⁻¹' (J w : Set _) := by
    ext x; simp [mem_prod]
  rw [this]
  exact isClosed_iInter fun w => (Subgroup.isClosed_of_isOpen _ (hJ.1 w).1).preimage (cmp_cont w)
theorem prod_cpt (hJ : IsLev J) : IsCompact (unitaryProductLevel₂ J : Set (UUa E)) :=
  (isClosedEmbedding_unitaryEmbedding.isCompact_preimage AutomorphicRepresentationsGL.Loc.Kf_compact).of_isClosed_subset (prod_closed hJ) (prod_sub hJ)
theorem prod_open (hJ : IsLev J) : IsOpen (unitaryProductLevel₂ J : Set (UUa E)) := by
  have : (unitaryProductLevel₂ J : Set (UUa E)) = rU ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin (2 * Rank.r)) : Set _) ∩ ⋂ w ∈ hJ.2.toFinset, unitaryLocalComponent w ⁻¹' (J w : Set _) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, SetLike.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨prod_sub hJ h, fun w _ => mem_prod.1 h w⟩, fun h => mem_prod.2 fun w => ?_⟩
    by_cases e : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
    · rw [e, ← localComponent_unitaryEmbedding]
      exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 h.1 w
    · exact h.2 w e
  rw [this]
  exact (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage isClosedEmbedding_unitaryEmbedding.continuous).inter
    (isOpen_biInter_finset fun w _ => (hJ.1 w).1.preimage (cmp_cont w))
end top
section lev
theorem openLev_of {Gf 𝒢 : Type} [Group Gf] [TopologicalSpace Gf] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
    (e : Gf ≃ₜ* 𝒢) (L : ArithmeticGroupCohomology.Level ℂ 𝒢) (hc : IsCompact (L.K : Set 𝒢)) (D : Subgroup 𝒢) (ho : IsOpen (D : Set 𝒢))
    (hcD : IsCompact (D : Set 𝒢)) (hDK : D ≤ L.K) (hχ : ∀ x : L.K, x.1 ∈ D → L.χ x = 1) :
    OpenLev (pullLev e.toMulEquiv.toMonoidHom L) := by
  have : CompactSpace L.K := isCompact_iff_compactSpace.1 hc
  have fin : Finite (L.K ⧸ D.subgroupOf L.K) :=
    Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  refine ⟨fun u => ?_, D.comap e.toMulEquiv.toMonoidHom, ho.preimage e.continuous,
    e.toHomeomorph.isCompact_preimage.2 hcD, fun x hx => hDK hx, fun u hu => hχ _ hu⟩
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := D.subgroupOf L.K)
    Subgroup.index_ne_zero_of_finite (e.toMulEquiv.toMonoidHom.subgroupComap L.K u)
  have h1 := hχ _ (Subgroup.mem_subgroupOf.1 hn)
  rw [map_pow] at h1
  have h2 : ((L.χ (e.toMulEquiv.toMonoidHom.subgroupComap L.K u) : ℂˣ) : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1]; rfl
  exact Complex.norm_eq_one_of_pow_eq_one h2 n0.ne'
end lev
end AutomorphicCohomology.UnitaryLatticeDatum
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnitaryHarmonicStatements
variable [Rank]
def Hyps : Prop := DeRhamInputs ∧ DeRhamIsomorphism ∧ HarmonicCuspFormsInject ∧ CuspidalLevelClassesHarmonic ∧ CohIso ∧ HarmonicModuleStatement ∧ UnitaryDatumExists ∧ HtU ∧ UnitaryGroupCusps ∧ UnitaryCohomologyComparison ∧ UnitarySupertraceFormula ∧ UpU ∧ UnitaryTraceFormula.SpectralInputs ∧ UnitaryTraceFormula.Up ∧
  UnitaryTraceFormula.Geo ∧ EulerPoincareLefschetz ∧ UnitaryWhittaker.IwasawaDecompositionAll ∧ UnitaryWhittaker.UnitarySiegelSetAll ∧ UnitaryWhittaker.THt ∧ UnitaryWhittaker.UnitaryMeasureAll ∧ UnitaryWhittaker.TDec ∧ TwistedTraceFormula.C.DegreeInvariance ∧ TwistedTraceFormula.C.DegreeSupermodularNorthcott ∧ IwahoriModel.VH.LocalUnitaryEmbeddingUnique
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
def InV (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ)
    (y : M.Y) : Prop := IsIsotypicVector (u.lev L) M y ∧ HasFormDegree k (h y)
def lift (u : UnitaryGroupDatum l) (t : MonoidAlgebra ℂ (UUa E)) : MonoidAlgebra ℂ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) :=
  MonoidAlgebra.mapDomain u.ef.symm t
structure Iso (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ)
    {C : Type} [AddCommGroup C] [Module T C] (ψ : M.Y → C) : Prop where
  add : ∀ y z, InV u L h k y → InV u L h k z → ψ (y + z) = ψ y + ψ z
  smul : ∀ (s : ℂ) y, InV u L h k y → ψ (s • y) = algebraMap ℂ T s • ψ y
  inj : ∀ y, InV u L h k y → ψ y = 0 → y = 0
  surj : ∀ x, ∃ y, InV u L h k y ∧ ψ y = x
  pres : ∀ t y, InV u L h k y → InV u L h k (M.π.asAlgebraHom (lift u (a.op t)) y)
  hk : ∀ t y, InV u L h k y → ψ (M.π.asAlgebraHom (lift u (a.op t)) y) = t • ψ y
def IsDeRhamModel (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) : Prop :=
  ∀ (L : Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T), UnitaryProductLevel L S →
    (∃ w ∈ S, TypeAt L w) → ∀ k, ∃ ψ : M.Y → coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) k, Iso u a h k ψ
def Eig (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ) (θ : T →ₐ[ℂ] ℂ) (y : M.Y) : Prop :=
  InV u L h k y ∧ y ≠ 0 ∧ ∀ t, M.π.asAlgebraHom (lift u (a.op t)) y = θ t • y
def ModelP : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ l : UnitaryWeight E,
  ∃ (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (i : _) (I : _) (h : _), u.IsHarmonicModule M i I h ∧ UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M ∧ IsDeRhamModel u h
def SphericalEigenvectorSpan : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ (l : UnitaryWeight E) (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h,
  u.IsHarmonicModule M i I h → UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel u h → ∀ (L : Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T]
  (a : L.Act T), UnitaryProductLevel L S → (∃ w ∈ S, TypeAt L w) → ∀ k, ∃ s : Finset M.Y, (∀ y ∈ s, InV u L h k y) ∧
    (∀ y ∈ s, ∀ t w n, w ∉ S → SphOp a w n t → ∃ z : ℂ, M.π.asAlgebraHom (lift u (a.op t)) y = z • y) ∧
    ∀ y, InV u L h k y → ∃ z : M.Y → ℂ, y = ∑ y' ∈ s, z y' • y'
def EigensystemMiddleDegree : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ (l : UnitaryWeight E) (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h,
  u.IsHarmonicModule M i I h → UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel u h → ∀ (L : Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T]
  (a : L.Act T), UnitaryProductLevel L S → (∃ w ∈ S, TypeAt L w) → ∀ k θ y (v : Pl E), Eig u a h k θ y → v ∉ S → cP v ≠ v →
  NoLow a (matRep l.ρ) S θ v → k = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)
def PiP : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ (l : UnitaryWeight E) (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h,
  u.IsHarmonicModule M i I h → UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel u h → ∀ (L : Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T]
  (a : L.Act T), UnitaryProductLevel L S → (∃ w ∈ S, TypeAt L w) → ∀ θ y (v v' : Pl E), Eig u a h (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) θ y →
  Aux S v v' → NoLow a (matRep l.ρ) S θ v → NoLow a (matRep l.ρ) S θ v' →
    ∃ Pi : Cusp E (Fin (2 * Rank.r)), UnitaryTraceFormula.Coh l.a Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w j, cP w ≠ w → IsLocalUnitaryEmbedding w j →
      ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : j z ∈ L.K), (Pi.loc w).π z y = (L.χ ⟨j z, h⟩ : ℂ) • y) ∧
        ∀ t z, a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
end UnitaryHarmonicStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CohomologyTransport
open UnitaryHarmonicStatements
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
theorem inV_zero (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ) : InV u L h k 0 := by
  refine ⟨fun g => by simp, fun x P _ => by simp⟩
theorem inV_add (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ) {y z : M.Y} (hy : InV u L h k y) (hz : InV u L h k z) :
    InV u L h k (y + z) := by
  refine ⟨fun g => by simp [hy.1 g, hz.1 g, smul_add], fun x P hP => ?_⟩
  simp [map_add, hy.2 x P hP, hz.2 x P hP]
theorem inV_smul (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ) (s : ℂ) {y : M.Y} (hy : InV u L h k y) :
    InV u L h k (s • y) := by
  refine ⟨fun g => by simp [hy.1 g, smul_comm s], fun x P hP => ?_⟩
  simp [map_smul, hy.2 x P hP]
section iso
variable {u : UnitaryGroupDatum l} {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T}
  {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ} {k : ℕ} {C : Type} [AddCommGroup C] [Module T C]
  {ψ : M.Y → C}
theorem iso_zero (hψ : Iso u a h k ψ) : ψ 0 = 0 := by
  have := hψ.smul 0 0 (inV_zero u L h k)
  simpa using this
theorem iso_sum (hψ : Iso u a h k ψ) (z : M.Y → ℂ) (s : Finset M.Y) (hs : ∀ y ∈ s, InV u L h k y) :
    InV u L h k (∑ y ∈ s, z y • y) ∧ ψ (∑ y ∈ s, z y • y) = ∑ y ∈ s, algebraMap ℂ T (z y) • ψ y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using inV_zero u L h k, by simpa using iso_zero hψ⟩
  | insert b s hb ih =>
    have ih' := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    have hb' := inV_smul u L h k (z b) (hs b (Finset.mem_insert_self b s))
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    refine ⟨inV_add u L h k hb' ih'.1, ?_⟩
    rw [hψ.add _ _ hb' ih'.1, hψ.smul _ _ (hs b (Finset.mem_insert_self b s)), ih'.2]
theorem iso_inj (hψ : Iso u a h k ψ) {y y' : M.Y} (hy : InV u L h k y) (hy' : InV u L h k y') (e : ψ y = ψ y') :
    y = y' := by
  have h1 := inV_smul u L h k (-1) hy'
  have h2 := hψ.inj _ (inV_add u L h k hy h1) (by
    rw [hψ.add _ _ hy h1, hψ.smul _ _ hy', e, map_neg, map_one, neg_one_smul, add_neg_cancel])
  have : y + -y' = 0 := by simpa using h2
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
theorem iso_map {C' : Type} [AddCommGroup C'] [Module T C'] (e : C ≃ₗ[T] C') (hψ : Iso u a h k ψ) :
    Iso u a h k fun y => e (ψ y) where
  add y z hy hz := by rw [hψ.add y z hy hz, map_add]
  smul s y hy := by rw [hψ.smul s y hy, map_smul]
  inj y hy e0 := hψ.inj y hy (by simpa using e0)
  surj x := by
    obtain ⟨y, hy, e0⟩ := hψ.surj (e.symm x)
    exact ⟨y, hy, by rw [e0]; simp⟩
  pres := hψ.pres
  hk t y hy := by rw [hψ.hk t y hy, map_smul]
end iso
section tr
variable {𝒢 Γ N N' T : Type} [Group 𝒢] [Group Γ] [CommRing T] [Algebra ℂ T] {L : Level ℂ 𝒢} [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N']
theorem transl_e (u : N →ₗ[ℂ] N') (t : MonoidAlgebra ℂ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def fnMap (a : L.Act T) (e : N ≃ₗ[ℂ] N') : ArithmeticGroupCohomology.Fn a N ≃ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun f := ⟨fun g => e (f.val g), fun k g => by
    show e (f.val _) = _ • e (f.val _)
    rw [← map_smul]; exact congrArg _ (f.2 k _)⟩
  invFun f := ⟨fun g => e.symm (f.val g), fun k g => by
    show e.symm (f.val _) = _ • e.symm (f.val _)
    rw [← map_smul]; exact congrArg _ (f.2 k _)⟩
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun g => map_add e _ _
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext fun g => (transl_e (e : N →ₗ[ℂ] N') (a.op t) f.val g).symm
  left_inv f := ArithmeticGroupCohomology.Fn.ext fun g => e.symm_apply_apply _
  right_inv f := ArithmeticGroupCohomology.Fn.ext fun g => e.apply_symm_apply _
theorem fnMap_eqv (a : L.Act T) (ρ : Representation ℂ Γ N) (ρ' : Representation ℂ Γ N') (ι : Γ →* 𝒢) (e : N ≃ₗ[ℂ] N')
    (he : ∀ γ v, e (ρ γ v) = ρ' γ (e v)) (γ : Γ) (x : ArithmeticGroupCohomology.Fn a N) :
    fnMap a e (coefficientRepresentation a ρ ι γ x) = coefficientRepresentation a ρ' ι γ (fnMap a e x) := ArithmeticGroupCohomology.Fn.ext fun g => he γ _
theorem coh_tr (hC : CohIso) (a : L.Act T) (ρ : Representation ℂ Γ N) (ρ' : Representation ℂ Γ N') (ι : Γ →* 𝒢) (e : N ≃ₗ[ℂ] N')
    (he : ∀ γ v, e (ρ γ v) = ρ' γ (e v)) (k : ℕ) : Nonempty (coefficientCohomology a ρ ι k ≃ₗ[T] coefficientCohomology a ρ' ι k) :=
  hC.1 T Γ Γ (MulEquiv.refl Γ) (coefficientModule a ρ ι) (coefficientModule a ρ' ι) (fnMap a e) (fnMap_eqv a ρ ρ' ι e he) k
end tr
theorem noLow_tr {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (UUq E) V) (hC : CohIso)
    (e : V ≃ₗ[ℂ] ((∀ i, Fin (l.d i)) → ℂ)) (he : ∀ γ v, e (ρ γ v) = l.ρ γ *ᵥ e v) {L : Level ℂ (UUa E)} {T : Type} [CommRing T]
    [Algebra ℂ T] {a : L.Act T} {S : Finset (Pl E)} {θ : T →ₐ[ℂ] ℂ} {v : Pl E} (nl : NoLow a ρ S θ v) :
    NoLow a (matRep l.ρ) S θ v := by
  obtain ⟨L', T', i1, i2, a', hL, h1, h2, h3, I, pl, n, t, t', hp, hz⟩ := nl
  refine ⟨L', T', i1, i2, a', hL, h1, h2, h3, I, pl, n, t, t', hp, fun k hk x hx => ?_⟩
  obtain ⟨f⟩ := coh_tr hC a' ρ (matRep l.ρ) (rationalToAdelicUnitary₂ E) e he k
  have := hz k hk (f.symm x) fun p => by rw [← map_smul, hx p, map_smul]
  simpa using this
end CohomologyTransport
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CharacterOfEigensystem
open UnitaryHarmonicStatements CohomologyTransport
variable [Rank]
theorem chrOf_of (hMo : ModelP) (hSe : SphericalEigenvectorSpan) (hDe : EigensystemMiddleDegree) (hPi : PiP) : ChrOf := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  have H : Hyps := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  intro E _ _ hB wt V _ _ ρ L S T _ _ a hW hL hT k
  obtain ⟨l, eV, rfl, hV⟩ := hW
  obtain ⟨u, M, i, I, h, hm, hHM, md⟩ := hMo H E hB l
  obtain ⟨ψ₀, hψ₀⟩ := md L S T a hL hT k
  obtain ⟨f⟩ := coh_tr h5 a ρ (matRep l.ρ) (rationalToAdelicUnitary₂ E) eV hV k
  obtain ⟨s, hs1, hs2, hs3⟩ := hSe H E hB l u M i I h hm hHM md L S T a hL hT k
  have hψ := iso_map f.symm hψ₀
  set ψ : M.Y → coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k := fun y => f.symm (ψ₀ y) with hψd
  refine ⟨⟨s.image ψ, ?_, ?_⟩, ?_⟩
  · intro x hx t w n hw hsp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz⟩ := hs2 y hy t w n hw hsp
    refine ⟨z, ?_⟩
    rw [← hψ.hk t y (hs1 y hy), hz, hψ.smul z y (hs1 y hy)]
  · intro x
    obtain ⟨y, hy, rfl⟩ := hψ.surj x
    obtain ⟨z, hz⟩ := hs3 y hy
    refine ⟨fun x' => z (if hx : ∃ y' ∈ s, ψ y' = x' then hx.choose else 0), ?_⟩
    rw [Finset.sum_image (fun y₁ h₁ y₂ h₂ e => iso_inj hψ (hs1 y₁ h₁) (hs1 y₂ h₂) e)]
    conv_lhs => rw [hz, (iso_sum hψ z s hs1).2]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    have hx : ∃ y'' ∈ s, ψ y'' = ψ y' := ⟨y', hy', rfl⟩
    dsimp only
    rw [dif_pos hx, iso_inj hψ (hs1 _ hx.choose_spec.1) (hs1 y' hy') hx.choose_spec.2]
  · intro x θ v v' hx0 hxe hA hN hN'
    obtain ⟨y, hy, rfl⟩ := hψ.surj x
    have hE : Eig u a h k θ y := by
      refine ⟨hy, fun h0 => hx0 (by rw [h0]; exact iso_zero hψ), fun t => ?_⟩
      refine iso_inj hψ (hψ.pres t y hy) (inV_smul u L h k (θ t) hy) ?_
      rw [hψ.hk t y hy, hψ.smul _ _ hy, hxe t]
    have n1 := noLow_tr ρ h5 eV hV hN
    have n2 := noLow_tr ρ h5 eV hV hN'
    have hk := hDe H E hB l u M i I h hm hHM md L S T a hL hT k θ y v hE hA.1 hA.2.2.1 n1
    subst hk
    exact ⟨rfl, hPi H E hB l u M i I h hm hHM md L S T a hL hT θ y v v' hE hA n1 n2⟩
end CharacterOfEigensystem
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeDegreeModel
open UnitaryHarmonicStatements CohomologyTransport
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
theorem heck_phiModuleDegree {G Gf ι δ : Type} [Group Gf] {k : ℕ} (t : MonoidAlgebra ℂ Gf) {c : Frm G Gf ι δ} (hc : HasFormDegree k c) :
    HasFormDegree k (heckeActionForm t c) := by
  intro x P hP
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [heckeActionForm]
  | add f g hf hg => simpa [heckeActionForm, map_add] using congrArg₂ (· + ·) hf hg
  | single a b => simp [heckeActionForm, ArithmeticGroupCohomology.transl_single, hc _ P hP]
theorem iso_of (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (a' : (u.lev L).Act T)
    (ha : ∀ t, a'.op t = lift u (a.op t))
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ)
    {cl : Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ → latticeCoefficientCohomology u.w (latticeImage u.g) a' k}
    (hcm : ClMap u.w (latticeImage u.g) a' k cl)
    (hForm : ∀ y, IsIsotypicVector (u.lev L) M y ↔ Form u.w (latticeImage u.g) (u.lev L) (h y))
    (hHeckeEigenfunctionLastRow : ∀ (t : MonoidAlgebra ℂ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) y, h (M.π.asAlgebraHom t y) = heckeActionForm t (h y))
    (hcl : ∀ y, dExt u.w (h y) = 0)
    (hinj : ∀ y, IsIsotypicVector (u.lev L) M y → IsExactForm u.w (latticeImage u.g) (u.lev L) (h y) → y = 0)
    (hsurj : ∀ c, Form u.w (latticeImage u.g) (u.lev L) c → HasFormDegree k c → dExt u.w c = 0 →
      ∃ y, IsIsotypicVector (u.lev L) M y ∧ HasFormDegree k (h y) ∧ IsExactForm u.w (latticeImage u.g) (u.lev L) (c - h y))
    (hlin : ∀ c c' (s : ℂ), Form u.w (latticeImage u.g) (u.lev L) c → Form u.w (latticeImage u.g) (u.lev L) c' →
      Form u.w (latticeImage u.g) (u.lev L) (s • c + c') ∧ dExt u.w (s • c + c') = s • dExt u.w c + dExt u.w c')
    (hheck : ∀ c, Form u.w (latticeImage u.g) (u.lev L) c → ∀ t ∈ (u.lev L).hecke, Form u.w (latticeImage u.g) (u.lev L) (heckeActionForm t c)) :
    Iso u a h k fun y => cl (h y) := by
  have fm : ∀ {y}, InV u L h k y → Form u.w (latticeImage u.g) (u.lev L) (h y) := fun hy => (hForm _).1 hy.1
  have i0 : InV u L h k (0 : M.Y) := inV_zero u L h k
  have c0 : cl (h 0) = 0 := (hcm.ker (h 0) (fm i0) i0.2 (hcl 0)).2 ⟨h 0, fm i0, by rw [hcl 0, map_zero]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y w hy hw
    have := hcm.lin (h y) (h w) 1 (fm hy) hy.2 (hcl y) (fm hw) hw.2 (hcl w)
    simp only [one_smul, map_one] at this
    show cl (h (y + w)) = _
    rw [map_add]; exact this
  · intro s y hy
    have := hcm.lin (h y) (h 0) s (fm hy) hy.2 (hcl y) (fm i0) i0.2 (hcl 0)
    rw [c0, add_zero, map_zero, add_zero] at this
    show cl (h (s • y)) = _
    rw [map_smul]; exact this
  · intro y hy h0
    exact hinj y hy.1 ((hcm.ker (h y) (fm hy) hy.2 (hcl y)).1 h0)
  · intro x
    obtain ⟨c, fc, dc, ec, rfl⟩ := hcm.surj x
    obtain ⟨y, iy, dy, β, fβ, eβ⟩ := hsurj c fc dc ec
    refine ⟨y, ⟨iy, dy⟩, ?_⟩
    have fy := (hForm y).1 iy
    obtain ⟨fw, dw⟩ := hlin (h y) c (-1) fy fc
    have ew : (-1 : ℂ) • h y + c = c - h y := by
      rw [neg_smul, one_smul]; abel
    have degw : HasFormDegree k ((-1 : ℂ) • h y + c) := by
      intro x P hP
      simp [dy x P hP, dc x P hP]
    have z0 : cl ((-1 : ℂ) • h y + c) = 0 :=
      (hcm.ker _ fw degw (by rw [dw, hcl y, ec]; simp)).2 ⟨β, fβ, by rw [eβ, ew]⟩
    have l := hcm.lin (h y) c (-1) fy dy (hcl y) fc dc ec
    rw [z0, map_neg, map_one, neg_smul, one_smul] at l
    exact neg_add_eq_zero.1 l.symm
  · intro t y hy
    refine ⟨(hForm _).2 ?_, ?_⟩
    · rw [hHeckeEigenfunctionLastRow, ← ha]; exact hheck _ (fm hy) _ (a'.mem t)
    · rw [hHeckeEigenfunctionLastRow]; exact heck_phiModuleDegree _ hy.2
  · intro t y hy
    show cl (h _) = _
    rw [hHeckeEigenfunctionLastRow, ← ha]
    exact hcm.hk (h y) t (fm hy) hy.2 (hcl y)
theorem modelP_holds : ModelP := by
  rintro ⟨hIn0, hDR, hInj, hSur, hCI, hAUT, hEx, hHt, hCu, hOk, hTr, hUp, hIn1, hUUp, hGeo, hEP, hIwa, hSieg,
    hTHt, hTMeas, hTDec, hD1, hD2, hLoc⟩ E _ _ hB l
  have hU : UnitaryLift.Unr E := hB.1.1
  obtain ⟨u⟩ := hEx E hU l
  obtain ⟨hEPa, hFlatFrameAtMovingPoint, hCalc, hFlow, hSmoo, hCut, hDecC, hDual, hHR, hHod⟩ := id hIn0
  obtain ⟨M, i, I, hH, -, -, tr⟩ := hAUT hEPa.1 hEPa.2.2.1 hEPa.2.1 hEPa.2.2.2 _ _ _ _ _ u.δ u.g u.S u.w u.finiteAdelicUnitaryGroupData u.smoothSymmetricSpace
    (by simp [u.one]) 1 id u.set.th
  have hHm := Harm.of u.w u.g hH
  obtain ⟨h, hR, -, -, -, hCmp, hFI, hHk, -⟩ := hHR hEPa hCalc hSmoo _ _ _ _ _ _ u.S u.w u.finiteAdelicUnitaryGroupData u.g M i u.smoothSymmetricSpace hHm
  refine ⟨u, M, i, I, h, ⟨hH, hR, hCmp, tr⟩, hH.hm, ?_⟩
  intro L S T _ _ a hL ⟨w, hw, hty⟩ k
  obtain ⟨b, hb⟩ := hHt hD1 hD2 hSieg hTHt E hU
  obtain ⟨C, hDA⟩ := hCu hIwa hSieg hTHt hTDec E hU l u b hb
  have hO := hOk hCI hIn1.1 hTMeas hLoc E hU l u
  obtain ⟨opn, cptK, le, coh, hcusp⟩ := hO.2.2 L S hL
  obtain ⟨a', ha', he⟩ := coh T a
  obtain ⟨e⟩ := he k
  have cal := hCalc _ _ _ _ _ _ u.S u.w u.finiteAdelicUnitaryGroupData (latticeImage u.g) (u.lev L)
  obtain ⟨cl, hcm⟩ := hDR hFlatFrameAtMovingPoint hCalc _ _ _ _ _ _ u.S u.w u.finiteAdelicUnitaryGroupData u.lie.star (latticeImage u.g) T (u.lev L) a' hO.2.1 opn cptK k
  refine ⟨_, iso_map e (iso_of u a a' ha' h k hcm (hFI _) hHk (fun y => (hR.cl y).1) ?_ ?_ ?_ ?_)⟩
  · exact fun y iy ex => (hInj hIn0 _ _ _ _ _ _ u.S u.w u.finiteAdelicUnitaryGroupData u.g M i u.smoothSymmetricSpace hHm h hR (u.lev L) u.Kf _ C hDA opn le y iy).1 ex
  · exact fun c fc dc ec => hSur hIn0 _ _ _ _ _ _ u.S u.w u.finiteAdelicUnitaryGroupData u.g M i u.smoothSymmetricSpace hHm u.lie.star h hR
      (u.lev L) u.Kf _ C hDA opn le cptK (hcusp w hw hty).1 c k fc dc ec
  · exact fun c c' s f f' => ⟨(cal.1 c c' s f f').1, (cal.1 c c' s f f').2.1⟩
  · exact fun c fc t ht => ((cal.2.1 c fc).2.2.2.2.2.2.2.1 t ht).1
end HeckeDegreeModel
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalEigenvalues
open UnitaryHarmonicStatements UnitaryBaseChange.UnitaryDescentAscent UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct
open LocallySymmetricDeRham.HarmonicModuleDecomposition (IrreducibleDecomposition₂ exists_irreducibleDecomposition irreducible_le_span_translates fix_mem exists_ne_zero_of_mem_span_translates sum_action_eq_smul_of_mem_spn dbl_sum fd_iso iso_eqv)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
theorem sum_localAction_eq_smul (u : UnitaryGroupDatum l) (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} (hρ : IsSplitLocalComponent u.q M Y w ρ) {I : Type} (t : Finset I)
    (f : I → GLv (Fin (2 * Rank.r)) w) (c : ℂ) (hc : ρ.Sph → ∀ z ∈ SymplecticTransfer.LB.fx ρ.π (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))), ∑ i ∈ t, ρ.π (f i) z = c • z)
    {y : M.Y} (hy : y ∈ Y) (hf : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), M.π (jj u.q hw k) y = y) :
    ∑ i ∈ t, M.π (jj u.q hw (f i)) y = c • y := by
  by_cases h0 : y = 0
  · simp [h0]
  obtain ⟨s, ir, φ, φ0, φN, φe⟩ := (loc_iff u.q M Y hw ρ).1 hρ
  have sp := spl u.q hS hw
  have h1 := irreducible_le_span_translates (j1 := jj u.q hw) (p := PP u.q w) sp.pj sp.comm hN φ φ0 φN φe hy
  have h2 := fix_mem sp.comm s (smooth_restrict₂ hM.1 (continuous_splitPlaceEmbedding u.q hw)) SymplecticTransfer.integralGLSubgroup_compact φ φe h1 hf
  obtain ⟨z, hz, z0⟩ := exists_ne_zero_of_mem_span_translates φ h2 h0
  exact sum_action_eq_smul_of_mem_spn sp.comm φ φe t f c (hc ⟨z, z0, hz⟩) h2
theorem m_eq (u : UnitaryGroupDatum l) {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) (a : GLv (Fin (2 * Rank.r)) w) :
    u.ef.symm (j a) = jj u.q hw (SimpleTraceFormula.cp w u.q.x₀ * a * (SimpleTraceFormula.cp w u.q.x₀)⁻¹) :=
  eq_of_PP_eq_of_ne_cP u.q w hw fun v hv => by
    rw [localProjection_eq, u.qe]
    simp only [ContinuousMulEquiv.apply_symm_apply]
    by_cases e : v = w
    · subst e; rw [hj.self, PP_jj_self]
    · rw [hj.other a v e hv, PP_jj_eq_one_of_ne u.q hw _ e hv]; simp
abbrev FiniteAdelicUnitaryAction (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) : Representation ℂ (UUa E) M.Y := M.π.comp u.ef.symm.toMulEquiv.toMonoidHom
theorem act_lift (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (t : MonoidAlgebra ℂ (UUa E)) :
    M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u t) = (FiniteAdelicUnitaryAction u M).asAlgebraHom t := by
  induction t using MonoidAlgebra.induction_on with
  | of g =>
    simp [UnitaryHarmonicStatements.lift, MonoidAlgebra.of, MonoidAlgebra.mapDomain_single]
    rfl
  | add a b ha hb => simp only [UnitaryHarmonicStatements.lift, MonoidAlgebra.mapDomain_add, map_add] at *; rw [ha, hb]
  | smul c a ha => simp only [UnitaryHarmonicStatements.lift, MonoidAlgebra.mapDomain_smul, map_smul] at *; rw [ha]
theorem act_sum (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) {I : Type} (F : Finset I) (g : I → UUa E) (y : M.Y) :
    M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u (∑ i ∈ F, MonoidAlgebra.single (g i) 1)) y = ∑ i ∈ F, M.π (u.ef.symm (g i)) y := by
  rw [act_lift, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Representation.asAlgebraHom_single]
  rfl
theorem sph_act (u : UnitaryGroupDatum l) (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} (hρ : IsSplitLocalComponent u.q M Y w ρ) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    {n : ℕ} {c : ℂ} (hev : ρ.Sph → ∀ z ∈ fx ρ (Kw w (2 * Rank.r)), hk ρ (Kw w (2 * Rank.r)) (tk w (2 * Rank.r) n) z = c • z)
    {y : M.Y} (hy : y ∈ Y) (hf : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), M.π (u.ef.symm (j k)) y = y) :
    M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u (ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (tk w (2 * Rank.r) n))) y = c • y := by
  have hX : SimpleTraceFormula.cp w u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := u.x0 w
  have fin : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (tk w (2 * Rank.r) n)).Finite := _root_.UnitaryTraceComparison.Gl.finite_doubleCoset_of_compact_open SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact _
  rw [dbl_sum _ _ _ fin, act_sum]
  simp only [m_eq u hw hj]
  refine sum_localAction_eq_smul u hS hM hN hw hρ fin.toFinset (fun c' => SimpleTraceFormula.cp w u.q.x₀ * c'.out * (SimpleTraceFormula.cp w u.q.x₀)⁻¹) c
    (fun sp z hz => ?_) hy fun k hk' => ?_
  · have h1 := hev sp z (mem_fx_iff₂.2 hz)
    rw [hk, finsum_mem_eq_finite_toFinset_sum _ fin] at h1
    have e : ∀ c' : GLv (Fin (2 * Rank.r)) w ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), ρ.π (SimpleTraceFormula.cp w u.q.x₀ * c'.out * (SimpleTraceFormula.cp w u.q.x₀)⁻¹) z =
        ρ.π (SimpleTraceFormula.cp w u.q.x₀) (ρ.π c'.out z) := fun c' => by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hz _ (inv_mem hX)]
    simp only [e]
    rw [← map_sum, h1, map_smul, hz _ hX]
  · have := hf ((SimpleTraceFormula.cp w u.q.x₀)⁻¹ * k * SimpleTraceFormula.cp w u.q.x₀) (mul_mem (mul_mem (inv_mem hX) hk') hX)
    rw [m_eq u hw hj] at this
    simpa [mul_assoc] using this
theorem symm_mem_level (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {x : UUa E} (hx : x ∈ L.K) : u.ef.symm x ∈ (u.lev L).K := by
  show u.ef (u.ef.symm x) ∈ L.K
  rw [ContinuousMulEquiv.apply_symm_apply]; exact hx
theorem lev_chi (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {x : UUa E} (hx : x ∈ L.K) :
    ((u.lev L).χ ⟨u.ef.symm x, symm_mem_level u hx⟩ : ℂ) = (L.χ ⟨x, hx⟩ : ℂ) := by
  show (L.χ ⟨u.ef (u.ef.symm x), _⟩ : ℂ) = _
  congr 3
  exact ContinuousMulEquiv.apply_symm_apply _ _
theorem ideal_act (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y)
    {x : MonoidAlgebra ℂ (UUa E)} (hx : x ∈ L.ideal) : M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u x) y = 0 := by
  rw [act_lift]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have := hy ⟨u.ef.symm k.1, symm_mem_level u k.2⟩
    rw [lev_chi u k.2] at this
    simp [Representation.asAlgebraHom_single, map_sub]
    exact sub_eq_zero.2 this
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
theorem op_act (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y)
    {x x' : MonoidAlgebra ℂ (UUa E)} (hx : x - x' ∈ L.ideal) :
    M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u x) y = M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u x') y := by
  have := ideal_act u hy hx
  rw [act_lift, map_sub, LinearMap.sub_apply, ← act_lift, ← act_lift, sub_eq_zero] at this
  exact this
def degreeSubmodule (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ) : Submodule ℂ M.Y where
  carrier := {y | HasFormDegree k (h y)}
  add_mem' ha hb x P hP := by simp [map_add, ha x P hP, hb x P hP]
  zero_mem' x P hP := by simp
  smul_mem' c y hy x P hP := by simp [map_smul, hy x P hP]
section hm
variable {u : UnitaryGroupDatum l} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i : M.Y →ₗ[ℂ] (Finset u.ι × u.δ → u.g.π.E)} {I : Module.End ℂ M.Y}
  {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ}
theorem deg_inv (H : u.IsHarmonicModule M i I h) (k : ℕ) : IsInvariantSubmodule M (degreeSubmodule u h k) := fun g y hy x P hP => by
  rw [H.rep.eqv]; exact hy _ P hP
theorem ex_deg (H : u.IsHarmonicModule M i I h) (k : ℕ) : ∃ P : Module.End ℂ M.Y, Eqv M P ∧ (∀ y, P y ∈ degreeSubmodule u h k) ∧
    ∀ y ∈ degreeSubmodule u h k, P y = y := by
  choose f hf using fun y => H.cmpt y k
  have inj := H.rep.inj
  refine ⟨{ toFun := f, map_add' := fun a b => inj ?_, map_smul' := fun c a => inj ?_ }, fun g y => inj ?_,
    fun y x P hP => ?_, fun y hy => inj ?_⟩
  · funext x P
    simp only [map_add, hf]
    by_cases e : P.1.card = k <;> simp [e, degreePart₂]
  · funext x P
    simp only [map_smul, hf, RingHom.id_apply]
    by_cases e : P.1.card = k <;> simp [e, degreePart₂]
  · funext x P
    show h (f _) x P = h (M.π g (f y)) x P
    rw [H.rep.eqv, hf, hf]
    simp only [degreePart₂, H.rep.eqv]
  · show h (f y) x P = 0
    rw [hf]; simp [degreePart₂, hP]
  · show h (f y) = h y
    rw [hf]
    funext x P
    by_cases e : P.1.card = k
    · simp [degreePart₂, e]
    · simp [degreePart₂, e, hy x P e]
theorem ex_dec_deg (H : u.IsHarmonicModule M i I h) (hM : IsSmoothAdmissibleUnitarisable M) (k : ℕ) :
    ∃ (A : Type) (N : A → Submodule ℂ M.Y) (e : A → Module.End ℂ M.Y), IrreducibleDecomposition₂ M (degreeSubmodule u h k) A N e := by
  obtain ⟨P, a, b, c⟩ := ex_deg H k
  exact exists_irreducibleDecomposition (ss u.finiteAdelicUnitaryGroupData hM) a b c
end hm
theorem fix_lev (u : UnitaryGroupDatum l) {L : Level ℂ (UUa E)} {S : Finset (Pl E)} (hL : UnitaryProductLevel L S) {w : Pl E} (hw : cP w ≠ w) (hwS : w ∉ S)
    {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {y : M.Y} (hy : IsIsotypicVector (u.lev L) M y) :
    ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), M.π (u.ef.symm (j k)) y = y := by
  intro k hk'
  obtain ⟨J, hJ, hK, hJS⟩ := hL.prod
  obtain ⟨J', hJ', hJS', hχ⟩ := hL.ker
  have hc : cP w ∉ S := fun h => hwS (by have := (hL.split _ h).2; rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at this)
  have hX : SimpleTraceFormula.cp w u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := u.x0 w
  have hXc : SimpleTraceFormula.cp (cP w) u.q.x₀ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) := u.x0 (cP w)
  have c3 : unitaryLocalComponent (cP w) (j k) ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) := by
    have e := PP_conjugate_place_eq_Jm u.q (w := w) rfl (u.ef.symm (j k))
    rw [localProjection_eq, localProjection_eq, u.qe, u.qe] at e
    simp only [ContinuousMulEquiv.apply_symm_apply, hj.self] at e
    have h1 : SimpleTraceFormula.cp (cP w) u.q.x₀ * unitaryLocalComponent (cP w) (j k) * (SimpleTraceFormula.cp (cP w) u.q.x₀)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) :=
      e ▸ conjugateTransposeInverse_mem_maximalCompact rfl (mul_mem (mul_mem hX hk') (inv_mem hX))
    have h2 := mul_mem (mul_mem (inv_mem hXc) h1) hXc
    simpa [mul_assoc] using h2
  have mem : ∀ J : ∀ v : Pl E, Subgroup (GLv (Fin (2 * Rank.r)) v), (∀ v ∉ S, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) → j k ∈ unitaryProductLevel₂ J := fun J hJ => by
    refine Subgroup.mem_iInf.2 fun v => ?_
    by_cases e : v = w
    · subst e; show unitaryLocalComponent v (j k) ∈ J v
      rw [hj.self, hJ v hwS]; exact hk'
    by_cases e' : v = cP w
    · subst e'; show unitaryLocalComponent _ (j k) ∈ J _
      rw [hJ _ hc]; exact c3
    · show unitaryLocalComponent v (j k) ∈ J v
      rw [hj.other k v e e']; exact one_mem _
  have m1 : j k ∈ L.K := hK ▸ mem J hJS
  have := hy ⟨_, symm_mem_level u m1⟩
  rw [lev_chi u m1, hχ ⟨j k, m1⟩ (mem J' hJS')] at this
  simpa using this
theorem soft_of (hI : UnitaryTraceFormula.SpectralInputs) (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : SimpleTraceFormula.Soft E (2 * Rank.r) := hI.1.2.2.2.1 E (2 * Rank.r)
theorem loc_ex (hI : UnitaryTraceFormula.SpectralInputs) (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) : (∃ ρ, IsSplitLocalComponent u.q M Y w ρ ∧ SymplecticTransfer.Admis ρ.π) ∧
      ∀ ρ ρ', IsSplitLocalComponent u.q M Y w ρ → IsSplitLocalComponent u.q M Y w ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  uq u.q (soft_of hI E) hM hN hw
theorem hecke_eq_satake_eigenvalue_smul (hI : UnitaryTraceFormula.SpectralInputs) {w : Pl E} {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} (g : ρ.Good) {n : ℕ} (hn : n ≤ 2 * Rank.r) (sp : ρ.Sph) :
    ∀ z ∈ fx ρ (Kw w (2 * Rank.r)), hk ρ (Kw w (2 * Rank.r)) (tk w (2 * Rank.r) n) z = ev w (2 * Rank.r) n (AutomorphicTensorProduct.sat ρ) • z := by
  obtain ⟨h0, hH, -, -, -, -, -, hL, -⟩ := hI
  have := (hL h0.2.2.1 hH E (2 * Rank.r) w (Nat.mul_pos Nat.zero_lt_two Rank.pos) ρ g).2.2.2.2.2.2.2 sp
  exact fun z hz => this.2.2.2.2.1 z hz n hn
theorem sph_eig (hI : UnitaryTraceFormula.SpectralInputs) (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {Y : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M Y)
    {w : Pl E} (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} (hρ : IsSplitLocalComponent u.q M Y w ρ) {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    {n : ℕ} (hn : n ≤ 2 * Rank.r) {y : M.Y} (hy : y ∈ Y) (hf : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), M.π (u.ef.symm (j k)) y = y) :
    M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u (ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (tk w (2 * Rank.r) n))) y = ev w (2 * Rank.r) n (AutomorphicTensorProduct.sat ρ) • y :=
  sph_act u (soft_of hI E) hM hN hw hρ hj (hecke_eq_satake_eigenvalue_smul hI hρ.1 hn) hy hf
end SphericalEigenvalues
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SphericalSemisimplicity
open UnitaryHarmonicStatements SphericalEigenvalues UnitaryBaseChange.UnitaryDescentAscent UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct
open LocallySymmetricDeRham.HarmonicModuleDecomposition (IrreducibleDecomposition₂ exists_irreducibleDecomposition irreducible_le_span_translates fix_mem exists_ne_zero_of_mem_span_translates sum_action_eq_smul_of_mem_spn dbl_sum fd_iso iso_eqv)
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E}
def inS (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ) :
    Submodule ℂ M.Y where
  carrier := {y | InV u L h k y}
  add_mem' {y z} hy hz := ⟨fun g => by simp [hy.1 g, hz.1 g, smul_add], (degreeSubmodule u h k).add_mem hy.2 hz.2⟩
  zero_mem' := ⟨fun g => by simp, (degreeSubmodule u h k).zero_mem⟩
  smul_mem' c y hy := ⟨fun g => by simp [hy.1 g, smul_comm c], (degreeSubmodule u h k).smul_mem c hy.2⟩
theorem semis_at (hI : UnitaryTraceFormula.SpectralInputs) (u : UnitaryGroupDatum l) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i I h} (H : u.IsHarmonicModule M i I h) (hM : IsSmoothAdmissibleUnitarisable M)
    {L : Level ℂ (UUa E)} {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (hL : UnitaryProductLevel L S)
    (hO : OpenLev (u.lev L)) (k : ℕ) : ∃ s : Finset M.Y, (∀ y ∈ s, InV u L h k y) ∧
    (∀ y ∈ s, ∀ t w n, w ∉ S → SphOp a w n t → ∃ z : ℂ, M.π.asAlgebraHom (UnitaryHarmonicStatements.lift u (a.op t)) y = z • y) ∧
    ∀ y, InV u L h k y → ∃ z : M.Y → ℂ, y = ∑ y' ∈ s, z y' • y' := by
  obtain ⟨A, N, e, d⟩ := ex_dec_deg H hM k
  obtain ⟨W, fd, hW⟩ := fd_iso hO hM
  obtain ⟨t, ht⟩ := d.sum W
  have le : inS u L h k ≤ W := fun y hy => hW y hy.1
  have fv : FiniteDimensional ℂ (inS u L h k) := Submodule.finiteDimensional_of_le le
  let b := Module.finBasis ℂ (inS u L h k)
  let s : Finset M.Y := (t ×ˢ Finset.univ).image fun p => e p.1 (b p.2).1
  have inv : ∀ x c, InV u L h k (e x (b c).1) := fun x c => ⟨iso_eqv (d.eqv x) (b c).2.1, d.le x (d.mem x _)⟩
  have sub : ∀ y, InV u L h k y → y ∈ Submodule.span ℂ (s : Set M.Y) := fun y hy => by
    rw [← ht y (hW y hy.1) hy.2]
    refine Submodule.sum_mem _ fun x hx => ?_
    have e2 : y = ∑ c, b.repr ⟨y, hy⟩ c • (b c).1 := by
      have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [e2, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, c), by simp [hx], rfl⟩)))
  refine ⟨s, ?_, ?_, fun y hy => ?_⟩
  · intro y hy
    obtain ⟨⟨x, c⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact inv x c
  · intro y hy t' w n hwS hsp
    obtain ⟨⟨x, c⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hw, hn, j, hj, hm⟩ := hsp
    obtain ⟨⟨ρ, hρ, -⟩, -⟩ := loc_ex hI u hM (d.irr x) hw
    refine ⟨ev w (2 * Rank.r) n (AutomorphicTensorProduct.sat ρ), ?_⟩
    rw [op_act u (inv x c).1 hm]
    exact sph_eig hI u hM (d.irr x) hw hρ hj hn (d.mem x _) (fix_lev u hL hw hwS hj (inv x c).1)
  · obtain ⟨f, -, e⟩ := Submodule.mem_span_finset.1 (sub y hy)
    exact ⟨f, e.symm⟩
theorem semis : SphericalEigenvectorSpan := by
  intro hy E _ _ bs l u M i I h H hM _ L S T _ _ a hL _ k
  obtain ⟨-, -, -, -, hCI, -, -, -, -, hOk, -, -, hI, -, -, -, -, -, -, hMe, -, -, -, hLoc⟩ := hy
  exact semis_at hI u H hM a hL ((hOk hCI hI.1 hMe hLoc E bs.1.1 l u).2.2 L S hL).1 k
end SphericalSemisimplicity
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Kronecker
namespace AutomorphicCohomology
namespace TensorStarDegree
open LocallySymmetricDeRham.ConjugateHodgeStar (StD)
section gen
variable {J : Type} [Fintype J] {F : Type} [AddCommGroup F] [Module ℂ F]
theorem tenC_apply (B : Matrix J J ℂ) (U : F →ₗ[ℂ] F) (c : J → F) (p : J) : matrixTensorOperator B U c p = ∑ q, B p q • U (c q) := rfl
theorem tenC_tenC_one_right [DecidableEq J] (A B : Matrix J J ℂ) (U : F →ₗ[ℂ] F) (c : J → F) :
    matrixTensorOperator A U (matrixTensorOperator B 1 c) = matrixTensorOperator (A * B) U c := by
  funext p
  simp only [tenC_apply, Module.End.one_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
theorem tenC_one_tenC_left [DecidableEq J] (A B : Matrix J J ℂ) (U : F →ₗ[ℂ] F) (c : J → F) :
    matrixTensorOperator B 1 (matrixTensorOperator A U c) = matrixTensorOperator (B * A) U c := by
  funext p
  simp only [tenC_apply, Module.End.one_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
theorem tensorAction_one [DecidableEq J] (c : J → F) : matrixTensorOperator (1 : Matrix J J ℂ) 1 c = c := by
  funext p
  simp [tenC_apply, Matrix.one_apply, ite_smul]
end gen
section star
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {g : Glob G Gf} {st : Matrix (Finset ι) (Finset ι) ℝ} {s : ℝ} {M : Rp Gf}
  {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ}
abbrev bS (st : Matrix (Finset ι) (Finset ι) ℝ) (δ : Type) [Fintype δ] [DecidableEq δ] : Matrix (Finset ι × δ) (Finset ι × δ) ℂ :=
  LocallySymmetricDeRham.complexify₂ st ⊗ₖ (1 : Matrix δ δ ℂ)
theorem bS_commute_Lam_kronecker (hst : StD st s) {k : G} (hk : k ∈ S.K) :
    ((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) * bS st δ = bS st δ * ((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) := by
  have l := hst.lam _ (S.adjointP_orthogonal k hk) (S.det_adp_eq_one hk)
  have l' : LocallySymmetricDeRham.complexify₂ (Lam (S.adp k)) * LocallySymmetricDeRham.complexify₂ st = LocallySymmetricDeRham.complexify₂ st * LocallySymmetricDeRham.complexify₂ (Lam (S.adp k)) := by
    rw [← LocallySymmetricDeRham.ConjugateHodgeStar.complexify_mul₅, ← LocallySymmetricDeRham.ConjugateHodgeStar.complexify_mul₅, l]
  rw [bS, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  exact congrArg (· ⊗ₖ w.W k) l'
theorem star_co (hst : StD st s) {c : Finset ι × δ → g.π.E} (hc : c ∈ w.RelativeLieCochains g.π1) : matrixTensorOperator (bS st δ) 1 c ∈ w.RelativeLieCochains g.π1 := by
  simp only [Sym.CoefficientSystem.RelativeLieCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply] at hc ⊢
  intro k hk
  rw [tenC_tenC_one_right, bS_commute_Lam_kronecker hst hk, ← tenC_one_tenC_left, hc k hk]
theorem casimir_coe (π : UnitaryContinuousRep G) (v : SmoothVectorEstimates.SmoothVectors₄ S π) :
    ((∑ j, SmoothVectorEstimates.D S π (S.Y j) * SmoothVectorEstimates.D S π (S.Y j) - ∑ a, SmoothVectorEstimates.D S π (S.X a) * SmoothVectorEstimates.D S π (S.X a)) v).1 =
      ∑ j, S.DL π (S.Y j) (S.DL π (S.Y j) v.1) - ∑ a, S.DL π (S.X a) (S.DL π (S.X a) v.1) := by
  simp [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, SmoothVectorEstimates.D_coe]
theorem star_mem (hst : StD st s) (hH : Harm w g M i) (y : M.Y) : matrixTensorOperator (bS st δ) 1 (i y) ∈ LinearMap.range i := by
  have R := (hH.range (i y)).1 ⟨y, rfl⟩
  have e : ∀ p, matrixTensorOperator (bS st δ) 1 (i y) p = ∑ q, bS st δ p q • i y q := fun p => rfl
  refine (hH.range _).2 ⟨star_co hst R.1, fun p => ⟨?_, ?_, ?_⟩⟩
  · rw [e]; exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (R.2 q).1
  · rw [e]
    exact (Submodule.sum_mem (SmoothVectorEstimates.SmoothVectors₄ S g.π1) fun q _ => Submodule.smul_mem _ _ (R.2 q).2.1 :
      ∑ q, bS st δ p q • i y q ∈ SmoothVectorEstimates.SmoothVectors₄ S g.π1)
  · let v : Finset ι × δ → SmoothVectorEstimates.SmoothVectors₄ S g.π1 := fun q => ⟨i y q, (R.2 q).2.1⟩
    have e2 : matrixTensorOperator (bS st δ) 1 (i y) p = (∑ q, bS st δ p q • v q).1 := by
      rw [e]; simp [v]
    have e3 := casimir_coe (S := S) g.π1 (∑ q, bS st δ p q • v q)
    rw [e2, ← e3, map_sum]
    simp only [map_smul, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [casimir_coe, smul_comm]
    exact congrArg _ (R.2 q).2.2
theorem repr_comb {T : Type} [Fintype T] (b : T → ℂ) {v : T → g.π.E} {f : T → G × Gf → ℂ} (r : ∀ q, LocallySymmetricDeRham.Repr g (v q) (f q)) :
    LocallySymmetricDeRham.Repr g (∑ q, b q • v q) fun x => ∑ q, b q * f q x := by
  choose φ e p using r
  refine ⟨∑ q, b q • φ q, ?_, fun x => ?_⟩
  · simp only [map_sum, map_smul, e]
  · simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, p]
theorem star_end (hst : StD st s) (hH : Harm w g M i) : ∃ P : Module.End ℂ M.Y, UnitaryBaseChange.UnitaryDescentAscent.Eqv M P ∧ Function.Injective P ∧
    ∀ y, i (P y) = matrixTensorOperator (bS st δ) 1 (i y) := by
  choose f hf using fun y => LinearMap.mem_range.1 (star_mem hst hH y)
  have inj := hH.inj
  refine ⟨{ toFun := f, map_add' := fun a b => inj ?_, map_smul' := fun c a => inj ?_ }, fun x y => inj ?_, fun a b e => ?_, hf⟩
  · simp only [map_add, hf]
  · simp only [map_smul, hf, RingHom.id_apply]
  · show i (f _) = i (M.π x (f y))
    funext p
    rw [hf, hH.eqv, hf]
    have e1 : matrixTensorOperator (bS st δ) 1 (i (M.π x y)) p = ∑ q, bS st δ p q • i (M.π x y) q := rfl
    have e2 : matrixTensorOperator (bS st δ) 1 (i y) p = ∑ q, bS st δ p q • i y q := rfl
    rw [e1, e2, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hH.eqv, map_smul]
  · have e' : f a = f b := e
    have e2 := congrArg i e'
    rw [hf, hf] at e2
    have e3 := congrArg (matrixTensorOperator (bS stᵀ δ) 1) e2
    have one : bS stᵀ δ * bS st δ = 1 := by
      rw [bS, bS, ← Matrix.mul_kronecker_mul, ← LocallySymmetricDeRham.ConjugateHodgeStar.complexify_mul₅, hst.orth, Matrix.mul_one]
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases a : p1 = q1 <;> by_cases b : p2 = q2 <;> simp [a, b]
    rw [tenC_tenC_one_right, tenC_tenC_one_right, one, tensorAction_one, tensorAction_one] at e3
    exact inj e3
theorem star_phiModuleDegree (hst : StD st s) (hH : Harm w g M i) (hr : HarmonicRepresentatives w g i h) {P : Module.End ℂ M.Y}
    (hP : ∀ y, i (P y) = matrixTensorOperator (bS st δ) 1 (i y)) {k : ℕ} {y : M.Y} (hy : HasFormDegree k (h y)) : HasFormDegree (Fintype.card ι - k) (h (P y)) := by
  intro x p hp
  have a := hr.rep (P y) p
  rw [hP] at a
  have b := repr_comb (bS st δ p) (fun q => hr.rep y q)
  have e := congrFun (LocallySymmetricDeRham.ConjugateHodgeStar.repr_uniq g a b) x
  rw [e]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases z : st p.1 q.1 = 0
  · simp [bS, Matrix.kroneckerMap_apply, z]
  · have : q.1.card ≠ k := fun c => hp (by rw [hst.supp _ _ z, Finset.card_compl, c])
    simp [hy x q this]
end star
end TensorStarDegree
end AutomorphicCohomology
end
end
