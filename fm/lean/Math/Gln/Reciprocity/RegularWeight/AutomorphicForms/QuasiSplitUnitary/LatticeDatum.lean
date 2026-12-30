import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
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
variable [Rank] (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E]
abbrev AdelicUnitaryGroup : Type := UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)
structure UnitaryWeight where
  a : (E →+* ℂ) → Fin (2 * Rank.r) → ℤ
  anti : ∀ τ, Antitone (a τ)
  cj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev
  d : AutomorphicRepresentationsGL.CP E → ℕ
  ξ : ∀ i, GL (Fin (2 * Rank.r)) ℂ →* WeilDeligneTheory.Mat (d i) ℂ
  hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a (AutomorphicRepresentationsGL.coE i)) (ξ i)
variable {E}
def UnitaryWeight.ρ (l : UnitaryWeight E) : UUq E →* Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ :=
  DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i)).comp (reindexGL₃.toMonoidHom.comp (Subgroup.subtype _)))
def IsUnitaryGroupWeightRep (a : (E →+* ℂ) → Fin (2 * Rank.r) → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (UUq E) V) : Prop :=
  ∃ (l : UnitaryWeight E) (e : V ≃ₗ[ℂ] ((∀ i, Fin (l.d i)) → ℂ)), l.a = a ∧ ∀ γ v, e (ρ γ v) = l.ρ γ *ᵥ e v
structure UnitaryGroupDatum (l : UnitaryWeight E) : Type 1 where
  𝔅 : Type
  [rg : Ring 𝔅]
  [al : Algebra E 𝔅]
  [sr : StarRing 𝔅]
  [sm : StarModule E 𝔅]
  [fd : FiniteDimensional E 𝔅]
  A : Arc (E := E) 𝔅 (2 * Rank.r)
  q : UnitaryTraceFormula.HermitianMatrixFrame A
  [lgI : LG A.ArchimedeanUnitaryProduct]
  [lgF : LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
  ι : Type
  κ : Type
  δ : Type
  [fι : Fintype ι]
  [oι : LinearOrder ι]
  [fκ : Fintype κ]
  [dκ : DecidableEq κ]
  [fδ : Fintype δ]
  [dδ : DecidableEq δ]
  S : Sym A.ArchimedeanUnitaryProduct (A.I → Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) ι κ
  w : S.CoefficientSystem δ
  g : Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)
  ef : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 ≃ₜ* UUa E
  eq : UnitarySubgroupOfUnits 𝔅 ≃* UUq E
  eH : g.H ≃ₜ* AdelicUnitaryGroup E
  c : GL (Fin (2 * Rank.r)) ℂ
  pl : A.I ≃ AutomorphicRepresentationsGL.CP E
  emb : UnitaryTraceFormula.Emb A ∧ ∀ i, A.φ i = AutomorphicRepresentationsGL.coE (pl i)
  sig : ∀ i, A.p i = Rank.r
  dim : Fintype.card ι = 2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)
  finiteAdelicUnitaryGroupData : HasCompactOpenSubgroupBasis (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)
  x0 : q.x₀ ∈ UnitaryTraceFormula.EverywhereIntegralSet E (2 * Rank.r)
  qe : ∀ x w, cp w (q.e x.1) = cp w q.x₀ * unitaryLocalComponent w (ef x) * (cp w q.x₀)⁻¹
  rat : ∀ b, ef (rationalUnitaryInclusion b) = rationalToAdelicUnitary₂ E (eq b)
  set : UnitarySetting A g S w fun i x => (l.ξ (pl i) x).trace
  one : w.I = 1
  cf : ∃ (P : Matrix δ (∀ i, Fin (l.d i)) ℂ) (P' : Matrix (∀ i, Fin (l.d i)) δ ℂ), P * P' = 1 ∧ P' * P = 1 ∧ ∀ x b,
    (∀ i, (x i).1 = A.gl i b.1) → w.W x * P = P * l.ρ (eq b)
  smoothSymmetricSpace : g.SmoothedCuspFormsBounded₃ S
  θ : ∀ x, g.θ x = x
  r : ∀ x i, S.r x i = (x i).1.val
  memLieAlgebraIff : ∀ Z, Z ∈ S.g ↔ ∀ i, Z i * A.S i + A.S i * (Z i)ᴴ = 0
  lie : LocallySymmetricDeRham.MatrixLieAlgebraData S
  uc : c.valᴴ * c.val = 1
  lat : ∀ x, x ∈ g.Γ ↔ eH x ∈ UnitaryWhittaker.ΓU _
  rad : ∀ U, U ∈ g.𝒩 ↔ ∃ U' ∈ (UnitaryWhittaker.unitaryDatumH E Rank.r).𝒩, U = U'.comap eH.toMulEquiv.toMonoidHom
  inf : ∀ x i, ((g.e x).1 i).1.val = c.val * (reindexGL₃ (eH x).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (pl i)) * (c⁻¹).val
  fin : ∀ x, (ef (g.e x).2).1.val = (eH x).1.val.map Prod.snd
attribute [instance] UnitaryGroupDatum.rg UnitaryGroupDatum.al UnitaryGroupDatum.sr UnitaryGroupDatum.sm UnitaryGroupDatum.fd UnitaryGroupDatum.lgI UnitaryGroupDatum.lgF UnitaryGroupDatum.fι UnitaryGroupDatum.oι UnitaryGroupDatum.fκ UnitaryGroupDatum.dκ UnitaryGroupDatum.fδ UnitaryGroupDatum.dδ
def UnitaryDatumExists : Prop := UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → ∀ l : UnitaryWeight E, Nonempty (UnitaryGroupDatum l)
def IsRealComponentInParabolic (j : ℕ) (p : AdelicUnitaryGroup E) : Prop := ∀ a b, (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j a < (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j b → (UnitaryLift.mat p a b).1 = 0
def IsSplitTorusElement (j : ℕ) (t : ℝ) (a : AdelicUnitaryGroup E) : Prop := a.1.val = Matrix.diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t * (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j i)
structure IsotropicHeights (b : Fin Rank.r → AdelicUnitaryGroup E → ℝ) : Prop where
  inv : ∀ j : Fin Rank.r, ∀ γ ∈ UnitaryWhittaker.ΓU _, IsRealComponentInParabolic (j.val + 1) γ → ∀ x, b j (γ * x) = b j x
  uniq : ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, ∀ x, 0 < b j x → 0 < b j (γ * x) → IsRealComponentInParabolic (j.val + 1) γ
  right : ∀ j, ∀ k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact _, ∀ x, b j (x * k) = b j x
  cont : ∀ j, Continuous (b j)
  lip : ∃ C : ℝ, ∀ j x z, |b j (x * z) - b j x| ≤ C * (1 + Real.log (UnitaryWhittaker.ht z.1) + Real.log (UnitaryWhittaker.ht z.1⁻¹))
  up : ∀ (j : Fin Rank.r) p a t, IsRealComponentInParabolic (j.val + 1) p → IsSplitTorusElement (j.val + 1) t a → 0 ≤ t → b j p + t ≤ b j (p * a)
  cmp : ∀ j j' : Fin Rank.r, j ≠ j' → ∀ γ ∈ UnitaryWhittaker.ΓU _, ∀ p a t, IsRealComponentInParabolic (j.val + 1) p → IsSplitTorusElement (j.val + 1) t a → 0 ≤ t → 0 < b j p →
    0 < b j' (γ * p) → b j' (γ * p) ≤ b j' (γ * (p * a))
  cpt : ∀ T, ∃ Q, IsCompact Q ∧ ∀ x, (∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, b j (γ * x) ≤ T) → ∃ γ ∈ UnitaryWhittaker.ΓU _, ∃ y ∈ Q, x = γ * y
  sieg : ∀ Ω c, (UnitaryWhittaker.unitaryDatumH E Rank.r).IsΩ Ω → ∃ C : ℝ, ∀ x t, (UnitaryWhittaker.unitaryDatumH E Rank.r).Sieg Ω c x t → ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _,
    b j (γ * x) ≤ C * (1 + ‖t‖)
def HtU : Prop := TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → UnitaryWhittaker.UnitarySiegelSetAll → UnitaryWhittaker.THt → UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → ∃ b, IsotropicHeights (E := E) b
variable {l : UnitaryWeight E}
def UnitaryGroupDatum.Kf (u : UnitaryGroupDatum l) : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) :=
  (unitaryProductLevel₂ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))).comap u.ef.toMulEquiv.toMonoidHom
def UnitaryGroupCusps : Prop := UnitaryWhittaker.IwasawaDecompositionAll → UnitaryWhittaker.UnitarySiegelSetAll → UnitaryWhittaker.THt → UnitaryWhittaker.TDec → UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → ∀ (l : UnitaryWeight E) (u : UnitaryGroupDatum l) b, IsotropicHeights (E := E) b →
  ∃ C : Cusps u.S (latticeImage u.g) u.Kf Rank.r, SmoothedCuspFormRapidDecay u.g C
structure UnitaryProductLevel (L : Level ℂ (UUa E)) (S : Finset (Pl E)) : Prop where
  prod : ∃ J, IsLev J ∧ L.K = unitaryProductLevel₂ J ∧ ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))
  ker : ∃ J, IsLev J ∧ (∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ∧ ∀ x : L.K, x.1 ∈ unitaryProductLevel₂ J → L.χ x = 1
  split : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S
def TypeAt (L : Level ℂ (UUa E)) (w : Pl E) : Prop := ∃ j, IsLocalUnitaryEmbedding w j ∧ ∀ (z : GLv (Fin (2 * Rank.r)) w) (c : Fin (2 * Rank.r)),
  (∃ b, c < b) → ∃ (x : GLv (Fin (2 * Rank.r)) w) (h : j x ∈ L.K), z⁻¹ * x * z ∈ MaximalUnipotentRadical w c ∧ L.χ ⟨j x, h⟩ ≠ 1
abbrev UnitaryGroupDatum.lev (u : UnitaryGroupDatum l) (L : Level ℂ (UUa E)) : Level ℂ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) := pullLev u.ef.toMulEquiv.toMonoidHom L
def UnitaryCohomologyComparison : Prop := CohIso → UnitaryTraceFormula.LocalInputs₃ → UnitaryWhittaker.UnitaryMeasureAll → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → ∀ (l : UnitaryWeight E) (u : UnitaryGroupDatum l),
  (∀ (a : u.A.ArchimedeanUnitaryProduct → ℂ) (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E (2 * Rank.r)), Continuous a → HasCompactSupport a → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
    CuspFn u.g.𝒩 (u.g.tensorTestFunction₂ a fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1))) ∧ LocallySymmetricDeRham.Disc (latticeImage u.g) ∧
  ∀ L S, UnitaryProductLevel L S → OpenLev (u.lev L) ∧ IsCompact ((u.lev L).K : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) ∧ (u.lev L).K ≤ u.Kf ∧
    (∀ (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T), ∃ a' : (u.lev L).Act T,
      (∀ t, a'.op t = MonoidAlgebra.mapDomain u.ef.symm (a.op t)) ∧
      ∀ k, Nonempty (latticeCoefficientCohomology u.w (latticeImage u.g) a' k ≃ₗ[T] coefficientCohomology a (matRep l.ρ) (rationalToAdelicUnitary₂ E) k)) ∧
    ∀ w ∈ S, TypeAt L w → CuspLev (u.lev L) u.g ∧ ∀ j, IsLocalUnitaryEmbedding w j → ∀ ρ : Rp (GLv (Fin (2 * Rank.r)) w), ρ.Good →
      (∃ y, y ≠ 0 ∧ ∀ x (h : j x ∈ L.K), ρ.π x y = (L.χ ⟨j x, h⟩ : ℂ) • y) → AutomorphicRepresentationsGL.SC ρ
structure UnitaryGroupDatum.IsHarmonicModule (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (i : M.Y →ₗ[ℂ] (Finset u.ι × u.δ → u.g.π.E)) (I : Module.End ℂ M.Y)
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) : Prop where
  harm : IsHarm u.g u.w 1 M i I
  rep : HarmonicRepresentatives u.w u.g i h
  cmpt : ∀ y k, ∃ y', h y' = degreePart₂ k (h y)
  tr : ∀ V, IsOpen V → (u.S.K : Set u.A.ArchimedeanUnitaryProduct) ⊆ V → ∃ Φ, EulerPoincareKernel u.S u.g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ ∀ f, IsLocallyConstantCompactSupport₂ f →
    CuspFn u.g.𝒩 (u.g.tensorTestFunction₂ (fun x => u.w.φ Φ (1⁻¹ * x)) f) →
    ∫ x in u.g.D, AutomorphicKernel u.g.Γ (u.g.tensorTestFunction₂ (fun x => u.w.φ Φ (1⁻¹ * x)) f) (u.g.θ x) x ∂u.g.μ = finiteRankTrace₃ (I * opR u.g.μf M f)
def ForAllUnitaryGroupData (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (l : UnitaryWeight E) (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)), Module.End ℂ M.Y →
    (M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) → Prop) : Prop :=
  UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ (l : UnitaryWeight E) (u : UnitaryGroupDatum l) M i I h, u.IsHarmonicModule M i I h → P E l u M I h
def UnitarySupertraceFormula : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.Geo → EulerPoincareLefschetz → UnitaryCohomologyComparison → CohIso → UnitaryWhittaker.UnitaryMeasureAll → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → ForAllUnitaryGroupData fun E _ _ l u M I h =>
  (∀ y k, HasFormDegree k (h y) → I y = (-1 : ℂ) ^ k • y) ∧ ∃ C : ℂ, ∀ (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E (2 * Rank.r)), (∃ w ∈ W.W, UnitaryTraceFormula.SupportedOnRegularSemisimple (τ.f w)) →
    (∃ w ∈ W.W, CuspLoc (τ.f w)) → finiteRankTrace₃ (I * opR u.g.μf M fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) =
      u.g.μf.real {x | u.q.e x.1 ∈ UnitaryTraceFormula.EverywhereIntegralSet E (2 * Rank.r)} * (2 * C) * UnitaryTraceFormula.St W (fun i => l.a (AutomorphicRepresentationsGL.coE i)) τ
def NoOdd (u : UnitaryGroupDatum l) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι u.δ) (k : ℕ)
    (ρ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w)) (v : Pl E) : Prop := ∀ N' k', IsIrreducibleSubrepresentation M N' → (∀ y ∈ N', HasFormDegree k' (h y)) → Odd (k + k') →
  UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N' → (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → UnitaryTraceFormula.IsSplitLocalComponent u.q M N' w (ρ w)) →
  ∀ ρ', UnitaryTraceFormula.IsSplitLocalComponent u.q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1)
def Aux (S : Finset (Pl E)) (v v' : Pl E) : Prop := v ∉ S ∧ v' ∉ S ∧ cP v ≠ v ∧ cP v' ≠ v' ∧ v' ≠ v ∧ v' ≠ cP v
def UpU : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.Up → UnitarySupertraceFormula → UnitaryTraceFormula.Geo → EulerPoincareLefschetz → UnitaryCohomologyComparison → CohIso → UnitaryWhittaker.UnitaryMeasureAll → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → ForAllUnitaryGroupData fun E _ _ l u M I h =>
  ∀ (N : Submodule ℂ M.Y) (k : ℕ) (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w)) (w₀ v v' : Pl E), IsIrreducibleSubrepresentation M N →
  (∀ y ∈ N, HasFormDegree k (h y)) → UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N → (∀ w, cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w (ρ w) ∧ (w ∉ S → (ρ w).Sph)) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → w₀ ∈ S → AutomorphicRepresentationsGL.SC (ρ w₀) → Aux S v v' → NoOdd u M h k ρ v → NoOdd u M h k ρ v' →
  ∃ Pi : Cusp E (Fin (2 * Rank.r)), UnitaryTraceFormula.Coh l.a Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w, cP w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Pi.loc w)
section chr
variable {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (UUq E) V)
def SphOp (w : Pl E) (k : ℕ) (t : T) : Prop := cP w ≠ w ∧ k ≤ 2 * Rank.r ∧ ∃ j, IsLocalUnitaryEmbedding w j ∧
  a.op t - ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k) ∈ L.ideal
def NoLow (S : Finset (Pl E)) (θ : T →ₐ[ℂ] ℂ) (v : Pl E) : Prop :=
  ∃ (L' : Level ℂ (UUa E)) (T' : Type) (_ : CommRing T') (_ : Algebra ℂ T') (a' : L'.Act T') (hL : L'.K ≤ L.K),
    (∀ x ∈ L.K, unitaryLocalComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1 → x ∈ L'.K) ∧ (∀ x ∈ L'.K, unitaryLocalComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1) ∧
    (∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩) ∧ ∃ (I : Type) (pl : I → Pl E) (n : I → ℕ) (t : I → T) (t' : I → T'),
      (∀ p, pl p ∉ S ∧ pl p ≠ v ∧ pl p ≠ cP v ∧ SphOp a (pl p) (n p) (t p) ∧ SphOp a' (pl p) (n p) (t' p)) ∧
      ∀ k < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E), ∀ x : coefficientCohomology a' ρ (rationalToAdelicUnitary₂ E) k,
        (∀ p, t' p • x = algebraMap ℂ T' (θ (t p)) • x) → x = 0
end chr
def Chr : Prop := UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ (wt : (E →+* ℂ) → Fin (2 * Rank.r) → ℤ) (V : Type) [AddCommGroup V]
  [Module ℂ V] (ρ : Representation ℂ (UUq E) V) (L : Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : L.Act T), IsUnitaryGroupWeightRep wt ρ → UnitaryProductLevel L S → (∃ w ∈ S, TypeAt L w) → ∀ k,
  (∃ s : Finset (coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k), (∀ x ∈ s, ∀ t w n, w ∉ S → SphOp a w n t → ∃ z : ℂ, t • x = algebraMap ℂ T z • x) ∧
    ∀ x, ∃ z : coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k → ℂ, x = ∑ y ∈ s, algebraMap ℂ T (z y) • y) ∧
  ∀ (x : coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k) (θ : T →ₐ[ℂ] ℂ) (v v' : Pl E), x ≠ 0 → (∀ t, t • x = algebraMap ℂ T (θ t) • x) → Aux S v v' →
    NoLow a ρ S θ v → NoLow a ρ S θ v' →
    k = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) ∧ ∃ Pi : Cusp E (Fin (2 * Rank.r)), UnitaryTraceFormula.Coh wt Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w j, cP w ≠ w → IsLocalUnitaryEmbedding w j →
      ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : j z ∈ L.K), (Pi.loc w).π z y = (L.χ ⟨j z, h⟩ : ℂ) • y) ∧
        ∀ t z, a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
def ChrOf : Prop := DeRhamInputs → DeRhamIsomorphism → HarmonicCuspFormsInject → CuspidalLevelClassesHarmonic → CohIso → HarmonicModuleStatement → UnitaryDatumExists → HtU → UnitaryGroupCusps → UnitaryCohomologyComparison → UnitarySupertraceFormula → UpU → UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.Up →
  UnitaryTraceFormula.Geo → EulerPoincareLefschetz → UnitaryWhittaker.IwasawaDecompositionAll → UnitaryWhittaker.UnitarySiegelSetAll → UnitaryWhittaker.THt → UnitaryWhittaker.UnitaryMeasureAll → UnitaryWhittaker.TDec → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → Chr
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
section fs
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}
def SgP (g : GLv (Fin (2 * n)) w) : Prop := ∀ a b : Fin (2 * n), b.val < n → n ≤ a.val → g.val a b = 0
def SgM (g : GLv (Fin (2 * n)) w) : Prop := ∀ a b : Fin (2 * n), ¬ (a.val < n ↔ b.val < n) → g.val a b = 0
def SgU (g : GLv (Fin (2 * n)) w) : Prop := ∀ a b : Fin (2 * n), ¬ (a.val < n ∧ n ≤ b.val) →
  g.val a b = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w)) a b
structure IsCuspidalType (p k r₀ : ℕ) (J : Subgroup (GLv (Fin (2 * n)) w)) (lam : J →* Multiplicative (ZMod (p ^ k)))
    (X : AddSubgroup (Matrix (Fin (2 * n)) (Fin (2 * n)) (Fv F w))) : Prop where
  opn : IsOpen (J : Set (GLv (Fin (2 * n)) w))
  le : J ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) r₀
  cusp : ∀ ψ : Multiplicative (ZMod (p ^ k)) →* ℂˣ, ψ ≠ 1 → ∀ (z : GLv (Fin (2 * n)) w) (c : Fin (2 * n)), (∃ b, c < b) →
    ∃ u : J, z⁻¹ * u * z ∈ MaximalUnipotentRadical w c ∧ ψ (lam u) ≠ 1
  dec : ∀ g ∈ J, SgP g → ∃ m ∈ J, ∃ u ∈ J, SgM m ∧ SgU u ∧ g = m * u
  rad : ∀ g, (g ∈ J ∧ SgU g) ↔ g.val - 1 ∈ X
  unit : ∀ x ∈ X, ∃ g : GLv (Fin (2 * n)) w, g.val = 1 + x
  smul : ∀ c : Fv F w, ‖c‖ ≤ 1 → ∀ x ∈ X, c • x ∈ X
  onto : ∀ y, ∃ u : J, SgU u.1 ∧ lam u = y
  triv : ∀ m ∈ J, SgM m → ∀ x ∈ X, ∃ x' ∈ X, m.val * x * (m⁻¹).val - x = p ^ k • x'
  deep : ∃ r₁, ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) r₁, ∃ h : g ∈ J, lam ⟨g, h⟩ = 1
  norm : ∀ h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * n) 1, ∀ g ∈ J, h * g * h⁻¹ ∈ J
end fs
def FSEx : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (n p k r₀ : ℕ), p.Prime → (p : 𝓞 F) ∈ w.asIdeal → 0 < n →
  ∃ J lam X, IsCuspidalType (w := w) (n := n) p k r₀ J lam X
def WeakApproximationGL : Prop := ∀ (F : Type) [Field F] [NumberField F] (N m : ℕ) (S : Finset (Pl F)) (g : ArithmeticGroupCohomology.GLa F N),
  ∃ γ : ArithmeticGroupCohomology.GLq F N, ∀ w ∈ S, ArithmeticGroupCohomology.localComponentGL w ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F N γ)⁻¹ * g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m
variable [Rank]
def WeakApproximationUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ) (S : Finset (Pl E)) (g : UUa E),
  ∃ γ : UUq E, ∀ w ∈ S, unitaryLocalComponent w ((rationalToAdelicUnitary₂ E γ)⁻¹ * g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m
section chr
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {L : Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (UUq E) V)
def NoLowF (S : Finset (Pl E)) (θ : T → ℂ) (v : Pl E) : Prop :=
  ∃ (L' : Level ℂ (UUa E)) (T' : Type) (_ : CommRing T') (_ : Algebra ℂ T') (a' : L'.Act T') (hL : L'.K ≤ L.K),
    (∀ x ∈ L.K, unitaryLocalComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1 → x ∈ L'.K) ∧ (∀ x ∈ L'.K, unitaryLocalComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) 1) ∧
    (∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩) ∧ ∃ (I : Type) (pl : I → Pl E) (n : I → ℕ) (t : I → T) (t' : I → T'),
      (∀ p, pl p ∉ S ∧ pl p ≠ v ∧ pl p ≠ cP v ∧ SphOp a (pl p) (n p) (t p) ∧ SphOp a' (pl p) (n p) (t' p)) ∧
      ∀ k < Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E), ∀ x : coefficientCohomology a' ρ (rationalToAdelicUnitary₂ E) k,
        (∀ p, t' p • x = algebraMap ℂ T' (θ (t p)) • x) → x = 0
def IsoAt {w : Pl E} (L : Level ℂ (UUa E)) (j : GLv (Fin (2 * Rank.r)) w →* UUa E) (σ : Rp (GLv (Fin (2 * Rank.r)) w)) (y : σ.Y) : Prop :=
  ∀ z (h : j z ∈ L.K), σ.π z y = (L.χ ⟨j z, h⟩ : ℂ) • y
end chr
def UnitaryCohomologyFiniteSpanning : Prop := UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E (2 * Rank.r) → ∀ (wt : (E →+* ℂ) → Fin (2 * Rank.r) → ℤ) (V : Type) [AddCommGroup V]
  [Module ℂ V] (ρ : Representation ℂ (UUq E) V) (L : Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : L.Act T), IsUnitaryGroupWeightRep wt ρ → UnitaryProductLevel L S → (∃ w ∈ S, TypeAt L w) → ∀ k,
  ∃ s : Finset (coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k), (∀ x, ∃ z : coefficientCohomology a ρ (rationalToAdelicUnitary₂ E) k → ℂ, x = ∑ y ∈ s, algebraMap ℂ T (z y) • y) ∧
    ∀ x ∈ s, x ≠ 0 ∧ ∃ σ : ∀ w : Pl E, Rp (GLv (Fin (2 * Rank.r)) w),
      (∀ w j, cP w ≠ w → IsLocalUnitaryEmbedding w j → (σ w).Good ∧ (w ∉ S → (σ w).Sph) ∧ (∃ y, y ≠ 0 ∧ IsoAt L j (σ w) y) ∧
        ∀ t z (c : ℂ), a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal →
          (∀ y, IsoAt L j (σ w) y → (σ w).π.asAlgebraHom z y = c • y) → t • x = algebraMap ℂ T c • x) ∧
      ∀ (θ : T → ℂ) (v v' : Pl E), (∀ t w n, w ∉ S → SphOp a w n t → t • x = algebraMap ℂ T (θ t) • x) → Aux S v v' →
        NoLowF a ρ S θ v → NoLowF a ρ S θ v' → k = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) ∧
        ∃ Pi : Cusp E (Fin (2 * Rank.r)), UnitaryTraceFormula.Coh wt Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w, cP w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (σ w) (Pi.loc w)
def ChrSOf : Prop := DeRhamInputs → DeRhamIsomorphism → HarmonicCuspFormsInject → CuspidalLevelClassesHarmonic → CohIso → HarmonicModuleStatement → UnitaryDatumExists → HtU → UnitaryGroupCusps → UnitaryCohomologyComparison → UnitarySupertraceFormula → UpU → UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.Up →
  UnitaryTraceFormula.Geo → EulerPoincareLefschetz → UnitaryWhittaker.IwasawaDecompositionAll → UnitaryWhittaker.UnitarySiegelSetAll → UnitaryWhittaker.THt → UnitaryWhittaker.UnitaryMeasureAll → UnitaryWhittaker.TDec → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → UnitaryCohomologyFiniteSpanning
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def wt4 (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (j : ℕ) (a : Fin (2 * Rank.r)) : ℤ := (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j (IwahoriModel.VH.ix4.symm a)
theorem wQ_tau_eq_neg {j : ℕ} (hj : j ≤ Rank.r) (i) : (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j ((UnitaryWhittaker.unitaryDatumH E Rank.r).τ i) = -(UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j i := by
  have := (UnitaryWhittaker.unitaryDatumH E Rank.r).neg i
  have n2 : (UnitaryWhittaker.unitaryDatumH E Rank.r).n = Rank.r := rfl
  unfold UnitaryWhittaker.UnitaryBorelDatum.maximalParabolicCocharacter₂
  rw [this, n2]
  split_ifs <;> push_cast at * <;> omega
theorem wt_lt_of_wQ_lt (j : ℕ) (a b) (h : (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j a < (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j b) : (UnitaryWhittaker.unitaryDatumH E Rank.r).wt a < (UnitaryWhittaker.unitaryDatumH E Rank.r).wt b := by
  unfold UnitaryWhittaker.UnitaryBorelDatum.maximalParabolicCocharacter₂ at h
  split_ifs at h <;> omega
variable {l : UnitaryWeight E} (u : UnitaryGroupDatum l)
def hh : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 ≃ₜ* AdelicUnitaryGroup E := u.g.e.symm.trans u.eH
theorem infinite_component_eq_conj_hh (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) :
    (z.1 i).1.val = u.c.val * (IwahoriModel.VH.reindexGL₃ (hh u z).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) * (u.c⁻¹).val := by
  have := u.inf (u.g.e.symm z) i
  simpa [hh] using this
theorem finite_component_eq_hh_map_snd (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) : (u.ef z.2).1.val = (hh u z).1.val.map Prod.snd := by
  have := u.fin (u.g.e.symm z)
  simpa [hh] using this
theorem toAdelicUnitary_mul (z z') : hh u (z * z') = hh u z * hh u z' := map_mul _ _ _
def cf (Z : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ := (u.c⁻¹).val * Z * u.c.val
theorem c_inv_mul_c : (u.c⁻¹).val * u.c.val = 1 := Units.inv_mul _
theorem c_mul_c_inv : u.c.val * (u.c⁻¹).val = 1 := Units.mul_inv _
theorem c_inv_eq_conjTranspose : (u.c⁻¹).val = u.c.valᴴ := by
  have := u.uc
  calc (u.c⁻¹).val = (u.c.valᴴ * u.c.val) * (u.c⁻¹).val := by rw [this, one_mul]
    _ = _ := by rw [mul_assoc, c_mul_c_inv, mul_one]
theorem changeFrame_mul (Z Z') : cf u (Z * Z') = cf u Z * cf u Z' := by
  simp only [cf]
  calc _ = (u.c⁻¹).val * Z * (u.c.val * (u.c⁻¹).val) * Z' * u.c.val := by rw [c_mul_c_inv]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]
theorem changeFrame_one₂ : cf u 1 = 1 := by simp [cf, c_inv_mul_c]
theorem changeFrame_add (Z Z') : cf u (Z + Z') = cf u Z + cf u Z' := by simp only [cf, mul_add, add_mul]
theorem changeFrame_sub (Z Z') : cf u (Z - Z') = cf u Z - cf u Z' := by simp only [cf, mul_sub, sub_mul]
theorem changeFrame_smul (s : ℂ) (Z) : cf u (s • Z) = s • cf u Z := by simp only [cf, Matrix.mul_smul, Matrix.smul_mul]
def fc (W : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ := u.c.val * W * (u.c⁻¹).val
theorem changeFrame_changeFrameInv (W) : cf u (fc u W) = W := by
  simp only [cf, fc]
  calc _ = ((u.c⁻¹).val * u.c.val) * W * ((u.c⁻¹).val * u.c.val) := by simp only [mul_assoc]
    _ = W := by rw [c_inv_mul_c]; simp
theorem changeFrameInv_changeFrame (Z) : fc u (cf u Z) = Z := by
  simp only [cf, fc]
  calc _ = (u.c.val * (u.c⁻¹).val) * Z * (u.c.val * (u.c⁻¹).val) := by simp only [mul_assoc]
    _ = Z := by rw [c_mul_c_inv]; simp
theorem hermitian_cf_conjTranspose (Z) : cf u Zᴴ = (cf u Z)ᴴ := by
  simp only [cf, Matrix.conjTranspose_mul, c_inv_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, mul_assoc]
theorem hermitian_fc_conjTranspose (W) : fc u Wᴴ = (fc u W)ᴴ := by
  simp only [fc, Matrix.conjTranspose_mul, c_inv_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, mul_assoc]
theorem eq_of_cf_eq₂ {Z Z'} (h : cf u Z = cf u Z') : Z = Z' := by rw [← changeFrameInv_changeFrame u Z, h, changeFrameInv_changeFrame]
theorem cf_eq_reix_hh_map (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) :
    cf u (z.1 i).1.val = (IwahoriModel.VH.reindexGL₃ (hh u z).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) := by
  rw [infinite_component_eq_conj_hh u z i]; exact changeFrame_changeFrameInv u _
theorem changeFrame_toAdelicUnitary_apply (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    cf u (z.1 i).1.val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i) (UnitaryLift.mat (hh u z) a b) := by
  rw [cf_eq_reix_hh_map u z i]
  simp [IwahoriModel.VH.reindexGL₃, Matrix.map_apply, UnitaryLift.mat]
theorem isEmpty_realPlaces : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem rk_ext {x y : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E} (h : ∀ w, x.2 w = y.2 w) : x = y :=
  have := isEmpty_realPlaces (E := E)
  Prod.ext (funext fun w => isEmptyElim w) (funext h)
theorem isRealComponentInParabolic_hh_iff (j : ℕ) (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) :
    IsRealComponentInParabolic j (hh u z) ↔ ∀ i, Sh (wt4 E j) (cf u (z.1 i).1.val) := by
  constructor
  · intro h i a b l
    have e := changeFrame_toAdelicUnitary_apply u z i (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b)
    simp only [Equiv.apply_symm_apply] at e
    rw [e]
    have := h _ _ l
    show (UnitaryLift.mat (hh u z) _ _).1.2 (u.pl i) = 0
    rw [this]; rfl
  · intro h a b l
    refine rk_ext fun w => ?_
    have e := changeFrame_toAdelicUnitary_apply u z (u.pl.symm w) a b
    simp only [Equiv.apply_symm_apply] at e
    have h0 := h (u.pl.symm w) (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) (by simpa [wt4] using l)
    rw [e] at h0
    exact h0
end AutomorphicCohomology.UnitaryWeightGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l)
theorem unitary_iff_cf_unitary {Z : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ} : Zᴴ * Z = 1 ↔ (cf u Z) * (cf u Z)ᴴ = 1 := by
  rw [← hermitian_cf_conjTranspose, ← changeFrame_mul, mul_eq_one_comm]
  constructor
  · intro h; rw [h, changeFrame_one₂]
  · intro h; exact eq_of_cf_eq₂ u (h.trans (changeFrame_one₂ u).symm)
theorem reix_apply_ix4 {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b) :
    (IwahoriModel.VH.reindexGL₃ g).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = g.val a b := by
  simp [IwahoriModel.VH.reindexGL₃]
theorem reix_eq_submatrix {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A) :
    (IwahoriModel.VH.reindexGL₃ g).val = g.val.submatrix IwahoriModel.VH.ix4.symm IwahoriModel.VH.ix4.symm := by
  ext a b
  obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective a
  obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective b
  simp [reix_apply_ix4]
theorem cf_eq_submatrix_map (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) :
    cf u (z.1 i).1.val = ((GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i))) (hh u z).1).val.submatrix IwahoriModel.VH.ix4.symm IwahoriModel.VH.ix4.symm := by
  rw [cf_eq_reix_hh_map, reix_eq_submatrix]; rfl
theorem fst_mem_K_of_hh_mem_KU {z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h : hh u z ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) : z.1 ∈ u.S.K := by
  rw [u.set.K]
  intro i
  rw [unitary_iff_cf_unitary u, cf_eq_submatrix_map u, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have h1 := (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 (Subgroup.mem_subgroupOf.1 h)).1.2 (u.pl i)
  have h2 : _ * _ = _ := h1
  rw [h2, Matrix.submatrix_one_equiv]
theorem mem_integralGL_of_reix_mem {v : AdelicSymplecticBasics.Pl E} {X : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AdelicSymplecticBasics.Fv E v)} (h : IwahoriModel.VH.reindexGL₃ X ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) : X ∈ SymplecticTransfer.IntegralGLSubgroup v (UnitaryLift.EvenUnitaryIndex Rank.r) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup] at h ⊢
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := h.1 (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)
    rwa [reix_apply_ix4] at this
  · have := h.2 (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)
    rwa [← map_inv, reix_apply_ix4] at this
theorem hh_mem_KU_of_mem {z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h1 : z.1 ∈ u.S.K) (h2 : z.2 ∈ u.Kf) : hh u z ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) := by
  have := isEmpty_realPlaces (E := E)
  refine Subgroup.mem_subgroupOf.2 (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => isEmptyElim w, fun w => ?_⟩, fun v => ?_⟩)
  · have h3 := (u.set.K _).1 h1 (u.pl.symm w)
    rw [unitary_iff_cf_unitary u, cf_eq_submatrix_map u, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] at h3
    simp only [Equiv.apply_symm_apply] at h3
    have := congrArg (fun M => M.submatrix IwahoriModel.VH.ix4 IwahoriModel.VH.ix4) h3
    have h5 : ((hh u z).1.val.map (LocalHarmonicAnalysis.FlathNumberField.eC w)) * ((hh u z).1.val.map (LocalHarmonicAnalysis.FlathNumberField.eC w))ᴴ = 1 := by simpa using this
    exact h5
  · have h3 : u.ef z.2 ∈ IwahoriModel.VH.unitaryProductLevel₂ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := h2
    have h4 := Subgroup.mem_iInf.1 h3 v
    apply mem_integralGL_of_reix_mem
    convert Subgroup.mem_comap.1 h4 using 1
    refine congrArg IwahoriModel.VH.reindexGL₃ (Units.ext ?_)
    show (hh u z).1.val.map _ = (u.ef z.2).1.val.map _
    rw [finite_component_eq_hh_map_snd]; rfl
theorem star_realAdele_eq_self (t : ℝ) : star (LocalHarmonicAnalysis.FlathNumberField.eA t : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) = LocalHarmonicAnalysis.FlathNumberField.eA t := by
  show (star (algebraMap ℝ (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (Real.exp t)), star (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = (algebraMap ℝ (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (Real.exp t), 1)
  rw [star_one]
  congr 1
  exact Prod.ext (funext fun w => star_trivial _) (funext fun w => Complex.conj_ofReal _)
def dH (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] {j : ℕ} (hj : j ≤ Rank.r) (t : ℝ) : AdelicUnitaryGroup E :=
  UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t * (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j i)) (by
    ext1 a b
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, (UnitaryWhittaker.unitaryDatumH E Rank.r).hS a b]
    split_ifs with h
    · subst h
      simp only [Pi.star_apply, star_realAdele_eq_self, mul_one, ← LocalHarmonicAnalysis.FlathNumberField.e_add, wQ_tau_eq_neg hj]
      have : (t * ((UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j a : ℝ) + t * (((-(UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j a : ℤ)) : ℝ)) = 0 := by push_cast; ring
      rw [this]
      simp [LocalHarmonicAnalysis.FlathNumberField.eA]
    · simp)
theorem dH_val_eq_diagonal {j : ℕ} (hj : j ≤ Rank.r) (t : ℝ) : (dH E hj t).1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t * (UnitaryWhittaker.unitaryDatumH E Rank.r).maximalParabolicCocharacter₂ j i) := rfl
theorem eC_eA_eq_exp (w) (t : ℝ) : LocalHarmonicAnalysis.FlathNumberField.eC w (LocalHarmonicAnalysis.FlathNumberField.eA t : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) = ((Real.exp t : ℝ) : ℂ) := rfl
theorem cf_dH_eq_diagonal_exp {j : ℕ} (hj : j ≤ Rank.r) (t : ℝ) (i) : cf u (((hh u).symm (dH E hj t)).1 i).1.val =
    diagonal fun a => ((Real.exp (t * wt4 E j a) : ℝ) : ℂ) := by
  rw [cf_eq_reix_hh_map]
  simp only [ContinuousMulEquiv.apply_symm_apply]
  ext a b
  obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective a
  obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective b
  rw [Matrix.map_apply, reix_apply_ix4, dH_val_eq_diagonal]
  by_cases e : a = b
  · subst e
    simp [eC_eA_eq_exp, wt4]
  · simp [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ (IwahoriModel.VH.ix4.injective.ne e)]
theorem hh_symm_dH_snd_eq_one {j : ℕ} (hj : j ≤ Rank.r) (t : ℝ) : ((hh u).symm (dH E hj t)).2 = 1 := by
  apply u.ef.injective
  rw [map_one]
  refine Subtype.ext (Units.ext ?_)
  rw [finite_component_eq_hh_map_snd]
  simp only [ContinuousMulEquiv.apply_symm_apply, dH_val_eq_diagonal]
  ext a b
  by_cases e : a = b
  · subst e
    simp [LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e]
end AutomorphicCohomology.UnitaryWeightGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l) {j : ℕ}
abbrev AA {l : UnitaryWeight E} (u : UnitaryGroupDatum l) := u.A.I → Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ
variable (j) in
def lpS : Submodule ℝ (AA u) where
  carrier := {Z | ∀ i, Sh (wt4 E j) (cf u (Z i))}
  zero_mem' := fun i a b l => by simp [cf]
  add_mem' := fun {Z Z'} h h' i => by
    simp only [Pi.add_apply, changeFrame_add]; exact (h i).add (h' i)
  smul_mem' := fun s Z h i => by
    have : (s • Z) i = (s : ℂ) • Z i := by ext; simp
    rw [this, changeFrame_smul]; exact (h i).smul _
theorem lp_one : (1 : AA u) ∈ lpS u j := fun i => by
  show Sh _ (cf u 1)
  rw [changeFrame_one₂]; exact Sh.one
theorem lp_mul {Z Z' : AA u} (h : Z ∈ lpS u j) (h' : Z' ∈ lpS u j) : Z * Z' ∈ lpS u j := fun i => by
  show Sh _ (cf u (Z i * Z' i))
  rw [changeFrame_mul]; exact (h i).mul (h' i)
theorem lp_pow {Z : AA u} (h : Z ∈ lpS u j) (n : ℕ) : Z ^ n ∈ lpS u j := by
  induction n with
  | zero => simpa using lp_one u
  | succ n ih => rw [pow_succ]; exact lp_mul u ih h
theorem lp_exp {Z : AA u} (h : Z ∈ lpS u j) : NormedSpace.exp Z ∈ lpS u j := by
  have cl : IsClosed (lpS u j : Set (AA u)) := Submodule.closed_of_finiteDimensional _
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z
  exact cl.mem_of_tendsto hs.tendsto_sum_nat (.of_forall fun n => sum_mem fun k _ => Submodule.smul_mem _ _ (lp_pow u h k))
variable (j) in
def Psub : Subgroup u.A.ArchimedeanUnitaryProduct where
  carrier := {x | ∀ i, Sh (wt4 E j) (cf u (x i).1.val)}
  one_mem' := fun i => by
    show Sh _ (cf u 1)
    rw [changeFrame_one₂]; exact Sh.one
  mul_mem' := fun {x y} h h' i => by
    show Sh _ (cf u ((x i).1.val * (y i).1.val))
    rw [changeFrame_mul]; exact (h i).mul (h' i)
  inv_mem' := fun {x} h i => by
    let g : GL (Fin (2 * Rank.r)) ℂ := u.c⁻¹ * (x i).1 * u.c
    have h1 : Sh (wt4 E j) g.val := h i
    have h2 := Sh.inv h1
    have e0 : g⁻¹ = u.c⁻¹ * (x i).1⁻¹ * u.c := by simp only [g, _root_.mul_inv_rev, inv_inv, mul_assoc]
    have e : (g⁻¹).val = cf u ((x⁻¹ i).1.val) := by
      rw [e0]; simp only [Units.val_mul, cf]; rfl
    rwa [e] at h2
theorem r_lp {x : u.A.ArchimedeanUnitaryProduct} (h : x ∈ Psub u j) : u.S.r x ∈ lpS u j := fun i => by
  rw [u.r]; exact h i
theorem ex_mem (Z : u.S.g) (h : Z.1 ∈ lpS u j) (t) : u.S.ex Z t ∈ Psub u j := fun i => by
  have e : ((u.S.ex Z t) i).1.val = u.S.r (u.S.ex Z t) i := (u.r _ _).symm
  rw [e, u.S.r_ex]
  exact lp_exp u (Submodule.smul_mem _ t h) i
def HermitianMatrixAtPlace (i : u.A.I) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ := cf u (u.A.S i)
theorem J_supp (hj : j ≤ Rank.r) (i a b) (h : HermitianMatrixAtPlace u i a b ≠ 0) : wt4 E j a + wt4 E j b = 0 := by
  have h1 : ((((hh u).symm (dH E hj 1)).1 i).1.val) * u.A.S i * (((hh u).symm (dH E hj 1)).1 i).1.valᴴ = u.A.S i :=
    (((hh u).symm (dH E hj 1)).1 i).2
  have h2 := congrArg (cf u) h1
  rw [changeFrame_mul, changeFrame_mul, hermitian_cf_conjTranspose, cf_dH_eq_diagonal_exp u hj, Matrix.diagonal_conjTranspose] at h2
  have h3 := congrFun (congrFun h2 a) b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, one_mul] at h3
  have h4 : (((Real.exp (wt4 E j a) * Real.exp (wt4 E j b) : ℝ) : ℂ)) = 1 := by
    refine mul_right_cancel₀ h ?_
    rw [one_mul, Complex.ofReal_mul]
    simp only [HermitianMatrixAtPlace]
    linear_combination h3
  have h5 : Real.exp ((wt4 E j a : ℝ) + wt4 E j b) = 1 := by
    rw [Real.exp_add]; exact_mod_cast h4
  have h6 := Real.exp_eq_one_iff _ |>.1 h5
  exact_mod_cast h6
theorem g_iff {Z : AA u} : Z ∈ u.S.g ↔ ∀ i, cf u (Z i) * HermitianMatrixAtPlace u i + HermitianMatrixAtPlace u i * (cf u (Z i))ᴴ = 0 := by
  rw [u.memLieAlgebraIff]
  refine forall_congr' fun i => ?_
  rw [HermitianMatrixAtPlace, ← hermitian_cf_conjTranspose, ← changeFrame_mul, ← changeFrame_mul, ← changeFrame_add]
  constructor
  · intro h; rw [h]; simp [cf]
  · intro h; exact eq_of_cf_eq₂ u (h.trans (by simp [cf]))
variable (j) in
def grZ (f : ℤ → ℝ) (Z : AA u) : AA u := fun i => fc u (gr (wt4 E j) f (cf u (Z i)))
theorem grZ_mem_lieAlgebra (hj : j ≤ Rank.r) (f) {Z : AA u} (h : Z ∈ u.S.g) : grZ u j f Z ∈ u.S.g :=
  (g_iff u).2 fun i => by
    simp only [grZ, changeFrame_changeFrameInv]
    exact gr_form (J_supp u hj i) ((g_iff u).1 h i) f
variable (j) in
def DiagonalWeightElement : AA u := fun i => fc u (diagonal fun a => (wt4 E j a : ℂ))
theorem AD_g (hj : j ≤ Rank.r) : DiagonalWeightElement u j ∈ u.S.g := (g_iff u).2 fun i => by
  simp only [DiagonalWeightElement, changeFrame_changeFrameInv, Matrix.diagonal_conjTranspose]
  ext a b
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : HermitianMatrixAtPlace u i a b = 0
  · simp [h]
  · have := J_supp u hj i a b h
    have e : (wt4 E j a : ℂ) + (wt4 E j b : ℂ) = 0 := by exact_mod_cast this
    simp only [Pi.star_apply, Complex.star_def, map_intCast, Matrix.zero_apply]
    linear_combination (HermitianMatrixAtPlace u i a b) * e
theorem AD_herm (i) : (DiagonalWeightElement u j i)ᴴ = DiagonalWeightElement u j i := by
  simp only [DiagonalWeightElement]
  rw [← hermitian_fc_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 2
  funext a
  simp
theorem diag_sh (φ : Fin (2 * Rank.r) → ℂ) : Sh (wt4 E j) (diagonal φ) := fun a b l =>
  Matrix.diagonal_apply_ne _ (by rintro rfl; exact lt_irrefl _ l)
theorem AD_lp : DiagonalWeightElement u j ∈ lpS u j := fun i => by
  simp only [DiagonalWeightElement, changeFrame_changeFrameInv]; exact diag_sh _
end AutomorphicCohomology.UnitaryWeightGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l) {j : ℕ}
theorem ex_AD (A0 : u.S.g) (hA : A0.1 = DiagonalWeightElement u j) (t : ℝ) (i) : u.S.r (u.S.ex A0 t) i = fc u (diagonal fun a => ((Real.exp (t * wt4 E j a) : ℝ) : ℂ)) := by
  letI : NormedAlgebra ℚ (AA u) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Continuous (Pi.evalRingHom (fun _ : u.A.I => Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) i) := continuous_apply i
  have e1 := NormedSpace.map_exp (Pi.evalRingHom (fun _ : u.A.I => Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) i) hc (t • DiagonalWeightElement u j)
  have e1' : u.S.r (u.S.ex A0 t) i = NormedSpace.exp ((t • DiagonalWeightElement u j) i) := by
    rw [u.S.r_ex, hA]; exact e1
  have e2 : (t • DiagonalWeightElement u j) i = u.c.val * (diagonal fun a => ((t * wt4 E j a : ℝ) : ℂ)) * (u.c.val)⁻¹ := by
    have h0 : (u.c.val)⁻¹ = (u.c⁻¹).val := (Matrix.coe_units_inv u.c).symm
    have d : (diagonal fun a => ((t * wt4 E j a : ℝ) : ℂ)) = (t : ℂ) • diagonal fun a => (wt4 E j a : ℂ) := by
      ext a b
      by_cases h : a = b
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [h0, d]
    show t • fc u _ = _
    simp only [fc, Matrix.mul_smul, Matrix.smul_mul]
    ext a b
    simp
  have e3 : (u.c.val)⁻¹ = (u.c⁻¹).val := (Matrix.coe_units_inv u.c).symm
  rw [e1', e2, Matrix.exp_conj _ _ u.c.isUnit, Matrix.exp_diagonal, e3]
  simp only [fc]
  congr 3
  funext a
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
theorem ex_eq (hj : j ≤ Rank.r) (A0 : u.S.g) (hA : A0.1 = DiagonalWeightElement u j) (t : ℝ) : (u.S.ex A0 t, (1 : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) = (hh u).symm (dH E hj t) := by
  refine Prod.ext (funext fun i => Subtype.ext (Units.ext ?_)) (hh_symm_dH_snd_eq_one u hj t).symm
  have e : ((u.S.ex A0 t) i).1.val = u.S.r (u.S.ex A0 t) i := (u.r _ _).symm
  apply eq_of_cf_eq₂ u
  rw [e, ex_AD u A0 hA, changeFrame_changeFrameInv, cf_dH_eq_diagonal_exp]
theorem cf_ex_eq_diagonal_exp (hj : j ≤ Rank.r) (A0 : u.S.g) (hA : A0.1 = DiagonalWeightElement u j) (t : ℝ) (i) : cf u (u.S.r (u.S.ex A0 t) i) =
    diagonal fun a => ((Real.exp (t * wt4 E j a) : ℝ) : ℂ) := by
  rw [ex_AD u A0 hA, changeFrame_changeFrameInv]
theorem exists_iwasawa_decomposition_Psub (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E Rank.r)) (x : u.A.ArchimedeanUnitaryProduct) : ∃ p ∈ Psub u j, ∃ k ∈ u.S.K, x = p * k := by
  obtain ⟨b, k, hk, hb, e⟩ := hI.2 (hh u (x, 1))
  have e2 : (x, (1 : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) = (hh u).symm b * (hh u).symm k := by
    rw [← map_mul, ← e]; simp
  refine ⟨((hh u).symm b).1, ?_, ((hh u).symm k).1, fst_mem_K_of_hh_mem_KU u (z := (hh u).symm k) (by simpa using hk), congrArg Prod.fst e2⟩
  refine (isRealComponentInParabolic_hh_iff u j _).1 fun a c l => ?_
  simp only [ContinuousMulEquiv.apply_symm_apply]
  rw [hb a c (wt_lt_of_wQ_lt j a c l)]
  rfl
theorem adj_sh {k : u.A.ArchimedeanUnitaryProduct} (hP : k ∈ Psub u j) (hk : k ∈ u.S.K) (i) : Sh (wt4 E j) (cf u (k i).1.val)ᴴ := by
  have hu := (u.set.K k).1 hk i
  have e : (k i).1.valᴴ = (k⁻¹ i).1.val := left_inv_eq_right_inv hu (Units.mul_inv _)
  rw [← hermitian_cf_conjTranspose, e]
  exact (inv_mem hP) i
theorem cen_thm (hj : j ≤ Rank.r) (A0 : u.S.g) (hA : A0.1 = DiagonalWeightElement u j) {k : u.A.ArchimedeanUnitaryProduct} (hP : k ∈ Psub u j) (hk : k ∈ u.S.K) (t : ℝ) :
    k * u.S.ex A0 t = u.S.ex A0 t * k := by
  apply u.S.emb.injective
  rw [map_mul, map_mul]
  funext i
  apply eq_of_cf_eq₂ u
  simp only [Pi.mul_apply, changeFrame_mul, cf_ex_eq_diagonal_exp u hj A0 hA, u.r k]
  exact comm_of (hP i) (adj_sh u hP hk i) fun z => ((Real.exp (t * z) : ℝ) : ℂ)
def fZ (k : ℤ) : ℝ := if k < 0 then 0 else if k = 0 then 1 else 2
theorem fZ_neg (k : ℤ) : fZ (-k) - 1 = -(fZ k - 1) := by
  unfold fZ
  split_ifs <;> first | omega | norm_num
theorem gr_skew {w : Fin (2 * Rank.r) → ℤ} {W : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ} (h : Wᴴ = W) : (gr w fZ W - W)ᴴ = -(gr w fZ W - W) := by
  ext a b
  have e : star (W b a) = W a b := by
    have := congrFun (congrFun h a) b
    simpa only [Matrix.conjTranspose_apply] using this
  have e2 : fZ (w b - w a) - 1 = -(fZ (w a - w b) - 1) := by
    rw [← fZ_neg]; congr 2; ring
  have e3 : ((fZ (w b - w a) : ℝ) : ℂ) - 1 = -(((fZ (w a - w b) : ℝ) : ℂ) - 1) := by exact_mod_cast e2
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, gr_apply, star_sub, star_mul', e,
    Complex.star_def, Complex.conj_ofReal]
  linear_combination (W a b) * e3
theorem lie_thm (hj : j ≤ Rank.r) (y) : ∃ Z : u.S.g, Z.1 ∈ lpS u j ∧ InCompactLieAlgebra₂ u.S (Z.1 - noncompactCombination u.S y) := by
  obtain ⟨h1, h2⟩ := (u.lie.herm (noncompactCombination u.S y)).1 ⟨y, rfl⟩
  have hZ := grZ_mem_lieAlgebra u hj fZ h1
  refine ⟨⟨_, hZ⟩, fun i => ?_, (u.lie.skew _).2 ⟨Submodule.sub_mem _ hZ h1, fun i => ?_⟩⟩
  · simp only [grZ, changeFrame_changeFrameInv]
    exact gr_sh (fun k hk => by simp [fZ, hk]) _
  · apply eq_of_cf_eq₂ u
    rw [hermitian_cf_conjTranspose]
    have e : cf u ((grZ u j fZ (noncompactCombination u.S y) - noncompactCombination u.S y) i) = gr (wt4 E j) fZ (cf u (noncompactCombination u.S y i)) - cf u (noncompactCombination u.S y i) := by
      simp only [Pi.sub_apply, changeFrame_sub, grZ, changeFrame_changeFrameInv]
    have cn : ∀ M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ, cf u (-M) = -cf u M := fun M => by simp only [cf, Matrix.mul_neg, Matrix.neg_mul]
    change (cf u ((grZ u j fZ (noncompactCombination u.S y) - noncompactCombination u.S y) i))ᴴ = cf u (-((grZ u j fZ (noncompactCombination u.S y) - noncompactCombination u.S y) i))
    rw [cn, e]
    exact gr_skew (by rw [← hermitian_cf_conjTranspose, h2])
theorem ad_thm (A0 : u.S.g) (hA : A0.1 ∈ lpS u j) {Z : AA u} (hZ : Z ∈ lpS u j) (t : ℝ) :
    u.S.r (u.S.ex A0 (-t)) * Z * u.S.r (u.S.ex A0 t) ∈ lpS u j :=
  lp_mul u (lp_mul u (r_lp u (ex_mem u A0 hA _)) hZ) (r_lp u (ex_mem u A0 hA _))
theorem conj_mem_lpS_of_mem_Psub {m : u.A.ArchimedeanUnitaryProduct} (hm : m ∈ Psub u j) {Z : AA u} (hZ : Z ∈ lpS u j) :
    u.S.r m * Z * u.S.r m⁻¹ ∈ lpS u j :=
  lp_mul u (lp_mul u (r_lp u hm) hZ) (r_lp u (inv_mem hm))
theorem commute_diagonalWeightElement_of_inK {Z : AA u} (hZ : Z ∈ lpS u j) (hK : InCompactLieAlgebra₂ u.S Z) : Z * DiagonalWeightElement u j = DiagonalWeightElement u j * Z := by
  obtain ⟨-, h2⟩ := (u.lie.skew _).1 hK
  funext i
  apply eq_of_cf_eq₂ u
  simp only [Pi.mul_apply, changeFrame_mul, DiagonalWeightElement, changeFrame_changeFrameInv]
  have h3 : (cf u (Z i))ᴴ = -cf u (Z i) := by
    rw [← hermitian_cf_conjTranspose, h2]; simp [cf]
  have h4 : Sh (wt4 E j) (cf u (Z i))ᴴ := by
    rw [h3]
    simpa using (hZ i).smul (-1)
  exact comm_of (hZ i) h4 fun z => (z : ℂ)
def par (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E Rank.r)) (hj : j ≤ Rank.r) : ParabolicData u.S where
  P := Psub u j
  a := ((u.lie.herm (DiagonalWeightElement u j)).2 ⟨AD_g u hj, fun i => AD_herm u i⟩).choose
  A0 := ⟨DiagonalWeightElement u j, AD_g u hj⟩
  hA := ((u.lie.herm (DiagonalWeightElement u j)).2 ⟨AD_g u hj, fun i => AD_herm u i⟩).choose_spec.symm
  mem := ex_mem u ⟨DiagonalWeightElement u j, AD_g u hj⟩ (AD_lp u)
  iw := exists_iwasawa_decomposition_Psub u hI
  cen := fun k hP hk t => cen_thm u hj ⟨DiagonalWeightElement u j, AD_g u hj⟩ rfl hP hk t
  lp := lpS u j
  lp_ex := ex_mem u
  lie := lie_thm u hj
  ad := fun Z hZ t => ad_thm u ⟨DiagonalWeightElement u j, AD_g u hj⟩ (AD_lp u) hZ t
  kc := fun Z hZ hK => commute_diagonalWeightElement_of_inK u hZ hK
  adK := fun m hm _ Z hZ => conj_mem_lpS_of_mem_Psub u hm hZ
theorem trace_cf (Y : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) : (cf u Y).trace = Y.trace := by
  rw [cf, Matrix.trace_mul_comm, ← mul_assoc, c_mul_c_inv, one_mul]
theorem parabolic_property_of_iwasawa (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E Rank.r)) (hj : j ≤ Rank.r) : (par u (j := j) hI hj).IsContracting := by
  intro t ht y y' Z hZ h1 h2
  obtain ⟨c, c0, hn⟩ := u.lie.nrm
  rw [hn y, hn y']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c0.le
  have hY := ((u.lie.herm (noncompactCombination u.S y)).1 ⟨y, rfl⟩).2 i
  have hY' := ((u.lie.herm (noncompactCombination u.S y')).1 ⟨y', rfl⟩).2 i
  have s1 := ((u.lie.skew _).1 h1).2 i
  have s2 := ((u.lie.skew _).1 h2).2 i
  have tr : ∀ Y : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ, (Yᴴ * Y).trace.re = ((cf u Y)ᴴ * cf u Y).trace.re := fun Y => by
    rw [← hermitian_cf_conjTranspose, ← changeFrame_mul, trace_cf]
  rw [tr (noncompactCombination u.S y' i), tr (noncompactCombination u.S y i)]
  have cn : ∀ M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ, cf u (-M) = -cf u M := fun M => by simp [cf]
  have e0 : cf u ((u.S.r (u.S.ex (par u (j := j) hI hj).A0 (-t)) * Z.1 * u.S.r (u.S.ex (par u (j := j) hI hj).A0 t)) i) =
      gr (wt4 E j) (fun k => Real.exp (-(t * k))) (cf u (Z.1 i)) := by
    simp only [Pi.mul_apply, changeFrame_mul, cf_ex_eq_diagonal_exp u hj (par u (j := j) hI hj).A0 rfl, neg_mul]
    exact gr_diag t _
  refine trace_hermitian_part_contraction ht (hZ i) ?_ ?_ ?_ ?_
  · rw [← hermitian_cf_conjTranspose, hY]
  · rw [← hermitian_cf_conjTranspose, hY']
  · have := congrArg (cf u) s1
    rw [hermitian_cf_conjTranspose] at this
    simpa only [Pi.sub_apply, changeFrame_sub, cn, Pi.neg_apply] using this
  · have := congrArg (cf u) s2
    rw [hermitian_cf_conjTranspose] at this
    simp only [Pi.sub_apply, changeFrame_sub, cn] at this
    rw [e0] at this
    exact this
end AutomorphicCohomology.UnitaryWeightGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l)
theorem hh_mem_of_mem_latt {γ : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h : γ ∈ latticeImage u.g) : hh u γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) := by
  obtain ⟨x, hx, rfl⟩ := h
  have : hh u (u.g.e x) = u.eH x := by simp [hh]
  show hh u (u.g.e x) ∈ _
  rw [this]
  exact (u.lat x).1 hx
theorem hh_symm_mem_latt {γ : AdelicUnitaryGroup E} (h : γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) : (hh u).symm γ ∈ latticeImage u.g := by
  refine ⟨u.eH.symm γ, (u.lat _).2 (by simpa using h), ?_⟩
  simp [hh]
  rfl
theorem kk_mem_K_and_mul_inv_mem_P (p : ParabolicData u.S) (x : u.A.ArchimedeanUnitaryProduct) : p.kk x ∈ u.S.K ∧ x * (p.kk x)⁻¹ ∈ p.P := by
  have h := (p.iw x).choose_spec
  have h2 := h.2.choose_spec
  refine ⟨h2.1, ?_⟩
  have e : x * (p.kk x)⁻¹ = (p.iw x).choose := by
    show x * (h.2.choose)⁻¹ = _
    nth_rw 1 [h2.2]
    simp
  rw [e]; exact h.1
variable (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E Rank.r)) {b : Fin Rank.r → AdelicUnitaryGroup E → ℝ}
theorem flow_toAdelicUnitary {j : ℕ} (hj : j ≤ Rank.r) (x t) : let k := (par u hI hj).kk x.1
    let z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 := (x.1 * k⁻¹, x.2)
    hh u x = hh u z * hh u (k, 1) ∧ hh u ((par u hI hj).flow t x) = hh u z * dH E hj t * hh u (k, 1) := by
  intro k z
  have e1 : x = z * (k, 1) := Prod.ext (by simp [z]) (by simp [z])
  have e2 : (par u hI hj).flow t x = z * (u.S.ex (par u hI hj).A0 t, 1) * (k, 1) := Prod.ext rfl (by simp [z, ParabolicData.flow])
  refine ⟨by rw [← toAdelicUnitary_mul, ← e1], ?_⟩
  rw [e2, toAdelicUnitary_mul, toAdelicUnitary_mul, ex_eq u hj _ rfl t]
  simp
theorem z_inf {j : ℕ} (hj : j ≤ Rank.r) (x : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) :
    IsRealComponentInParabolic j (hh u (x.1 * ((par u hI hj).kk x.1)⁻¹, x.2)) :=
  (isRealComponentInParabolic_hh_iff u j _).2 (kk_mem_K_and_mul_inv_mem_P u (par u hI hj) x.1).2
theorem hh_kk_mem_KU {j : ℕ} (hj : j ≤ Rank.r) (x : u.A.ArchimedeanUnitaryProduct) : hh u ((par u hI hj).kk x, 1) ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) :=
  hh_mem_KU_of_mem u (kk_mem_K_and_mul_inv_mem_P u _ x).1 (one_mem _)
theorem continuous_one_add_log_height (hH : UnitaryWhittaker.StHt E (UnitaryLift.EvenUnitaryIndex Rank.r)) : Continuous fun z : AdelicUnitaryGroup E => 1 + Real.log (UnitaryWhittaker.ht z.1) + Real.log (UnitaryWhittaker.ht z.1⁻¹) := by
  have hc := hH.2.2.1
  have a : Continuous fun z : AdelicUnitaryGroup E => z.1 := continuous_subtype_val
  have h1 : Continuous fun z : AdelicUnitaryGroup E => UnitaryWhittaker.ht z.1 := hc.comp a
  have h2 : Continuous fun z : AdelicUnitaryGroup E => UnitaryWhittaker.ht z.1⁻¹ := hc.comp a.inv
  exact (continuous_const.add (h1.log fun z => (zero_lt_one.trans_le (hH.1 _)).ne')).add (h2.log fun z => (zero_lt_one.trans_le (hH.1 _)).ne')
def cusps (hH : UnitaryWhittaker.StHt E (UnitaryLift.EvenUnitaryIndex Rank.r)) (hb : IsotropicHeights (E := E) b) : Cusps u.S (latticeImage u.g) u.Kf Rank.r where
  par j := par u hI (j := j.val + 1) (by omega)
  b j x := b j (hh u x)
  ctr j := parabolic_property_of_iwasawa u hI _
  inv j γ hγ hP x := by
    rw [toAdelicUnitary_mul]
    exact hb.inv j _ (hh_mem_of_mem_latt u hγ) ((isRealComponentInParabolic_hh_iff u _ γ).2 hP) _
  uniq j γ hγ x h1 h2 := by
    rw [toAdelicUnitary_mul] at h2
    exact (isRealComponentInParabolic_hh_iff u _ γ).1 (hb.uniq j _ (hh_mem_of_mem_latt u hγ) _ h1 h2)
  right j k hk v hv x := by
    have e : ((x.1 * k, x.2 * v) : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) = x * (k, v) := rfl
    rw [e, toAdelicUnitary_mul]
    exact hb.right j _ (hh_mem_KU_of_mem u hk hv) _
  meas j y := by
    have hc : Continuous fun x : u.A.ArchimedeanUnitaryProduct => hh u (x, y) := (hh u).continuous.comp (continuous_id.prodMk continuous_const)
    exact (hb.cont j).measurable.comp hc.measurable
  lip Q hQ := by
    obtain ⟨C0, hC⟩ := hb.lip
    obtain ⟨B, hB⟩ := (hQ.image (hh u).continuous).exists_bound_of_continuousOn (continuous_one_add_log_height hH).continuousOn
    refine ⟨|C0| * B, fun j x q hq => ?_⟩
    rw [toAdelicUnitary_mul]
    refine (hC j _ _).trans ?_
    have h1 := hB _ ⟨q, hq, rfl⟩
    have h2 := le_abs_self C0
    have h3 := Real.norm_eq_abs _ ▸ h1
    calc _ ≤ |C0| * |1 + Real.log (UnitaryWhittaker.ht (hh u q).1) + Real.log (UnitaryWhittaker.ht (hh u q).1⁻¹)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  up j x t ht := by
    obtain ⟨e1, e2⟩ := flow_toAdelicUnitary u hI (j := j.val + 1) (by omega) x t
    show b j _ + t ≤ b j _
    rw [e1, e2, hb.right j _ (hh_kk_mem_KU u hI _ _), hb.right j _ (hh_kk_mem_KU u hI _ _)]
    exact hb.up j _ _ t (z_inf u hI _ x) rfl ht
  cmp j j' hne γ hγ x t ht h1 h2 := by
    obtain ⟨e1, e2⟩ := flow_toAdelicUnitary u hI (j := j.val + 1) (by omega) x t
    have h1' := h1
    have h2' := h2
    change 0 < b j (hh u x) at h1'
    change 0 < b j' (hh u (γ * x)) at h2'
    rw [e1, hb.right j _ (hh_kk_mem_KU u hI _ _)] at h1'
    rw [toAdelicUnitary_mul u γ x, e1, ← mul_assoc, hb.right j' _ (hh_kk_mem_KU u hI _ _)] at h2'
    show b j' (hh u (γ * x)) ≤ b j' (hh u (γ * _))
    rw [toAdelicUnitary_mul u γ x, toAdelicUnitary_mul u γ, e2, e1, ← mul_assoc, hb.right j' _ (hh_kk_mem_KU u hI _ _), ← mul_assoc (hh u γ) (_ * _),
      hb.right j' _ (hh_kk_mem_KU u hI _ _)]
    exact hb.cmp j j' hne _ (hh_mem_of_mem_latt u hγ) _ (dH E (j := j.val + 1) (by omega) t) t (z_inf u hI (j := j.val + 1) (by omega) x) rfl ht h1' h2'
  cpt T := by
    obtain ⟨Q, hQ, h⟩ := hb.cpt T
    refine ⟨(hh u).symm '' Q, hQ.image (hh u).symm.continuous, fun x hx => ?_⟩
    obtain ⟨γ, hγ, y, hy, e⟩ := h (hh u x) fun j γ hγ => by
      have := hx j _ (hh_symm_mem_latt u hγ)
      rwa [toAdelicUnitary_mul, ContinuousMulEquiv.apply_symm_apply] at this
    refine ⟨_, hh_symm_mem_latt u hγ, _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← map_mul, ← e]
    simp
end AutomorphicCohomology.UnitaryWeightGrading
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CuspidalTypeExistence
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicCohomology.InterleavedLatticeChain AutomorphicCohomology.CuspidalTypeStatements

theorem cuspidalType_exists_of_parts (hG : FsGrp) (hR : FsRad) (hC : FsChr) (hU : FsCusp) : FSEx := by
  intro F _ _ w n p k r₀ hp hw hn
  have hpw : ‖(p : Fv F w)‖ < 1 := by simpa using (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (p : 𝓞 F)).2 hw
  obtain ⟨hJ, hop, hle, hnorm, hdec⟩ := hG F w n p k r₀ hp hpw hn
  obtain ⟨hX, hunit, hsmul, htriv⟩ := hR F w n p k r₀ hp hpw hn
  obtain ⟨⟨lam, hlam⟩, honto, r₁, hdeep⟩ := hC F w n p k r₀ hp hpw hn
  have hcusp := hU F w n p k r₀ hp hpw hn
  have hSU : ∀ g : GLv (Fin (2 * n)) w, SgU g ↔ URs w n (g.val - 1) := fun g => by
    simp only [SgU, URs, Matrix.sub_apply, sub_eq_zero]
  refine ⟨PrincipalUnitFiltration w n (rr w n p k r₀), lam, UpperBlockRadicalPower w n (rr w n p k r₀), ?_⟩
  exact {
    opn := hop
    le := hle
    cusp := fun ψ hψ z c hc => by
      obtain ⟨u, hu, hz, hne⟩ := hcusp ψ hψ z c hc
      exact ⟨⟨u, hu⟩, hz, by rw [hlam]; exact hne⟩
    dec := fun g hg hP => by
      obtain ⟨m, hm, u, hu, hM, hU', e⟩ := hdec g hg hP
      exact ⟨m, hm, u, hu, hM, (hSU u).2 hU', e⟩
    rad := fun g => by
      rw [hX, ← hJ, hSU]
    unit := hunit
    smul := hsmul
    onto := fun y => by
      obtain ⟨u, hu, hs, hv⟩ := honto (Multiplicative.toAdd y)
      exact ⟨⟨u, hu⟩, (hSU u).2 hs, by rw [hlam, hv]; rfl⟩
    triv := fun m hm hM x hx => htriv m hm hM x hx
    deep := ⟨r₁, fun g hg => ⟨(hdeep g hg).1, by rw [hlam, (hdeep g hg).2]; rfl⟩⟩
    norm := hnorm }

end AutomorphicCohomology.CuspidalTypeExistence
end
end
