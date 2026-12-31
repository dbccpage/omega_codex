import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AbstractSeparation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.HalvesOfSplitPlaces
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def AllG (Q : ∀ (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l)
    (S T : Finset (Pl k)) (Y : Submodule ℂ D.M.Y) (lam : Pl k → Multiset ℂ) (α : Pl k → Fin (n + 1) → ℂ) (r : Rep (n + 1) (Ol p)), Prop) :
    Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) S T Y lam α r, IsGoodField k p ι (n + 1) → IwahoriPlaceSets p S T →
  PointWithGaloisRep ι D S T Y lam α r → Q k p ι n l D S T Y lam α r
def DeterminantWeightsAndFrobenius : Prop := AllG fun k _ _ p _ ι n l D S T Y lam α r => ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p →
  (∀ j wt, LocalLiftingRing.Induces j v.P → DRj j r wt → ∑ i, wt i = ∑ i, exW (l.a (emb ι k j)) i) ∧ (n = 0 → ExD ι l.a v.P r) ∧
  ∀ ρ, IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph → (n = 0 → PadicHodge.D.cris (n + 1) p k v.P r) ∧ ∀ A, EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A →
    ι A.det = ((AutomorphicTensorProduct.sat ρ).map fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * z).prod
def SphericalPointProperty : Prop := AllG fun k _ _ p _ ι n l D S T Y lam α r => ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) ρ, w ∈ ovP k p →
  IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph → Crystallinity.IsCrystallineInWeightRange ι l.a v.P r ∧ EichlerShimuraIwahori.PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ)) ∧
    (∀ j wt, LocalLiftingRing.Induces j v.P → DRj j r wt → ∑ i, wt i = ∑ i, exW (l.a (emb ι k j)) i) ∧ (∃ A, EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A) ∧
    ∀ A, EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A → ι A.det = ((AutomorphicTensorProduct.sat ρ).map fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * z).prod
def NewtonAboveHodge₂ : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (r : Rep N (Ol p)) (A : Matrix (Fin N) (Fin N) (Ql p))
  (β : Fin N → Ql p) (W : (k →+* ℂ) → Fin N → ℤ) (τ₀ : k →+* ℂ), w ∈ ovP k p → OvT ι τ₀ w → IsRep (Gal k) r → PadicHodge.D.cris N p k v.P r →
  EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A → A.charpoly = ∏ i, (X - C (β i)) → Function.Injective β → (∀ j, LocalLiftingRing.Induces j v.P → DRj j r (W (emb ι k j))) →
  ∀ J : Finset (Fin N), ‖∏ i ∈ J, β i‖ ≤ ‖uniformiserImage ι τ₀ w‖ ^ (∑ τ with OvT ι τ w, lowS (Finset.univ.val.map (W τ)) J.card)
def IsConjugatePlaceTransversal {k : Fld} [NumberField k] [IsCMField k] (p : ℕ) (T : Finset (Pl k)) : Prop := ∀ w ∈ ovP k p, w ∈ T ∨ cP w ∈ T
def ExactWeightsOfSphericalSeparated (R : ℕ → Prop) : Prop := AllG fun k _ _ p _ ι n l D S T Y lam α r => R n → IsConjugatePlaceTransversal p T →
  (∀ w ∈ T, ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph) →
  (∀ w ∈ T, ∀ (v : UnitarySimilitudeShimura.Over k w) j wt, LocalLiftingRing.Induces j v.P → DRj j r wt → IsSeparatedMultiset (Finset.univ.val.map wt)) →
  ∀ w ∈ T, ∀ (v : UnitarySimilitudeShimura.Over k w) j wt, LocalLiftingRing.Induces j v.P → DRj j r wt →
    Finset.univ.val.map wt = Finset.univ.val.map (exW (l.a (emb ι k j)))
def ExpectedSenPolynomials (R : ℕ → Prop) : Prop := AllG fun k _ _ p _ ι n l D S T Y lam α r => R n → IsConjugatePlaceTransversal p T →
  ∀ w ∈ T, ∀ (v : UnitarySimilitudeShimura.Over k w) j, LocalLiftingRing.Induces j v.P → HasSenPolynomialAt j r (PhiModuleTheory.T.wPol (exW (l.a (emb ι k j))))
def GeoPolR (R : ℕ → Prop) : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), R n →
  P.IsRegularAlgebraicConjSelfDual → P.Wt a → IsAttachedAlmostEverywhere ι P r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → ExD ι a v.P r
def GeoPol2 : Prop := GeoPolR (· ≤ 1)
def ExactWeightsForPoints (R : ℕ → Prop) : Prop := AllG fun k _ _ p _ ι n l D S T Y lam α r => R n → IsConjugatePlaceTransversal p T →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → ExD ι l.a v.P r
section world
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
def UpW : Prop := AllG fun k _ _ p _ ι n l D S T Y lam α r => ∃ (J : Type) (_ : Fintype J) (d : J → ℕ) (σ : J → W0.C k) (wt : J → ℤ)
  (ρ : ∀ i, DworkFamily.St.Rep p (d i)), IsSum (Gal k) (gen r) ρ ∧
    (∀ i, W0.rk (σ i) = d i ∧ Alg (W := W0) {σ i} (wt i) ∧ Reg (W := W0) {σ i} ∧ IsPolarisedIf (W := W0) True {σ i} ∧ IsSemisimpleOver k (ρ i) ∧ FrobeniusSatakeMatch (W := W0) ι {σ i} (wt i) (ρ i)) ∧
    ∀ (μ : J → HTw p), (∀ i, WtI (W := W0) ι {σ i} (wt i) (μ i)) → ∀ j, ∑ i, μ i j = Finset.univ.val.map (exW (l.a (emb ι k j)))
def PolarisedSymmetricMonodromy : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (n : ℕ) (F : Fld) (ι : Ql p ≃+* ℂ) (w : ℤ) η (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ →
  IsConstantSignCharacter F η → PolTr F ι w η ρ → SymMon F ρ
def CrystallineSeparatedWeights (W : World) (R : ℕ → Prop) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (n : ℕ) (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (μ : HTw p)
  (ρ : DworkFamily.St.Rep p n), R n → IsCMNumberField₂ F → W.rk π = n → Alg {π} w → Reg {π} → IsPolarisedIf (W := W) True {π} → IsSemisimpleOver F ρ → FrobeniusSatakeMatch ι {π} w ρ → Geo .pcr F μ ρ →
  (∀ c, IsComplexConjugationElement c → ∀ j, IsSeparatedMultiset (μ j) ∨ IsSeparatedMultiset (μ (j.comp (c : Qb →+* Qb)))) → WtI ι {π} w μ
def WorldLaws (W : World) : Prop := Basic ∧ Hodge ∧ GeometricSummands .pcr ∧ W.Laws ∧ W.Calc
def EndWeightsOfSymmetricCase : Prop := ∀ W : World, WorldLaws W → PolarisedSymmetricMonodromy →
  (W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => IrrInf F ρ ∧ clsSym p n ι μ F ρ) → CrystallineSeparatedWeights W fun _ => True
def EndWeightsRankTwo : Prop := ∀ W : World, WorldLaws W → (W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => n = 2 ∧ St.Irr F ρ ∧ Pol F ρ) → CrystallineSeparatedWeights W (· ≤ 2)
def WeightAscentImplication : Prop := SpectralInputs → Up → Mem → WorldLaws W0 → UpW
def EndGaloisOfEndWeights : Prop := ∀ R : ℕ → Prop, (∀ m n, m ≤ n → R n → R m) → PlaceSplittingProperties → ConjugatePlaceComponent → WorldLaws W0 → Glue → SphericalPointProperty → UpW → CrystallineSeparatedWeights W0 R → ExactWeightsOfSphericalSeparated fun n => R (n + 1)
end world
def LocalCrystallineInputs : Prop := EichlerShimuraIwahori.RDw ∧ ∀ (l : ℕ) [Fact l.Prime], EichlerShimuraIwahori.Laws l ∧ EichlerShimuraIwahori.CharpolyOfKillingProduct₂ l ∧ SemistableCompatibility.T.OpenSubgroupInvariantsStructure l ∧ SemistableCompatibility.T.Eig l ∧ SemistableCompatibility.T.InvariantMinorsFiltrationBound l
def DeterminantWeightsImplication : Prop := SpectralInputs → Up → WeakGaloisRepresentationsOfCuspForms → ExistsHeckeCharacter → GaloisAlgebraicCharacter → PlaceSplittingProperties → LocalCrystallineInputs → EichlerShimuraIwahori.R1 → EichlerShimuraIwahori.CrystallineFrobeniusDeterminant → LocalDeRhamSenInputs → Glue → DeterminantWeightsAndFrobenius
def SphericalPointImplication : Prop := SpectralInputs → PlaceSplittingProperties → LocalCrystallineInputs → CrystallineConstituents → EichlerShimuraIwahori.EsD → Glue → DeterminantWeightsAndFrobenius → SphericalPointProperty
def NewtonHodgeImplication : Prop := LocalDeRhamSenInputs → LocalCrystallineInputs → Glue → Slp → NewtonAboveHodge₂
def SenWeightsImplication : Prop := ∀ R : ℕ → Prop, SpectralInputs → PlaceSplittingProperties → LocalCrystallineInputs → IwahoriRefinements → Slp → GaloisWeightInterpolation → Glue → LimitsOfPoints → SphericalPointProperty → NewtonAboveHodge₂ → Sep → ExactWeightsOfSphericalSeparated R → ExpectedSenPolynomials R
def ExactWeightsImplication : Prop := ∀ R : ℕ → Prop, PlaceSplittingProperties → LocalDeRhamSenInputs → Glue → PointsDeRhamInBox → DeterminantWeightsAndFrobenius → ExpectedSenPolynomials R → ExactWeightsForPoints R
def PolarisedGeometricImplication : Prop := ∀ R : ℕ → Prop, PlaceSplittingProperties → Glue → IwahoriBaseChange → CuspFormPointExists → ExactWeightsForPoints R → GeoPolR R
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.FrobeniusMatrixRankOne
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem tensorMap_galoisAction_mul (g h : PadicHodge.Γ p) (x : EichlerShimuraIwahori.BQ p) :
    PadicHodge.algClosureTensorMap (PadicHodge.σB (g * h)) x = PadicHodge.algClosureTensorMap (PadicHodge.σB g) (PadicHodge.algClosureTensorMap (PadicHodge.σB h) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [PadicHodge.algClosureTensorMap, Algebra.TensorProduct.map_tmul, PadicHodge.W.galois_bcris_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tmap_cmap_phi_comm (g : PadicHodge.Γ p) (x : EichlerShimuraIwahori.BQ p) :
    PadicHodge.algClosureTensorMap (PadicHodge.σB g) (PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB x) = PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB (PadicHodge.algClosureTensorMap (PadicHodge.σB g) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [PadicHodge.algClosureTensorMap, PadicHodge.coeffTensorMap, Algebra.TensorProduct.map_tmul, PadicHodge.W.galois_frobenius_comm_bcris]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tmap_iterate_cmap_phi_comm (g : PadicHodge.Γ p) (f : ℕ) (x : EichlerShimuraIwahori.BQ p) :
    PadicHodge.algClosureTensorMap (PadicHodge.σB g) ((PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB)^[f] x) = (PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB)^[f] (PadicHodge.algClosureTensorMap (PadicHodge.σB g) x) :=
  Function.Commute.iterate_right (f := PadicHodge.algClosureTensorMap (PadicHodge.σB g)) (g := PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB) (fun x => tmap_cmap_phi_comm g x) f x

theorem tmap_algebraMap (g : PadicHodge.Γ p) (c : PadicHodge.Qp p) :
    PadicHodge.algClosureTensorMap (PadicHodge.σB g) (algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p) c) = algebraMap (PadicHodge.Qp p) (EichlerShimuraIwahori.BQ p) c :=
  (PadicHodge.algClosureTensorMap (PadicHodge.σB g)).commutes c

theorem tmap_tmap_eq_tmap_conj (g γ : PadicHodge.Γ p) (x : EichlerShimuraIwahori.BQ p) :
    PadicHodge.algClosureTensorMap (PadicHodge.σB g) (PadicHodge.algClosureTensorMap (PadicHodge.σB γ) x) = PadicHodge.algClosureTensorMap (PadicHodge.σB γ) (PadicHodge.algClosureTensorMap (PadicHodge.σB (γ⁻¹ * g * γ)) x) := by
  rw [← tensorMap_galoisAction_mul, ← tensorMap_galoisAction_mul, show γ * (γ⁻¹ * g * γ) = g * γ by group]

theorem frobeniusNormalForm_conj {H H' : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p n} {f : ℕ} {A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (γ : PadicHodge.Γ p) (hH : ∀ g ∈ H', γ⁻¹ * g * γ ∈ H) (hρ : ∀ g ∈ H', ρ' g = ρ (γ⁻¹ * g * γ))
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H' ρ' f A := by
  obtain ⟨W, hW, hF⟩ := h
  let T : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p := (PadicHodge.algClosureTensorMap (PadicHodge.σB γ)).toRingHom
  have hT : ∀ x, T x = PadicHodge.algClosureTensorMap (PadicHodge.σB γ) x := fun _ => rfl
  refine ⟨Matrix.GeneralLinearGroup.map T W, fun g hg => ?_, ?_⟩
  · change (ρ' g).val.map (algebraMap _ _) * (W.val.map T).map (PadicHodge.algClosureTensorMap (PadicHodge.σB g)) = W.val.map T
    rw [hρ g hg]
    have e := hW _ (hH g hg)
    conv_rhs => rw [← e]
    ext a b
    simp only [PadicHodge.act, Matrix.mul_apply, Matrix.map_apply, hT, map_sum, map_mul, tmap_algebraMap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tmap_tmap_eq_tmap_conj g γ]
  · change (W.val.map T).map (PadicHodge.coeffTensorMap (PadicHodge.Qp p) PadicHodge.φB)^[f] = W.val.map T * A.map (algebraMap _ (EichlerShimuraIwahori.BQ p))
    have e := congrArg (fun M => M.map T) hF
    simp only [Matrix.map_mul] at e
    have e2 : A.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) = (A.map (algebraMap _ (EichlerShimuraIwahori.BQ p))).map T := by
      ext a b; exact (tmap_algebraMap γ (A a b)).symm
    rw [e2, ← e]
    ext a b
    simp only [Matrix.map_apply, hT, tmap_iterate_cmap_phi_comm]

theorem frobeniusNormalForm_of_induces {k : Fld} {P : Ideal Zb} {N : ℕ} {r : Rep N (Ol p)} {f : ℕ} {A : Matrix (Fin N) (Fin N) (Ql p)}
    {j₀ j : Qb →+* Ql p} (h₀ : PadicHodge.Ind j₀ P) (hj : PadicHodge.Ind j P) (h : EichlerShimuraIwahori.HasFrobeniusMatrix (PadicHodge.localGaloisComap j₀ k P) (PadicHodge.localPullbackRep j₀ r) f A) :
    EichlerShimuraIwahori.HasFrobeniusMatrix (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j r) f A := by
  obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal (PadicHodge.Ind.max h₀) h₀ hj
  refine frobeniusNormalForm_conj γ (fun g hg => ?_) (fun g hg => ?_) h
  · have e : PadicHodge.res j g ∈ loc k P := hg
    rw [LarsenPink.res_conj hγ] at e
    exact e
  · simp only [PadicHodge.localPullbackRep, LarsenPink.res_conj hγ]

theorem exists_frobeniusMatrix_of_crystalline (hr : EichlerShimuraIwahori.RDw) (L : EichlerShimuraIwahori.Laws p) {k : Fld} [NumberField k] {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) {N : ℕ}
    {r : Rep N (Ol p)} (hp : (p : Zb) ∈ v.P) (cr : PadicHodge.cris N p k v.P r) : ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A := by
  obtain ⟨⟨f₀, hf₀⟩, H⟩ := hr p k w v hp
  obtain ⟨j₀, h₀⟩ := LarsenPink.exists_ind v.max hp
  obtain ⟨hRD, -⟩ := H j₀ h₀ f₀ hf₀
  obtain ⟨A, hA⟩ := L.ex N _ _ f₀ hRD (cr.2 j₀ h₀)
  refine ⟨A, fun j hj f hf => ?_⟩
  have : f = f₀ := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hf.symm.trans hf₀)
  subst this
  exact frobeniusNormalForm_of_induces h₀ hj hA


theorem heckePolynomial_kills_frobenius_rank_one (hr : EichlerShimuraIwahori.RDw) (L : EichlerShimuraIwahori.Laws p) (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] [IsCMField k] {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) {r : Rep 1 (Ol p)} (hp : (p : Zb) ∈ v.P) (cr : PadicHodge.cris 1 p k v.P r) {s : Multiset ℂ}
    (hs : s.card = 1) {A : Matrix (Fin 1) (Fin 1) (Ql p)} (hA : EichlerShimuraIwahori.HasFrobeniusMatrixAt v r A)
    (hd : ι A.det = (s.map fun z => (SymplecticTransfer.qv w : ℂ) ^ ((((1 : ℕ) : ℂ) - 1) / 2) * z).prod) :
    EichlerShimuraIwahori.PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial 1 w s) := by
  obtain ⟨α, rfl⟩ := Multiset.card_eq_one.1 hs
  intro j hj f hf
  obtain ⟨hRD, -⟩ := (hr p k w v hp).2 j hj f hf
  have hO : IsOpen (PadicHodge.localGaloisComap j k v.P : Set (PadicHodge.Γ p)) := (cr.2 j hj).1.1
  refine ((L.iff 1 _ _ f A _ hO hRD (hA j hj f hf)).2 ?_)
  have e1 : ((((1 : ℕ) : ℂ) - 1) / 2) = 0 := by simp
  simp only [Multiset.map_singleton, Multiset.prod_singleton, e1, Complex.cpow_zero, one_mul] at hd
  have e2 : A.det = A 0 0 := Matrix.det_unique A
  rw [e2] at hd
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, e1, Complex.cpow_zero, one_mul, Multiset.map_singleton, Multiset.prod_singleton,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub, aeval_X, aeval_C]
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [← hd, Matrix.algebraMap_eq_diagonal]
end NonPolarizableAndCovers.FrobeniusMatrixRankOne
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.SphericalPointMembership
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem box_zero {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (a : (k →+* ℂ) → Fin (0 + 1) → ℤ) (P : Ideal Zb) (r : Rep (0 + 1) (Ol p)) (cr : PadicHodge.D.cris (0 + 1) p k P r)
    (h : ExD ι a P r) : Crystallinity.IsCrystallineInWeightRange ι a P r := by
  refine ⟨cr, _, h, fun j hj x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  fin_cases i
  simp only [exW, Fin.last, Nat.sub_self, Nat.cast_zero, add_zero]
  exact ⟨le_of_eq (by rfl), le_of_eq (by rfl)⟩

theorem sphericalPointImplication_proof : SphericalPointImplication := by
  intro I hP hF hC hE hG hD k _ _ p _ ι n l D S T Y lam α r gf pl pt w v ρ hw loc sph
  obtain ⟨hsum, hex, hρ⟩ := hD k p ι n l D S T Y lam α r gf pl pt w v hw
  obtain ⟨hcr0, hdet⟩ := hρ ρ loc sph
  have hp : (p : Zb) ∈ v.P := ((hP.2.2.1 k).2.2.2.1 w v p).1 hw
  have box : Crystallinity.IsCrystallineInWeightRange ι l.a v.P r := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      exact box_zero ι l.a v.P r (hcr0 rfl) (hex rfl)
    · refine hC k p ι n l D Y r hn gf.bs gf.spl pt.pt.irr pt.pt.sph pt.att.1 pt.att.2.1 ?_ w v hw ⟨ρ, loc, sph⟩
        (gf.oth w hw)
      filter_upwards [pt.att.2.2, (eventually_cofinite.2 (by simp only [not_not, Set.ofPred_mem_eq]; exact S.finite_toSet) :
        ∀ᶠ u in cofinite, u ∉ (S : Set (Pl k)))] with u hu hS v' ρ' hc l' s'
      obtain ⟨ρ₀, l₀, s₀, e₀⟩ := pt.pt.off u hS hc
      have iso := AttachedGaloisRepresentation.uniq I D pt.pt.irr hc l₀ l'
      rw [(AttachedGaloisRepresentation.sat_eq I l₀.1 iso s₀).2, e₀]
      exact hu hc v'
  have cr : PadicHodge.cris (n + 1) p k v.P r := box.1
  obtain ⟨A, hA⟩ := FrobeniusMatrixRankOne.exists_frobeniusMatrix_of_crystalline hF.1 (hF.2 p).1 v hp cr
  refine ⟨box, ?_, hsum, ⟨A, hA⟩, hdet⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have card := ((AttachedGaloisRepresentation.i_lr I (AttachedGaloisRepresentation.localOrbitalIntegralBasics_holds I) (AttachedGaloisRepresentation.heckePreservesSpherical_holds I) k (0 + 1) w (Nat.succ_pos 0) ρ loc.1).2.2.2.2.2.2.2 sph).1
    exact FrobeniusMatrixRankOne.heckePolynomial_kills_frobenius_rank_one hF.1 (hF.2 p).1 ι v hp cr card hA (hdet A hA)
  · obtain ⟨E₀, hBl⟩ := gf.bl
    let S' : Set (Pl k) := (S : Set (Pl k)) ∪
      {u | ¬ (cP u ≠ u → ∀ v' : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (lam u)))}
    have fin : S'.Finite := S.finite_toSet.union (eventually_cofinite.1 pt.att.2.2)
    have off : D.Off Y S' lam := fun u hu hc => pt.pt.off u (fun h => hu (Or.inl h)) hc
    have ats : AtS ι E₀ S' lam r := ⟨pt.att.1, pt.att.2.1, fun u v' hu hs => by
      have q : cP u ≠ u → ∀ v' : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) u (lam u)) := by
        by_contra hq; exact hu (Or.inr hq)
      exact q (AttachedGaloisRepresentation.split_ne hs) v'⟩
    exact hE k p ι E₀ n l D Y S' lam r w v ρ hn hBl.1 gf.bs gf.spl pt.pt.irr pt.pt.sph fin off ats hw (gf.oth w hw)
      loc sph
end NonPolarizableAndCovers.SphericalPointMembership
end
end
section
namespace NonPolarizableAndCovers
theorem sphericalPointImplication_holds : SphericalPointImplication := SphericalPointMembership.sphericalPointImplication_proof
end NonPolarizableAndCovers
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def CentralCharacterForm₂ : Prop := ForallDefiniteUnitaryForms fun k _ _ n l D => ∀ Y, IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → ∃ P₁ : Cusp k (Fin (0 + 1)),
  Coh (fun τ _ => ∑ i, l.a τ i) P₁ ∧ ∀ w, cP w ≠ w → ∀ ρ, IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph →
    (P₁.loc w).Sph ∧ AutomorphicTensorProduct.sat (P₁.loc w) = {(AutomorphicTensorProduct.sat ρ).prod}
def One : Prop := AllL fun k _ _ p _ ι => ∀ (P : Cusp k (Fin (0 + 1))) a (r : Rep (0 + 1) (Ol p)), UnitaryLift.Unr k → Coh a P → IsAttachedAlmostEverywhere ι P r →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → ExD ι a v.P r
def CentralCharacterImplication : Prop := SpectralInputs → Up → CentralCharacterForm₂
def RankOneImplication₂ : Prop := SpectralInputs → WeakGaloisRepresentationsOfCuspForms → ExistsHeckeCharacter → GaloisAlgebraicCharacter → PlaceSplittingProperties → EichlerShimuraIwahori.R1 → LocalDeRhamSenInputs → Glue → One
def DeterminantWeightsOfRankOne : Prop := SpectralInputs → WeakGaloisRepresentationsOfCuspForms → ConjugateSelfDualPolarisation → PlaceSplittingProperties → LocalCrystallineInputs → EichlerShimuraIwahori.CrystallineFrobeniusDeterminant → LocalDeRhamSenInputs → Glue → CentralCharacterForm₂ → One → DeterminantWeightsAndFrobenius
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical Matrix
open NumberField Polynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.ConjugateEmbeddingsAndPlaces
variable {p : ℕ} [Fact p.Prime]

theorem polynomialUnipotentMatrix_roots {N : ℕ} (u : Fin N → ℤ) :
    (PhiModuleTheory.T.wPol (p := p) u).roots = (Finset.univ.val.map u).map (fun z : ℤ => (z : PadicHodge.Qp p)) := by
  have e : PhiModuleTheory.T.wPol (p := p) u = (((Finset.univ.val.map u).map (fun z : ℤ => (z : PadicHodge.Qp p))).map
      fun a => X - C a).prod := by
    rw [PhiModuleTheory.T.wPol, Finset.prod_eq_multiset_prod, Multiset.map_map, Multiset.map_map]; rfl
  rw [e, Polynomial.roots_multiset_prod_X_sub_C]

theorem polynomialUnipotentMatrix_inj {N : ℕ} {w w' : Fin N → ℤ} (h : PhiModuleTheory.T.wPol (p := p) w = PhiModuleTheory.T.wPol w') :
    Finset.univ.val.map w = Finset.univ.val.map w' := by
  have := congrArg Polynomial.roots h
  rw [polynomialUnipotentMatrix_roots, polynomialUnipotentMatrix_roots] at this
  exact Multiset.map_injective Int.cast_injective this

theorem complexConj_apply_coe {k : Fld} [NumberField k] [IsCMField k] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (x : k) :
    c (x : Qb) = ((IsCMField.complexConj k x : k) : Qb) := by
  obtain ⟨φ, h⟩ := hc
  apply φ.injective
  rw [h]
  have := IsCMField.complexEmbedding_complexConj (K := k) (φ.comp (algebraMap k Qb)) x
  exact this.symm

theorem emb_conj {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c)
    (j : Qb →+* Ql p) : emb ι k (j.comp (c : Qb →+* Qb)) = ComplexEmbedding.conjugate (emb ι k j) := by
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq, ← IsCMField.complexEmbedding_complexConj (K := k) (emb ι k j) x]
  show ι (j (c (x : Qb))) = ι (j ((IsCMField.complexConj k x : k) : Qb))
  rw [complexConj_apply_coe hc x]

theorem over_conj {k : Fld} [NumberField k] [IsCMField k] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) {w w' : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) (v' : UnitarySimilitudeShimura.Over k w') {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j v.P)
    (hj' : LocalLiftingRing.Induces (j.comp (c : Qb →+* Qb)) v'.P) : w' = cP w := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [v'.ov, Ideal.mem_comap, hj']
  show ‖j (c ((x : k) : Qb))‖ < 1 ↔ _
  rw [complexConj_apply_coe hc]
  show ‖j ((algebraMap (𝓞 k) Zb (IsCMField.ringOfIntegersComplexConj k x) : Zb) : Qb)‖ < 1 ↔ _
  rw [← hj, ← Ideal.mem_comap, ← v.ov]
  rfl
end NonPolarizableAndCovers.ConjugateEmbeddingsAndPlaces
end
end
section
open scoped Matrix
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open PadicHodge
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.DeRhamConjugateWeights
variable {p : ℕ} [Fact p.Prime]

theorem mat_eq {K : Type} [Field K] {m : ℕ} (A B Bi X Xi : Matrix (Fin m) (Fin m) K) (e : K) (N : ℕ) (he : e ≠ 0)
    (hX : X * Xi = 1) (hB : Bi * B = 1) (h : e ^ N • (A * X * Bᵀ) = X) : A = (e ^ N)⁻¹ • (X * (Biᵀ * Xi)) := by
  have hB' : Bᵀ * Biᵀ = 1 := by rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  have h2 : A * X * Bᵀ = (e ^ N)⁻¹ • X :=
    calc A * X * Bᵀ = (e ^ N)⁻¹ • (e ^ N • (A * X * Bᵀ)) := by
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ he), one_smul]
      _ = (e ^ N)⁻¹ • X := by rw [h]
  calc A = A * X * Bᵀ * (Biᵀ * Xi) := by
          rw [Matrix.mul_assoc (A * X), ← Matrix.mul_assoc Bᵀ, hB', Matrix.one_mul, Matrix.mul_assoc, hX, Matrix.mul_one]
    _ = (e ^ N)⁻¹ • (X * (Biᵀ * Xi)) := by rw [h2, Matrix.smul_mul]

theorem res_c (j : Qb →+* Ql p) (c : G) (γ : Γ p) : res (j.comp (c : Qb →+* Qb)) γ = c⁻¹ * res j γ * c := by
  ext x
  apply (j.comp (c : Qb →+* Qb)).injective
  rw [res_spec]
  change _ = j (c (c⁻¹ (res j γ (c x))))
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, res_spec]
  rfl

theorem nonsingInvUnit_val {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (h : IsUnit A.det) :
    (Matrix.nonsingInvUnit A h).val = A := rfl

theorem transpose_nonsingInvUnit_inv_transpose {K : Type} [Field K] {m : ℕ} (U : GL (Fin m) K) (h : IsUnit U.val.transpose.det) :
    ((Matrix.nonsingInvUnit (U.val.transpose) h)⁻¹).val.transpose = (U⁻¹).val := by
  rw [Matrix.coe_units_inv, nonsingInvUnit_val, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    ← Matrix.coe_units_inv]

theorem isUnit_det_transpose_gl {K : Type} [Field K] {m : ℕ} (U : GL (Fin m) K) : IsUnit U.val.transpose.det := by
  rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 U.isUnit

theorem deRham_weights_of_conj_embedding (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {k : Fld} [NumberField k] {N : ℕ} {r : Rep (N + 1) (Ol p)} (hr : IsRep (Gal k) r)
    {c : G} {X : GL (Fin (N + 1)) (Ql p)}
    (hX : ∀ g ∈ Gal k, eps p g ^ (N + 1 - 1) • ((gen r (c * g * c⁻¹)).val * X.val * (gen r g).valᵀ) = X.val)
    {j : Qb →+* Ql p} {P' : Ideal Zb} (hj' : LocalLiftingRing.Induces (j.comp (c : Qb →+* Qb)) P') {wt : Fin (N + 1) → ℤ}
    (h : NonPolarizableAndCovers.DRj (j.comp (c : Qb →+* Qb)) r wt) : NonPolarizableAndCovers.DRj j r (fun i => (N : ℤ) - wt i) := by
  set j' := j.comp (c : Qb →+* Qb) with hj'def
  have rep0 := GenericFibreOfIntegralRep.isRep_local_pullback (k := k) hj' hr
  let X' : GL (Fin (N + 1)) (Ql p) := Matrix.nonsingInvUnit _ (isUnit_det_transpose_gl X⁻¹)
  let ρ1 : LRep p (N + 1) := fun g => X' * localPullbackRep j' r g * X'⁻¹
  have d1 : PhiModuleTheory.T.DBs ρ1 1 wt := hD.res _ ⊤ (localPullbackRep j' r) ρ1 X' 1 1 wt isOpen_univ (fun g _ => by simp [ρ1])
    ⟨_, rep0⟩ (by rw [mul_one]; exact h)
  let ρ2 : LRep p (N + 1) := fun g => Matrix.nonsingInvUnit ((ρ1 g)⁻¹.val.transpose) (isUnit_det_transpose_gl _)
  have d2 : PhiModuleTheory.T.DBs ρ2 1 fun l => -wt l := hD.dual _ ⊤ ρ1 ρ2 1 wt isOpen_univ (fun g _ => rfl) d1
  have d3 := hD.twist _ (localGaloisComap j' k P') ρ2 (localPullbackRep j r) (-(N : ℤ)) 1 _ (GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj') (fun g hg => ?_) d2
  · have e : (fun i => (N : ℤ) - wt i) = fun l => -wt l - -(N : ℤ) := funext fun _ => by ring
    rw [e]; exact d3
  have hg' := hX _ (GenericFibreOfIntegralRep.mem_gal hg)
  have e1 : c * res j' g * c⁻¹ = res j g := by rw [hj'def, res_c]; group
  rw [e1, Nat.add_sub_cancel, PadicHodge.eps_res] at hg'
  have m := mat_eq (localPullbackRep j r g).val (localPullbackRep j' r g).val (localPullbackRep j' r g)⁻¹.val X.val (X⁻¹).val (epsL g : Qp p) N
    (Units.ne_zero _) (Units.mul_inv X) (Units.inv_mul _) hg'
  have e2 : (ρ1 g)⁻¹ = X' * (localPullbackRep j' r g)⁻¹ * X'⁻¹ := by simp only [ρ1]; group
  have e3 : (ρ2 g).val = (ρ1 g)⁻¹.val.transpose := rfl
  rw [e3, e2, Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul, transpose_nonsingInvUnit_inv_transpose X⁻¹ (isUnit_det_transpose_gl X⁻¹), inv_inv,
    nonsingInvUnit_val, Matrix.transpose_transpose, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val]
  exact m

end NonPolarizableAndCovers.DeRhamConjugateWeights
end
end
section
open scoped Matrix
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def DeRhamCharacterPure : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (K : Fld) (a : (Qb →+* Ql p) → ℤ) (θ : G → (Ql p)ˣ), IsFiniteOverRat K →
  Geo .dR K (fun j => {a j}) (chRep θ) → ∃ w₀ : ℤ, ∀ c, IsComplexConjugationElement c → ∀ j : Qb →+* Ql p, a (j.comp (c : Qb →+* Qb)) = w₀ - a j
def RankTwoSymmetricSquareAlgebra : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ρ : DworkFamily.St.Rep p 2), IsFiniteOverRat F → DworkFamily.St.IsRep F ρ → St.Irr F ρ →
  ∃ (S : DworkFamily.St.Rep p 3) (δ : G → (Ql p)ˣ), (∀ g, (δ g : Ql p) = (ρ g).val.det) ∧ DworkFamily.St.IsRep F S ∧
    (∀ τ, IsTens (Gal F) ρ ρ τ → IsSum (I := Bool) (d := fun b => cond b 3 1) (Gal F) τ fun b => match b with | true => S | false => chRep δ) ∧
    (∀ (χ : G → Ql p) (c : G) (X : GL (Fin 2) (Ql p)), (∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) →
      ∃ X' : GL (Fin 3) (Ql p), ∀ g ∈ Gal F, (S g).valᵀ * X'.val * (S (c * g * c)).val = χ g ^ 2 • X'.val) ∧
    (St.Irr F S ∨ ∃ (K : Fld) (h : G) (θ : G → (Ql p)ˣ), IsFiniteOverRat K ∧ F ≤ K ∧ h ∈ Gal F ∧ h ∉ Gal K ∧
      (∀ g ∈ Gal F, g ∈ Gal K ∨ h⁻¹ * g ∈ Gal K) ∧
      IsSum (I := Bool) (d := fun _ => 1) (Gal K) ρ fun b => cond b (chRep θ) (conjugateRep h (chRep θ)))
def EndWeightsOfOddRank : Prop := ∀ W : World, WorldLaws W → DeRhamCharacterPure → RankTwoSymmetricSquareAlgebra →
  (W.FontaineMazur₂ .pcr IsCMNumberField₂ fun p n _ ι μ F ρ => Odd n ∧ St.Irr F ρ ∧ PolAny F ρ) → CrystallineSeparatedWeights W (· ≤ 2)
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.PolarisedGeometricWeights

theorem half_T {k : Fld} [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (hs : ∀ w ∈ ovP k p, cP (E := k) w ≠ w) :
    ∃ T : Finset (Pl k), (∀ w ∈ T, w ∈ ovP k p ∧ cP w ∉ T) ∧ IsConjugatePlaceTransversal p T := by
  obtain ⟨W, -⟩ := UnitaryBaseChange.LocT.half_sup (E := k) ∅ (by simp)
  refine ⟨(UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p)).toFinset.filter (· ∈ W.W), fun w hw => ?_, fun w hw => ?_⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hw ⊢
    exact ⟨hw.1, fun h => W.disj w hw.2 h.2⟩
  · simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    rcases (W.spec w).1 (hs w hw) with h | h
    · exact .inl ⟨hw, h⟩
    · exact .inr ⟨UnitaryTraceFormula.AttachedGaloisRepresentation.conjPlace_mem_placesOver₆ hw, h⟩

theorem geo_pol (R : ℕ → Prop) (hL : PlaceSplittingProperties) (hGl : Glue) (hT : IwahoriBaseChange) (hD : CuspFormPointExists) (hX : ExactWeightsForPoints R) : GeoPolR R := by
  intro k _ _ p _ ι n P a r hR hRA hW hr w v hw
  obtain ⟨k', i1, i2, h, P', gF, coh', sph', at', fix⟩ := hT k p ι n P a r hRA hW hr
  obtain ⟨ex', -, -, mem', -⟩ := hL.2.2.1 k'
  obtain ⟨w', v', e⟩ := ex' v.P v.max
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have hw' : w' ∈ ovP k' p := (mem' w' v' p).2 (e ▸ hpv)
  obtain ⟨T, hT1, hT2⟩ := half_T (k := k') p gF.spl
  obtain ⟨l, D, S, Y, α, la, pl, -, -, pg⟩ := hD k' p ι n P' _ r T gF coh' sph' at' fun x hx =>
    ⟨(hT1 x hx).1, (hT1 x hx).2, fix x (hT1 x hx).1⟩
  have bx := hX k' p ι n l D S T Y _ α r gF pl pg hR hT2 w' v' hw'
  rw [e, la] at bx
  have g1 := (hGl p (n + 1) k' v.P r v.max hpv at'.1).1
    (fun j => Finset.univ.val.map (exW (a ((emb ι k' j).comp (IntermediateField.inclusion h).toRingHom))))
  have g2 := (hGl p (n + 1) k v.P r v.max hpv hr.1).1 (fun j => Finset.univ.val.map (exW (a (emb ι k j))))
  have ee : ∀ j : Qb →+* Ql p, (emb ι k' j).comp (IntermediateField.inclusion h).toRingHom = emb ι k j :=
    fun j => RingHom.ext fun x => rfl
  show PadicHodge.D.dR (n + 1) p k v.P r _
  refine g2.2 fun j hj => ?_
  obtain ⟨u, hu, hu'⟩ := g1.1 bx j hj
  exact ⟨u, hu, by rw [← ee j]; exact hu'⟩
end NonPolarizableAndCovers.PolarisedGeometricWeights
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def PolarisedFormDeRham (ex : Prop) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n), Nice F →
  W0.rk π = n → Alg (W := W0) {π} w → Reg (W := W0) {π} → IsPolarisedIf (W := W0) True {π} → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ →
  FrobeniusSatakeMatch (W := W0) ι {π} w ρ → ∃ μ, Geo .dR F μ ρ ∧ (ex → WtI (W := W0) ι {π} w μ)
def PolarisedDeRhamOfBox : Prop := WorldLaws W0 → Glue → One → GeoBox → PolarisedFormDeRham False
def PolarisedDeRhamExact : Prop := WorldLaws W0 → Glue → GeoPol → PolarisedFormDeRham True
end NonPolarizableAndCovers
end
end
