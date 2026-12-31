import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.TorsionLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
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
section defs
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def LevAt (s : Prop) {n : ℕ} (P : Cusp F (Fin n)) (a : Pl F) : Prop :=
  ∀ w, w = a ∨ w = cP a → (s → (P.loc w).Sph) ∧ AutomorphicRepresentationsGL.Fixes (P.loc w) (AutomorphicRepresentationsGL.Iw w n)
def IsSumOfPolarisedTwists (s : Prop) (B : ℕ) (a : Pl F) (lam : Pl F → Multiset ℂ) (N : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (n : I → ℕ) (Q : ∀ i, Cusp F (Fin (n i + 1))) (wt : ∀ i, (F →+* ℂ) → Fin (n i + 1) → ℤ) (e : I → ℤ),
    (∀ i, Coh (wt i) (Q i) ∧ (Q i).IsRegularAlgebraicConjSelfDual ∧ SphIn (Q i) ∧ LevAt s (Q i) a ∧ |e i| ≤ B ∧ n i + 1 ≤ N ∧
      ∀ τ, OvT ι τ a ∨ OvT ι τ (cP a) → ∀ j, |wt i τ j| ≤ B) ∧
    ∀ᶠ w in cofinite, cP w ≠ w → (lam w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2)) =
      ∑ i, (AutomorphicTensorProduct.sat ((Q i).loc w)).map (· * ((SymplecticTransfer.qv w : ℂ) ^ ((n i : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ e i))
def GoodN (s : Prop) (N : ℕ) : Prop := (∃ E₀, UnitarySimilitudeShimura.Base F E₀) ∧ IsLargeCMField F N ∧ (∀ w ∈ ovP F p, cP (E := F) w ≠ w ∧
    2 * (Finset.univ.filter fun τ => OvT (k := F) ι τ w).card ≤ Fintype.card (AutomorphicRepresentationsGL.CP F)) ∧
  (¬ s → (∀ n ≤ N, IsGoodField F p ι n) ∧ ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → N ≤ PerfectRingCohomology.deg p F Q)
end defs
def DsA (s : Prop) : Prop := AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ)
  (S : Finset (Pl F)) (a : Pl F), 0 < N → UnitarySimilitudeShimura.Base F E₀ → IsLargeCMField F (2 * N) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → ovP F p ⊆ S →
  P.Wt wt → (∀ w ∉ S, (P.loc w).Sph) → a ∈ ovP F p →
  2 * (Finset.univ.filter fun τ => OvT ι τ a).card ≤ Fintype.card (AutomorphicRepresentationsGL.CP F) → LevAt s P a →
  ∃ (B : ℕ) (j : ℤ), ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (x : J → WeightedShifting.GPt p ι E₀ (2 * N) S),
    (∀ i, IsSumOfPolarisedTwists ι s B a (x i).lam (2 * N)) ∧ ∀ t ∈ WeightedShifting.galoisPointVanishingIdeal p ι x, ‖WeightedShifting.thP p ι N S P (WeightedShifting.siegelSatake p N S j t)‖ ≤ ‖(p : Ql p)‖ ^ m
def PolarisedTwistsRegularSum (s : Prop) : Prop := AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N B : ℕ) (S : Finset (Pl F)) (a : Pl F) (v : UnitarySimilitudeShimura.Over F a),
  UnitarySimilitudeShimura.Base F E₀ → a ∈ ovP F p → GoodN (F := F) ι s N → ∃ lo hi : ℤ, lo ≤ hi ∧
    ∀ x : WeightedShifting.GPt p ι E₀ N S, IsSumOfPolarisedTwists ι s B a x.lam N → BlkAt s lo hi F v.P x.r
def AtN {F : Fld} [NumberField F] [IsCMField F] {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (P : Cusp F (Fin N)) (r : Rep N (Ol p)) : Prop :=
  AtL ι (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
def ConstituentsRegularOverGoodField (s : Prop) : Prop := AllL fun F _ _ p _ ι => ∀ (N d : ℕ) (P : Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ)
  (r : Rep N (Ol p)) (ρ : Rep d (Ol p)) (X : Matrix (Fin d) (Fin N) (Ql p)) (Y : Matrix (Fin N) (Fin d) (Ql p)) (a : Pl F) (v : UnitarySimilitudeShimura.Over F a),
  0 < N → GoodN (F := F) ι s (2 * N) → P.Wt wt → SphIn P → AtN ι P r → a ∈ ovP F p → LevAt s P a →
  IsRep (Gal F) ρ → Irr (Gal F) (gen ρ) → X * Y = 1 → (∀ g ∈ Gal F, X * (gen r g).val = (gen ρ g).val * X) →
  ∃ lo hi, RegAt s lo hi F v.P ρ
section world
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
def RegularAlgebraicBaseChange (s : Prop) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F →
  W0.rk π = n → Alg (W := W0) {π} w → Reg (W := W0) {π} → (s → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph π P) →
  DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W0) ι {π} w ρ →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (π' : W0.C K) (P : Cusp K (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ) (r : Rep n (Ol p)),
    F ≤ K ∧ IsBC (W := W0) {π} {π'} ∧ GoodN (F := K) ι s (2 * n) ∧ P.Wt wt ∧ SphIn P ∧ AtN ι P r ∧ Iso K (gen r) ρ ∧
    (s → ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc F Q ≤ Gal K) ∧ ∀ a ∈ ovP K p, LevAt s P a
def CrystallineBlockImplication : Prop := SpectralInputs → PlaceSplittingProperties → WeakGaloisRepresentationsOfCuspForms → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → Glue → LocalDeRhamSenInputs → EichlerShimuraIwahori.EsW → GeoPol → PolarisedTwistsRegularSum True
def SemistableBlockImplication : Prop := SpectralInputs → PlaceSplittingProperties → WeakGaloisRepresentationsOfCuspForms → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → Glue → LocalDeRhamSenInputs → EichlerShimuraIwahori.EsW → CuspFormPointExists → SemistableCompatibility.T.LocalGlobalIwahoriDefinite → GeoPol → PolarisedTwistsRegularSum False
def RegularAlgebraicGeometricImplication : Prop := ∀ s, PlaceSplittingProperties → GaloisAlgebraicCharacter → Glue → LocalDeRhamSenInputs → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → DsA s → PolarisedTwistsRegularSum s → ConstituentsOfSemisimpleLimit s → ConstituentsRegularOverGoodField s
def GeometricInRank (k : Kind) (s : Prop) (n : ℕ) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W0.C F) (w : ℤ) (ρ : DworkFamily.St.Rep p n),
  IsCMNumberField₂ F → W0.rk π = n → Alg (W := W0) {π} w → Reg (W := W0) {π} → (s → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph π P) →
  DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W0) ι {π} w ρ → ∃ μ, RegGeom k F μ ρ ∧
    (s → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ))
def FontaineMazurBelowRank (k : Kind) (n : ℕ) : Prop := W0.FontaineMazur₂ k IsCMNumberField₂ fun _ m _ _ _ F ρ => 2 ≤ m ∧ m < n ∧ St.Irr F ρ
def GeometricCrystallineInduction : Prop := ∀ n, WorldLaws W0 → FontaineMazurBelowRank .pcr n → RegularAlgebraicBaseChange True → ConstituentsRegularOverGoodField True → GeometricInRank .pcr True n
def GeometricSemistableInduction : Prop := ∀ n, WorldLaws W0 → FontaineMazurBelowRank .pst n → RegularAlgebraicBaseChange False → ConstituentsRegularOverGoodField False → GeometricInRank .pst False n ∧ GeometricInRank .dR False n
end world
end NonPolarizableAndCovers
