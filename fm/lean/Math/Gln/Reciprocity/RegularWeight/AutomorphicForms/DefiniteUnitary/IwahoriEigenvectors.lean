import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.PolynomialModels
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
section loc
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
def refinementEigenvalue (w : Pl E) (α : Fin N → ℂ) (a : Fin N → ℤ) : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB N i * a i) * ∏ i, α i ^ a i
def HasIwahoriEigenvector {w : Pl E} (ρ : Rp (GLv (Fin N) w)) (α : Fin N → ℂ) : Prop := (∀ i, α i ≠ 0) ∧ ∃ y, y ≠ 0 ∧ y ∈ fx ρ (AutomorphicRepresentationsGL.Iw w N) ∧
  ∀ a, Antitone a → hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a) y = refinementEigenvalue w α a • y
def fundamentalCoweight (N k : ℕ) : Fin N → ℤ := fun i => if (i : ℕ) < k then 1 else 0
end loc
def IwahoriOperatorsMultiply : Prop := ForallNumberFieldPlaces fun E _ _ w => ∀ N : ℕ, (∀ g, (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) g).Finite) ∧
  ∀ (Y : Type) [AddCommGroup Y] (ρ : GLv (Fin N) w →* AddMonoid.End Y) (y : Y), (∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ k y = y) →
    ∀ a b, Antitone a → Antitone b →
      ∑ᶠ c ∈ UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a), ρ c.out (∑ᶠ c' ∈ UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w b), ρ c'.out y) =
        ∑ᶠ c ∈ UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (a + b)), ρ c.out y
def IwahoriRefinements : Prop := ∀ (E : Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)), 0 < N → ρ.Good →
  (AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw w N) → ∃ α, HasIwahoriEigenvector ρ α) ∧
  (∀ y ∈ fx ρ (AutomorphicRepresentationsGL.Iw w N), y ≠ 0 → ∀ c : ℕ → ℂ, (∀ k ≤ N, hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (fundamentalCoweight N k)) y = c k • y) →
    ∃ α, HasIwahoriEigenvector ρ α ∧ ∀ k ≤ N, c k = refinementEigenvalue w α (fundamentalCoweight N k)) ∧
  ∀ α, HasIwahoriEigenvector ρ α → (SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w) α → ρ.Sph) ∧ (ρ.Sph → AutomorphicTensorProduct.sat ρ = Finset.univ.val.map α) ∧
    ∀ ρ' : Rp (GLv (Fin N) w), AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → HasIwahoriEigenvector ρ' α
section glob
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
def OvT (τ : k →+* ℂ) (w : Pl k) : Prop := ∀ x : 𝓞 k, x ∈ w.asIdeal ↔ ‖ι.symm (τ x)‖ < 1
def IsEx (τ : k →+* ℂ) (w : Pl k) (e : Fv k w →+* Ql p) : Prop := Continuous e ∧ ∀ x : k, e (algebraMap k _ x) = ι.symm (τ x)
def uniformiserImage (τ : k →+* ℂ) (w : Pl k) : Ql p := Classical.epsilon fun z => ∃ e, IsEx ι τ w e ∧ z = e (SymplecticTransfer.unif w : (Fv k w)ˣ)
def normalisedRefinement (a : (k →+* ℂ) → Fin N → ℤ) (w : Pl k) (α : Fin N → ℂ) (j : Fin N) : Ql p :=
  ι.symm ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N j * α j) / ∏ τ with OvT ι τ w, uniformiserImage ι τ w ^ a τ j.rev
def IsNearWeight₂ (a a' : (k →+* ℂ) → Fin N → ℤ) (τ₀ : k →+* ℂ) (w₀ : Pl k) (p M : ℕ) : Prop :=
  (∀ τ, τ ≠ τ₀ → τ ≠ ComplexEmbedding.conjugate τ₀ → a' τ = a τ) ∧
    ∀ j, (((Ideal.absNorm w₀.asIdeal - 1) * p ^ M : ℕ) : ℤ) ∣ a' τ₀ j - a τ₀ j
variable [IsCMField k]
structure IwahoriPlaceSets (p : ℕ) (S T : Finset (Pl k)) : Prop where
  ov : ∀ w ∈ ovP k p, cP w ≠ w ∧ w ∈ S
  cl : ∀ w ∈ S, cP w ∈ S
  iw : ∀ w ∈ T, w ∈ ovP k p ∧ cP w ∉ T
  aux : ∃ u ∈ S, cP u ≠ u ∧ u ∉ T ∧ cP u ∉ T
structure RefinedConstituent {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) (Y : Submodule ℂ D.M.Y) (lam : Pl k → Multiset ℂ)
    (α : Pl k → Fin (n + 1) → ℂ) : Prop where
  irr : IsIrreducibleSubrepresentation D.M Y
  sph : IsSphericalAtInertPlaces D.q D.M Y
  off : D.Off Y S lam
  iw : ∀ w ∈ T, ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ HasIwahoriEigenvector ρ (α w)
end glob
def WeightInterpolation : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α (τ₀ : k →+* ℂ) w₀,
  UnitaryLift.Unr k → IwahoriPlaceSets p S T → w₀ ∈ T → OvT ι τ₀ w₀ → RefinedConstituent D S T Y lam α →
  ∃ b : Ix (n + 1) S → Ol p, IsEv ι lam b ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (l' : AlgebraicWeight₂ (A0 k n)) (D' : DefiniteUnitaryForms₂ l'), IsNearWeight₂ l.a l'.a τ₀ w₀ p M →
    ∃ Y' lam' α', ∃ b' : Ix (n + 1) S → Ol p, RefinedConstituent D' S T Y' lam' α' ∧ IsEv ι lam' b' ∧ (∀ x, ‖(b' x : Ql p) - b x‖ ≤ ε) ∧
      ∀ w ∈ T, ∀ j, ‖normalisedRefinement ι l'.a w (α' w) j - normalisedRefinement ι l.a w (α w) j‖ ≤ ε
section lev
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (q : HermitianMatrixFrame (A0 k n))
def IwahoriPrincipalLevel₂ (S T : Finset (Pl k)) (m : ℕ) : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :=
  U1 q ⊓ (⨅ w ∈ T, (AutomorphicRepresentationsGL.Iw w (n + 1)).comap (pG q w)) ⊓
    ⨅ u ∈ S, ⨅ _ : cP u ≠ u ∧ u ∉ T ∧ cP u ∉ T, (PrincipalCongruenceSubgroup₆ u (n + 1) m).comap (pG q u)
def JIw (w : Pl k) (a : Fin (n + 1) → ℤ) : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :=
  if h : cP w ≠ w ∧ (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a)).Finite then h.2.toFinset.image fun c => jG q h.1
    (Classical.epsilon fun x => (∃ u ∈ AutomorphicRepresentationsGL.Iw w (n + 1), x = u * SymplecticTransfer.tμ (n + 1) w a) ∧ (x : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = c) else ∅
def AllHeckeOperators (S T : Finset (Pl k)) : Ix (n + 1) S ⊕ T × {a : Fin (n + 1) → ℤ // Antitone a} → Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))
  | .inl x => SmallMatrixCongruences.HeckeCosetImages q S x
  | .inr x => JIw q x.1.1 x.2.1
end lev
def AllF (P : ∀ (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) (q : HermitianMatrixFrame (A0 k n))
    (S T : Finset (Pl k)), Prop) : Prop :=
  AllL fun k _ _ p _ ι => ∀ n (q : HermitianMatrixFrame (A0 k n)) (S T : Finset (Pl k)), q.e = e0 k (n + 1) → UnitaryLift.Unr k → IwahoriPlaceSets p S T → P k p ι n q S T
def Frame : Prop := AllF fun k _ _ p _ ι n q S T => ∃ (τ : AutomorphicRepresentationsGL.CP k → (k →+* ℂ)) (w : AutomorphicRepresentationsGL.CP k → Pl k) (e : ∀ i, Fv k (w i) →+* Ql p),
  (∀ i, (τ i = AutomorphicRepresentationsGL.coE i ∨ τ i = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) ∧ w i ∈ ovP k p ∧ OvT ι (τ i) (w i) ∧ cP (w i) ∉ T ∧
    IsEx ι (τ i) (w i) (e i) ∧ uniformiserImage ι (τ i) (w i) = e i (SymplecticTransfer.unif (w i) : (Fv k (w i))ˣ) ∧
    (∀ x, ‖e i x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (∀ x, ‖e i x‖ < 1 ↔ ‖x‖ < 1) ∧
    (∀ x, ‖x‖ < 1 → ‖e i x‖ ≤ ‖e i (SymplecticTransfer.unif (w i) : (Fv k (w i))ˣ)‖) ∧
    ∀ x : Fv k (w i), ‖x‖ = 1 → ‖x ^ (Ideal.absNorm (w i).asIdeal - 1) - 1‖ < 1) ∧
  (∀ u ∈ T, ∀ τ', OvT ι τ' u ↔ ∃ i, τ i = τ' ∧ w i = u) ∧ Function.Injective τ ∧
  ∀ l : AlgebraicWeight₂ (A0 k n), ∃ ζ : ∀ i, GL (Fin (n + 1)) ℂ →* WeilDeligneTheory.Mat (l.d i) ℂ, (∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (l.a (τ i)) (ζ i)) ∧
    ∀ γ, DefiniteUnitaryGroup.piHom (fun i => (ζ i).comp ((Matrix.GeneralLinearGroup.map (ι.toRingHom.comp (e i))).comp (pG q (w i)))) (rationalUnitaryInclusion γ) = l.ρ γ
def Hec : Prop := AllF fun k _ _ p _ ι n q S T =>
  (∃ m₀, ∀ m ≥ m₀, ∀ γ g, g⁻¹ * rationalUnitaryInclusion γ * g ∈ IwahoriPrincipalLevel₂ q S T m → γ = 1) ∧ ∀ m, IsOpen (IwahoriPrincipalLevel₂ q S T m : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))) ∧
  (∃ R : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))), ∀ g, ∃ γ, ∃ x ∈ R, ∃ u ∈ IwahoriPrincipalLevel₂ q S T m, g = rationalUnitaryInclusion γ * x * u) ∧
  ∀ (V : Type) [AddCommGroup V] (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V), (∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, H (g * u) = H g) → ∀ b,
    (∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, TT (AllHeckeOperators q S T b) H (g * u) = TT (AllHeckeOperators q S T b) H g) ∧
    ∀ b', TT (AllHeckeOperators q S T b) (TT (AllHeckeOperators q S T b') H) = TT (AllHeckeOperators q S T b') (TT (AllHeckeOperators q S T b) H)
def Vec : Prop := AllF fun k _ _ p _ ι n q S T => ∀ (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))) Y (α : Pl k → Fin (n + 1) → ℂ), IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M Y →
  IsSphericalAtInertPlaces q M Y → (∀ w ∉ S, cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ρ.Sph) → (∀ w ∈ T, ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ HasIwahoriEigenvector ρ (α w)) →
  ∃ y ∈ Y, y ≠ 0 ∧ (∃ m₀, ∀ m ≥ m₀, ∀ g ∈ IwahoriPrincipalLevel₂ q S T m, M.π g y = y) ∧
    ∀ w ∈ T, ∀ a, Antitone a → ∑ x ∈ JIw q w a, M.π x y = refinementEigenvalue w (α w) a • y
def Ext : Prop := AllF fun k _ _ p _ ι n q S T => ∀ (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))) y m
  (s : Ix (n + 1) S ⊕ T × {a : Fin (n + 1) → ℤ // Antitone a} → ℂ), IsSmoothAdmissibleUnitarisable M → y ≠ 0 →
  (∀ g ∈ IwahoriPrincipalLevel₂ q S T m, M.π g y = y) → (∀ b, ∑ x ∈ AllHeckeOperators q S T b, M.π x y = s b • y) →
  ∃ Y, ∃ (lam : Pl k → Multiset ℂ) (α : Pl k → Fin (n + 1) → ℂ), IsIrreducibleSubrepresentation M Y ∧ IsSphericalAtInertPlaces q M Y ∧
    (∀ w ∉ S, cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w) ∧
    (∀ x : Ix (n + 1) S, (lam x.1.1).card = n + 1 ∧ (s (.inl x) : ℂ) = ev x.1.1 (n + 1) x.2 (lam x.1.1)) ∧
    (∀ w ∈ T, ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ HasIwahoriEigenvector ρ (α w)) ∧ ∀ x : T × {a : Fin (n + 1) → ℤ // Antitone a}, s (.inr x) = refinementEigenvalue x.1.1 (α x.1.1) x.2.1
def IwahoriRefinementsImplication : Prop := LocalOrbitalIntegralBasics → HeckePreservesSpherical → LocalTraceProperties → SimpleTraceFormula.IwahoriDoubleCosetTrace → IwahoriOperatorsMultiply → IwahoriRefinements
def HeckeImplication : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → IwahoriOperatorsMultiply → Hec
def EigenvectorImplication : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → IwahoriOperatorsMultiply → Vec
def ExtensionImplication : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → IwahoriOperatorsMultiply → IwahoriRefinements → Ext
def HighestWeightImpliesFrame : Prop := HwD → Frame
def InterpolationImplication : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → IwahoriOperatorsMultiply → ModEx → Core → Frame → Hec → Vec → Ext → WeightInterpolation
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
namespace NonPolarizableAndCovers
section defs
variable {p N : ℕ} [Fact p.Prime]
def DRj (j : Qb →+* Ql p) (r : Rep N (Ol p)) (w : Fin N → ℤ) : Prop := PhiModuleTheory.T.DBs (PadicHodge.localPullbackRep j r) 1 w
def HasSenPolynomialAt (j : Qb →+* Ql p) (r : Rep N (Ol p)) (Q : (Ql p)[X]) : Prop := PhiModuleTheory.T.IsSen (PadicHodge.localPullbackRep j r) 1 Q
abbrev emb (ι : Ql p ≃+* ℂ) (k : Fld) (j : Qb →+* Ql p) : k →+* ℂ := ι.toRingHom.comp (j.comp (algebraMap k Qb))
def exW {n : ℕ} (a : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : ℤ := a i + (n - i.val : ℕ)
def InBox {n : ℕ} (a w : Fin (n + 1) → ℤ) : Prop := ∀ i, a (Fin.last n) ≤ w i ∧ w i ≤ a 0 + n
def IsDeRhamInWeightBox {k : Fld} {n : ℕ} (ι : Ql p ≃+* ℂ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (P : Ideal Zb) (r : Rep (n + 1) (Ol p)) : Prop :=
  ∃ M : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.D.dR (n + 1) p k P r M ∧ ∀ j, LocalLiftingRing.Induces j P → ∀ h ∈ M j, a (emb ι k j) (Fin.last n) ≤ h ∧ h ≤ a (emb ι k j) 0 + n
def ExD {k : Fld} {n : ℕ} (ι : Ql p ≃+* ℂ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (P : Ideal Zb) (r : Rep (n + 1) (Ol p)) : Prop :=
  PadicHodge.D.dR (n + 1) p k P r fun j => Finset.univ.val.map (exW (a (emb ι k j)))
variable {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ)
def AtL (lam : Pl k → Multiset ℂ) (r : Rep N (Ol p)) : Prop := IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
  ∀ᶠ w in cofinite, cP w ≠ w → ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (lam w))
def IsAttachedAlmostEverywhere (P : Cusp k (Fin N)) (r : Rep N (Ol p)) : Prop := IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
  ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
end defs
def LocalDeRhamSenInputs : Prop := ∀ (p : ℕ) [Fact p.Prime], PhiModuleTheory.T.DeRhamBasisLaws p ∧ PhiModuleTheory.T.SenPolynomialLaws p ∧ PhiModuleTheory.T.LimitsOfPointsProperty p ∧ PhiModuleTheory.T.ConjugatesConvergeOfTraces p
def Glue : Prop := ∀ (p N : ℕ) [Fact p.Prime] (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol p)), P.IsMaximal → (p : Zb) ∈ P →
  IsRep (Gal k) r → (∀ M : LocalLiftingRing.HodgeTateWeightFamily p, PadicHodge.D.dR N p k P r M ↔ ∀ j, LocalLiftingRing.Induces j P → ∃ w, DRj j r w ∧ M j = Finset.univ.val.map w) ∧
  (∀ j w, LocalLiftingRing.Induces j P → DRj j r w → HasSenPolynomialAt j r (PhiModuleTheory.T.wPol w)) ∧ (∀ j, LocalLiftingRing.Induces j P → ∃! Q, HasSenPolynomialAt j r Q) ∧
  ∀ (k' : Fld) (r' : Rep N (Ol p)) (X : GL (Fin N) (Ql p)), FiniteDimensional ℚ k' → (∀ g ∈ Gal k', gen r' g = X * gen r g * X⁻¹) →
    ∀ j, LocalLiftingRing.Induces j P → (∀ w, DRj j r w → DRj j r' w) ∧ ∀ Q, HasSenPolynomialAt j r Q → HasSenPolynomialAt j r' Q
def TrCl : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (S : Finset (Pl k)) lam lam' (b b' : Ix N S → Ol p) (r r' : Rep N (Ol p)) (ε : ℝ),
  0 < N → IsEv ι lam b → IsEv ι lam' b' → AtL ι lam r → AtL ι lam' r' → (∀ x, ‖(b' x : Ql p) - b x‖ ≤ ε) →
  ∀ g ∈ Gal k, ‖(gen r' g).val.trace - (gen r g).val.trace‖ ≤ ε
def LimitsOfPoints : Prop := ∀ (p N : ℕ) [Fact p.Prime] (k : Fld) [NumberField k] (r : Rep N (Ol p)) (s : ℕ → Rep N (Ol p)) (ε : ℕ → ℝ),
  IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) → (∀ m, IsRep (Gal k) (s m)) → Tendsto ε atTop (𝓝 0) →
  (∀ m, ∀ g ∈ Gal k, ‖(gen (s m) g).val.trace - (gen r g).val.trace‖ ≤ ε m) →
  ∀ (P : Ideal Zb) j, P.IsMaximal → LocalLiftingRing.Induces j P →
    (∀ a b : ℤ, (∀ m, ∃ w, (∀ i, a ≤ w i ∧ w i ≤ b) ∧ DRj j (s m) w) → ∃ w, (∀ i, a ≤ w i ∧ w i ≤ b) ∧ DRj j r w) ∧
    ∀ Q (R : ℕ → (Ql p)[X]), HasSenPolynomialAt j r Q → (∀ m, HasSenPolynomialAt j (s m) (R m)) → ∀ i, Tendsto (fun m => (R m).coeff i) atTop (𝓝 (Q.coeff i))
def CrystallineConstituents : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (r : Rep (n + 1) (Ol p)), 0 < n →
  IsLargeCMField k (n + 1) → (∀ w ∈ ovP k p, cP (E := k) w ≠ w) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ᶠ w in cofinite, ∀ (v : UnitarySimilitudeShimura.Over k w) ρ, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph) →
    (∃ w₀ ∈ ovP k p, w₀ ≠ w ∧ w₀ ≠ cP w) → Crystallinity.IsCrystallineInWeightRange ι l.a v.P r
def Slp : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (w : Pl k), w ∈ ovP k p →
  (∀ τ, OvT ι τ w → ‖uniformiserImage ι τ w‖ < 1 ∧ uniformiserImage ι τ w ≠ 0 ∧ ∀ τ', OvT ι τ' w → ‖uniformiserImage ι τ' w‖ = ‖uniformiserImage ι τ w‖) ∧
  ∀ ν : Fin N → ℝ, (∀ j, 0 < ν j) → ∃ g : ℕ, ∀ (a : (k →+* ℂ) → Fin N → ℤ) (α : Fin N → ℂ) τ₀, OvT ι τ₀ w → (∀ τ, Antitone (a τ)) →
    (∀ i j, i < j → a τ₀ j + g ≤ a τ₀ i) → (∀ j, ‖normalisedRefinement ι a w α j‖ = ν j) → SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w) α
structure PointWithGaloisRep {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l)
    (S T : Finset (Pl k)) (Y : Submodule ℂ D.M.Y) (lam : Pl k → Multiset ℂ) (α : Pl k → Fin (n + 1) → ℂ) (r : Rep (n + 1) (Ol p)) :
    Prop where
  pt : RefinedConstituent D S T Y lam α
  att : AtL ι lam r
  conjSelfDual₂ : UnitarySimilitudeShimura.IsConjugateSelfDual k r
  unr : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, Unram k v.P r
def GaloisWeightInterpolation : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α r (τ₀ : k →+* ℂ) w₀,
  IsLargeCMField k (n + 1) → IwahoriPlaceSets p S T → w₀ ∈ T → OvT ι τ₀ w₀ → PointWithGaloisRep ι D S T Y lam α r →
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ a' : (k →+* ℂ) → Fin (n + 1) → ℤ, (∀ τ, Antitone (a' τ)) →
    (∀ τ i, a' (ComplexEmbedding.conjugate τ) i = -a' τ i.rev) → IsNearWeight₂ l.a a' τ₀ w₀ p M →
    ∃ (l' : AlgebraicWeight₂ (A0 k n)) (D' : DefiniteUnitaryForms₂ l') (Y' : Submodule ℂ D'.M.Y), ∃ lam' α' r', l'.a = a' ∧ PointWithGaloisRep ι D' S T Y' lam' α' r' ∧
      (∀ g ∈ Gal k, ‖(gen r' g).val.trace - (gen r g).val.trace‖ ≤ ε) ∧
      ∀ w ∈ T, ∀ j, ‖normalisedRefinement ι a' w (α' w) j - normalisedRefinement ι l.a w (α w) j‖ ≤ ε ∧ ‖normalisedRefinement ι a' w (α' w) j‖ = ‖normalisedRefinement ι l.a w (α w) j‖
def PointsDeRhamInBox : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S T : Finset (Pl k)) Y lam α r w₀ (v : UnitarySimilitudeShimura.Over k w₀),
  0 < n → IsLargeCMField k (n + 1) → IwahoriPlaceSets p S T → w₀ ∈ T → (∃ w₁ ∈ ovP k p, w₁ ≠ w₀ ∧ w₁ ≠ cP w₀) → (∃ τ τ', τ ≠ τ' ∧ OvT ι τ w₀ ∧ OvT ι τ' w₀) →
  PointWithGaloisRep ι D S T Y lam α r → IsDeRhamInWeightBox ι l.a v.P r
structure IsGoodField (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ) : Prop where
  bl : ∃ E₀, IsLargeBaseField k E₀ N p
  bs : IsLargeCMField k N
  spl : ∀ w ∈ ovP k p, cP (E := k) w ≠ w
  oth : ∀ w ∈ ovP k p, ∃ w₁ ∈ ovP k p, w₁ ≠ w ∧ w₁ ≠ cP w
  two : ∀ w ∈ ovP k p, ∃ τ τ', τ ≠ τ' ∧ OvT ι τ w ∧ OvT ι τ' w
def IwahoriBaseChange : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), P.IsRegularAlgebraicConjSelfDual → P.Wt a → IsAttachedAlmostEverywhere ι P r →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (h : k ≤ k') (P' : Cusp k' (Fin (n + 1))), IsGoodField k' p ι (n + 1) ∧
    Coh (fun τ => a (τ.comp (IntermediateField.inclusion h).toRingHom)) P' ∧ SphIn P' ∧ IsAttachedAlmostEverywhere ι P' r ∧
    ∀ w ∈ ovP k' p, AutomorphicRepresentationsGL.Fixes (P'.loc w) (AutomorphicRepresentationsGL.Iw w (n + 1))
def CuspFormPointExists : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)) (T : Finset (Pl k)),
  IsGoodField k p ι (n + 1) → Coh a P → SphIn P → IsAttachedAlmostEverywhere ι P r → (∀ w ∈ T, w ∈ ovP k p ∧ cP w ∉ T ∧ AutomorphicRepresentationsGL.Fixes (P.loc w) (AutomorphicRepresentationsGL.Iw w (n + 1))) →
  ∃ (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (S : Finset (Pl k)) (Y : Submodule ℂ D.M.Y) (α : Pl k → Fin (n + 1) → ℂ), l.a = a ∧ IwahoriPlaceSets p S T ∧
    D.IsUnitaryBaseChange₃ Y P ∧ (∀ w ∈ T, HasIwahoriEigenvector (P.loc w) (α w)) ∧ PointWithGaloisRep ι D S T Y (fun w => AutomorphicTensorProduct.sat (P.loc w)) α r
def GeoBox : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), 0 < n → P.IsRegularAlgebraicConjSelfDual → P.Wt a →
  IsAttachedAlmostEverywhere ι P r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → IsDeRhamInWeightBox ι a v.P r
def GeoPol : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), P.IsRegularAlgebraicConjSelfDual → P.Wt a →
  IsAttachedAlmostEverywhere ι P r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → ExD ι a v.P r
def GluingImplication₂ : Prop := LocalDeRhamSenInputs → Glue ∧ LimitsOfPoints
def GaloisInterpolationImplication : Prop := SpectralInputs → GaloisDefiniteAllForms → Slp → WeightInterpolation → TrCl → GaloisWeightInterpolation
def DefiniteGeometricImplication : Prop := SpectralInputs → IwahoriRefinements → Slp → GaloisWeightInterpolation → Glue → LimitsOfPoints → CrystallineConstituents → PointsDeRhamInBox
def DWN : Prop := SpectralInputs → Down → ConjugateSelfDualPolarisation → WeakGaloisRepresentationsOfCuspForms → IwahoriRefinements → CuspFormPointExists
def GeometricBoxImplication : Prop := PlaceSplittingProperties → Glue → IwahoriBaseChange → CuspFormPointExists → PointsDeRhamInBox → GeoBox
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphyLiftingStatement (Ql)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.TeichmullerRepresentatives
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {w : Pl k}
theorem nle (x : Fv k w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem nlt (x : Fv k w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff
section emb
variable (e : Fv k w →+* Ql p) (c3 : ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1)
include c3
theorem e_le (x : Fv k w) : ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := (c3 x).symm.trans (nle x).symm
theorem e_lt (x : Fv k w) : ‖e x‖ < 1 ↔ ‖x‖ < 1 := by
  by_cases x0 : x = 0
  · subst x0; simp
  have h := e_le e c3 x⁻¹
  rw [map_inv₀, norm_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero e).2 x0)),
    inv_le_one₀ (norm_pos_iff.2 x0)] at h
  exact not_le.symm.trans (h.not.trans not_le)
theorem e_unif (x : Fv k w) (h : ‖x‖ < 1) : ‖e x‖ ≤ ‖e (SymplecticTransfer.unif w : (Fv k w)ˣ)‖ := by
  have hu : ‖((SymplecticTransfer.unif w : (Fv k w)ˣ) : Fv k w)‖ = (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.norm_unif w
  have hq := SymplecticTransfer.residueCard_pos₃ w
  have h1 : ‖x‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
    have := (SymplecticTransfer.norm_lt_zpow_iff x (-1)).1 (by simpa using h)
    simpa using this
  have y1 : ‖x * ((SymplecticTransfer.unif w)⁻¹ : (Fv k w)ˣ).val‖ ≤ 1 := by
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, hu, inv_inv]
    calc ‖x‖ * SymplecticTransfer.qv w ≤ (SymplecticTransfer.qv w)⁻¹ * SymplecticTransfer.qv w := by gcongr
      _ = 1 := inv_mul_cancel₀ hq.ne'
  have e1 : x = x * ((SymplecticTransfer.unif w)⁻¹ : (Fv k w)ˣ).val * (SymplecticTransfer.unif w : (Fv k w)ˣ) := by simp
  conv_lhs => rw [e1]
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((e_le e c3 _).2 y1)
end emb
theorem res_pow {R : Type} [CommRing R] [IsLocalRing R] {q : ℕ} (h : Nat.card (IsLocalRing.ResidueField R) = q) (q0 : q ≠ 0)
    (y : R) (ru : IsLocalRing.residue R y ≠ 0) : IsLocalRing.residue R (y ^ (q - 1) - 1) = 0 := by
  have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (h.trans_ne q0)
  have := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have e1 := FiniteField.pow_card_sub_one_eq_one _ ru
  rw [← Nat.card_eq_fintype_card, h] at e1
  rw [map_sub, map_pow, e1, map_one, sub_self]
theorem res_ne (r : w.adicCompletionIntegers k) (h2 : ¬ Valued.v (r : Fv k w) < 1) :
    IsLocalRing.residue (w.adicCompletionIntegers k) r ≠ 0 := fun c => h2 ((AutomorphyLiftingStatement.nonunit_iff w r).1 c)
theorem ex_int (x : Fv k w) (h1 : Valued.v x ≤ 1) : ∃ r : w.adicCompletionIntegers k, (r : Fv k w) = x :=
  ⟨⟨x, (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 k) k w).2 h1⟩, rfl⟩
theorem teich_r (r : w.adicCompletionIntegers k) (h2 : ¬ Valued.v (r : Fv k w) < 1) :
    ‖(r : Fv k w) ^ (Ideal.absNorm w.asIdeal - 1) - 1‖ < 1 := by
  have e2 := res_pow (AutomorphyLiftingStatement.card_res w) (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot) r (res_ne r h2)
  have e3 := (AutomorphyLiftingStatement.nonunit_iff w _).1 e2
  refine (nlt _).2 ?_
  simpa using e3
theorem teich (x : Fv k w) (h : ‖x‖ = 1) : ‖x ^ (Ideal.absNorm w.asIdeal - 1) - 1‖ < 1 := by
  have h1 : Valued.v x ≤ 1 := (nle x).1 h.le
  have h2 : ¬ Valued.v x < 1 := fun c => by
    have := (nlt x).2 c
    rw [h] at this
    exact lt_irrefl _ this
  obtain ⟨r, rfl⟩ := ex_int x h1
  exact teich_r r h2
theorem ex_unique {e e' : Fv k w →+* Ql p} (h : Continuous e) (h' : Continuous e')
    (a : ∀ x : k, e (algebraMap k _ x) = e' (algebraMap k _ x)) : e = e' :=
  RingHom.ext fun x => congrFun ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap k w).equalizer h h' (funext a)) x
end NonPolarizableAndCovers.TeichmullerRepresentatives
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphyLiftingStatement (Ql)
open CharactersWithLocalConditions WeilDeligneTheory UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.InverseTransposeAtComplexPlaces
open ComplexEmbedding (conjugate)
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
variable {ι} in
theorem place_unique_of_over {τ : k →+* ℂ} {u u' : Pl k} (h : OvT ι τ u) (h' : OvT ι τ u') : u = u' :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans (h' x).symm)
variable {ι} in
theorem mem_placesOver_of_over {τ : k →+* ℂ} {u : Pl k} (h : OvT ι τ u) : u ∈ ovP k p := by
  refine (h (p : 𝓞 k)).2 ?_
  simpa using DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p)
variable {ι} in
theorem uniformiserImage_eq {τ : k →+* ℂ} {u : Pl k} {e : Fv k u →+* Ql p} (h : IsEx ι τ u e) :
    uniformiserImage ι τ u = e (SymplecticTransfer.unif u : (Fv k u)ˣ) := by
  obtain ⟨e', h', z⟩ := Classical.epsilon_spec (p := fun z => ∃ e, IsEx ι τ u e ∧ z = e (SymplecticTransfer.unif u : (Fv k u)ˣ)) ⟨_, e, h, rfl⟩
  have : e' = e := TeichmullerRepresentatives.ex_unique h'.1 h.1 fun x => (h'.2 x).trans (h.2 x).symm
  unfold uniformiserImage
  rw [z, this]
theorem data [IsCMField k] : ∃ (W : (k →+* ℂ) → Pl k) (X : ∀ φ, Fv k (W φ) →+* Ql p), (∀ φ, OvT ι φ (W φ)) ∧ (∀ φ, IsEx ι φ (W φ) (X φ)) ∧
    ∀ φ x, Valued.v x ≤ 1 ↔ ‖X φ x‖ ≤ 1 := by
  obtain ⟨pl, ext, c1, c2, c3, c4⟩ := (DefiniteUnitaryGroup.tEmb k).1 p
  let t : (k →+* ℂ) → (k →+* Ql p) := fun φ => ι.symm.toRingHom.comp φ
  refine ⟨fun φ => pl (t φ), fun φ => ext (t φ), fun φ x => ?_, fun φ => ⟨c1 _, fun x => c2 (t φ) x⟩, fun φ => c3 (t φ)⟩
  exact Crystallinity.PadicWeightPlaces.mem_iff (τ := t φ) (ext (t φ)) (c2 (t φ)) (c3 (t φ)) x
variable [IsCMField k]
variable {ι} in
theorem over_conjugate {τ : k →+* ℂ} {u : Pl k} (h : OvT ι τ u) : OvT ι (conjugate τ) (cP u) := fun x => by
  show IsCMField.ringOfIntegersComplexConj k x ∈ u.asIdeal ↔ _
  rw [h]
  have e : τ ((IsCMField.ringOfIntegersComplexConj k x : 𝓞 k) : k) = conjugate τ (x : k) :=
    IsCMField.complexEmbedding_complexConj (K := k) τ (x : k)
  rw [e]
def adaptedEmbedding (W : (k →+* ℂ) → Pl k) (T : Finset (Pl k)) (i : AutomorphicRepresentationsGL.CP k) : k →+* ℂ :=
  if cP (W (AutomorphicRepresentationsGL.coE i)) ∈ T then conjugate (AutomorphicRepresentationsGL.coE i) else AutomorphicRepresentationsGL.coE i
section sel
variable {W : (k →+* ℂ) → Pl k} {T : Finset (Pl k)}
theorem adaptedEmbedding_of_mem {i : AutomorphicRepresentationsGL.CP k} (h : cP (W (AutomorphicRepresentationsGL.coE i)) ∈ T) : adaptedEmbedding W T i = conjugate (AutomorphicRepresentationsGL.coE i) := if_pos h
theorem adaptedEmbedding_of_not_mem {i : AutomorphicRepresentationsGL.CP k} (h : cP (W (AutomorphicRepresentationsGL.coE i)) ∉ T) : adaptedEmbedding W T i = AutomorphicRepresentationsGL.coE i := if_neg h
theorem adaptedEmbedding_eq_or_eq_conjugate (i : AutomorphicRepresentationsGL.CP k) : adaptedEmbedding W T i = AutomorphicRepresentationsGL.coE i ∨ adaptedEmbedding W T i = conjugate (AutomorphicRepresentationsGL.coE i) := by
  by_cases h : cP (W (AutomorphicRepresentationsGL.coE i)) ∈ T
  · exact .inr (adaptedEmbedding_of_mem h)
  · exact .inl (adaptedEmbedding_of_not_mem h)
theorem mk_adaptedEmbedding (i : AutomorphicRepresentationsGL.CP k) : InfinitePlace.mk (adaptedEmbedding W T i) = i.1 := by
  rcases adaptedEmbedding_eq_or_eq_conjugate (W := W) (T := T) i with e | e <;> rw [e]
  · exact InfinitePlace.mk_embedding _
  · rw [InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding _
theorem adaptedEmbedding_injective : Function.Injective (adaptedEmbedding W T) := fun i j e =>
  Subtype.ext ((mk_adaptedEmbedding (W := W) (T := T) i).symm.trans ((congrArg _ e).trans (mk_adaptedEmbedding j)))
variable (hc : ∀ φ, W (conjugate φ) = cP (W φ)) (hT : ∀ w ∈ T, cP w ∉ T)
include hc hT
theorem conj_place_adaptedEmbedding_not_mem (i : AutomorphicRepresentationsGL.CP k) : cP (W (adaptedEmbedding W T i)) ∉ T := by
  by_cases h : cP (W (AutomorphicRepresentationsGL.coE i)) ∈ T
  · rw [adaptedEmbedding_of_mem h, hc]; exact hT _ h
  · rw [adaptedEmbedding_of_not_mem h]; exact h
theorem over_iff_exists_adaptedEmbedding (H : ∀ φ, OvT ι φ (W φ)) {u : Pl k} (hu : u ∈ T) (τ' : k →+* ℂ) :
    OvT ι τ' u ↔ ∃ i, adaptedEmbedding W T i = τ' ∧ W (adaptedEmbedding W T i) = u := by
  constructor
  · intro h
    have e1 : W τ' = u := place_unique_of_over (H τ') h
    let i : AutomorphicRepresentationsGL.CP k := ⟨InfinitePlace.mk τ', IsTotallyComplex.isComplex _⟩
    have e2 : adaptedEmbedding W T i = τ' := by
      rcases InfinitePlace.embedding_mk_eq τ' with e | e
      · have e' : AutomorphicRepresentationsGL.coE i = τ' := e
        rw [adaptedEmbedding_of_not_mem (by rw [e', e1]; exact hT u hu), e']
      · have e' : AutomorphicRepresentationsGL.coE i = conjugate τ' := e
        rw [adaptedEmbedding_of_mem (by rw [e', hc, e1, UnitaryTraceFormula.SplitPlaceFrame.conjPlace_conjPlace_eq_self]; exact hu), e']
        exact star_star τ'
    exact ⟨i, e2, by rw [e2, e1]⟩
  · rintro ⟨i, rfl, rfl⟩
    exact H _
end sel
def inverseTranspose₃ (N : ℕ) : GL (Fin N) ℂ →* GL (Fin N) ℂ where
  toFun g := ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  map_one' := by ext1; simp
  map_mul' g h := by ext1; simp [mul_inv_rev, Matrix.transpose_mul]
theorem inverseTranspose_val {N : ℕ} (g : GL (Fin N) ℂ) : (inverseTranspose₃ N g).val = (g⁻¹).valᵀ := rfl
theorem inverseTranspose_conjugate_embedding {n : ℕ} (i : AutomorphicRepresentationsGL.CP k) (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra k (n + 1))) (G : GL (Fin (n + 1)) ℂ)
    (hG : G.val = γ.1.val.map (conjugate (AutomorphicRepresentationsGL.coE i))) : inverseTranspose₃ (n + 1) G = (A0 k n).gl i γ.1 := by
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := γ.1.val.map (AutomorphicRepresentationsGL.coE i) with hC
  have e1 : ((A0 k n).gl i γ.1).val = C := rfl
  have e2 : (A0 k n).ψ i (star γ.1.val) = G.valᵀ := by
    have := (A0 k n).adj i γ.1.val
    refine this.trans ?_
    rw [hG]
    ext a b
    simp [A0, Matrix.mul_apply, Matrix.one_apply, ComplexEmbedding.conjugate]
  have e3 : G.valᵀ * C = 1 := by
    have h : star γ.1 * γ.1 = 1 := γ.2
    have h' : star γ.1.val * γ.1.val = 1 := congrArg Units.val h
    rw [← e2]
    have := congrArg ((A0 k n).ψ i) h'
    rwa [map_mul, map_one] at this
  refine Units.ext ?_
  rw [inverseTranspose_val, e1]
  have e4 : C * G.valᵀ = 1 := mul_eq_one_comm.1 e3
  have e5 : G.valᵀ * (G⁻¹).valᵀ = 1 := by rw [← Matrix.transpose_mul]; simp
  calc (G⁻¹).valᵀ = (C * G.valᵀ) * (G⁻¹).valᵀ := by rw [e4, one_mul]
    _ = C := by rw [mul_assoc, e5, mul_one]
end NonPolarizableAndCovers.InverseTransposeAtComplexPlaces
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphyLiftingStatement (Ql)
open CharactersWithLocalConditions WeilDeligneTheory UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.ContragredientHighestWeight
open ComplexEmbedding (conjugate)
open NonPolarizableAndCovers.InverseTransposeAtComplexPlaces
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
theorem map_val {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) (qe : q.e = e0 k (n + 1)) {φ : k →+* ℂ} {u : Pl k} {e : Fv k u →+* Ql p}
    (h : IsEx ι φ u e) (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra k (n + 1))) :
    ((Matrix.GeneralLinearGroup.map (ι.toRingHom.comp e)) (pG q u (rationalUnitaryInclusion γ))).val = γ.1.val.map φ := by
  ext a b
  have e0' : (q.e (rationalUnitaryInclusion γ).1).val = γ.1.val.map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := by
    rw [qe]; exact UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_rat γ.1
  show ι (e (AutomorphicRepresentationsGL.ev _ ((q.e (rationalUnitaryInclusion γ).1).val a b))) = φ (γ.1.val a b)
  rw [e0']
  exact (congrArg ι (h.2 (γ.1.val a b))).trans (ι.apply_symm_apply _)
def zt {n : ℕ} (W : (k →+* ℂ) → Pl k) (T : Finset (Pl k)) (l : AlgebraicWeight₂ (A0 k n)) (i : AutomorphicRepresentationsGL.CP k) : GL (Fin (n + 1)) ℂ →* WeilDeligneTheory.Mat (l.d i) ℂ :=
  if cP (W (AutomorphicRepresentationsGL.coE i)) ∈ T then (l.ξ i).comp (inverseTranspose₃ (n + 1)) else l.ξ i
theorem isHW_zt {n : ℕ} (hw : HwD) (W : (k →+* ℂ) → Pl k) (T : Finset (Pl k)) (l : AlgebraicWeight₂ (A0 k n)) (i : AutomorphicRepresentationsGL.CP k) :
    DefiniteUnitaryGroup.IsHighestWeightRep (l.a (adaptedEmbedding W T i)) (zt W T l i) := by
  by_cases c : cP (W (AutomorphicRepresentationsGL.coE i)) ∈ T
  · rw [adaptedEmbedding_of_mem c]
    unfold zt
    rw [if_pos c]
    have h := hw (n + 1) (l.d i) (l.a (AutomorphicRepresentationsGL.coE i)) (l.ξ i) ((l.ξ i).comp (inverseTranspose₃ (n + 1))) (l.hw i) fun g g' e => by
      show l.ξ i (inverseTranspose₃ (n + 1) g) = l.ξ i g'
      congr 1
      exact Units.ext e.symm
    have e : l.a (conjugate (AutomorphicRepresentationsGL.coE i)) = fun j => -l.a (AutomorphicRepresentationsGL.coE i) j.rev := funext fun j => l.cj _ j
    rw [e]
    exact h
  · rw [adaptedEmbedding_of_not_mem c]
    unfold zt
    rw [if_neg c]
    exact l.hw i
theorem weightRep_eq_of_val_eq_map {n : ℕ} (W : (k →+* ℂ) → Pl k) (T : Finset (Pl k)) (l : AlgebraicWeight₂ (A0 k n)) (i : AutomorphicRepresentationsGL.CP k) (γ : UnitarySubgroupOfUnits (StandardMatrixAlgebra k (n + 1)))
    (G : GL (Fin (n + 1)) ℂ) (hG : G.val = γ.1.val.map (adaptedEmbedding W T i)) : zt W T l i G = l.ξ i ((A0 k n).gl i γ.1) := by
  by_cases c : cP (W (AutomorphicRepresentationsGL.coE i)) ∈ T
  · rw [adaptedEmbedding_of_mem c] at hG
    unfold zt
    rw [if_pos c, MonoidHom.comp_apply, inverseTranspose_conjugate_embedding i γ G hG]
  · rw [adaptedEmbedding_of_not_mem c] at hG
    unfold zt
    rw [if_neg c]
    congr 1
    exact Units.ext hG
end NonPolarizableAndCovers.ContragredientHighestWeight
namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.InverseTransposeAtComplexPlaces NonPolarizableAndCovers.ContragredientHighestWeight NonPolarizableAndCovers.TeichmullerRepresentatives
theorem frame_holds : NonPolarizableAndCovers.HighestWeightImpliesFrame := by
  intro hw k _ _ p _ ι n q S T qe hu pc
  obtain ⟨W, X, H1, H2, H3⟩ := data (k := k) ι
  have hc : ∀ φ, W (ComplexEmbedding.conjugate φ) = cP (W φ) := fun φ => place_unique_of_over (H1 _) (over_conjugate (H1 φ))
  have hT : ∀ w ∈ T, cP w ∉ T := fun w h => (pc.iw w h).2
  refine ⟨adaptedEmbedding W T, fun i => W (adaptedEmbedding W T i), fun i => X _, fun i => ⟨adaptedEmbedding_eq_or_eq_conjugate i, mem_placesOver_of_over (H1 _), H1 _, conj_place_adaptedEmbedding_not_mem hc hT i, H2 _, uniformiserImage_eq (H2 _),
    e_le _ (H3 _), e_lt _ (H3 _), e_unif _ (H3 _), teich⟩, fun u hu' τ' => over_iff_exists_adaptedEmbedding ι hc hT H1 hu' τ', adaptedEmbedding_injective, fun l => ⟨zt W T l, isHW_zt hw W T l, fun γ => ?_⟩⟩
  ext x y
  refine Finset.prod_congr rfl fun i _ => congrFun (congrFun ?_ _) _
  exact weightRep_eq_of_val_eq_map W T l i γ _ (map_val ι q qe (H2 _) γ)
end NonPolarizableAndCovers
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.HeckeGelfandTrick
variable {G V : Type} [Group G] [AddCommMonoid V] {K : Subgroup G}
theorem mem_doubleCoset_iff₂ {t : G} {c : G ⧸ K} : c ∈ UnitaryTraceComparison.dc K t ↔ ∃ a ∈ K, ∃ b ∈ K, c.out = a * t * b := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K (u * t)
    exact ⟨u, hu, h, h.2, e⟩
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨a, ha, ?_⟩
    rw [← QuotientGroup.out_eq' c, e, QuotientGroup.eq]
    have : (a * t * b)⁻¹ * (a * t) = b⁻¹ := by group
    rw [this]; exact inv_mem hb
theorem out_eq_of {F : G → V} (hF : ∀ x, ∀ k ∈ K, F (x * k) = F x) {x : G} {z : G ⧸ K} (h : (x : G ⧸ K) = z) :
    F z.out = F x := by
  subst h
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [e, hF x k k.2]
variable {τ : G → G} (mul : ∀ a b, τ (a * b) = τ b * τ a) (inv : ∀ a, τ (τ a) = a)
include mul inv
theorem tau_one : τ 1 = 1 := by
  have : τ 1 * τ 1 = τ 1 := by
    have := mul 1 1
    rw [one_mul] at this
    exact this.symm
  simpa using this
theorem tau_inv (a : G) : τ a⁻¹ = (τ a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← mul, mul_inv_cancel, tau_one mul inv]
variable (hK : ∀ k ∈ K, τ k ∈ K) (hdc : ∀ g, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k')
include hK hdc
theorem key_tau {t x : G} (hx : ∃ a ∈ K, ∃ b ∈ K, x = a * t * b) : ∃ a ∈ K, ∃ b ∈ K, τ x = a * t * b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨k, hk', k', hk'', e⟩ := hdc t
  refine ⟨τ b * k, mul_mem (hK b hb) hk', k' * τ a, mul_mem hk'' (hK a ha), ?_⟩
  rw [mul, mul, e]; group
omit hdc in
theorem mem_of_tau {x : G} (h : τ x ∈ K) : x ∈ K := by
  rw [← inv x]; exact hK _ h
theorem card_le {t s : G} (ft : (UnitaryTraceComparison.dc K t).Finite) (fs : (UnitaryTraceComparison.dc K s).Finite) (z : G ⧸ K) :
    ((ft.toFinset ×ˢ fs.toFinset).filter (fun p : (G ⧸ K) × (G ⧸ K) => ((p.1.out * p.2.out : G) : G ⧸ K) = z)).card ≤
    ((fs.toFinset ×ˢ ft.toFinset).filter (fun p : (G ⧸ K) × (G ⧸ K) => ((p.1.out * p.2.out : G) : G ⧸ K) = z)).card := by
  obtain ⟨k, hk, k', hk', e⟩ := hdc z.out
  let f1 : G ⧸ K → G ⧸ K := fun c => ((k⁻¹ * τ (c.out⁻¹ * z.out) : G) : G ⧸ K)
  let f : (G ⧸ K) × (G ⧸ K) → (G ⧸ K) × (G ⧸ K) := fun p => (f1 p.1, (((f1 p.1).out⁻¹ * z.out : G) : G ⧸ K))
  refine Finset.card_le_card_of_injOn f (fun p hp => ?_) (fun p hp p' hp' h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨a, ha, b, hb, e1⟩ := mem_doubleCoset_iff₂.1 h1
    obtain ⟨c, hc, d, hd, e2⟩ := mem_doubleCoset_iff₂.1 h2
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K (p.1.out * p.2.out)
    rw [h3] at eh
    obtain ⟨a', ha', b', hb', e3⟩ := key_tau mul inv hK hdc (t := s) (x := p.1.out⁻¹ * z.out)
      ⟨c, hc, d * h, mul_mem hd h.2, by rw [eh, e2]; group⟩
    obtain ⟨a'', ha'', b'', hb'', e4⟩ := key_tau mul inv hK hdc (t := t) (x := p.1.out) ⟨a, ha, b, hb, e1⟩
    obtain ⟨h1', eh1⟩ := QuotientGroup.mk_out_eq_mul K (k⁻¹ * τ (p.1.out⁻¹ * z.out))
    have ef : (f1 p.1).out = z.out * k' * (τ p.1.out)⁻¹ * h1' := by
      show (((k⁻¹ * τ (p.1.out⁻¹ * z.out) : G) : G ⧸ K)).out = _
      rw [eh1, mul, e, tau_inv mul inv]; group
    obtain ⟨h2', eh2⟩ := QuotientGroup.mk_out_eq_mul K ((f1 p.1).out⁻¹ * z.out)
    simp only [Finset.coe_filter, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq, f]
    refine ⟨⟨mem_doubleCoset_iff₂.2 ⟨k⁻¹ * a', mul_mem (inv_mem hk) ha', b' * h1', mul_mem hb' h1'.2, ?_⟩,
      mem_doubleCoset_iff₂.2 ⟨(h1' : G)⁻¹ * a'', mul_mem (inv_mem h1'.2) ha'', b'' * k'⁻¹ * h2', mul_mem (mul_mem hb'' (inv_mem hk')) h2'.2, ?_⟩⟩, ?_⟩
    · show (((k⁻¹ * τ (p.1.out⁻¹ * z.out) : G) : G ⧸ K)).out = _
      rw [eh1, e3]; group
    · rw [eh2, ef, e4]; group
    · rw [eh2, show (f1 p.1).out * ((f1 p.1).out⁻¹ * z.out * (h2' : G)) = z.out * h2' by group]
      conv_rhs => rw [← QuotientGroup.out_eq' z]
      rw [QuotientGroup.eq]
      simp [h2'.2]
  · simp only [Finset.coe_filter, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp hp'
    have e1 : f1 p.1 = f1 p'.1 := congrArg Prod.fst h
    simp only [f1, QuotientGroup.eq] at e1
    have e2 : τ (p'.1.out⁻¹ * p.1.out) ∈ K := by
      have : τ (p'.1.out⁻¹ * p.1.out) = (k⁻¹ * τ (p.1.out⁻¹ * z.out))⁻¹ * (k⁻¹ * τ (p'.1.out⁻¹ * z.out)) := by
        rw [mul, mul, mul, tau_inv mul inv, tau_inv mul inv]; group
      rw [this]; exact e1
    have q1 : p.1 = p'.1 := by
      rw [← QuotientGroup.out_eq' p.1, ← QuotientGroup.out_eq' p'.1, QuotientGroup.eq]
      simpa using inv_mem (mem_of_tau mul inv hK e2)
    refine Prod.ext q1 ?_
    have := hp.2.trans hp'.2.symm
    rw [q1, QuotientGroup.eq] at this
    rw [← QuotientGroup.out_eq' p.2, ← QuotientGroup.out_eq' p'.2, QuotientGroup.eq]
    simpa [mul_assoc] using this
theorem doubleCoset_comm_gelfand {t s : G} (ft : (UnitaryTraceComparison.dc K t).Finite) (fs : (UnitaryTraceComparison.dc K s).Finite) (F : G → V)
    (hF : ∀ x, ∀ k ∈ K, F (x * k) = F x) :
    ∑ c ∈ ft.toFinset, ∑ d ∈ fs.toFinset, F (c.out * d.out) = ∑ d ∈ fs.toFinset, ∑ c ∈ ft.toFinset, F (d.out * c.out) := by
  let φ : (G ⧸ K) × (G ⧸ K) → G ⧸ K := fun p => ((p.1.out * p.2.out : G) : G ⧸ K)
  let Z := (ft.toFinset ×ˢ fs.toFinset).image φ ∪ (fs.toFinset ×ˢ ft.toFinset).image φ
  have red : ∀ (A B : Finset (G ⧸ K)), (∀ p ∈ A ×ˢ B, φ p ∈ Z) →
      ∑ c ∈ A, ∑ d ∈ B, F (c.out * d.out) = ∑ z ∈ Z, ((A ×ˢ B).filter (fun p => φ p = z)).card • F z.out := by
    intro A B hAB
    rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hAB]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp => (out_eq_of hF (Finset.mem_filter.1 hp).2).symm
  rw [red _ _ (fun p hp => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
    red _ _ (fun p hp => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [le_antisymm (card_le mul inv hK hdc ft fs z) (card_le mul inv hK hdc fs ft z)]
end NonPolarizableAndCovers.HeckeGelfandTrick
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.HeckeRightTranslationOperators
open NonPolarizableAndCovers.HeckeGelfandTrick
variable {H G1 G2 V : Type} [Group H] [Group G1] [Group G2] [AddCommMonoid V]
theorem sum_left {j : G1 →* H} {K : Subgroup G1} {t : G1} (fin : (UnitaryTraceComparison.dc K t).Finite) (Φ : H → V)
    (hΦ : ∀ k ∈ K, ∀ g, Φ (g * j k) = Φ g) {k : G1} (hk : k ∈ K) (g : H) :
    ∑ c ∈ fin.toFinset, Φ (g * j (k * c.out)) = ∑ c ∈ fin.toFinset, Φ (g * j c.out) := by
  refine Finset.sum_nbij' (fun c => ((k * c.out : G1) : G1 ⧸ K)) (fun c => ((k⁻¹ * c.out : G1) : G1 ⧸ K))
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Set.Finite.mem_toFinset] at hc ⊢
    obtain ⟨a, ha, b, hb, e⟩ := mem_doubleCoset_iff₂.1 hc
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K (k * c.out)
    exact mem_doubleCoset_iff₂.2 ⟨k * a, mul_mem hk ha, b * h, mul_mem hb h.2, by rw [eh, e]; group⟩
  · intro c hc
    simp only [Set.Finite.mem_toFinset] at hc ⊢
    obtain ⟨a, ha, b, hb, e⟩ := mem_doubleCoset_iff₂.1 hc
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K (k⁻¹ * c.out)
    exact mem_doubleCoset_iff₂.2 ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b * h, mul_mem hb h.2, by rw [eh, e]; group⟩
  · intro c _
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K (k * c.out)
    rw [eh, show k⁻¹ * (k * c.out * h) = c.out * h by group, QuotientGroup.mk_mul_of_mem _ h.2,
      QuotientGroup.out_eq']
  · intro c _
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K (k⁻¹ * c.out)
    rw [eh, show k * (k⁻¹ * c.out * h) = c.out * h by group, QuotientGroup.mk_mul_of_mem _ h.2,
      QuotientGroup.out_eq']
  · intro c _
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K (k * c.out)
    rw [eh, show g * j (k * c.out * h) = (g * j (k * c.out)) * j h by simp [mul_assoc], hΦ _ h.2]
theorem op_inv {j : G1 →* H} {p : H →* G1} (pj : ∀ a, p (j a) = a) (comm : ∀ a b, p b = 1 → j a * b = b * j a)
    {L : Subgroup H} {K : Subgroup G1} (hjK : ∀ k ∈ K, j k ∈ L) {t : G1} (fin : (UnitaryTraceComparison.dc K t).Finite)
    (Φ : H → V) (hΦ : ∀ u ∈ L, ∀ g, Φ (g * u) = Φ g) {u : H} (hu : u ∈ L) (hpu : p u ∈ K) (g : H) :
    ∑ c ∈ fin.toFinset, Φ (g * u * j c.out) = ∑ c ∈ fin.toFinset, Φ (g * j c.out) := by
  have e1 : ∀ c : G1, g * u * j c = g * j (p u * c) * ((j (p u))⁻¹ * u) := fun c => by
    have hc := comm c ((j (p u))⁻¹ * u) (by rw [map_mul, map_inv, pj, inv_mul_cancel])
    rw [map_mul, show g * (j (p u) * j c) * ((j (p u))⁻¹ * u) = g * j (p u) * (j c * ((j (p u))⁻¹ * u)) by group,
      hc]
    group
  have m1 : (j (p u))⁻¹ * u ∈ L := mul_mem (inv_mem (hjK _ hpu)) hu
  simp_rw [e1, hΦ _ m1]
  exact sum_left fin Φ (fun k hk g => hΦ _ (hjK k hk) g) hpu g
theorem op_transport (φ : G2 →* G1) (ψ : G1 →* G2) (hφψ : ∀ a, φ (ψ a) = a) (hψφ : ∀ b, ψ (φ b) = b)
    {K1 : Subgroup G1} {K2 : Subgroup G2} (h1 : ∀ k ∈ K2, φ k ∈ K1) (h2 : ∀ k ∈ K1, ψ k ∈ K2) {t : G2}
    (f2 : (UnitaryTraceComparison.dc K2 t).Finite) (f1 : (UnitaryTraceComparison.dc K1 (φ t)).Finite) (F : G1 → V) (hF : ∀ x, ∀ k ∈ K1, F (x * k) = F x) :
    ∑ c ∈ f2.toFinset, F (φ c.out) = ∑ c ∈ f1.toFinset, F c.out := by
  refine Finset.sum_nbij' (fun c => ((φ c.out : G1) : G1 ⧸ K1)) (fun c => ((ψ c.out : G2) : G2 ⧸ K2)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Set.Finite.mem_toFinset] at hc ⊢
    obtain ⟨a, ha, b, hb, e⟩ := mem_doubleCoset_iff₂.1 hc
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K1 (φ c.out)
    exact mem_doubleCoset_iff₂.2 ⟨φ a, h1 a ha, φ b * h, mul_mem (h1 b hb) h.2, by rw [eh, e, map_mul, map_mul]; group⟩
  · intro c hc
    simp only [Set.Finite.mem_toFinset] at hc ⊢
    obtain ⟨a, ha, b, hb, e⟩ := mem_doubleCoset_iff₂.1 hc
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K2 (ψ c.out)
    exact mem_doubleCoset_iff₂.2 ⟨ψ a, h2 a ha, ψ b * h, mul_mem (h2 b hb) h.2, by
      rw [eh, e, map_mul, map_mul, hψφ]; group⟩
  · intro c _
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K1 (φ c.out)
    rw [eh, map_mul, hψφ, QuotientGroup.mk_mul_of_mem _ (h2 _ h.2), QuotientGroup.out_eq']
  · intro c _
    obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K2 (ψ c.out)
    rw [eh, map_mul, hφψ, QuotientGroup.mk_mul_of_mem _ (h1 _ h.2), QuotientGroup.out_eq']
  · intro c _
    exact (out_eq_of hF rfl).symm
def rightTranslationHom (j : G1 →* H) : G1 →* AddMonoid.End (H → V) where
  toFun a := { toFun := fun Φ g => Φ (g * j a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one' := AddMonoidHom.ext fun Φ => funext fun g => show Φ (g * j 1) = Φ g by rw [map_one, mul_one]
  map_mul' a b := AddMonoidHom.ext fun Φ => funext fun g =>
    show Φ (g * j (a * b)) = Φ (g * j a * j b) by rw [map_mul, mul_assoc]
theorem rightTranslationHom_apply₂ (j : G1 →* H) (a : G1) (Φ : H → V) (g : H) : rightTranslationHom j a Φ g = Φ (g * j a) := rfl
end NonPolarizableAndCovers.HeckeRightTranslationOperators
end
end
section
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.HeckeTorsionFreeCongruenceSubgroup
variable {R : Type} [NormedField R] [IsUltrametricDist R] [CharZero R]
theorem delta_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ l : ℕ, l.Prime → δ ≤ ‖(l : R)‖ := by
  by_cases hex : ∃ l0 : ℕ, l0.Prime ∧ ‖(l0 : R)‖ < 1
  · obtain ⟨l0, hp, hl⟩ := hex
    refine ⟨‖(l0 : R)‖, norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero), hl.le, fun l hl' => ?_⟩
    by_cases e : l = l0
    · rw [e]
    by_contra h
    push Not at h
    have cop : Nat.Coprime l l0 := (Nat.coprime_primes hl' hp).2 e
    have key := Int.gcd_eq_gcd_ab (l : ℤ) (l0 : ℤ)
    rw [Int.gcd_natCast_natCast, cop.gcd_eq_one] at key
    have k2 := congrArg (fun z : ℤ => (z : R)) key
    simp only [Int.cast_one, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at k2
    have h1 := IsUltrametricDist.norm_add_le_max ((l : R) * ((l : ℤ).gcdA l0 : R)) ((l0 : R) * ((l : ℤ).gcdB l0 : R))
    rw [← k2, norm_one, norm_mul, norm_mul] at h1
    have a1 := IsUltrametricDist.norm_intCast_le_one R ((l : ℤ).gcdA l0)
    have a2 := IsUltrametricDist.norm_intCast_le_one R ((l : ℤ).gcdB l0)
    have b1 : ‖(l : R)‖ * ‖(((l : ℤ).gcdA l0 : ℤ) : R)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a1) (h.trans hl)
    have b2 : ‖(l0 : R)‖ * ‖(((l : ℤ).gcdB l0 : ℤ) : R)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a2) hl
    exact absurd h1 (not_le.2 (max_lt b1 b2))
  · push Not at hex
    exact ⟨1, one_pos, le_rfl, hex⟩
variable {n : Type} [Fintype n] [DecidableEq n]
theorem mul_bd {A B : Matrix n n R} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : n) : ‖(A * B) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha
theorem pow_bd {Y : Matrix n n R} {e : ℝ} (he : 0 ≤ e) (hY : ∀ i j, ‖Y i j‖ ≤ e) (m : ℕ) (hm : 1 ≤ m) (i j : n) :
    ‖(Y ^ m) i j‖ ≤ e ^ m := by
  induction m, hm using Nat.le_induction generalizing i j with
  | base => simpa using hY i j
  | succ m hm ih => rw [pow_succ, pow_succ]; exact mul_bd (pow_nonneg he _) he ih hY i j
theorem ent_nat (M : Matrix n n R) (c : ℕ) (a b : n) : (M * (c : Matrix n n R)) a b = M a b * c := by
  rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul, mul_comm]
theorem eq_zero_of_add_one_pow_prime {l : ℕ} (hl : l.Prime) {δ : ℝ} (hδ : δ ≤ ‖(l : R)‖) {Y : Matrix n n R} {e : ℝ} (he : e < δ)
    (e1 : e ≤ 1) (hY : ∀ i j, ‖Y i j‖ ≤ e) (h : (Y + 1) ^ l = 1) : Y = 0 := by
  by_contra Y0
  obtain ⟨a0, b0, hab⟩ : ∃ a b, Y a b ≠ 0 := by
    by_contra hc; push Not at hc; exact Y0 (Matrix.ext fun a b => hc a b)
  obtain ⟨⟨a, b⟩, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (n × n)) (fun p => ‖Y p.1 p.2‖)
    ⟨(a0, b0), Finset.mem_univ _⟩
  have hY' : ∀ i j, ‖Y i j‖ ≤ ‖Y a b‖ := fun i j => hm (i, j) (Finset.mem_univ _)
  have ε0 : 0 < ‖Y a b‖ := lt_of_lt_of_le (norm_pos_iff.2 hab) (hY' a0 b0)
  have εe : ‖Y a b‖ ≤ e := hY a b
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  have h3 : Y * (((k + 2 : ℕ)) : Matrix n n R) =
      -∑ m ∈ Finset.range (k + 1), Y ^ (m + 2) * (((k + 2).choose (m + 2) : ℕ) : Matrix n n R) := by
    rw [(Commute.one_right Y).add_pow, Finset.sum_range_succ', Finset.sum_range_succ'] at h
    simp only [one_pow, mul_one, pow_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
      pow_one] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact add_eq_right.1 h
  have h4 := congrArg norm (congrFun (congrFun h3 a) b)
  rw [ent_nat, Matrix.neg_apply, Matrix.sum_apply, norm_neg, norm_mul] at h4
  have h5 : ‖∑ m ∈ Finset.range (k + 1), (Y ^ (m + 2) * (((k + 2).choose (m + 2) : ℕ) : Matrix n n R)) a b‖ ≤
      ‖Y a b‖ ^ 2 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ => by
    rw [ent_nat, norm_mul]
    have := (pow_bd ε0.le hY' (m + 2) (by omega) a b).trans (pow_le_pow_of_le_one ε0.le (εe.trans e1) (show 2 ≤ m + 2 by omega))
    calc _ ≤ ‖Y a b‖ ^ 2 * 1 :=
          mul_le_mul this (IsUltrametricDist.norm_natCast_le_one R _) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h6 : ‖Y a b‖ * δ ≤ ‖Y a b‖ * ‖((k + 2 : ℕ) : R)‖ := mul_le_mul_of_nonneg_left hδ ε0.le
  have h7 : ‖Y a b‖ ^ 2 < ‖Y a b‖ * δ := by rw [sq]; exact mul_lt_mul_of_pos_left (εe.trans_lt he) ε0
  linarith
theorem principalCongruence_torsionFree (os : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ) :
    ∃ m₀, ∀ m ≥ m₀, ∀ u ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, IsOfFinOrder u → u = 1 := by
  obtain ⟨δ, δ0, δ1, hδ⟩ := delta_ex (R := Fv E w)
  have q1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  have q0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (zero_le_one.trans (SymplecticTransfer.one_lt_residueCard₇ w).le)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one δ0 q1
  refine ⟨m₀, fun m hm u hu fo => ?_⟩
  have mem := ((os E w N).2.2.2.2.2.1 m).2.2.1
  by_contra u1
  have r1 : orderOf u ≠ 1 := fun e => u1 (orderOf_eq_one_iff.1 e)
  obtain ⟨l, hl, hdvd⟩ := Nat.exists_prime_and_dvd r1
  have r0 : orderOf u ≠ 0 := (orderOf_pos_iff.2 fo).ne'
  have ho : orderOf (u ^ (orderOf u / l)) = l := orderOf_pow_orderOf_div r0 hdvd
  have hK : u ^ (orderOf u / l) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m := pow_mem hu _
  have hb := ((mem _).1 hK).2
  have Y0 := eq_zero_of_add_one_pow_prime hl (hδ l hl) (Y := (u ^ (orderOf u / l)).val - 1) (e := (SymplecticTransfer.qv w)⁻¹ ^ m)
    (lt_of_le_of_lt (pow_le_pow_of_le_one q0 q1.le hm) hm₀) (pow_le_one₀ q0 q1.le) hb
    (by
      have := pow_orderOf_eq_one (u ^ (orderOf u / l))
      rw [ho] at this
      rw [sub_add_cancel, ← Units.val_pow_eq_pow_val, this, Units.val_one])
  have : u ^ (orderOf u / l) = 1 := Units.ext (sub_eq_zero.1 Y0)
  rw [this, orderOf_one] at ho
  exact hl.one_lt.ne ho
end NonPolarizableAndCovers.HeckeTorsionFreeCongruenceSubgroup
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.HeckeIwahoriLevelFreeness
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) {p : ℕ} {S T : Finset (Pl k)}
theorem mem_iwahoriPrincipalLevel {m : ℕ} {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))} : g ∈ IwahoriPrincipalLevel₂ q S T m ↔ g ∈ U1 q ∧ (∀ w ∈ T, pG q w g ∈ AutomorphicRepresentationsGL.Iw w (n + 1)) ∧
    ∀ u ∈ S, cP u ≠ u ∧ u ∉ T ∧ cP u ∉ T → pG q u g ∈ PrincipalCongruenceSubgroup₆ u (n + 1) m := by
  simp only [IwahoriPrincipalLevel₂, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, and_assoc]
theorem pG_mem_Kw_of_mem_U1 {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))} (h : g ∈ U1 q) (w : Pl k) : pG q w g ∈ Kw w (n + 1) := ((mem_U1 q).1 h) w
theorem iwahori_le_maximalCompact₅ (w : Pl k) : AutomorphicRepresentationsGL.Iw w (n + 1) ≤ Kw w (n + 1) := Subgroup.closure_le _ |>.2 fun g hg => hg.1
theorem jG_mem_levI_of_mem_Kw (hP : IwahoriPlaceSets p S T) {w : Pl k} (hwS : w ∉ S) (hw : cP w ≠ w) (m : ℕ) {a : GLv (Fin (n + 1)) w}
    (ha : a ∈ Kw w (n + 1)) : jG q hw a ∈ IwahoriPrincipalLevel₂ q S T m := by
  have ne : ∀ u ∈ S, u ≠ w ∧ u ≠ cP w := fun u hu =>
    ⟨fun e => hwS (e ▸ hu), fun e => hwS (conjPlace_conjPlace_eq_self w ▸ hP.cl _ (e ▸ hu))⟩
  refine (mem_iwahoriPrincipalLevel q).2 ⟨jG_mem_U1 q hw ha, fun w' hw' => ?_, fun u hu _ => ?_⟩
  · have := ne w' (hP.ov _ (hP.iw _ hw').1).2
    rw [pG_jG_eq_one_of_ne q hw this.1 this.2]; exact one_mem _
  · rw [pG_jG_eq_one_of_ne q hw (ne u hu).1 (ne u hu).2]; exact one_mem _
theorem jG_mem_levI_of_plc_of_mem_Iw (hP : IwahoriPlaceSets p S T) {w : Pl k} (hwT : w ∈ T) (hw : cP w ≠ w) (m : ℕ) {a : GLv (Fin (n + 1)) w}
    (ha : a ∈ AutomorphicRepresentationsGL.Iw w (n + 1)) : jG q hw a ∈ IwahoriPrincipalLevel₂ q S T m := by
  refine (mem_iwahoriPrincipalLevel q).2 ⟨jG_mem_U1 q hw (iwahori_le_maximalCompact₅ w ha), fun w' hw' => ?_, fun u hu hc => ?_⟩
  · by_cases e : w' = w
    · subst e; rw [(spl q hw).pj]; exact ha
    · rw [pG_jG_eq_one_of_ne q hw e fun e' => (hP.iw _ hwT).2 (e' ▸ hw')]; exact one_mem _
  · rw [pG_jG_eq_one_of_ne q hw (u := u) (fun e => hc.2.1 (e ▸ hwT)) fun e => hc.2.2 (by rw [e, conjPlace_conjPlace_eq_self]; exact hwT)]
    exact one_mem _
theorem isOpen_iwahori₄ (os : LocalOrbitalIntegralBasics) (w : Pl k) : IsOpen (AutomorphicRepresentationsGL.Iw w (n + 1) : Set (GLv (Fin (n + 1)) w)) := by
  have h1 := (os k w (n + 1)).2.2.2.2.2.1 1
  refine Subgroup.isOpen_mono (fun g hg => ?_) h1.1
  obtain ⟨gK, gb⟩ := (h1.2.2.1 g).1 hg
  refine Subgroup.subset_closure ⟨gK, fun a b hab => ?_⟩
  have := gb a b
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hab).symm, sub_zero, pow_one] at this
  exact this.trans_lt (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
theorem isOpen_iwahoriPrincipalLevel (os : LocalOrbitalIntegralBasics) (SA : SoftAt (A0 k n)) (hP : IwahoriPlaceSets p S T) (m : ℕ) :
    IsOpen (IwahoriPrincipalLevel₂ q S T m : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have T1 : ∀ w ∈ T, {g | pG q w g ∈ AutomorphicRepresentationsGL.Iw w (n + 1)} ∈ 𝓝 (1 : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) := fun w hw =>
    ((isOpen_iwahori₄ os w).preimage (spl q (hP.ov _ (hP.iw _ hw).1).1).cp).mem_nhds
      (by simp only [Set.mem_preimage, map_one]; exact one_mem _)
  have S1 : ∀ u ∈ S, {g | cP u ≠ u ∧ u ∉ T ∧ cP u ∉ T → pG q u g ∈ PrincipalCongruenceSubgroup₆ u (n + 1) m} ∈
      𝓝 (1 : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) := fun u hu => by
    by_cases c : cP u ≠ u ∧ u ∉ T ∧ cP u ∉ T
    · exact Filter.mem_of_superset ((((os k u (n + 1)).2.2.2.2.2.1 m).1.preimage (spl q c.1).cp).mem_nhds
        (by simp only [Set.mem_preimage, map_one]; exact one_mem _)) fun g hg _ => hg
    · exact Filter.univ_mem' fun g h => absurd h c
  filter_upwards [(U1_open q SA).mem_nhds (one_mem (U1 q)), (Filter.biInter_finset_mem T).2 T1,
    (Filter.biInter_finset_mem S).2 S1] with g h1 h2 h3
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at h2 h3
  exact (mem_iwahoriPrincipalLevel q).2 ⟨h1, h2, h3⟩
theorem iwahoriPrincipalLevel_acts_freely (h0 : LocalInputs₃) (hP : IwahoriPlaceSets p S T) (qe : q.e = e0 k (n + 1)) :
    ∃ m₀, ∀ m ≥ m₀, ∀ γ g, g⁻¹ * rationalUnitaryInclusion γ * g ∈ IwahoriPrincipalLevel₂ q S T m → γ = 1 := by
  obtain ⟨u, hu, c⟩ := hP.aux
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  obtain ⟨m₀, hm⟩ := HeckeTorsionFreeCongruenceSubgroup.principalCongruence_torsionFree os u (n + 1)
  exact ⟨m₀, fun m hm' γ g h => free q SA (fun _ _ => rfl) (rat_inj q qe) (hm m hm') γ g ((mem_iwahoriPrincipalLevel q).1 h).1
    (((mem_iwahoriPrincipalLevel q).1 h).2.2 u hu c)⟩
theorem fin_rep {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ] (j : Γ →* G)
    {L : Subgroup G} (hL : IsOpen (L : Set G)) (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ x ∈ Q, g = j γ * x) :
    ∃ R : Finset G, ∀ g, ∃ γ, ∃ x ∈ R, ∃ u ∈ L, g = j γ * x * u := by
  obtain ⟨Q, cQ, hQ⟩ := hc
  obtain ⟨t, ht⟩ := cQ.elim_finite_subcover (fun x : G => (fun y => x⁻¹ * y) ⁻¹' (L : Set G))
    (fun x => hL.preimage (continuous_const_mul x⁻¹)) (fun y _ => Set.mem_iUnion.2 ⟨y, by
      show y⁻¹ * y ∈ L; rw [inv_mul_cancel]; exact one_mem _⟩)
  refine ⟨t, fun g => ?_⟩
  obtain ⟨γ, y, hy, rfl⟩ := hQ g
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ht hy)
  exact ⟨γ, x, hx, x⁻¹ * y, hxy, by group⟩
end NonPolarizableAndCovers.HeckeIwahoriLevelFreeness
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.HeckeOperatorCosetSums
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) {p : ℕ} {S T : Finset (Pl k)}
  {V : Type} [AddCommMonoid V]
theorem heckeSum_spherical_eq (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (x : Ix (n + 1) S) (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :
    TT (SmallMatrixCongruences.HeckeCosetImages q S x) H g = ∑ c ∈ ((hl os k x.1.1 (n + 1) (tk x.1.1 (n + 1) x.2)).1).toFinset,
      H (g * jG q x.1.2.2 c.out) := by
  have fin := (hl os k x.1.1 (n + 1) (tk x.1.1 (n + 1) x.2)).1
  unfold TT SmallMatrixCongruences.HeckeCosetImages
  rw [dif_pos fin, Finset.sum_image fun a _ b _ e => Quotient.out_injective (by
    simpa only [(spl q x.1.2.2).pj] using congrArg (pG q x.1.1) e)]
  rfl
theorem heckeSum_iwahori_eq {w : Pl k} (hw : cP w ≠ w) {a : Fin (n + 1) → ℤ}
    (fin : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a)).Finite) (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V)
    (hH : ∀ i ∈ AutomorphicRepresentationsGL.Iw w (n + 1), ∀ g, H (g * jG q hw i) = H g) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :
    TT (JIw q w a) H g = ∑ c ∈ fin.toFinset, H (g * jG q hw c.out) := by
  unfold TT JIw
  rw [dif_pos ⟨hw, fin⟩]
  have spec : ∀ c ∈ fin.toFinset, ((Classical.epsilon fun x => (∃ u ∈ AutomorphicRepresentationsGL.Iw w (n + 1), x = u * SymplecticTransfer.tμ (n + 1) w a) ∧
      (x : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = c : GLv (Fin (n + 1)) w) : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = c := fun c hc => by
    obtain ⟨u, hu, e⟩ := (Set.Finite.mem_toFinset fin).1 hc
    exact (Classical.epsilon_spec (p := fun x => (∃ u ∈ AutomorphicRepresentationsGL.Iw w (n + 1), x = u * SymplecticTransfer.tμ (n + 1) w a) ∧
      (x : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = c) ⟨u * SymplecticTransfer.tμ (n + 1) w a, ⟨u, hu, rfl⟩, e.symm⟩).2
  rw [Finset.sum_image fun c hc d hd e => by
    have := congrArg (pG q w) e
    simp only [(spl q hw).pj] at this
    rw [← spec c hc, ← spec d hd, this]]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (AutomorphicRepresentationsGL.Iw w (n + 1)) (Classical.epsilon fun x =>
    (∃ u ∈ AutomorphicRepresentationsGL.Iw w (n + 1), x = u * SymplecticTransfer.tμ (n + 1) w a) ∧ (x : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = c)
  rw [spec c hc] at eh
  rw [eh, map_mul, ← mul_assoc, hH _ h.2]
end NonPolarizableAndCovers.HeckeOperatorCosetSums
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.LocalHeckeCommutation
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) {V : Type} [AddCommMonoid V]
theorem gelfand_spherical_double_coset_comm {w : Pl k} (hw : cP w ≠ w) {t s : GLv (Fin (n + 1)) w} (ft : (UnitaryTraceComparison.dc (Kw w (n + 1)) t).Finite)
    (fs : (UnitaryTraceComparison.dc (Kw w (n + 1)) s).Finite) (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V)
    (hH : ∀ a ∈ Kw w (n + 1), ∀ g, H (g * jG q hw a) = H g) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :
    ∑ c ∈ ft.toFinset, ∑ d ∈ fs.toFinset, H (g * jG q hw c.out * jG q hw d.out) =
      ∑ d ∈ fs.toFinset, ∑ c ∈ ft.toFinset, H (g * jG q hw d.out * jG q hw c.out) := by
  have := HeckeGelfandTrick.doubleCoset_comm_gelfand LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.mul LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.inv LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset ft fs
    (fun x => H (g * jG q hw x)) fun x a ha => by simp only [map_mul, ← mul_assoc, hH a ha]
  simpa only [map_mul, mul_assoc] using this
theorem jG_pG_jG_conj {w : Pl k} (hw : cP w ≠ w) (hw' : cP (cP w) ≠ cP w) (b : GLv (Fin (n + 1)) (cP w)) :
    jG q hw (pG q w (jG q hw' b)) = jG q hw' b :=
  splitPlaceSection_projection q hw fun u h1 h2 => pG_jG_eq_one_of_ne q hw' h2 (by rwa [conjPlace_conjPlace_eq_self]) b
theorem jG_conj_pG_jG {w : Pl k} (hw : cP w ≠ w) (hw' : cP (cP w) ≠ cP w) (a : GLv (Fin (n + 1)) w) :
    jG q hw' (pG q (cP w) (jG q hw a)) = jG q hw a :=
  splitPlaceSection_projection q hw' fun u h1 h2 => pG_jG_eq_one_of_ne q hw (by rwa [conjPlace_conjPlace_eq_self] at h2) h1 a
theorem conjW (hl : HeckePreservesSpherical) (os : LocalOrbitalIntegralBasics) {w : Pl k} (hw : cP w ≠ w) (hw' : cP (cP w) ≠ cP w) {t : GLv (Fin (n + 1)) (cP w)}
    (ft : (UnitaryTraceComparison.dc (Kw (cP w) (n + 1)) t).Finite) (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V)
    (hH : ∀ a ∈ Kw w (n + 1), ∀ g, H (g * jG q hw a) = H g) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :
    ∑ c ∈ ft.toFinset, H (g * jG q hw' c.out) =
      ∑ c ∈ ((hl os k w (n + 1) (pG q w (jG q hw' t))).1).toFinset, H (g * jG q hw c.out) := by
  let φ : GLv (Fin (n + 1)) (cP w) →* GLv (Fin (n + 1)) w := (pG q w).comp (jG q hw')
  let ψ : GLv (Fin (n + 1)) w →* GLv (Fin (n + 1)) (cP w) := (pG q (cP w)).comp (jG q hw)
  have e1 : ∀ c : GLv (Fin (n + 1)) (cP w), H (g * jG q hw' c) = H (g * jG q hw (φ c)) := fun c => by
    simp only [φ, MonoidHom.comp_apply, jG_pG_jG_conj q hw hw']
  simp_rw [e1]
  exact HeckeRightTranslationOperators.op_transport φ ψ (fun a => by simp only [φ, ψ, MonoidHom.comp_apply, jG_conj_pG_jG q hw hw', (spl q hw).pj])
    (fun b => by simp only [φ, ψ, MonoidHom.comp_apply, jG_pG_jG_conj q hw hw', (spl q hw').pj])
    (fun a ha => HeckeIwahoriLevelFreeness.pG_mem_Kw_of_mem_U1 q (jG_mem_U1 q hw' ha) w) (fun a ha => HeckeIwahoriLevelFreeness.pG_mem_Kw_of_mem_U1 q (jG_mem_U1 q hw ha) (cP w)) ft _
    (fun x => H (g * jG q hw x)) fun x a ha => by simp only [map_mul, ← mul_assoc, hH a ha]
theorem heckeSum_comm_of_place_ne {w w' : Pl k} (hw : cP w ≠ w) (hw' : cP w' ≠ w') (h1 : w' ≠ w) (h2 : w' ≠ cP w)
    {K : Subgroup (GLv (Fin (n + 1)) w)} {K' : Subgroup (GLv (Fin (n + 1)) w')} {t : GLv (Fin (n + 1)) w}
    {t' : GLv (Fin (n + 1)) w'} (f : (UnitaryTraceComparison.dc K t).Finite) (f' : (UnitaryTraceComparison.dc K' t').Finite)
    (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :
    ∑ c ∈ f.toFinset, ∑ d ∈ f'.toFinset, H (g * jG q hw c.out * jG q hw' d.out) =
      ∑ d ∈ f'.toFinset, ∑ c ∈ f.toFinset, H (g * jG q hw' d.out * jG q hw c.out) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  have : pG q w (jG q hw' d.out) = 1 :=
    pG_jG_eq_one_of_ne q hw' (fun e => h1 e.symm) (fun e => h2 (by rw [e, conjPlace_conjPlace_eq_self])) _
  rw [mul_assoc, (spl q hw).comm _ _ this, ← mul_assoc]
theorem iwahori_operators_comm {V : Type} [AddCommGroup V] (iwm : IwahoriOperatorsMultiply) {w : Pl k} (hw : cP w ≠ w) {a b : Fin (n + 1) → ℤ}
    (ha : Antitone a) (hb : Antitone b) (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V)
    (hH : ∀ i ∈ AutomorphicRepresentationsGL.Iw w (n + 1), ∀ g, H (g * jG q hw i) = H g) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :
    ∑ c ∈ ((iwm k w (n + 1)).1 (SymplecticTransfer.tμ (n + 1) w a)).toFinset, ∑ d ∈ ((iwm k w (n + 1)).1 (SymplecticTransfer.tμ (n + 1) w b)).toFinset,
        H (g * jG q hw c.out * jG q hw d.out) =
      ∑ d ∈ ((iwm k w (n + 1)).1 (SymplecticTransfer.tμ (n + 1) w b)).toFinset, ∑ c ∈ ((iwm k w (n + 1)).1 (SymplecticTransfer.tμ (n + 1) w a)).toFinset,
        H (g * jG q hw d.out * jG q hw c.out) := by
  obtain ⟨fin, hm⟩ := iwm k w (n + 1)
  have key : ∀ a b : Fin (n + 1) → ℤ, Antitone a → Antitone b →
      ∑ c ∈ (fin (SymplecticTransfer.tμ (n + 1) w a)).toFinset, ∑ d ∈ (fin (SymplecticTransfer.tμ (n + 1) w b)).toFinset,
        H (g * jG q hw c.out * jG q hw d.out) =
      (∑ᶠ c ∈ UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w (a + b)), HeckeRightTranslationOperators.rightTranslationHom (jG q hw) c.out H) g := by
    intro a b ha hb
    rw [← hm _ (HeckeRightTranslationOperators.rightTranslationHom (jG q hw)) H (fun i hi => funext fun g => hH i hi g) a b ha hb,
      finsum_mem_eq_finite_toFinset_sum _ (fin _), Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (fin _), HeckeRightTranslationOperators.rightTranslationHom_apply₂, Finset.sum_apply]
    rfl
  rw [key a b ha hb, key b a hb ha, add_comm a b]
end NonPolarizableAndCovers.LocalHeckeCommutation
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.HeckeOperatorDoubleSum
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) {p : ℕ} {S T : Finset (Pl k)}
  {V : Type} [AddCommMonoid V]
theorem TT_inv (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (iwm : IwahoriOperatorsMultiply) (hP : IwahoriPlaceSets p S T) (m : ℕ)
    (b : Ix (n + 1) S ⊕ T × {a : Fin (n + 1) → ℤ // Antitone a})
    (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V) (hH : ∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, H (g * u) = H g) :
    ∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, TT (AllHeckeOperators q S T b) H (g * u) = TT (AllHeckeOperators q S T b) H g := by
  intro u hu g
  rcases b with x | ⟨⟨w, hwT⟩, ⟨a, ha⟩⟩
  · show TT (SmallMatrixCongruences.HeckeCosetImages q S x) H (g * u) = TT (SmallMatrixCongruences.HeckeCosetImages q S x) H g
    rw [HeckeOperatorCosetSums.heckeSum_spherical_eq q os hl, HeckeOperatorCosetSums.heckeSum_spherical_eq q os hl]
    exact HeckeRightTranslationOperators.op_inv (spl q x.1.2.2).pj (spl q x.1.2.2).comm
      (fun a ha => HeckeIwahoriLevelFreeness.jG_mem_levI_of_mem_Kw q hP x.1.2.1 x.1.2.2 m ha) _ H hH hu (HeckeIwahoriLevelFreeness.pG_mem_Kw_of_mem_U1 q ((HeckeIwahoriLevelFreeness.mem_iwahoriPrincipalLevel q).1 hu).1 _) g
  · have hw : cP w ≠ w := (hP.ov _ (hP.iw _ hwT).1).1
    have fin := (iwm k w (n + 1)).1 (SymplecticTransfer.tμ (n + 1) w a)
    have hI : ∀ i ∈ AutomorphicRepresentationsGL.Iw w (n + 1), ∀ g, H (g * jG q hw i) = H g := fun i hi g =>
      hH _ (HeckeIwahoriLevelFreeness.jG_mem_levI_of_plc_of_mem_Iw q hP hwT hw m hi) g
    show TT (JIw q w a) H (g * u) = TT (JIw q w a) H g
    rw [HeckeOperatorCosetSums.heckeSum_iwahori_eq q hw fin H hI, HeckeOperatorCosetSums.heckeSum_iwahori_eq q hw fin H hI]
    exact HeckeRightTranslationOperators.op_inv (spl q hw).pj (spl q hw).comm (fun a ha => HeckeIwahoriLevelFreeness.jG_mem_levI_of_plc_of_mem_Iw q hP hwT hw m ha) _ H hH hu
      (((HeckeIwahoriLevelFreeness.mem_iwahoriPrincipalLevel q).1 hu).2.1 w hwT) g
def RepOp (L : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))) (J : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))) {w : Pl k} (hw : cP w ≠ w)
    {K : Subgroup (GLv (Fin (n + 1)) w)} {t : GLv (Fin (n + 1)) w} (f : (UnitaryTraceComparison.dc K t).Finite) : Prop :=
  ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V, (∀ u ∈ L, ∀ g, Φ (g * u) = Φ g) → ∀ g, TT J Φ g = ∑ c ∈ f.toFinset, Φ (g * jG q hw c.out)
theorem dbl_sum {L : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))} {J J' : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))} {w w' : Pl k}
    {hw : cP w ≠ w} {hw' : cP w' ≠ w'} {K : Subgroup (GLv (Fin (n + 1)) w)} {K' : Subgroup (GLv (Fin (n + 1)) w')}
    {t : GLv (Fin (n + 1)) w} {t' : GLv (Fin (n + 1)) w'} {f : (UnitaryTraceComparison.dc K t).Finite} {f' : (UnitaryTraceComparison.dc K' t').Finite}
    (r : RepOp q (V := V) L J hw f) (r' : RepOp q (V := V) L J' hw' f')
    (i' : ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V, (∀ u ∈ L, ∀ g, Φ (g * u) = Φ g) → ∀ u ∈ L, ∀ g, TT J' Φ (g * u) = TT J' Φ g)
    (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V) (hH : ∀ u ∈ L, ∀ g, H (g * u) = H g) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) :
    TT J (TT J' H) g = ∑ c ∈ f.toFinset, ∑ d ∈ f'.toFinset, H (g * jG q hw c.out * jG q hw' d.out) := by
  rw [r _ (i' H hH)]
  exact Finset.sum_congr rfl fun c _ => r' H hH _
end NonPolarizableAndCovers.HeckeOperatorDoubleSum
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.HeckeRepresentativeInvariance
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) {p : ℕ} {S T : Finset (Pl k)}
  {V : Type} [AddCommMonoid V]
theorem repOp_spherical (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (L : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))) (x : Ix (n + 1) S) :
    HeckeOperatorDoubleSum.RepOp q (V := V) L (SmallMatrixCongruences.HeckeCosetImages q S x) x.1.2.2 (hl os k x.1.1 (n + 1) (tk x.1.1 (n + 1) x.2)).1 :=
  fun Φ _ g => HeckeOperatorCosetSums.heckeSum_spherical_eq q os hl x Φ g
theorem repOp_spherical_conj (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (hP : IwahoriPlaceSets p S T) (m : ℕ) {w : Pl k} (hwS : w ∉ S) (hw : cP w ≠ w)
    (hS' : cP w ∉ S) (hw' : cP (cP w) ≠ cP w) (i : Fin (n + 1 + 1)) :
    HeckeOperatorDoubleSum.RepOp q (V := V) (IwahoriPrincipalLevel₂ q S T m) (SmallMatrixCongruences.HeckeCosetImages q S (⟨cP w, hS', hw'⟩, i)) hw
      (hl os k w (n + 1) (pG q w (jG q hw' (tk (cP w) (n + 1) i)))).1 :=
  fun Φ hΦ g => (HeckeOperatorCosetSums.heckeSum_spherical_eq q os hl _ Φ g).trans
    (LocalHeckeCommutation.conjW q hl os hw hw' _ Φ (fun a ha g => hΦ _ (HeckeIwahoriLevelFreeness.jG_mem_levI_of_mem_Kw q hP hwS hw m ha) g) g)
theorem repOp_iwahori (iwm : IwahoriOperatorsMultiply) (hP : IwahoriPlaceSets p S T) (m : ℕ) {w : Pl k} (hwT : w ∈ T) (hw : cP w ≠ w) (a : Fin (n + 1) → ℤ) :
    HeckeOperatorDoubleSum.RepOp q (V := V) (IwahoriPrincipalLevel₂ q S T m) (JIw q w a) hw ((iwm k w (n + 1)).1 (SymplecticTransfer.tμ (n + 1) w a)) :=
  fun Φ hΦ g => HeckeOperatorCosetSums.heckeSum_iwahori_eq q hw _ Φ (fun i hi g => hΦ _ (HeckeIwahoriLevelFreeness.jG_mem_levI_of_plc_of_mem_Iw q hP hwT hw m hi) g) g
theorem comm_of {L : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))} {J J' : Finset (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))} {w w' : Pl k}
    {hw : cP w ≠ w} {hw' : cP w' ≠ w'} {K : Subgroup (GLv (Fin (n + 1)) w)} {K' : Subgroup (GLv (Fin (n + 1)) w')}
    {t : GLv (Fin (n + 1)) w} {t' : GLv (Fin (n + 1)) w'} {f : (UnitaryTraceComparison.dc K t).Finite} {f' : (UnitaryTraceComparison.dc K' t').Finite}
    (r : HeckeOperatorDoubleSum.RepOp q (V := V) L J hw f) (r' : HeckeOperatorDoubleSum.RepOp q (V := V) L J' hw' f')
    (i : ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V, (∀ u ∈ L, ∀ g, Φ (g * u) = Φ g) → ∀ u ∈ L, ∀ g, TT J Φ (g * u) = TT J Φ g)
    (i' : ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V, (∀ u ∈ L, ∀ g, Φ (g * u) = Φ g) → ∀ u ∈ L, ∀ g, TT J' Φ (g * u) = TT J' Φ g)
    (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V) (hH : ∀ u ∈ L, ∀ g, H (g * u) = H g) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))
    (h : ∑ c ∈ f.toFinset, ∑ d ∈ f'.toFinset, H (g * jG q hw c.out * jG q hw' d.out) =
      ∑ d ∈ f'.toFinset, ∑ c ∈ f.toFinset, H (g * jG q hw' d.out * jG q hw c.out)) :
    TT J (TT J' H) g = TT J' (TT J H) g :=
  (HeckeOperatorDoubleSum.dbl_sum q r r' i' H hH g).trans (h.trans (HeckeOperatorDoubleSum.dbl_sum q r' r i H hH g).symm)
theorem heckeSum_spherical_invariant (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (iwm : IwahoriOperatorsMultiply) (hP : IwahoriPlaceSets p S T) (m : ℕ) (x : Ix (n + 1) S) :
    ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V, (∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, Φ (g * u) = Φ g) →
      ∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, TT (SmallMatrixCongruences.HeckeCosetImages q S x) Φ (g * u) = TT (SmallMatrixCongruences.HeckeCosetImages q S x) Φ g :=
  HeckeOperatorDoubleSum.TT_inv q os hl iwm hP m (.inl x)
theorem heckeSum_iwahori_invariant (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (iwm : IwahoriOperatorsMultiply) (hP : IwahoriPlaceSets p S T) (m : ℕ) {w : Pl k} (hwT : w ∈ T)
    {a : Fin (n + 1) → ℤ} (ha : Antitone a) :
    ∀ Φ : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V, (∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, Φ (g * u) = Φ g) →
      ∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, TT (JIw q w a) Φ (g * u) = TT (JIw q w a) Φ g :=
  HeckeOperatorDoubleSum.TT_inv q os hl iwm hP m (.inr (⟨w, hwT⟩, ⟨a, ha⟩))
end NonPolarizableAndCovers.HeckeRepresentativeInvariance
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.HeckeOperatorsCommute
open NonPolarizableAndCovers.HeckeRepresentativeInvariance
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (q : HermitianMatrixFrame (A0 k n)) {p : ℕ} {S T : Finset (Pl k)}
  {V : Type} [AddCommGroup V] (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (iwm : IwahoriOperatorsMultiply) (hP : IwahoriPlaceSets p S T) (m : ℕ)
  (H : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) → V) (hH : ∀ u ∈ IwahoriPrincipalLevel₂ q S T m, ∀ g, H (g * u) = H g) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)))
include os hl iwm hP hH
theorem heckeSum_spherical_comm {w : Pl k} (hwS : w ∉ S) (hw : cP w ≠ w) (i i' : Fin (n + 1 + 1)) :
    TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) (TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i')) H) g =
      TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i')) (TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) H) g :=
  comm_of q (repOp_spherical q os hl (IwahoriPrincipalLevel₂ q S T m) (⟨w, hwS, hw⟩, i)) (repOp_spherical q os hl (IwahoriPrincipalLevel₂ q S T m) (⟨w, hwS, hw⟩, i'))
    (heckeSum_spherical_invariant q os hl iwm hP m _) (heckeSum_spherical_invariant q os hl iwm hP m _) H hH g
    (LocalHeckeCommutation.gelfand_spherical_double_coset_comm q hw _ _ H (fun a ha g => hH _ (HeckeIwahoriLevelFreeness.jG_mem_levI_of_mem_Kw q hP hwS hw m ha) g) g)
theorem spherical_comm_conj_place {w : Pl k} (hwS : w ∉ S) (hw : cP w ≠ w) (hS' : cP w ∉ S) (hw' : cP (cP w) ≠ cP w)
    (i i' : Fin (n + 1 + 1)) :
    TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) (TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨cP w, hS', hw'⟩, i')) H) g =
      TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨cP w, hS', hw'⟩, i')) (TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) H) g :=
  comm_of q (repOp_spherical q os hl (IwahoriPrincipalLevel₂ q S T m) (⟨w, hwS, hw⟩, i)) (repOp_spherical_conj q os hl hP m hwS hw hS' hw' i')
    (heckeSum_spherical_invariant q os hl iwm hP m _) (heckeSum_spherical_invariant q os hl iwm hP m _) H hH g
    (LocalHeckeCommutation.gelfand_spherical_double_coset_comm q hw _ _ H (fun a ha g => hH _ (HeckeIwahoriLevelFreeness.jG_mem_levI_of_mem_Kw q hP hwS hw m ha) g) g)
theorem spherical_comm_distinct_place {w w' : Pl k} (hwS : w ∉ S) (hw : cP w ≠ w) (hwS' : w' ∉ S) (hw' : cP w' ≠ w')
    (e1 : w' ≠ w) (e2 : w' ≠ cP w) (i i' : Fin (n + 1 + 1)) :
    TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) (TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w', hwS', hw'⟩, i')) H) g =
      TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w', hwS', hw'⟩, i')) (TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) H) g :=
  comm_of q (repOp_spherical q os hl (IwahoriPrincipalLevel₂ q S T m) (⟨w, hwS, hw⟩, i)) (repOp_spherical q os hl (IwahoriPrincipalLevel₂ q S T m) (⟨w', hwS', hw'⟩, i'))
    (heckeSum_spherical_invariant q os hl iwm hP m _) (heckeSum_spherical_invariant q os hl iwm hP m _) H hH g (LocalHeckeCommutation.heckeSum_comm_of_place_ne q hw hw' e1 e2 _ _ H g)
theorem c_lr {w w' : Pl k} (hwS : w ∉ S) (hw : cP w ≠ w) (hwT' : w' ∈ T) (hw' : cP w' ≠ w') (i : Fin (n + 1 + 1))
    {a' : Fin (n + 1) → ℤ} (ha' : Antitone a') :
    TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) (TT (JIw q w' a') H) g =
      TT (JIw q w' a') (TT (SmallMatrixCongruences.HeckeCosetImages q S (⟨w, hwS, hw⟩, i)) H) g := by
  have TS : w' ∈ S := (hP.ov _ (hP.iw _ hwT').1).2
  exact comm_of q (repOp_spherical q os hl (IwahoriPrincipalLevel₂ q S T m) (⟨w, hwS, hw⟩, i)) (repOp_iwahori q iwm hP m hwT' hw' a')
    (heckeSum_spherical_invariant q os hl iwm hP m _) (heckeSum_iwahori_invariant q os hl iwm hP m hwT' ha') H hH g
    (LocalHeckeCommutation.heckeSum_comm_of_place_ne q hw hw' (fun e => hwS (e ▸ TS)) (fun e => hwS (conjPlace_conjPlace_eq_self w ▸ hP.cl _ (e ▸ TS))) _ _ H g)
theorem heckeSum_iwahori_comm {w : Pl k} (hwT : w ∈ T) (hw : cP w ≠ w) {a a' : Fin (n + 1) → ℤ} (ha : Antitone a) (ha' : Antitone a') :
    TT (JIw q w a) (TT (JIw q w a') H) g = TT (JIw q w a') (TT (JIw q w a) H) g :=
  comm_of q (repOp_iwahori q iwm hP m hwT hw a) (repOp_iwahori q iwm hP m hwT hw a')
    (heckeSum_iwahori_invariant q os hl iwm hP m hwT ha) (heckeSum_iwahori_invariant q os hl iwm hP m hwT ha') H hH g
    (LocalHeckeCommutation.iwahori_operators_comm q iwm hw ha ha' H (fun i hi g => hH _ (HeckeIwahoriLevelFreeness.jG_mem_levI_of_plc_of_mem_Iw q hP hwT hw m hi) g) g)
theorem iwahori_comm_distinct_place {w w' : Pl k} (hwT : w ∈ T) (hw : cP w ≠ w) (hwT' : w' ∈ T) (hw' : cP w' ≠ w') (e1 : w' ≠ w)
    {a a' : Fin (n + 1) → ℤ} (ha : Antitone a) (ha' : Antitone a') :
    TT (JIw q w a) (TT (JIw q w' a') H) g = TT (JIw q w' a') (TT (JIw q w a) H) g :=
  comm_of q (repOp_iwahori q iwm hP m hwT hw a) (repOp_iwahori q iwm hP m hwT' hw' a')
    (heckeSum_iwahori_invariant q os hl iwm hP m hwT ha) (heckeSum_iwahori_invariant q os hl iwm hP m hwT' ha') H hH g
    (LocalHeckeCommutation.heckeSum_comm_of_place_ne q hw hw' e1 (fun e => (hP.iw _ hwT).2 (e ▸ hwT')) _ _ H g)
theorem comm_all (b b' : Ix (n + 1) S ⊕ T × {a : Fin (n + 1) → ℤ // Antitone a}) :
    TT (AllHeckeOperators q S T b) (TT (AllHeckeOperators q S T b') H) g = TT (AllHeckeOperators q S T b') (TT (AllHeckeOperators q S T b) H) g := by
  rcases b with ⟨⟨w, hwS, hw⟩, i⟩ | ⟨⟨w, hwT⟩, ⟨a, ha⟩⟩ <;>
    rcases b' with ⟨⟨w', hwS', hw'⟩, i'⟩ | ⟨⟨w', hwT'⟩, ⟨a', ha'⟩⟩
  · by_cases e1 : w' = w
    · subst e1; exact heckeSum_spherical_comm q os hl iwm hP m H hH g hwS' hw' i i'
    by_cases e2 : w' = cP w
    · subst e2; exact spherical_comm_conj_place q os hl iwm hP m H hH g hwS hw hwS' hw' i i'
    exact spherical_comm_distinct_place q os hl iwm hP m H hH g hwS hw hwS' hw' e1 e2 i i'
  · exact c_lr q os hl iwm hP m H hH g hwS hw hwT' ((hP.ov _ (hP.iw _ hwT').1).1) i ha'
  · exact (c_lr q os hl iwm hP m H hH g hwS' hw' hwT ((hP.ov _ (hP.iw _ hwT).1).1) i' ha).symm
  · by_cases e1 : w' = w
    · subst e1; exact heckeSum_iwahori_comm q os hl iwm hP m H hH g hwT' ((hP.ov _ (hP.iw _ hwT').1).1) ha ha'
    exact iwahori_comm_distinct_place q os hl iwm hP m H hH g hwT ((hP.ov _ (hP.iw _ hwT).1).1) hwT' ((hP.ov _ (hP.iw _ hwT').1).1) e1 ha ha'
end NonPolarizableAndCovers.HeckeOperatorsCommute
theorem NonPolarizableAndCovers.hecke_level_holds : NonPolarizableAndCovers.HeckeImplication := by
  intro h0 hl lr iwm k _ _ p _ ι n q S T qe un hP
  have os := h0.2.2.1
  have SA : SoftAt (A0 k n) := h0.2.2.2.2.1 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) n.succ_pos
  have hs : ∀ i a, (A0 k n).sg i a = 1 := fun _ _ => rfl
  exact ⟨NonPolarizableAndCovers.HeckeIwahoriLevelFreeness.iwahoriPrincipalLevel_acts_freely q h0 hP qe, fun m => ⟨NonPolarizableAndCovers.HeckeIwahoriLevelFreeness.isOpen_iwahoriPrincipalLevel q os SA hP m,
    NonPolarizableAndCovers.HeckeIwahoriLevelFreeness.fin_rep rationalUnitaryInclusion (NonPolarizableAndCovers.HeckeIwahoriLevelFreeness.isOpen_iwahoriPrincipalLevel q os SA hP m) (CocompactLatticeForms.lat (A0 k n) n.succ_pos hs).cpt,
    fun V _ H hH b => ⟨NonPolarizableAndCovers.HeckeOperatorDoubleSum.TT_inv q os hl iwm hP m b H hH,
      fun b' => funext fun g => NonPolarizableAndCovers.HeckeOperatorsCommute.comm_all q os hl iwm hP m H hH g b b'⟩⟩⟩
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.IwahoriOperatorSums
section occ
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1} {M : Rp H} {N : Submodule ℂ M.Y}
theorem span_mem {r : Module.End ℂ M.Y} (hr : r ∈ Submodule.span ℂ (Set.range fun a => M.π (j1 a))) (hN : IsIrreducibleSubrepresentation M N)
    {x} (hx : x ∈ N) : r x ∈ N := by
  induction hr using Submodule.span_induction with
  | mem _ h => obtain ⟨g, rfl⟩ := h; exact hN.2.1 _ x hx
  | zero => simp
  | add _ _ _ _ a b => exact N.add_mem a b
  | smul c _ _ a => exact N.smul_mem c a
theorem span_comm {r : Module.End ℂ M.Y} (hr : r ∈ Submodule.span ℂ (Set.range fun a => M.π (j1 a)))
    {B : Module.End ℂ M.Y} (hB : ∀ a x, B (M.π (j1 a) x) = M.π (j1 a) (B x)) (x : M.Y) : B (r x) = r (B x) := by
  induction hr using Submodule.span_induction with
  | mem _ h => obtain ⟨g, rfl⟩ := h; exact hB g x
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul c _ _ a => simp [a]
theorem up_of (hs : LocA.Spl j1 p) (hN : IsIrreducibleSubrepresentation M N) {ρ : Rp G1} (ho : LocA.OccursAlong j1 M N ρ) {y} (yN : y ∈ N) :
    y ∈ UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y) := by
  obtain ⟨f, f0, fN, hf⟩ := ho.2.2
  rcases hN.2.2 (N ⊓ UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y)) inf_le_left (fun g x hx => ⟨hN.2.1 g x hx.1, by
    obtain ⟨a, b, hb, rfl⟩ := dec hs g
    refine UnitaryDescentAscent.up_le (X := (UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y)).comap (M.π (j1 a * b))) (fun f hf u _ => ?_) hx.2
    have := UnitaryDescentAscent.mem_up (D := ⊤) (j := M.π b ∘ₗ f) (u := ρ.π a u) (fun a' y => by
      show M.π b (f _) = M.π _ (M.π b (f y))
      rw [hf, cm hs _ hb]) trivial
    show M.π (j1 a * b) (f u) ∈ UnitaryDescentAscent.up M j1 (⊤ : Submodule ℂ ρ.Y)
    rw [map_mul, Module.End.mul_apply, cm hs _ hb, ← hf]
    exact this⟩) with e | e
  · obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 f0
    exact absurd ((Submodule.eq_bot_iff _).1 e (f u) ⟨fN u, UnitaryDescentAscent.mem_up hf trivial⟩) hu
  · exact (e.ge yN).2
theorem exists_span_eq_intertwiner_ne_zero (hs : LocA.Spl j1 p) (hN : IsIrreducibleSubrepresentation M N) {ρ : Rp G1} (ho : LocA.OccursAlong j1 M N ρ) (ad : SymplecticTransfer.Admis ρ.π) {y} (yN : y ∈ N)
    (y0 : y ≠ 0) {v : ρ.Y} (v0 : v ≠ 0) : ∃ r ∈ Submodule.span ℂ (Set.range fun a => M.π (j1 a)), ∃ J ∈ UnitaryDescentAscent.IntertwinersAlong ρ M j1,
      r y = J v ∧ J v ≠ 0 := by
  have sch : UnitaryDescentAscent.IsSchurIrreducible ρ := ⟨ho.2.1, LocalHarmonicAnalysis.schur_adm ad ho.2.1⟩
  obtain ⟨Λ, L⟩ := UnitaryDescentAscent.lift (M := M) (i := j1) sch
  have up := up_of hs hN ho yN
  obtain ⟨U, yU, hU⟩ := L.ann y up
  have Ub : U ≠ ⊥ := fun e => y0 (by
    subst e
    exact (Submodule.mem_bot ℂ).1 (UnitaryDescentAscent.up_le (X := ⊥) (fun j _ u hu => by
      rw [(Submodule.mem_bot ℂ).1 hu, map_zero]; exact zero_mem _) yU))
  obtain ⟨u, uU, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Ub
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ ρ.Y, φ u ≠ 0 := by
    by_contra h
    push Not at h
    exact u0 ((Module.forall_dual_apply_eq_zero_iff ℂ u).1 h)
  let A : Module.End ℂ ρ.Y := φ.smulRight v
  have hA : Λ A y ≠ 0 := fun e => by
    have := hU A e u uU
    simp only [A, LinearMap.smulRight_apply] at this
    exact hφ ((smul_eq_zero.1 this).resolve_right v0)
  have ys : y ∈ Submodule.span ℂ {x | ∃ j ∈ UnitaryDescentAscent.IntertwinersAlong ρ M j1, ∃ w, x = j w} :=
    UnitaryDescentAscent.up_le (X := Submodule.span ℂ {x | ∃ j ∈ UnitaryDescentAscent.IntertwinersAlong ρ M j1, ∃ w, x = j w})
      (fun j hj w _ => Submodule.subset_span ⟨j, hj, w, rfl⟩) up
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 ys
  choose jj hjj uu huu using fun i => (g i).2
  obtain ⟨r, hr, e⟩ := SymplecticTransfer.GenericIrreducibility.dens ρ.π sch.1.1 sch.1.2 sch.2 A (Finset.univ.image uu)
  obtain ⟨r', hr'1, hr'⟩ : ∃ r' ∈ Submodule.span ℂ (Set.range fun a => M.π (j1 a)),
      ∀ j ∈ UnitaryDescentAscent.IntertwinersAlong ρ M j1, ∀ w, r' (j w) = j (r w) := by
    clear e
    induction hr using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨M.π (j1 g), Submodule.subset_span ⟨g, rfl⟩, fun j hj w => (hj g w).symm⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨x, xm, a⟩ := a; obtain ⟨z, zm, b⟩ := b
      exact ⟨x + z, add_mem xm zm, fun j hj w => by simp [a j hj, b j hj]⟩
    | smul c _ _ a => obtain ⟨x, xm, a⟩ := a; exact ⟨c • x, Submodule.smul_mem _ c xm, fun j hj w => by simp [a j hj]⟩
  have ry : r' y = ∑ i, f i • jj i (A (uu i)) := by
    rw [← hfg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, huu i, hr' _ (hjj i), ← e _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  have ly : Λ A y = ∑ i, f i • jj i (A (uu i)) := by
    rw [← hfg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, huu i, L.app _ (hjj i)]
  refine ⟨r', hr'1, ∑ i, (f i * φ (uu i)) • jj i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hjj i), ?_, ?_⟩
  · rw [ry, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A, mul_smul]
  · have : (∑ i, (f i * φ (uu i)) • jj i) v = r' y := by
      rw [ry, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [A, mul_smul]
    rw [this, ry, ← ly]; exact hA
end occ
section glob
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
def iwahoriCosetRep (w : Pl E) (a : Fin (n + 1) → ℤ) (c : GLv (Fin (n + 1)) w ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) : GLv (Fin (n + 1)) w :=
  Classical.epsilon fun x => (∃ u ∈ AutomorphicRepresentationsGL.Iw w (n + 1), x = u * SymplecticTransfer.tμ (n + 1) w a) ∧ (x : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = c
theorem rep_mk {w : Pl E} {a : Fin (n + 1) → ℤ} {c} (hc : c ∈ UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a)) :
    ((iwahoriCosetRep w a c : GLv (Fin (n + 1)) w) : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = c := by
  obtain ⟨u, hu, rfl⟩ := hc
  exact (Classical.epsilon_spec (p := fun x => (∃ u ∈ AutomorphicRepresentationsGL.Iw w (n + 1), x = u * SymplecticTransfer.tμ (n + 1) w a) ∧
    (x : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)) = ((u * SymplecticTransfer.tμ (n + 1) w a : GLv (Fin (n + 1)) w) : _ ⧸ AutomorphicRepresentationsGL.Iw w (n + 1)))
    ⟨_, ⟨u, hu, rfl⟩, rfl⟩).2
theorem iwahoriReps_eq_image {w : Pl E} (hw : cP w ≠ w) {a : Fin (n + 1) → ℤ} (fin : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a)).Finite) :
    JIw q w a = fin.toFinset.image fun c => jG q hw (iwahoriCosetRep w a c) := by
  unfold JIw; rw [dif_pos ⟨hw, fin⟩]; rfl
theorem sum_iwahoriReps_eq {w : Pl E} (hw : cP w ≠ w) {a : Fin (n + 1) → ℤ} (fin : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a)).Finite)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {z : M.Y} (hz : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q hw k) z = z) :
    ∑ x ∈ JIw q w a, M.π x z = ∑ c ∈ fin.toFinset, M.π (jG q hw c.out) z := by
  rw [iwahoriReps_eq_image q hw fin, Finset.sum_image]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have e := rep_mk (fin.mem_toFinset.1 hc)
    have : (iwahoriCosetRep w a c)⁻¹ * c.out ∈ AutomorphicRepresentationsGL.Iw w (n + 1) := QuotientGroup.eq.1 (e.trans (QuotientGroup.out_eq' c).symm)
    rw [show c.out = iwahoriCosetRep w a c * ((iwahoriCosetRep w a c)⁻¹ * c.out) by group, map_mul, map_mul, Module.End.mul_apply, hz _ this]
  · intro c1 h1 c2 h2 e
    have := congrArg (pG q w) e
    rw [(spl q hw).pj, (spl q hw).pj] at this
    rw [← rep_mk (fin.mem_toFinset.1 h1), ← rep_mk (fin.mem_toFinset.1 h2), this]
theorem iwahoriOp_intertwiner {w : Pl E} (hw : cP w ≠ w) {a : Fin (n + 1) → ℤ} (fin : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a)).Finite)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {ρ : Rp (GLv (Fin (n + 1)) w)} {J : ρ.Y →ₗ[ℂ] M.Y} (hJ : J ∈ UnitaryDescentAscent.IntertwinersAlong ρ M (jG q hw))
    {v : ρ.Y} (hv : v ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1))) :
    ∑ x ∈ JIw q w a, M.π x (J v) = J (hk ρ (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a) v) := by
  rw [sum_iwahoriReps_eq q hw fin (fun k hk => by rw [← hJ]; exact congrArg J ((Representation.mem_invariants _ _).1 hv ⟨k, hk⟩)), hk,
    finsum_mem_eq_finite_toFinset_sum _ fin, map_sum]
  exact Finset.sum_congr rfl fun c _ => (hJ _ _).symm
end glob
end NonPolarizableAndCovers.IwahoriOperatorSums
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences NonPolarizableAndCovers.IwahoriOperatorSums
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.IwahoriTestVector
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
theorem iwahoriReps_component_eq_one {u : Pl E} {a : Fin (n + 1) → ℤ} {x} (hx : x ∈ JIw q u a) {w : Pl E} (h1 : w ≠ u) (h2 : w ≠ cP u) :
    pG q w x = 1 := by
  unfold JIw at hx
  split_ifs at hx with h
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact pG_jG_eq_one_of_ne q h.1 h1 h2 _
  · simp at hx
theorem comm_of {w : Pl E} (hw : cP w ≠ w) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {r : Module.End ℂ M.Y}
    (hr : r ∈ Submodule.span ℂ (Set.range fun a => M.π (jG q hw a))) {g} (hg : pG q w g = 1) (x : M.Y) :
    M.π g (r x) = r (M.π g x) :=
  span_comm hr (fun a x => by
    rw [← Module.End.mul_apply, ← map_mul, ← (spl q hw).comm a g hg, map_mul]; rfl) x
set_option maxHeartbeats 1000000 in
theorem exists_iwahori_eigenvector (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (im : IwahoriOperatorsMultiply) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {Y} (hY : IsIrreducibleSubrepresentation M Y)
    {S T : Finset (Pl E)} (TS : ∀ w ∈ T, w ∈ S ∧ cP w ≠ w ∧ cP w ∉ T) {α : Pl E → Fin (n + 1) → ℂ}
    (hT : ∀ w ∈ T, ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ HasIwahoriEigenvector ρ (α w)) {y} (yY : y ∈ Y) (y0 : y ≠ 0) (hy : ∀ g ∈ SphericalVectorFixers q S, M.π g y = y) :
    ∃ z ∈ Y, z ≠ 0 ∧ (∀ g ∈ SphericalVectorFixers q S, M.π g z = z) ∧ ∀ w ∈ T, ∀ h : cP w ≠ w,
      (∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q h k) z = z) ∧
      ∀ a, Antitone a → ∑ x ∈ JIw q w a, M.π x z = refinementEigenvalue w (α w) a • z := by
  suffices H : ∀ T' ⊆ T, ∃ z ∈ Y, z ≠ 0 ∧ (∀ g ∈ SphericalVectorFixers q S, M.π g z = z) ∧ ∀ w ∈ T', ∀ h : cP w ≠ w,
      (∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q h k) z = z) ∧
      ∀ a, Antitone a → ∑ x ∈ JIw q w a, M.π x z = refinementEigenvalue w (α w) a • z from H T subset_rfl
  intro T'
  induction T' using Finset.induction_on with
  | empty => exact fun _ => ⟨y, yY, y0, hy, by simp⟩
  | insert w T' hw ih =>
    intro hsub
    obtain ⟨y, yY, y0, hyS, hyT⟩ := ih ((Finset.subset_insert w T').trans hsub)
    have wT : w ∈ T := hsub (Finset.mem_insert_self w T')
    obtain ⟨wS, cw, cwT⟩ := TS w wT
    obtain ⟨ρ, hρ, -, v, v0, vf, ve⟩ := hT w wT
    have ho := (localComponent_iff_occurs q cw).1 hρ
    have ad := (lr os hl E (n + 1) w n.succ_pos ρ hρ.1).1
    have t1 := exists_span_eq_intertwiner_ne_zero (j1 := jG q cw) (p := pG q w) (M := M) (N := Y) (ρ := ρ) (spl q cw)
    have t2 := t1 hY ho
    have t4 := t2 ad yY y0 v0
    obtain ⟨r, hr, J, hJ, rJ, J0⟩ := t4
    have cm' : ∀ g, pG q w g = 1 → ∀ x, M.π g (r x) = r (M.π g x) := fun g hg x => comm_of q cw hr hg x
    have zY : J v ∈ Y := by rw [← rJ]; exact span_mem (j1 := jG q cw) hr hY yY
    refine ⟨J v, zY, J0, ?_, ?_⟩
    · intro g hg
      have g1 : pG q w g = 1 := by
        rcases hg with h | h
        · exact h.2 w (Finset.mem_coe.2 wS)
        · exact sph_one q h cw
      have e1 := cm' g g1 y
      have e2 : M.π g y = y := hyS g hg
      rw [e2, rJ] at e1
      exact e1
    intro u hu h
    rcases Finset.mem_insert.1 hu with rfl | hu
    · refine ⟨fun k hk => ?_, fun a ha => ?_⟩
      · rw [← hJ]; exact congrArg J ((Representation.mem_invariants _ _).1 vf ⟨k, hk⟩)
      · rw [iwahoriOp_intertwiner q h ((im _ u (n + 1)).1 _) hJ vf, ve a ha, map_smul]
    · have uT : u ∈ T := hsub (Finset.mem_insert_of_mem hu)
      have h1 : w ≠ u := fun e => hw (e ▸ hu)
      have h2 : w ≠ cP u := fun e => (TS u uT).2.2 (e ▸ wT)
      obtain ⟨f1, f2⟩ := hyT u hu h
      refine ⟨fun k hk => ?_, fun a ha => ?_⟩
      · rw [← rJ, cm' _ (pG_jG_eq_one_of_ne q h h1 h2 k) y, f1 k hk]
      · rw [← rJ, Finset.sum_congr rfl fun x hx => cm' x (iwahoriReps_component_eq_one q hx h1 h2) y, ← map_sum, f2 a ha, map_smul]
end NonPolarizableAndCovers.IwahoriTestVector
end
end
