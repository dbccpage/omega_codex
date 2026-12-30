import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace SemistableCompatibility.T
structure SteinbergPointRep {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl k)
    (a : (k →+* ℂ) → Fin 2 → ℤ) (lam : Pl k → Multiset ℂ) (α : Fin 2 → ℂ) (r : Rep 2 (Ol p)) : Prop where
  rep : IsRep (Gal k) r
  ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)
  conjSelfDual₂ : UnitarySimilitudeShimura.IsConjugateSelfDual k r
  attachedAtPlaces : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ≠ w → u ≠ cP w → cP u ≠ u → u ∉ ovP k p →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial 2 u (lam u))
  inert : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), cP u = u → u ∉ ovP k p → Unram k v.P r
  lamU : ∀ u, u ≠ w → u ≠ cP w → cP u ≠ u → (lam u).card = 2 ∧ ‖((lam u).prod : ℂ)‖ = 1
  sst : ∀ v : UnitarySimilitudeShimura.Over k w, PadicHodge.sst 2 p k v.P r ∧ ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f →
    ∀ R N g, PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) R N → g ∈ PadicHodge.localGaloisComap j k v.P → PadicHodge.Deg g 0 f →
      (R g).charpoly.map ι.toRingHom = NormalizedHeckePolynomial 2 w (Finset.univ.val.map α)
  cen : ‖α 0 * α 1‖ = 1
  box : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∈ ovP k p → NonPolarizableAndCovers.IsDeRhamInWeightBox ι a v.P r
def StGal : Prop := AllL fun k _ _ p _ ι => ∀ (w : Pl k) (m : ℕ) (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y)
  (lam : Pl k → Multiset ℂ) (α : Fin 2 → ℂ), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k → DeRhamReciprocity.ContainsTwoPRootsOfUnity p k → w ∈ ovP k p →
  (∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∈ ovP k p → 2 ≤ PerfectRingCohomology.deg p k v.P) →
  (∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → D.Off Y {w, cP w} lam →
  (∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) → α 1 = (SymplecticTransfer.qv w : ℂ) * α 0 →
  ∃ r : Rep 2 (Ol p), SteinbergPointRep ι w l.a lam α r ∧ (Irr (Gal k) (gen r) → ∃ P : Cusp k (Fin 2), D.IsUnitaryBaseChange₃ Y P)
def StIrr : Prop := AllL fun k _ _ p _ ι => ∀ (w : Pl k) (m : ℕ) (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y)
  (lam : Pl k → Multiset ℂ) (α : Fin 2 → ℂ) (r : Rep 2 (Ol p)), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k → DeRhamReciprocity.ContainsTwoPRootsOfUnity p k → w ∈ ovP k p → 0 < m →
  (∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → D.Off Y {w, cP w} lam →
  α 1 = (SymplecticTransfer.qv w : ℂ) * α 0 → SteinbergPointRep ι w l.a lam α r → DeRhamReciprocity.StrIrr k r
def StAut : Prop := AllL fun k _ _ p _ ι => ∀ (w : Pl k) (m : ℕ) (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y)
  (lam : Pl k → Multiset ℂ) (α : Fin 2 → ℂ) (r : Rep 2 (Ol p)) (P : Cusp k (Fin 2)), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k → DeRhamReciprocity.ContainsTwoPRootsOfUnity p k →
  w ∈ ovP k p → 0 < m → (∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → D.Off Y {w, cP w} lam → D.IsUnitaryBaseChange₃ Y P →
  SteinbergPointRep ι w l.a lam α r → DeRhamReciprocity.StrIrr k r →
  ∃ (ε : ℤˣ) (π : Cusp k (Fin 2)), DeRhamReciprocity.Aut k ι 1 (stW p m) r π ∧ DeRhamReciprocity.HasBigAdjointImage k r ∧ HasPairingOfSign k 1 ε r ∧ DrW k (stW p m) r ∧
    ∀ Q : Ideal Zb, Q.IsMaximal → ∀ v : UnitarySimilitudeShimura.Over k w, ¬ Same (PolarisedDeformation.kp k) v.P Q → PolarisedDeformation.Sph π Q
def StN : Prop := AllL fun k _ _ p _ ι => ∀ (w : Pl k) (m : ℕ) (a : (k →+* ℂ) → Fin 2 → ℤ) (lam : Pl k → Multiset ℂ)
  (α : Fin 2 → ℂ) (r : Rep 2 (Ol p)) (ε : ℤˣ) (π : Cusp k (Fin 2)), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k → DeRhamReciprocity.ContainsTwoPRootsOfUnity p k → w ∈ ovP k p → 0 < m →
  α 1 = (SymplecticTransfer.qv w : ℂ) * α 0 → SteinbergPointRep ι w a lam α r → DeRhamReciprocity.Aut k ι 1 (stW p m) r π → DeRhamReciprocity.HasBigAdjointImage k r → HasPairingOfSign k 1 ε r →
  DrW k (stW p m) r → (∀ Q : Ideal Zb, Q.IsMaximal → ∀ v : UnitarySimilitudeShimura.Over k w, ¬ Same (PolarisedDeformation.kp k) v.P Q → PolarisedDeformation.Sph π Q) →
  ∀ (v : UnitarySimilitudeShimura.Over k w) (j : Qb →+* Ql p), PadicHodge.Ind j v.P →
    ∀ R N, PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) R N → N ≠ 0
def SteinbergBlockTwoEmbeddings : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (P₀ : Ideal Zb), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M →
  DeRhamReciprocity.ContainsTwoPRootsOfUnity p M → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 ≤ PerfectRingCohomology.deg p M P) → P₀.IsMaximal → (p : Zb) ∈ P₀ →
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ ε Y π, IsSteinbergBlock ι M P₀ m ε Y π
def SteinbergBlockReduction : Prop := StPt → StGal → StIrr → StAut → StN → SemistableLocalLaws → EichlerShimuraIwahori.RDw → SteinbergBlockTwoEmbeddings
def MuDeg : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld), FiniteDimensional ℚ K → DeRhamReciprocity.ContainsTwoPRootsOfUnity p K →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 ≤ PerfectRingCohomology.deg p K P
def CharacterStatementSplitPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k K N : Fld) (ψ : G → (Ol p)ˣ) (t : ℝ) (B : Finset ℕ)
  (P : Ideal Zb), FiniteDimensional ℚ K → k ≤ K → PolarisedDeformation.Fd k → IsRep (Gal K) (PolarisedDeformation.c1 ψ) →
  (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q → PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ))) →
  (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → Unram K Q (PolarisedDeformation.c1 ψ)) →
  (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → PolarisedDeformation.Spl k Q → ∀ φ, IsFrob K Q φ →
    ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq K Q : ℝ) ^ t) →
  P.IsMaximal → (p : Zb) ∈ P → K ≤ N → FiniteDimensional ℚ N → Unram N P (PolarisedDeformation.c1 ψ) →
  ∀ φ, IsFrob N P φ → ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq N P : ℝ) ^ t
def CharacterStatementSplitPlacesSign : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k K N : Fld) (ψ : G → (Ol p)ˣ) (t : ℝ) (B : Finset ℕ)
  (P : Ideal Zb), FiniteDimensional ℚ K → k ≤ K → PolarisedDeformation.Fd k → IsRep (Gal K) (PolarisedDeformation.c1 ψ) →
  (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q → PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ))) →
  (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → Unram K Q (PolarisedDeformation.c1 ψ)) →
  (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → PolarisedDeformation.Spl k Q → ∀ φ, IsFrob K Q φ →
    ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq K Q : ℝ) ^ t ∨ ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq K Q : ℝ) ^ (-t)) →
  P.IsMaximal → (p : Zb) ∈ P → K ≤ N → FiniteDimensional ℚ N → Unram N P (PolarisedDeformation.c1 ψ) →
  ∀ φ, IsFrob N P φ → ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq N P : ℝ) ^ t ∨
    ‖ι ((ψ φ : Ol p) : Ql p)‖ = (GaloisComparison.qq N P : ℝ) ^ (-t)
def RamanujanConjSelfDualAlmostEverywhere : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (N : ℕ) (a : (E →+* ℂ) → Fin N → ℤ) (Pi : Cusp E (Fin N)), 0 < N → UnitaryTraceFormula.Coh a Pi →
  ∀ᶠ w in cofinite, cP w ≠ w → (Pi.loc w).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (Pi.loc w), ‖z‖ = 1
def StSat : Prop := AllL fun k _ _ p _ ι => ∀ (w : Pl k) (m : ℕ) (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y)
  (lam : Pl k → Multiset ℂ), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k → DeRhamReciprocity.ContainsTwoPRootsOfUnity p k → w ∈ ovP k p → 0 < m →
  (∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → D.Off Y {w, cP w} lam →
  ∃ T : ℝ, T ≠ 1 ∧ T ≠ -1 ∧ ∀ᶠ u in cofinite, cP u ≠ u →
    ∃ z₁ z₂ : ℂ, lam u = {z₁, z₂} ∧ (‖z₁‖ = (SymplecticTransfer.qv u : ℝ) ^ T * ‖z₂‖ ∨ ‖z₂‖ = (SymplecticTransfer.qv u : ℝ) ^ T * ‖z₁‖)
def MatchingOfSplitPlaces : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (P : Cusp k (Fin N)) (a : (k →+* ℂ) → Fin N → ℤ) (r : Rep N (Ol p)),
  0 < N → UnitaryTraceFormula.Coh a P → UnitaryTraceFormula.SphIn P → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ᶠ u in cofinite, cP u ≠ u → (P.loc u).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N u (AutomorphicTensorProduct.sat (P.loc u)))) →
  AutomorphyLifting.E.IsAttachedHalfExponent P ι (AutomorphyLifting.E.hf N) r
def LocSub : Prop := ∀ (p : ℕ) [Fact p.Prime] (H H' : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p 2) (r : PadicHodge.Γ p → Matrix (Fin 2) (Fin 2) (PadicHodge.Qp p))
  (N : Matrix (Fin 2) (Fin 2) (PadicHodge.Qp p)) (Y : GL (Fin 2) (PadicHodge.Qp p)) (χ : Fin 2 → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (g₀ : PadicHodge.Γ p) (f : ℕ) (α β : PadicHodge.Qp p),
  IsOpen (H' : Set (PadicHodge.Γ p)) → H' ≤ H → PadicHodge.SSt H ρ → PadicHodge.IsWeilDeligneRepOf H ρ r N → g₀ ∈ H → 0 < f → PadicHodge.Deg g₀ 0 f →
  (r g₀).charpoly = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) → ‖α‖ ≠ ‖β‖ →
  (∀ g ∈ H', Y * ρ g * Y⁻¹ = PadicHodge.dgL χ g) →
  ∀ i, ∃ χ' : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ, PadicHodge.IsRepL H (PadicHodge.dgL fun _ : Fin 1 => χ') ∧ ∀ g ∈ H', χ' g = χ i g
def LocSub2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (H H' : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p 2) (r : PadicHodge.Γ p → Matrix (Fin 2) (Fin 2) (PadicHodge.Qp p))
  (N : Matrix (Fin 2) (Fin 2) (PadicHodge.Qp p)) (Y : GL (Fin 2) (PadicHodge.Qp p)) (χ : Fin 2 → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (g₀ : PadicHodge.Γ p) (f : ℕ)
  (α β : PadicHodge.Qp p), IsOpen (H' : Set (PadicHodge.Γ p)) → H' ≤ H → PadicHodge.SSt H ρ → PadicHodge.IsWeilDeligneRepOf H ρ r N → g₀ ∈ H → 0 < f →
  PadicHodge.Deg g₀ 0 f → (r g₀).charpoly = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) → ‖α‖ ≠ ‖β‖ →
  (∀ g ∈ H', Y * ρ g * Y⁻¹ = PadicHodge.dgL χ g) →
  ∃ χ' : Fin 2 → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ, ∀ g ∈ H, Y * ρ g * Y⁻¹ = PadicHodge.dgL χ' g
def ThetaX : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : Fld) [NumberField k] [IsCMField k] (w : Pl k)
  (P₀ : Ideal Zb) (j₀ : Qb →+* Ql p) (A : PadicHodge.Γ p → ℤ), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k → w ∈ ovP k p → TameTaylorWilesSystems.Ov w P₀ → PadicHodge.Ind j₀ P₀ →
  (∀ γ, ∀ h ∈ PadicHodge.localGaloisComap j₀ k P₀, A (γ * h) = A γ) →
  ∃ (θ : G → (Ol p)ˣ) (B : Finset ℕ) (U : Subgroup (PadicHodge.Γ p)) (R : PadicHodge.Γ p → Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p)),
    IsRep (Gal k) (PolarisedDeformation.c1 θ) ∧ (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → Unram k Q (PolarisedDeformation.c1 θ)) ∧
    (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → ∀ φ, IsFrob K Q φ →
      ‖ι ((θ φ : Ol p) : Ql p)‖ = 1) ∧
    (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q → PadicHodge.DeR (PadicHodge.localGaloisComap j k Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 θ))) ∧
    IsOpen (U : Set (PadicHodge.Γ p)) ∧ U ≤ PadicHodge.localGaloisComap j₀ k P₀ ∧ PadicHodge.Crys U (PadicHodge.localPullbackRep j₀ (PolarisedDeformation.c1 θ)) ∧
    (∀ γ, PadicHodge.HasHT U (PadicHodge.localPullbackRep j₀ (PolarisedDeformation.c1 θ)) γ {A γ}) ∧
    PadicHodge.IsWeilDeligneRepOf U (PadicHodge.localPullbackRep j₀ (PolarisedDeformation.c1 θ)) R 0 ∧ ∀ g ∈ U, ∀ f : ℕ, 0 < f → PadicHodge.Deg g 0 f → ‖ι (R g 0 0)‖ = 1
end SemistableCompatibility.T
end
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.SphericalLocalComponents
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]

theorem two_of (ι : Ql p ≃+* ℂ) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (h : 2 ≤ PerfectRingCohomology.deg p k v.P) :
    ∃ τ τ', τ ≠ τ' ∧ NonPolarizableAndCovers.OvT ι τ w ∧ NonPolarizableAndCovers.OvT ι τ' w := by
  have fin : (PerfectRingCohomology.Emb p k v.P).Finite := Set.finite_of_ncard_ne_zero (by unfold PerfectRingCohomology.deg at h; omega)
  obtain ⟨a, b, ha, hb, ne⟩ := (Set.one_lt_ncard_iff fin).1 (by unfold PerfectRingCohomology.deg at h; omega)
  have ov : ∀ τ ∈ PerfectRingCohomology.Emb p k v.P, NonPolarizableAndCovers.OvT ι (ι.toRingHom.comp τ) w := by
    rintro τ ⟨j, hj, e⟩ x
    have h1 : ι.symm ((ι.toRingHom.comp τ) (x : k)) = j ((x : k) : Qb) := by
      simp [e]
    rw [h1, v.ov, Ideal.mem_comap]
    exact hj _
  refine ⟨_, _, fun e => ne ?_, ov a ha, ov b hb⟩
  ext y
  have := congrArg (fun f : k →+* ℂ => ι.symm (f y)) e
  simpa using this

theorem goodF_and_bs_of_two_le_deg (ι : Ql p ≃+* ℂ) (hB : AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k)
    (hd : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∈ ovP k p → 2 ≤ PerfectRingCohomology.deg p k v.P) : NonPolarizableAndCovers.IsGoodField k p ι 2 ∧ IsLargeCMField k 2 := by
  obtain ⟨b1, b2, sp⟩ := AutomorphyLifting.U.baseField_conditions_and_split_over_ell (n := 1) hB
  obtain ⟨-, ovi, ex, sm, -, pm, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict k hB.fd
  obtain ⟨⟨E₀, iq, le, two⟩, rq⟩ := hB.fd.2
  refine ⟨⟨⟨E₀, ⟨iq, le, rq, two⟩, b2, sp⟩, b1, sp, fun w hw => ?_, fun w hw => ?_⟩, b1⟩
  · obtain ⟨P, hP⟩ := ex w
    obtain ⟨-, P', hP', hp', ns⟩ := hB.ell P hP.1 ((pm p w P hP).2 hw)
    obtain ⟨w₁, o₁⟩ : ∃ w₁, TameTaylorWilesSystems.Ov w₁ P' := ⟨_, (ovi _ P').2 ⟨hP', rfl⟩⟩
    exact ⟨w₁, (pm p w₁ P' o₁).1 hp', fun e => ns ((sm w w₁ P P' hP o₁).2 (.inl e)),
      fun e => ns ((sm w w₁ P P' hP o₁).2 (.inr e))⟩
  · obtain ⟨P, hP⟩ := ex w
    exact two_of ι ⟨P, hP.1, hP.2.symm⟩ (hd w _ hw)

theorem half_at (u : Pl k) (hu : cP u ≠ u) : ∃ W : UnitaryTraceComparison.Half k, u ∈ W.W := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Pl k)
  let g : Pl k → ℕ := fun w => if w = u then 0 else f w + 1
  have gi : Function.Injective g := by
    intro a b e
    by_cases ha : a = u <;> by_cases hb : b = u <;> simp only [g, ha, hb, if_true, if_false] at e
    · rw [ha, hb]
    · omega
    · omega
    · exact hf (by omega)
  have cc : ∀ w, conjPlace k (conjPlace k w) = w := AutomorphyLiftingStatement.cPl_cPl
  refine ⟨⟨{w | g w < g (conjPlace k w)}, fun w => ?_, fun w h h' => ?_⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq, cc]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (fun e => h (gi e).symm) with a | a
      · exact .inl a
      · exact .inr a
    · rintro (a | a) e <;> rw [e] at a <;> exact lt_irrefl _ a
  · simp only [Set.mem_ofPred_eq, cc] at h h'
    omega
  · show g u < g (conjPlace k u)
    have : conjPlace k u ≠ u := hu
    simp [g, this]

theorem mul_parallel_cocharacter_comm (u : Pl k) (g : GLv (Fin 2) u) : g * SymplecticTransfer.tμ 2 u (fun _ => 1) = SymplecticTransfer.tμ 2 u (fun _ => 1) * g := by
  ext i j
  simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem hk_iwahori_tmu_eq_action {u : Pl k} (ρ : Rp (GLv (Fin 2) u)) {y : ρ.Y} (hy : y ∈ fx ρ (AutomorphicRepresentationsGL.Iw u 2)) :
    hk ρ (AutomorphicRepresentationsGL.Iw u 2) (SymplecticTransfer.tμ 2 u (fun _ => 1)) y = ρ.π (SymplecticTransfer.tμ 2 u (fun _ => 1)) y := by
  set t := SymplecticTransfer.tμ 2 u (fun _ => 1)
  have e : UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw u 2) t = {((t : GLv (Fin 2) u) : GLv (Fin 2) u ⧸ AutomorphicRepresentationsGL.Iw u 2)} := by
    ext c
    simp only [UnitaryTraceComparison.dc, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mul_parallel_cocharacter_comm u x]
      exact QuotientGroup.mk_mul_of_mem t hx
    · rintro rfl
      exact ⟨1, one_mem _, by rw [one_mul]⟩
  unfold hk
  rw [e, finsum_mem_singleton]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (AutomorphicRepresentationsGL.Iw u 2) t
  rw [hh, map_mul, Module.End.mul_apply]
  congr 1
  exact (Representation.mem_invariants _ _).1 hy h

theorem uev_const_one (u : Pl k) (α : Fin 2 → ℂ) : NonPolarizableAndCovers.refinementEigenvalue u α (fun _ => 1) = α 0 * α 1 := by
  simp [NonPolarizableAndCovers.refinementEigenvalue, AutomorphicRepresentationsGL.rhoB, Fin.sum_univ_two, Fin.prod_univ_two]
  norm_num

theorem norm_of_unitz {V : Type} [AddCommGroup V] [Module ℂ V] {H : Type} [Group H] (π : Representation ℂ H V)
    (hU : LocalHarmonicAnalysis.IsUnitarizableSmooth π) (g : H) (z : V) (hz : z ≠ 0) (c : ℂ) (h : π g z = c • z) : ‖c‖ = 1 := by
  obtain ⟨ip, pos, -, inv⟩ := hU
  have e := inv g z z
  rw [h] at e
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at e
  have ne : ip z z ≠ 0 := fun h0 => by have := pos z hz; rw [h0] at this; simp at this
  have e2 : (starRingEnd ℂ) c * c = 1 := by
    have : ((starRingEnd ℂ) c * c) * ip z z = 1 * ip z z := by linear_combination e
    exact mul_right_cancel₀ ne this
  have e3 : ‖c‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self, e2]; simp
  have := norm_nonneg c
  nlinarith [sq_nonneg (‖c‖ - 1), sq_nonneg (‖c‖ + 1)]

theorem cen (I : SpectralInputs) {l : AlgebraicWeight₂ (A0 k 1)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y)
    (sph : IsSphericalAtInertPlaces D.q D.M Y) {u : Pl k} (hu : cP u ≠ u) {ρ : Rp (GLv (Fin 2) u)} {α : Fin 2 → ℂ}
    (hl : IsSplitLocalComponent D.q D.M Y u ρ) (he : NonPolarizableAndCovers.HasIwahoriEigenvector ρ α) : ‖α 0 * α 1‖ = 1 := by
  obtain ⟨W, hW⟩ := half_at u hu
  obtain ⟨ι', c, Ys, σ, g⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.gx I D W
  obtain ⟨i, hi⟩ := g.all Y irr sph
  obtain ⟨e, he'⟩ := (g.uniq Y irr u hu).2 ρ (σ i u) hl (hi u hW)
  have hU := ((g.irr i).2.2 u hW).2.2
  obtain ⟨-, y, hy0, hyf, hev⟩ := he
  have h1 := hev (fun _ => 1) (fun _ _ _ => le_rfl)
  rw [hk_iwahori_tmu_eq_action ρ hyf, uev_const_one] at h1
  refine norm_of_unitz _ hU (SymplecticTransfer.tμ 2 u (fun _ => 1)) (e y) (fun h0 => hy0 (e.map_eq_zero_iff.1 h0)) _ ?_
  rw [← he', h1, map_smul]

theorem fixes_of {u : Pl k} {ρ : Rp (GLv (Fin 2) u)} (hs : ρ.Sph) : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw u 2) := by
  obtain ⟨y, hy, hf⟩ := hs
  exact ⟨y, hy, fun g hg => hf g (Subgroup.closure_le _ |>.2 (fun x hx => hx.1) hg)⟩

theorem satake_card_eq_two_and_norm_prod_eq_one (I : SpectralInputs) (hIL : NonPolarizableAndCovers.IwahoriRefinements) {l : AlgebraicWeight₂ (A0 k 1)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y)
    (sph : IsSphericalAtInertPlaces D.q D.M Y) {u : Pl k} (hu : cP u ≠ u) {ρ : Rp (GLv (Fin 2) u)} (hl : IsSplitLocalComponent D.q D.M Y u ρ)
    (hs : ρ.Sph) : (AutomorphicTensorProduct.sat ρ).card = 2 ∧ ‖(AutomorphicTensorProduct.sat ρ).prod‖ = 1 := by
  obtain ⟨f1, -, f3⟩ := hIL k u 2 ρ (by norm_num) hl.1
  obtain ⟨α, hα⟩ := f1 (fixes_of hs)
  rw [(f3 α hα).2.1 hs]
  refine ⟨by simp, ?_⟩
  rw [← Finset.prod_eq_multiset_prod, Fin.prod_univ_two]
  exact cen I D irr sph hu hl hα
end SemistableCompatibility.SphericalLocalComponents
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.SemistableDeRhamOfLocal
variable {l : ℕ} [Fact l.Prime]

theorem deg_mono {K K' : Fld} (h : K ≤ K') (fd : FiniteDimensional ℚ K') (P : Ideal Zb) :
    PerfectRingCohomology.deg l K P ≤ PerfectRingCohomology.deg l K' P := by
  unfold PerfectRingCohomology.deg
  refine Set.ncard_le_ncard_of_injOn
    (fun τ => (PerfectRingCohomology.ext K P τ).comp (algebraMap K' Qb)) ?_ ?_ (PerfectRingCohomology.CrystallineLiftingDimension.finEmb fd)
  · intro τ hτ
    exact ⟨PerfectRingCohomology.ext K P τ, (PerfectRingCohomology.CrystallineLiftingDimension.ext_spec hτ).1, fun a => rfl⟩
  · intro τ hτ τ' hτ' e
    ext a
    have := congrArg (fun f : K' →+* Ql l => f (IntermediateField.inclusion h a)) e
    simp only [RingHom.comp_apply] at this
    rw [← (PerfectRingCohomology.CrystallineLiftingDimension.ext_spec hτ).2 a, ← (PerfectRingCohomology.CrystallineLiftingDimension.ext_spec hτ').2 a]
    exact this

theorem semistable_of_loc_eq {n : ℕ} {k k' : Fld} {P : Ideal Zb} {r : Rep n (Ol l)} (fd : FiniteDimensional ℚ k)
    (e : loc k' P = loc k P) (h : PadicHodge.sst n l k' P r) : PadicHodge.sst n l k P r := by
  obtain ⟨⟨-, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨fd, h1, h2, e ▸ h3⟩, fun j hj => ?_⟩
  have := h4 j hj
  simp only [PadicHodge.localGaloisComap, e] at this ⊢
  exact this

theorem dR_of_loc_eq {n : ℕ} {k k' : Fld} {P : Ideal Zb} {r : Rep n (Ol l)} {M : LocalLiftingRing.HodgeTateWeightFamily l}
    (fd : FiniteDimensional ℚ k) (e : loc k' P = loc k P) (h : PadicHodge.deRhamWithHodgeTateWeights n l k' P r M) : PadicHodge.deRhamWithHodgeTateWeights n l k P r M := by
  obtain ⟨⟨-, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨fd, h1, h2, e ▸ h3⟩, fun j hj => ?_⟩
  have := h4 j hj
  simp only [PadicHodge.localGaloisComap, e] at this ⊢
  exact this

theorem loc_eq {k k' : Fld} (h : k ≤ k') {P : Ideal Zb} (hle : loc k P ≤ Gal k') : loc k' P = loc k P := by
  apply le_antisymm
  · exact inf_le_inf_left _ (AutomorphicRepresentationsGL.gal_anti h)
  · exact le_inf (inf_le_left.trans le_rfl) hle

end SemistableCompatibility.SemistableDeRhamOfLocal
end
end
