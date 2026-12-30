import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviProjection
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentElements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviImageOfLevel
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AlgebraicLatticeStatements
section arith
open scoped Matrix
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open scoped Classical
abbrev TM [Rank] (r : ℕ) (a b : Fin r → ℕ) : Type := (i : Fin (r + r)) → Fin (Fin.append a b i) → Fin Rank.r
def leviTensorRep [Rank] {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {r : ℕ}
    (τ : Fin r → (F →+* ℂ)) (a b : Fin r → ℕ) (g : GLq F Rank.r) : Matrix (TM r a b) (TM r a b) (Ql p) :=
  tprod (Fin.append (fun i => g.val.map (fun x => ι.symm (τ i x)))
    (fun i => (g.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)) (Fin.append a b)
def LeviTensorLatticeFiltration : Prop := ∀ [Rank] (d B : ℕ), ∃ C : ℕ, ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) (S : Finset (Pl F)) (w : Pl F) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : (F →+* ℂ) → Fin Rank.r → ℤ) (j : ℤ) (R Ra : ℕ) (ΓM : Subgroup (GLq F Rank.r))
  (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM) (y : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k))
  (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dd : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (uI : Ol p)
  (r : ℕ) (τ : Fin r → (F →+* ℂ)) (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (prq : siegel F →* GLq F Rank.r),
  Fintype.card (AutomorphicRepresentationsGL.CP F) = d → w ∈ S → cP w ∈ S → cP w ≠ w → J w = unitaryLocalLevel iw w → J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) →
  IsSiegelProjection prq → (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) → Function.Surjective π →
  uI * (1 + (p : Ol p)) = 1 → (∀ τ i, |lam τ i| ≤ B) → (∀ τ, Antitone (lam τ)) → |j| ≤ B →
  (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) → (∀ γ, π (dd⁻¹ * γ * dd) = π γ) →
  (∀ γ i, y (dd⁻¹ * γ * dd) i = (if R - Ra ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ i) →
  (∃ x z : Fv F w, (∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0) ∧
    ∀ i, (∃ o : Ol p, e i x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e i z - 1 = (p : Ql p) ^ k * o) →
  (∃ m' : Pl F → ℕ, arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM) →
  Ra = Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card → w ∈ UnitaryTraceFormula.ovP F p → Ra ≤ R →
  Function.Injective τ → (∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ) → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) →
  (∀ σ i, 0 ≤ lam σ i + j) → (∀ i, a i = ∑ t, Int.toNat (lam (τ i) t + j)) →
  (∀ i, b i = ∑ t, Int.toNat (lam ((τ i).comp (IsCMField.complexConj F).toRingEquiv.toRingHom) t + j)) →
  ∃ (δM : ℕ) (Wu : unitaryCongruenceSubgroup S J →* Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p)) (WM : ΓM →* Matrix (Fin δM) (Fin δM) (Ol p))
    (ι₀ : Matrix (TensorPowerIndex r a b) (Fin δM) (Ol p)) (s : ℕ) (Fl : ℕ → Submodule (Ol p) (TensorPowerIndex r a b → Ok p k)) (ew : ℕ → Ol p) (d' : Ol p),
    (∀ γ : unitaryCongruenceSubgroup S J, (Wu γ).map (algebraMap (Ol p) (Ql p)) = tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))) ∧
    (∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), Wu ⟨γ.1, γ.2.1⟩ * ι₀ = ι₀ * WM (π γ)) ∧
    Function.Injective ((ι₀.map (algebraMap (Ol p) (Ok p k))).mulVecLin) ∧
    Fl 0 = LinearMap.range ((ι₀.map (algebraMap (Ol p) (Ok p k))).mulVecLin.restrictScalars (Ol p)) ∧ Fl s = ⊤ ∧ Monotone Fl ∧
    (∀ i (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)), ∀ v ∈ Fl i, (Wu ⟨γ.1, γ.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v ∈ Fl i) ∧
    (∀ i, ∀ v ∈ Fl (i + 1), (Wu ⟨dd.1, dd.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v - ew (i + 1) • v ∈ Fl i) ∧
    (∀ i (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)), π γ = 1 → ∀ v ∈ Fl (i + 1),
      (Wu ⟨γ.1, γ.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v - v ∈ Fl i) ∧
    (∀ v, (Wu ⟨dd.1, dd.2.1⟩) *ᵥ (ι₀ *ᵥ v) = ew 0 • (ι₀ *ᵥ v)) ∧
    d' * (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin Ra))), (ew 0 - ew i * uI ^ I.card)) = (p : Ol p) ^ C ∧
    (∀ s' : ℕ, ∃ m' : ℕ, ∀ γ : unitaryCongruenceSubgroup S J, (∀ u ∈ UnitaryTraceFormula.ovP F p, unitaryLocalComponent u (rationalToAdelicUnitary₂ F γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) m') →
      ∀ x x', ∃ o : Ol p, Wu γ x x' - (1 : Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p)) x x' = (p : Ol p) ^ s' * o) ∧
    ∃ eq : TM r a b ≃ Fin δM, ∀ γ : ΓM, (WM γ).map (algebraMap (Ol p) (Ql p)) = (leviTensorRep ι τ a b γ.1).reindex eq eq
def UnitEigenvalueLatticeFiltration : Prop := ∀ [Rank] (d B : ℕ), ∃ N : ℕ, ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) (S : Finset (Pl F)) (w : Pl F) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : (F →+* ℂ) → Fin Rank.r → ℤ) (j : ℤ) (R Ra : ℕ) (ΓM : Subgroup (GLq F Rank.r))
  (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM) (y : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k))
  (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dd : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (uI : Ol p)
  (r : ℕ) (τ : Fin r → (F →+* ℂ)) (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (prq : siegel F →* GLq F Rank.r),
  Fintype.card (AutomorphicRepresentationsGL.CP F) = d → w ∈ S → cP w ∈ S → cP w ≠ w → J w = unitaryLocalLevel iw w → J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) →
  IsSiegelProjection prq → (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) → Function.Surjective π →
  uI * (1 + (p : Ol p)) = 1 → (∀ τ i, |lam τ i| ≤ B) → (∀ τ, Antitone (lam τ)) → |j| ≤ B →
  (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) → (∀ γ, π (dd⁻¹ * γ * dd) = π γ) →
  (∀ γ i, y (dd⁻¹ * γ * dd) i = (if R - Ra ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ i) →
  (∃ x z : Fv F w, (∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0) ∧
    ∀ i, (∃ o : Ol p, e i x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e i z - 1 = (p : Ql p) ^ k * o) →
  (∃ m' : Pl F → ℕ, arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM) →
  Ra = Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card → w ∈ UnitaryTraceFormula.ovP F p → Ra ≤ R →
  Function.Injective τ → (∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ) → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) →
  (∀ σ i, 0 ≤ lam σ i + j) → (∀ i, a i = ∑ t, Int.toNat (lam (τ i) t + j)) →
  (∀ i, b i = ∑ t, Int.toNat (lam ((τ i).comp (IsCMField.complexConj F).toRingEquiv.toRingHom) t + j)) →
  ∃ (δM : ℕ) (Wu : unitaryCongruenceSubgroup S J →* Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p)) (WM : ΓM →* Matrix (Fin δM) (Fin δM) (Ol p))
    (ι₀ : Matrix (TensorPowerIndex r a b) (Fin δM) (Ol p)) (s : ℕ) (Fl : ℕ → Submodule (Ol p) (TensorPowerIndex r a b → Ok p k)) (ew0 : Ol p),
    s + Ra ≤ N ∧ IsUnit ew0 ∧
    (∀ γ : unitaryCongruenceSubgroup S J, (Wu γ).map (algebraMap (Ol p) (Ql p)) = tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))) ∧
    (∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), Wu ⟨γ.1, γ.2.1⟩ * ι₀ = ι₀ * WM (π γ)) ∧
    Function.Injective ((ι₀.map (algebraMap (Ol p) (Ok p k))).mulVecLin) ∧
    Fl 0 = LinearMap.range ((ι₀.map (algebraMap (Ol p) (Ok p k))).mulVecLin.restrictScalars (Ol p)) ∧ Fl s = ⊤ ∧ Monotone Fl ∧
    (∀ i (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)), ∀ v ∈ Fl i, (Wu ⟨γ.1, γ.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v ∈ Fl i) ∧
    (∀ i, ∀ v ∈ Fl (i + 1), (Wu ⟨dd.1, dd.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v - (ew0 * uI ^ (i + 1)) • v ∈ Fl i) ∧
    (∀ i (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)), π γ = 1 → ∀ v ∈ Fl (i + 1),
      (Wu ⟨γ.1, γ.2.1⟩).map (algebraMap (Ol p) (Ok p k)) *ᵥ v - v ∈ Fl i) ∧
    (∀ v, (Wu ⟨dd.1, dd.2.1⟩) *ᵥ (ι₀ *ᵥ v) = ew0 • (ι₀ *ᵥ v)) ∧
    (∀ s' : ℕ, ∃ m' : ℕ, ∀ γ : unitaryCongruenceSubgroup S J, (∀ u ∈ UnitaryTraceFormula.ovP F p, unitaryLocalComponent u (rationalToAdelicUnitary₂ F γ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) m') →
      ∀ x x', ∃ o : Ol p, Wu γ x x' - (1 : Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) (Ol p)) x x' = (p : Ol p) ^ s' * o) ∧
    ∃ eq : TM r a b ≃ Fin δM, ∀ γ : ΓM, (WM γ).map (algebraMap (Ol p) (Ql p)) = (leviTensorRep ι τ a b γ.1).reindex eq eq
def EigenvalueDifferenceProductBound : Prop := ∀ N : ℕ, ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (uI ew0 : Ol p) (s Ra : ℕ), uI * (1 + (p : Ol p)) = 1 →
  IsUnit ew0 → s + Ra ≤ N → ∃ d' : Ol p,
    d' * (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin Ra))), (ew0 - ew0 * uI ^ i * uI ^ I.card)) = (p : Ol p) ^ C
def LatticeSummandOfLeviTensor : Prop := ∀ [Rank] (d B : ℕ), ∃ c : ℕ, ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (S : Finset (Pl F)) (w : Pl F) (lam : (F →+* ℂ) → Fin Rank.r → ℤ) (j : ℤ)
  (ΓM : Subgroup (GLq F Rank.r)) (r : ℕ) (τ : Fin r → (F →+* ℂ)) (a b : Fin r → ℕ) (δM : ℕ)
  (WM : ΓM →* Matrix (Fin δM) (Fin δM) (Ol p)) (eq : TM r a b ≃ Fin δM),
  Fintype.card (AutomorphicRepresentationsGL.CP F) = d → w ∈ S → cP w ∈ S → cP w ≠ w →
  (∃ m' : Pl F → ℕ, arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u
      else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM) → (∀ τ i, |lam τ i| ≤ B) → (∀ τ, Antitone (lam τ)) → |j| ≤ B →
  Function.Injective τ → (∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ) →
  (∀ σ k, 0 ≤ lam σ k + j) → (∀ i, a i = ∑ k, Int.toNat (lam (τ i) k + j)) →
  (∀ i, b i = ∑ k, Int.toNat (lam ((τ i).comp (IsCMField.complexConj F).toRingEquiv.toRingHom) k + j)) →
  w ∈ UnitaryTraceFormula.ovP F p → (∀ γ : ΓM, (WM γ).map (algebraMap (Ol p) (Ql p)) = (leviTensorRep ι τ a b γ.1).reindex eq eq) →
  ∀ (dW : ℕ) (W : ΓM →* Matrix (Fin dW) (Fin dW) (Ol p)), IsLatticeOfWeight ι w (fun τ i => lam τ i + j) ΓM W →
    ∃ (P : Matrix (Fin dW) (Fin δM) (Ol p)) (I : Matrix (Fin δM) (Fin dW) (Ol p)),
      P * I = (p : Matrix (Fin dW) (Fin dW) (Ol p)) ^ c ∧ ∀ γ, WM γ * I = I * W γ ∧ P * WM γ = W γ * P
end arith
end AlgebraicLatticeStatements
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
namespace WeightedShifting.IwahoriLevelDatumStatements
def mixedCongruenceLevel {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (n : ℕ) (a : Pl F) (m : Pl F → ℕ) (w : Pl F) :
    Subgroup (GL (Fin n) (Fv F w)) :=
  if w = a ∨ w = cP a then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)
def IntMidW (n : ℕ) : Prop := ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ d B j : ℕ, B ≤ j → ∃ (N B' : ℕ), ∀ (iw : Prop) (F : Fld)
  [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (a : Pl F) (lam : (F →+* ℂ) → Fin n → ℤ),
  Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S →
  a ∈ UnitaryTraceFormula.ovP F p → 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ d → (∀ τ j, |lam τ j| ≤ B) →
  (∀ τ, Antitone (lam τ)) → ∀ m₀ : Pl F → ℕ, (∀ v, m₀ (cP v) = m₀ v) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → k * Module.finrank ℚ F ≤ m w) →
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ),
    Γ ≤ arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m) ∧ (Γ.subgroupOf (arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m))).Normal ∧ arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m') ≤ Γ ∧
    (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧
    ∀ (dW : ℕ) (W : Γ →* Matrix (Fin dW) (Fin dW) (Ol p)), IsLatticeOfWeight ι a lam Γ W →
    ∀ (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p A →
      ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S),
      (∀ i, IsSumOfRACSDCTwists ι iw (B' + j) a (x i).lam (2 * n)) ∧
      ∀ q, n ^ 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ q → q ≤ B → q < n ^ 2 * d →
        ∀ t ∈ ((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N).map (siegelSatake p n S (s * (j : ℤ))),
        ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
          (AutomorphicCohomology.coefficientModule A (wRep p k dW W) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q,
          t • y = 0
def IntHiW (n : ℕ) : Prop := ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (ι : Ql p ≃+* ℂ) (a : Pl F) (d k q : ℕ) (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (dW : ℕ) (W : Γ →* Matrix (Fin dW) (Fin dW) (Ol p))
  (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), 0 < n → Fintype.card (AutomorphicRepresentationsGL.CP F) = d → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) →
  UnitaryTraceFormula.ovP F p ⊆ S → a ∈ UnitaryTraceFormula.ovP F p → 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ d →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → k * Module.finrank ℚ F ≤ m w) →
  Γ ≤ arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m) → arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m') ≤ Γ → IsSphG p A → n ^ 2 * d ≤ q →
  ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    (AutomorphicCohomology.coefficientModule A (wRep p k dW W) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q, y = 0
def GeometricDatumIntermediateLevel (n : ℕ) : Prop := ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
  (ι : Ql p ≃+* ℂ) (a : Pl F) (d k : ℕ) (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)), 0 < n → 0 < k → Fintype.card (AutomorphicRepresentationsGL.CP F) = d →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → a ∈ UnitaryTraceFormula.ovP F p → 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ d →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → k * Module.finrank ℚ F ≤ m w) →
  Γ ≤ arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m) → arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m') ≤ Γ →
  IntegralDuality.HasGeo ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) (hyperspecialAwayLevel p n S).K (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily (n ^ 2 * d - 1)
def IntMidWOf : Prop := SiegDatW → WeightedTensorCoefficients → DecTens → InteriorDegreeShiftWeighted → AlphaInj → CupInjL → UnipotentCoefficientComparison → BocksteinFreeCoefficients → (∀ [IwahoriModel.Rank], AutomorphicCohomology.LiftCW) → IntegralDuality.SiegelStratumInteriorClassExtends →
  IntegralDuality.UnitarySiegelStratum₂ → ResSec → Cmp → GlobalSatakeSiegel → ActExU → SiegelProjectionExists → IntegralDuality.InteriorMapNaturality → IntegralDuality.InteriorCupNaturality → IntegralDuality.FinTop → IntegralDuality.Elem → ConjugationCohomologyEquiv →
  (∀ [IwahoriModel.Rank], AutomorphicCohomology.FSEx) → AutomorphicCohomology.TwChar → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → ∀ n, 0 < n → IntMidW n
end WeightedShifting.IwahoriLevelDatumStatements
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelIwahoriStatements
structure SiegelIwahoriHypotheses [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ) (S : Finset (Pl F))
    (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
    (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
    (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r) : Prop where
  kpos : 0 < k
  unr : UnitaryLift.Unr F
  spl : ∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S
  ovp : UnitaryTraceFormula.ovP F p ⊆ S
  wover : w ∈ UnitaryTraceFormula.ovP F p
  wzero : w₀ ∈ UnitaryTraceFormula.ovP F p
  ne1 : w₀ ≠ w
  ne2 : w₀ ≠ cP w
  isCuspidalType₂ : AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k (m w₀) (J w₀) lam X
  top : J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r))
  jw : J w = unitaryLocalLevel iw w
  level_conjPlace_eq_integral : J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r))
  level_eq_congruence : ∀ u ∈ S, u ≠ w₀ → u ≠ cP w₀ → u ≠ w → u ≠ cP w → J u = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u)
  deep : ∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w → k * Module.finrank ℚ F ≤ m u
  auxProperty : IsSiegelProjection pr
  isSiegelProjection_rational : IsSiegelProjection prq
  exponent_conj_le : m (cP w₀) ≤ m w₀
def SiegelTwoStepQuotient : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  ∀ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM), (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) →
  Function.Surjective π → ΓM ≤ arithmeticGroupOfLevel Rank.r S (fun u => if u = w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else if u = cP w then leviConjugateLevel iw Rank.r u
      else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)) →
  ∃ (R' Ra : ℕ) (hR : 0 < R') (Q' : Type) (_ : Group Q') (π₁ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* Q') (π₂ : Q' →* ΓM) (σ : ΓM →* Q')
    (y' : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R' → ZMod (p ^ k)) (ya : Q' → Fin Ra → ZMod (p ^ k))
    (A : ΓM →* Matrix (Fin Ra) (Fin Ra) (ZMod (p ^ k))) (d : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (φ : Q' →* Q'),
    R' + Ra = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ Ra = Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card ∧
    (∀ γ, π₂ (π₁ γ) = π γ) ∧ Function.Surjective π₁ ∧ (∀ x, π₂ (σ x) = x) ∧
    (∀ g h, y' (g * h) = y' g + y' h) ∧ HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) π₁.ker y' ∧
    (∀ γ, ∃ h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀, y' γ ⟨0, hR⟩ = Multiplicative.toAdd (lam ⟨_, h⟩)) ∧
    (∀ g h, ya (g * h) = ya g + (A (π₂ g)).mulVec (ya h)) ∧ HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) π₂.ker ya ∧
    HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (SiegelDataStatements.siegelUnipotentKernel S J prq) (fun γ => Fin.append (y' γ) (ya (π₁ γ))) ∧
    (∀ γ, π₁ (d⁻¹ * γ * d) = φ (π₁ γ)) ∧ (∀ x, π₂ (φ x) = π₂ x) ∧
    (∀ x i, ya (φ x) i = ((1 + p : ZMod (p ^ k)))⁻¹ * ya x i)
def SiegelLeviQuotientBetween : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  ∃ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM),
    (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) ∧ Function.Surjective π ∧
    ΓM ≤ arithmeticGroupOfLevel Rank.r S (fun u => if u = w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else if u = cP w then leviConjugateLevel iw Rank.r u
      else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)) ∧ ∃ m' : Pl F → ℕ, arithmeticGroupOfLevel Rank.r S (fun u => if u = w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else if u = cP w then leviConjugateLevel iw Rank.r u
      else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM
def SiegelUnipotentPowerMemConjugate : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  ∀ g : UUa F, g ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) → ∀ γ ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, ∃ e : ℕ, e.Coprime p ∧
    g⁻¹ * rationalToAdelicUnitary₂ F (γ ^ e).1 * g ∈ (hyperspecialUnitaryLevel p S).K
def SiegelUnipotentStrongApproximation : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  ∀ g : UUa F, g ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) → ∀ (x : UUa F) (hx : x ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), pr ⟨x, hx⟩ = 1 →
    ∃ γ ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, g⁻¹ * ((rationalToAdelicUnitary₂ F γ.1)⁻¹ * x) * g ∈ (hyperspecialUnitaryLevel p S).K
end SiegelIwahoriStatements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelLeviQuotientStatements
open SiegelIwahoriStatements
def SiegelLeviQuotientNormal : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  ∃ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM),
    (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) ∧ Function.Surjective π ∧
    ΓM ≤ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)) ∧
    (∀ g ∈ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)),
      ∀ γ ∈ ΓM, g * γ * g⁻¹ ∈ ΓM) ∧
    ∃ m' : Pl F → ℕ, (∀ u, m u ≤ m' u) ∧ (∀ u, u ≠ w₀ → u ≠ cP w₀ → m' u = m u) ∧
      arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM
def SiegelCrossedHomomorphism : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ)
  (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r), SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq →
  (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  ∀ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM), (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) →
  Function.Surjective π →
  ΓM ≤ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)) →
  ∃ (R Ra : ℕ) (hR : Ra < R) (y : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → Fin R → ZMod (p ^ k))
    (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (d : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)),
    R = Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ Ra = Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card ∧
    (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) ∧
    (∀ x i j, (i.val < R - Ra ∨ j.val < R - Ra) → A x i j = if i = j then 1 else 0) ∧
    (∀ γ, ∃ h : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ.1) ∈ J w₀, y γ ⟨0, by omega⟩ = Multiplicative.toAdd (lam ⟨_, h⟩)) ∧
    HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (SiegelDataStatements.siegelUnipotentKernel S J prq) y ∧
    (∀ γ, π (d⁻¹ * γ * d) = π γ) ∧
    (∀ γ i, y (d⁻¹ * γ * d) i = (if R - Ra ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ i) ∧
    (∃ x z : Fv F w, (∀ i j, (unitaryLocalComponent w (rationalToAdelicUnitary₂ F d.1)).val i j = if i = j then (if i.val < Rank.r then x else z) else 0) ∧
      ∀ e : Fv F w →+* Ql p, Continuous e → (∃ o : Ol p, e x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e z - 1 = (p : Ql p) ^ k * o)
end SiegelLeviQuotientStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PrimeUnitDivisibility
open AutomorphyLiftingStatement hiding Pl

theorem p_nonunit (p : ℕ) [Fact p.Prime] : ¬ IsUnit ((p : ℕ) : Ol p) := by
  rintro ⟨u, hu⟩
  have h1 : ((u⁻¹ : (Ol p)ˣ) : Ol p) * (p : Ol p) = 1 := by rw [← hu]; simp
  have h2 : ((((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) * (p : Ql p) = 1 := by
    have := congrArg (fun x : Ol p => (x : Ql p)) h1; simpa using this
  have h3 := congrArg Valued.v h2
  rw [map_mul, map_one, PadicAlgCl.valuation_p] at h3
  have h4 : Valued.v ((((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) ≤ 1 := (((u⁻¹ : (Ol p)ˣ) : Ol p)).2
  have hp : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h5 : Valued.v ((((u⁻¹ : (Ol p)ˣ) : Ol p) : Ql p)) * (1 / (p : NNReal)) < 1 := by
    calc _ ≤ 1 * (1 / (p : NNReal)) := by gcongr
      _ < 1 := by rw [one_mul, one_div]; exact inv_lt_one_of_one_lt₀ hp
  exact absurd h3 (ne_of_lt h5)

theorem nat_unit (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : ¬ p ∣ m) : IsUnit ((m : ℕ) : Ol p) := by
  have hc : Nat.Coprime m p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hm))
  have hi : IsCoprime (m : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  obtain ⟨x, y, hxy⟩ := hi.map (Int.castRingHom (Ol p))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hxy ▸ isUnit_one) with h | h
  · exact isUnit_of_mul_isUnit_right h
  · exact absurd (isUnit_of_mul_isUnit_right h) (p_nonunit p)

theorem pow_sub_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ((1 + (p : Ol p)) ^ n - 1) ∣ (p : Ol p) ^ (2 * n) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : 1 < (1 + p) ^ n := Nat.one_lt_pow (by omega) (by omega)
  have hM : (1 + p) ^ n - 1 ≠ 0 := by omega
  obtain ⟨e, m, hm, hM'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM p (Fact.out : p.Prime).ne_one
  have hle : p ^ e ≤ (1 + p) ^ n - 1 := by
    rw [hM']; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
  have hlt : (1 + p) ^ n - 1 < p ^ (2 * n) := by
    have : 1 + p ≤ p ^ 2 := by nlinarith
    calc (1 + p) ^ n - 1 < (1 + p) ^ n := by omega
      _ ≤ (p ^ 2) ^ n := Nat.pow_le_pow_left this n
      _ = p ^ (2 * n) := by rw [← pow_mul]
  have he : e ≤ 2 * n := by
    have := lt_of_le_of_lt hle hlt
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega)).mp this)
  have hcast : ((1 + (p : Ol p)) ^ n - 1) = (((1 + p) ^ n - 1 : ℕ) : Ol p) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast, hM']; push_cast
  rw [show 2 * n = e + (2 * n - e) by omega, pow_add]
  exact mul_dvd_mul_left _ ((nat_unit p m hm).dvd)

theorem factor_dvd (p : ℕ) [Fact p.Prime] (uI ew0 : Ol p) (huI : uI * (1 + (p : Ol p)) = 1) (hu : IsUnit ew0)
    (n : ℕ) (hn : 1 ≤ n) : (ew0 - ew0 * uI ^ n) ∣ (p : Ol p) ^ (2 * n) := by
  have hfac : ew0 - ew0 * uI ^ n = (ew0 * uI ^ n) * ((1 + (p : Ol p)) ^ n - 1) := by
    have : uI ^ n * (1 + (p : Ol p)) ^ n = 1 := by rw [← mul_pow, huI, one_pow]
    linear_combination (-ew0) * this
  have hv : IsUnit uI := ⟨⟨uI, 1 + (p : Ol p), huI, by rw [mul_comm]; exact huI⟩, rfl⟩
  rw [hfac]
  exact (hu.mul (hv.pow n)).mul_left_dvd.mpr (pow_sub_dvd p n hn)

theorem eigenvalueDifferenceProductBound_holds : AlgebraicLatticeStatements.EigenvalueDifferenceProductBound := by
  intro N
  refine ⟨2 * N * (N * 2 ^ N), ?_⟩
  intro p _ uI ew0 s Ra huI hu hsN
  have hall : ∀ i ∈ Finset.Icc 1 s, ∀ I ∈ (Finset.univ : Finset (Finset (Fin Ra))),
      (ew0 - ew0 * uI ^ i * uI ^ I.card) ∣ (p : Ol p) ^ (2 * N) := by
    intro i hi I _
    rw [Finset.mem_Icc] at hi
    have hI : I.card ≤ Ra := by simpa using I.card_le_univ
    rw [mul_assoc, ← pow_add]
    exact (factor_dvd p uI ew0 huI hu (i + I.card) (by omega)).trans (pow_dvd_pow _ (by omega))
  have hprod := Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => Finset.prod_dvd_prod_of_dvd _ _ (hall i hi))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.card_Icc,
    Nat.add_sub_cancel] at hprod
  rw [← pow_mul, ← pow_mul] at hprod
  have hle : 2 * N * (2 ^ Ra * s) ≤ 2 * N * (N * 2 ^ N) := by
    have h1 : 2 ^ Ra ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : s ≤ N := by omega
    calc 2 * N * (2 ^ Ra * s) ≤ 2 * N * (2 ^ N * N) := by gcongr
      _ = 2 * N * (N * 2 ^ N) := by ring
  obtain ⟨c, hc⟩ := hprod.trans (pow_dvd_pow (p : Ol p) hle)
  exact ⟨c, by rw [hc, mul_comm]⟩

end PrimeUnitDivisibility
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace IwahoriBlockCriteria
open CongruenceEntryComparison
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem mem_integralGL_iff_mem_km_zero {w : Pl F} {N : ℕ} (x : GL (Fin N) (Fv F w)) : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ↔ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 0 := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero]
theorem mem_iwahori_iff_integral_and_norm_lt_one {w : Pl F} {N : ℕ} (g : GL (Fin N) (Fv F w)) :
    g ∈ AutomorphicRepresentationsGL.Iw w N ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1 := SimpleTraceFormula.Iw.mem_I
theorem blockIndex_inl_coe (i : Fin Rank.r) : ((IwahoriModel.VH.ix4 (.inl i) : Fin (2 * Rank.r)) : ℕ) = i := by
  simp [IwahoriModel.VH.ix4]
theorem blockIndex_inr_coe (i : Fin Rank.r) : ((IwahoriModel.VH.ix4 (.inr i) : Fin (2 * Rank.r)) : ℕ) = Rank.r + (Rank.r - (i + 1)) := by
  simp [IwahoriModel.VH.ix4, Fin.val_rev]; omega
theorem siegelProjection_mem_iwahori (w : Pl F) (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (δ : UUq F) (hδ : δ ∈ siegel F)
    (h : unitaryLocalComponent w (rationalToAdelicUnitary₂ F δ) ∈ AutomorphicRepresentationsGL.Iw w (2 * Rank.r)) :
    localComponentGL w (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ AutomorphicRepresentationsGL.Iw w Rank.r ∧
      localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ AutomorphicRepresentationsGL.Iw (cP w) Rank.r := by
  have h' : unitaryLocalComponent w (rationalToAdelicUnitary₂ F δ⁻¹) ∈ AutomorphicRepresentationsGL.Iw w (2 * Rank.r) := by rw [map_inv, map_inv]; exact inv_mem h
  rw [mem_iwahori_iff_integral_and_norm_lt_one] at h h'
  have hk := blk w prq hp δ hδ ((mem_integralGL_iff_mem_km_zero _).1 h.1)
  have e1 : ∀ i j, (prq ⟨δ, hδ⟩).val i j = UnitaryLift.mat δ (.inl i) (.inl j) := hp _
  refine ⟨(mem_iwahori_iff_integral_and_norm_lt_one _).2 ⟨(mem_integralGL_iff_mem_km_zero _).2 hk.1, fun i j hij => ?_⟩, (mem_iwahori_iff_integral_and_norm_lt_one _).2 ⟨(mem_integralGL_iff_mem_km_zero _).2 hk.2, fun i j hij => ?_⟩⟩
  · rw [ent_gl, e1, ← unitary_component_rational_entry]
    exact h.2 _ _ (by rw [Fin.lt_def, blockIndex_inl_coe, blockIndex_inl_coe]; exact hij)
  · rw [ent_gl, ← nrm_star, e1, ← matrix_inv_inr_inr_eq_star, ← unitary_component_rational_entry]
    have := i.isLt; have := j.isLt; rw [Fin.lt_def] at hij
    exact h'.2 _ _ (by rw [Fin.lt_def, blockIndex_inr_coe, blockIndex_inr_coe]; omega)
theorem leviEmbedding_mem_of_mem_iwahori (w : Pl F) (g : GLq F Rank.r) (h1 : localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ AutomorphicRepresentationsGL.Iw w Rank.r)
    (h2 : localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r g) ∈ AutomorphicRepresentationsGL.Iw (cP w) Rank.r) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F (UnitaryLift.mH (n := Rank.r) g)) ∈ AutomorphicRepresentationsGL.Iw w (2 * Rank.r) := by
  have h2' : localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r g⁻¹) ∈ AutomorphicRepresentationsGL.Iw (cP w) Rank.r := by rw [map_inv, map_inv]; exact inv_mem h2
  rw [mem_iwahori_iff_integral_and_norm_lt_one] at h1 h2 h2'
  refine (mem_iwahori_iff_integral_and_norm_lt_one _).2 ⟨(mem_integralGL_iff_mem_km_zero _).2 (leviEmbedding_mem_principalCongruence w g ((mem_integralGL_iff_mem_km_zero _).1 h1.1) ((mem_integralGL_iff_mem_km_zero _).1 h2.1) le_rfl le_rfl), fun a b hab => ?_⟩
  obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective a
  obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective b
  rw [unitary_component_rational_entry, matrix_leviEmbedding]
  rw [Fin.lt_def] at hab
  rcases a with i | i <;> rcases b with j | j
  · have := h1.2 i j (by rw [Fin.lt_def]; rw [blockIndex_inl_coe, blockIndex_inl_coe] at hab; exact hab)
    rw [ent_gl] at this; simpa using this
  · rw [blockIndex_inl_coe, blockIndex_inr_coe] at hab; have := i.isLt; omega
  · simp
  · have hi := i.isLt; have hj := j.isLt
    rw [blockIndex_inr_coe, blockIndex_inr_coe] at hab
    have := h2'.2 j i (by rw [Fin.lt_def]; omega)
    rw [ent_gl, ← nrm_star] at this
    simpa [conjTranspose_apply] using this
end IwahoriBlockCriteria
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelLeviLevelStatement
def SiegelLeviQuotientLevel : Prop := ∀ [Rank] (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (k : ℕ) (S : Finset (Pl F)) (w w₀ : Pl F) (m : Pl F → ℕ) (J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u)))
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀)))
  (pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (prq : siegel F →* GLq F Rank.r),
  0 < k → UnitaryLift.Unr F → (∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → w ∈ UnitaryTraceFormula.ovP F p → w₀ ∈ UnitaryTraceFormula.ovP F p →
  w₀ ≠ w → w₀ ≠ cP w → AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k (m w₀) (J w₀) lam X → (∀ u, m (cP u) = m u ∨ u = w₀ ∨ cP u = w₀) →
  J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) → m (cP w₀) ≤ m w₀ → J w = unitaryLocalLevel iw w → J (cP w) = SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)) →
  (∀ u ∈ S, u ≠ w₀ → u ≠ cP w₀ → u ≠ w → u ≠ cP w → J u = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u)) →
  (∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w → k * Module.finrank ℚ F ≤ m u) → IsSiegelProjection pr → IsSiegelProjection prq →
  ∀ (ΓM : Subgroup (GLq F Rank.r)) (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM), (∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) →
    Function.Surjective π →
    ΓM ≤ arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m u)) ∧
    ∃ m' : Pl F → ℕ, arithmeticGroupOfLevel Rank.r S (fun u => if u = w ∨ u = cP w then iwahoriOrHyperspecialLevel₂ iw Rank.r u else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (m' u)) ≤ ΓM
end SiegelLeviLevelStatement
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LeviBlockLevel
open CongruenceEntryComparison IwahoriBlockCriteria
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem blk_lev (iw : Prop) (w : Pl F) (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (δ : UUq F) (hδ : δ ∈ siegel F)
    (h : unitaryLocalComponent w (rationalToAdelicUnitary₂ F δ) ∈ unitaryLocalLevel iw w) :
    localComponentGL w (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r w ∧
      localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r (cP w) := by
  by_cases hiw : iw
  · simp only [unitaryLocalLevel, iwahoriOrHyperspecialLevel₂, if_pos hiw] at h ⊢; exact siegelProjection_mem_iwahori w prq hp δ hδ h
  · simp only [unitaryLocalLevel, iwahoriOrHyperspecialLevel₂, if_neg hiw] at h ⊢
    have := blk w prq hp δ hδ ((mem_integralGL_iff_mem_km_zero _).1 h)
    exact ⟨(mem_integralGL_iff_mem_km_zero _).2 this.1, (mem_integralGL_iff_mem_km_zero _).2 this.2⟩
theorem mem_level_zero_of_mem_iwahoriOrHyperspecial {iw : Prop} {n : ℕ} {w : Pl F} {x : GL (Fin n) (Fv F w)} (h : x ∈ iwahoriOrHyperspecialLevel₂ iw n w) : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n 0 := by
  by_cases hiw : iw
  · simp only [iwahoriOrHyperspecialLevel₂, if_pos hiw] at h; exact (mem_integralGL_iff_mem_km_zero _).1 ((mem_iwahori_iff_integral_and_norm_lt_one _).1 h).1
  · simp only [iwahoriOrHyperspecialLevel₂, if_neg hiw] at h; exact (mem_integralGL_iff_mem_km_zero _).1 h
theorem diag_lev (iw : Prop) (w : Pl F) (g : GLq F Rank.r) (h1 : localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r w)
    (h2 : localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r g) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r (cP w)) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F (UnitaryLift.mH (n := Rank.r) g)) ∈ unitaryLocalLevel iw w := by
  by_cases hiw : iw
  · simp only [unitaryLocalLevel, iwahoriOrHyperspecialLevel₂, if_pos hiw] at h1 h2 ⊢; exact leviEmbedding_mem_of_mem_iwahori w g h1 h2
  · simp only [unitaryLocalLevel]; rw [if_neg hiw]
    exact (mem_integralGL_iff_mem_km_zero _).2 (leviEmbedding_mem_principalCongruence w g (mem_level_zero_of_mem_iwahoriOrHyperspecial h1) (mem_level_zero_of_mem_iwahoriOrHyperspecial h2) le_rfl le_rfl)
theorem mem_rationalCongruenceSubgroup_iff {n : ℕ} {S : Finset (Pl F)} {L : ∀ u : Pl F, Subgroup (GL (Fin n) (Fv F u))} {g : GLq F n} :
    g ∈ arithmeticGroupOfLevel n S L ↔ ∀ u ∈ S, localComponentGL u (rationalToAdelicGL₅ F n g) ∈ L u := by
  simp [arithmeticGroupOfLevel, Subgroup.mem_iInf]
end LeviBlockLevel
open CongruenceEntryComparison IwahoriBlockCriteria LeviBlockLevel
theorem siegelLeviQuotientLevel_holds : SiegelLeviLevelStatement.SiegelLeviQuotientLevel := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq kpos unr spl ovp wover wzero ne1 ne2 isCuspidalType₂ mcp top exponent_conj_le jw level_conjPlace_eq_integral level_eq_congruence deep
    auxProperty hp ΓM π hπ hs
  have w0S : w₀ ∈ S := ovp wzero
  have wS : w ∈ S := ovp wover
  have hc : cP w₀ ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl w₀ p).2 wzero
  have c1 : cP w₀ ≠ w := fun e => ne2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
  have c2 : cP w₀ ≠ cP w := fun e => ne1 (by have := congrArg cP e; rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this)
  have fr : 0 < Module.finrank ℚ F := Module.finrank_pos
  have m0 : 1 ≤ m w₀ := Nat.succ_le_of_lt ((Nat.mul_pos kpos fr).trans_le (deep _ wzero ne1 ne2))
  have m1 : 1 ≤ m (cP w₀) := Nat.succ_le_of_lt ((Nat.mul_pos kpos fr).trans_le (deep _ hc c1 c2))
  constructor
  · intro g hg
    obtain ⟨γ, hγ⟩ := hs ⟨g, hg⟩
    have eg : g = prq ⟨γ.1, γ.2.2⟩ := by rw [← hπ, hγ]
    rw [eg, mem_rationalCongruenceSubgroup_iff]
    intro u hu
    have hγu := (mem_unitaryLevelSubgroup_iff.1 γ.2.1) u hu
    by_cases ew : u = w ∨ u = cP w
    · rw [if_pos ew]
      have hw := (mem_unitaryLevelSubgroup_iff.1 γ.2.1) w wS
      rw [jw] at hw
      have hb := blk_lev iw w prq hp γ.1 γ.2.2 hw
      rcases ew with rfl | rfl
      · exact hb.1
      · exact hb.2
    · rw [if_neg ew]
      obtain ⟨ew1, ew2⟩ := not_or.1 ew
      by_cases e0 : u = w₀
      · rw [e0] at hγu ⊢; exact (blk w₀ prq hp γ.1 γ.2.2 (isCuspidalType₂.le hγu)).1
      by_cases e1 : u = cP w₀
      · rw [e1]
        have h0 := (mem_unitaryLevelSubgroup_iff.1 γ.2.1) w₀ w0S
        exact lvl (blk w₀ prq hp γ.1 γ.2.2 (isCuspidalType₂.le h0)).2 exponent_conj_le
      · rw [level_eq_congruence u hu e0 e1 ew1 ew2] at hγu; exact (blk u prq hp γ.1 γ.2.2 hγu).1
  · obtain ⟨r₁, hr₁⟩ := isCuspidalType₂.deep
    refine ⟨fun _ => r₁ + ∑ u ∈ S, m u, fun g hg => ?_⟩
    have hgS := mem_rationalCongruenceSubgroup_iff.1 hg
    have hmS : ∀ u ∈ S, m u ≤ r₁ + ∑ u ∈ S, m u := fun u hu =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu).trans (Nat.le_add_left _ _)
    have gw : localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r w := by
      have := hgS w wS; dsimp only at this; rwa [if_pos (Or.inl rfl)] at this
    have gcw : localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r g) ∈ iwahoriOrHyperspecialLevel₂ iw Rank.r (cP w) := by
      have := hgS _ (spl w wS).2; dsimp only at this; rwa [if_pos (Or.inr rfl)] at this
    have hK : ∀ u ∈ S, u ≠ w → u ≠ cP w → localComponentGL u (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (r₁ + ∑ u ∈ S, m u) :=
      fun u hu a b => by have := hgS u hu; dsimp only at this; rwa [if_neg (not_or.2 ⟨a, b⟩)] at this
    have hd : UnitaryLift.mH (n := Rank.r) g ∈ unitaryCongruenceSubgroup S J ⊓ siegel F := by
      refine ⟨mem_unitaryLevelSubgroup_iff.2 fun u hu => ?_, leviEmbedding_mem_siegel g⟩
      have hcu := (spl u hu).2
      by_cases ew : u = w
      · rw [ew, jw]; exact diag_lev iw w g gw gcw
      by_cases ecw : u = cP w
      · rw [ecw, level_conjPlace_eq_integral]
        exact mem_integralGLSubgroup_of_mem_level (leviEmbedding_mem_principalCongruence (cP w) g (mem_level_zero_of_mem_iwahoriOrHyperspecial gcw) (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact mem_level_zero_of_mem_iwahoriOrHyperspecial gw) le_rfl le_rfl)
      have ecu1 : cP u ≠ w := fun e => ecw (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
      have ecu2 : cP u ≠ cP w := fun e => ew (by have := congrArg cP e; rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this)
      have hk := leviEmbedding_mem_principalCongruence u g (hK u hu ew ecw) (hK _ hcu ecu1 ecu2) le_rfl le_rfl
      by_cases e0 : u = w₀
      · rw [e0] at hk ⊢; exact (hr₁ _ (lvl hk (Nat.le_add_right _ _))).fst
      by_cases e1 : u = cP w₀
      · rw [e1] at hk ⊢; rw [top]; exact mem_integralGLSubgroup_of_mem_level hk
      · rw [level_eq_congruence u hu e0 e1 ew ecw]; exact lvl hk (hmS u hu)
    have e : (π ⟨_, hd⟩).1 = g := (hπ _).trans (siegelProjection_leviEmbedding prq hp g)
    rw [← e]; exact (π _).2
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GeneralLinearProductLevel
open AutomorphicCohomology.CongruenceLevelIdempotent AutomorphicCohomology.SphericalLevelStatements WeightedShifting.LocalHeckeOperators
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
def levelHyperspecialOutside (n : ℕ) (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (w : Pl F) :
    Subgroup (GL (Fin n) (Fv F w)) :=
  if w ∈ S then J w else SymplecticTransfer.IntegralGLSubgroup w (Fin n)
theorem isLevG (S : Finset (Pl F)) {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))}
    (hJ : ∀ w ∈ S, IsOpen (J w : Set (GL (Fin n) (Fv F w))) ∧ J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : IsLev (levelHyperspecialOutside n S J) := by
  refine ⟨fun w => ?_, S.finite_toSet.subset fun w hw => by_contra fun h => hw (if_neg h)⟩
  unfold levelHyperspecialOutside
  split_ifs with h
  · exact hJ w h
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
theorem isLevel_prodGL_localLevel (S : Finset (Pl F)) {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))}
    (hJ : ∀ w ∈ S, IsOpen (J w : Set (GL (Fin n) (Fv F w))) ∧ J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : IntegralDuality.IsGeneralLinearLevel (prodGL (levelHyperspecialOutside n S J)) :=
  ⟨fun g hg => mem_prod.2 fun w => ((isLevG S hJ).1 w).2 (mem_prod.1 hg w), _, isLevG S hJ, le_rfl⟩
theorem sPart_prodGL_levG {S : Finset (Pl F)} (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (Λ : Type) [CommRing Λ]
    {e : GLa F n →* GLa F n}
    (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (hidem : ∀ g, e (e g) = e g)
    (hcomm : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (prodGL (levelHyperspecialOutside n S J)) (sphericalLevelOverRing Λ n S).K (arithmeticGroupOfLevel n S J) e := by
  refine ⟨hidem, hcomm, ?_, ?_, ?_⟩
  · intro k hk
    refine mem_prod.2 fun w => ?_
    rw [he]; split_ifs
    · exact mem_prod.1 hk w
    · exact one_mem _
  · intro g
    show g ∈ prodGL _ ↔ _
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, he, levelHyperspecialOutside]
    split_ifs with hw
    · simp
    · simp
  · intro γ
    rw [mem_prod]
    simp only [arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro hγ w
      rw [he]; split_ifs with hw
      · rw [levelHyperspecialOutside, if_pos hw]; exact hγ w hw
      · exact one_mem _
    · intro hγ w hw
      have := hγ w
      rwa [he, if_pos hw, levelHyperspecialOutside, if_pos hw] at this
end GeneralLinearProductLevel
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriLevelNeat
open AutomorphicCohomology.CongruenceLevelIdempotent WeightedShifting.LocalHeckeOperators WeightedShifting.ConjugatePlacePrimeNorm WeightedShifting.GeneralLinearProductLevel WeightedShifting.IwahoriLevelDatumStatements
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
theorem neat_prodGL_localLevel (hC : IntegralDuality.CongruenceTorsionFree) {p : ℕ} (hp : p.Prime) {S : Finset (Pl F)} {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))}
    {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F p) (hwS : w ∈ S) (hc : cP w ≠ w) {M : ℕ} (hJ : J w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n M)
    (hM : Module.finrank ℚ F ≤ M) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL (levelHyperspecialOutside n S J)) := by
  intro g γ h hf
  have h1 := mem_prod.1 h w
  rw [levelHyperspecialOutside, if_pos hwS, hJ] at h1
  have h2 := ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 _).1 h1).2
  have q1 : 1 ≤ SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  have h3 := hC F (Fin n) w p _ hp hw (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
    rw [norm_pow]
    exact le_trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q1) hM) (norm_p2 w hp hw hc))))
    ((localComponentGL w).isOfFinOrder (by
      have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicGL₅ F n).isOfFinOrder hf)
      simpa using this))
  have h4 : localComponentGL w (rationalToAdelicGL₅ F n γ) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
    exact mul_eq_right.1 h3.symm
  refine Units.ext (Matrix.ext fun i j => (algebraMap F (Fv F w)).injective ?_)
  have := congrArg (fun x : GL (Fin n) (Fv F w) => x.val i j) h4
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp [Matrix.one_apply]
theorem isOpen_levW_and_le_integralGL (iw : Prop) (a : Pl F) (m : Pl F → ℕ) (w : Pl F) :
    IsOpen (mixedCongruenceLevel iw n a m w : Set (GL (Fin n) (Fv F w))) ∧ mixedCongruenceLevel iw n a m w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold mixedCongruenceLevel iwahoriOrHyperspecialLevel₂
  split_ifs
  · exact ⟨UnitaryCusps.IwahoriOpenLevel.isOpen_iwahori₅ w n, UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ w n⟩
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
  · exact ⟨((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).1, fun g hg => ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 g).1 hg).1⟩
theorem mixedCongruenceLevel_anti (iw : Prop) (a : Pl F) {m M : Pl F → ℕ} (h : m ≤ M) (w : Pl F) :
    mixedCongruenceLevel iw n a M w ≤ mixedCongruenceLevel iw n a m w := by
  unfold mixedCongruenceLevel
  split_ifs
  · exact le_rfl
  · exact WeightedShifting.CongruenceLevelNeat.principalCongruence_antitone₅ w (h w)
theorem mixedCongruenceLevel_conj_mem (iw : Prop) (a : Pl F) (m M : Pl F → ℕ) (w : Pl F) {x y : GL (Fin n) (Fv F w)}
    (hx : x ∈ mixedCongruenceLevel iw n a m w) (hy : y ∈ mixedCongruenceLevel iw n a M w) : x * y * x⁻¹ ∈ mixedCongruenceLevel iw n a M w := by
  unfold mixedCongruenceLevel at hx hy ⊢
  split_ifs at hx hy ⊢
  · exact mul_mem (mul_mem hx hy) (inv_mem hx)
  · exact ((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.2 _ ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 _).1 hx).1 _ hy
end IwahoriLevelNeat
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
namespace WeightedShifting.IwahoriInteriorHighDegree
open CategoryTheory
theorem cardPos (F : Fld) [NumberField F] [IsCMField F] : 0 < Fintype.card (AutomorphicRepresentationsGL.CP F) := by
  have : IsTotallyComplex F := IsCMField.to_isTotallyComplex
  have v : InfinitePlace F := Classical.arbitrary _
  exact Fintype.card_pos_iff.mpr ⟨⟨v, IsTotallyComplex.isComplex v⟩⟩
theorem kZeroW (n : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F))
    (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (dW : ℕ) (W : Γ →* Matrix (Fin dW) (Fin dW) (Ol p)) (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S))
    (q : ℕ) (y : AutomorphicCohomology.coefficientCohomology A (wRep p 0 dW W) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) q) : y = 0 := by
  have h0 : Subsingleton (Ok p 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
  have h1 : Subsingleton (ArithmeticGroupCohomology.Fn A (Fin dW → Ok p 0)) := by
    unfold ArithmeticGroupCohomology.Fn
    infer_instance
  have h2 : Subsingleton ((Fin q → Γ) → ArithmeticGroupCohomology.Fn A (Fin dW → Ok p 0)) := inferInstance
  have hZ : Limits.IsZero ((groupCohomology.inhomogeneousCochains
      (AutomorphicCohomology.coefficientModule A (wRep p 0 dW W) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))).X q) :=
    ModuleCat.isZero_of_subsingleton _
  have hH := ShortComplex.isZero_homology_of_isZero_X₂ (HomologicalComplex.sc (groupCohomology.inhomogeneousCochains
      (AutomorphicCohomology.coefficientModule A (wRep p 0 dW W) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) q) hZ
  exact (ModuleCat.subsingleton_of_isZero hH).elim y 0
theorem intHiW (n : ℕ) (hF : IntegralDuality.FinTop) (hG : IwahoriLevelDatumStatements.GeometricDatumIntermediateLevel n) : IwahoriLevelDatumStatements.IntHiW n := by
  intro iw F _ _ p _ S ι a d k q m m' Γ dW W A hn hd hS hp ha h2 hk hΓ hΓ' hsA hq y hy
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact kZeroW n F p S Γ dW W A q y
  have hgeo := hG iw F p S ι a d k m m' Γ hn hk0 hd hS hp ha h2 hk hΓ hΓ'
  have hfin : (hyperspecialAwayLevel p n S).χ = 1 := rfl
  have hd1 := cardPos F
  have hn2 : 0 < n ^ 2 * d := Nat.mul_pos (pow_pos hn 2) (hd ▸ hd1)
  have h := ((hF _ _ _ _ _ _ (hyperspecialAwayLevel p n S) A (wRep p k dW W) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) _
    (n ^ 2 * d - 1) hgeo hfin q).1 (by omega)).1
  exact Subsingleton.elim _ _
end WeightedShifting.IwahoriInteriorHighDegree
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelTwoStepAssembly
open SiegelIwahoriStatements SiegelLeviQuotientStatements SiegelDataStatements
theorem assemble (hM : SiegelLeviQuotientNormal) (hY : SiegelCrossedHomomorphism) (hS : RationalSiegelMapsToAdelic) (hC : SiegelProjectionCompatible) (hU : SiegelProjectionSurjective) (hSt : SiegelUnipotentPowerMemConjugate)
    (hD : SiegelUnipotentStrongApproximation) (hL : PLatSub) : SiegDatW := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq hk hunr hspl hov hw hw0 hne1 hne2 hfs hms htop hmc hjw hjwc hkm hdeep hpr hprq
  have H : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq :=
    ⟨hk, hunr, hspl, hov, hw, hw0, hne1, hne2, hfs, htop, hjw, hjwc, hkm, hdeep, hpr, hprq, hmc⟩
  obtain ⟨ΓM, π, hπ, hπs, hle, hnor, hdeepM⟩ := hM iw F p k S w w₀ m J lam X pr prq H hms
  obtain ⟨R, Ra, hR, y, A, d, hRe, hRa, hy, hA, hy0, hpl, hd1, hd2, hd3⟩ :=
    hY iw F p ι k S w w₀ m J lam X pr prq H hms ΓM π hπ hπs hle
  let ιP : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    ((rationalToAdelicUnitary₂ F).comp (unitaryCongruenceSubgroup S J ⊓ siegel F).subtype).codRestrict _ (fun γ => hS F γ.1 γ.2.2)
  have hker : π.ker = siegelUnipotentKernel S J prq := by
    ext γ
    rw [MonoidHom.mem_ker, ← OneMemClass.coe_eq_one, hπ]
    exact Iff.rfl
  refine ⟨R, Ra, hR, ιP, ΓM, π, y, A, d, hRe, hRa, fun γ => rfl, hπ, hπs, hy, hA, hy0, ?_, hd1, hd2, hd3, hle, hnor, hdeepM⟩
  refine ⟨fun γ => ?_, ⟨hπs, hU _ pr hpr⟩, hker ▸ hpl, fun g => ?_, fun g x hx => ?_⟩
  · show pr ⟨rationalToAdelicUnitary₂ F γ.1, _⟩ = rationalToAdelicGL₅ F Rank.r (π γ).1
    rw [hπ]
    exact hC F pr prq hpr hprq γ.1 γ.2.2 _
  · refine hL _ p k R π.ker _ _ (Fact.out) (hker ▸ hpl) inf_le_left (fun a ha => ?_)
    have ha' : a ∈ siegelUnipotentKernel S J prq := hker ▸ ha
    obtain ⟨e, he, hm⟩ := hSt iw F p k S w w₀ m J lam X pr prq H g.1 g.2 a ha'
    refine ⟨e, he, pow_mem ha e, ?_⟩
    show ((g⁻¹ * ιP (a ^ e) * g⁻¹⁻¹ : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) ∈ (hyperspecialUnitaryLevel p S).K
    have ee : ((g⁻¹ * ιP (a ^ e) * g⁻¹⁻¹ : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) = (g : UUa F)⁻¹ * rationalToAdelicUnitary₂ F (a ^ e).1 * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]; rfl
    rw [ee]; exact hm
  · obtain ⟨γ, hγ, h⟩ := hD iw F p k S w w₀ m J lam X pr prq H g.1 g.2 x.1 x.2 hx
    refine ⟨γ, hker ▸ hγ, ?_⟩
    show ((g⁻¹ * ((ιP γ)⁻¹ * x) * g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) ∈ (hyperspecialUnitaryLevel p S).K
    have ee : ((g⁻¹ * ((ιP γ)⁻¹ * x) * g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : UUa F) =
        (g : UUa F)⁻¹ * ((rationalToAdelicUnitary₂ F γ.1)⁻¹ * x.1) * g := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rfl
    rw [ee]; exact h
end SiegelTwoStepAssembly
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriUnipotentPower
open SiegelUnipotentShape SiegelUnipotentPower
theorem sgStabW : SiegelIwahoriStatements.SiegelUnipotentPowerMemConjugate := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy g hg γ hγ
  have hq : prq ⟨γ.1, γ.2.2⟩ = 1 := hγ
  have h21 : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0 := γ.2.2
  have h11 : (UnitaryLift.mat γ.1).toBlocks₁₁ = 1 := by
    ext i j
    simp only [toBlocks₁₁, of_apply]
    rw [← hy.isSiegelProjection_rational ⟨γ.1, γ.2.2⟩ i j, hq]; rfl
  set N := UnitaryLift.mat γ.1 - 1 with hNdef
  have hN : N * N = 0 := nil_sq _ h21 h11
  let f := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  set y : UUa F := g⁻¹ * rationalToAdelicUnitary₂ F γ.1 * g with hydef
  set u := UnitaryLift.mat g⁻¹ * N.map f * UnitaryLift.mat g with hudef
  have hgg : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have hgg' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  have hrat : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ.1) = 1 + N.map f := by
    have : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ.1) = (UnitaryLift.mat γ.1).map f := rfl
    rw [this, show UnitaryLift.mat γ.1 = 1 + N by rw [hNdef]; abel, Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f)]
  have hy1 : UnitaryLift.mat y = 1 + u := by
    rw [hydef, mat_mul, mat_mul, hrat, Matrix.mul_add, Matrix.mul_one, add_mul, hgg', hudef]
  have hu : u * u = 0 := by
    have hNf : N.map f * N.map f = 0 := by rw [← Matrix.map_mul, hN]; simp
    rw [hudef]
    calc _ = UnitaryLift.mat g⁻¹ * N.map f * (UnitaryLift.mat g * UnitaryLift.mat g⁻¹) * N.map f * UnitaryLift.mat g := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgg, Matrix.mul_one, Matrix.mul_assoc (UnitaryLift.mat g⁻¹), hNf]; simp
  obtain ⟨e, he, hsm⟩ := small_mul p (Fact.out) (fun ij : UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r => u ij.1 ij.2)
  refine ⟨e, he, ?_⟩
  have hpow : g⁻¹ * rationalToAdelicUnitary₂ F (γ ^ e).1 * g = y ^ e := by
    have := conj_pow (a := g⁻¹) (b := rationalToAdelicUnitary₂ F γ.1) (i := e)
    rw [inv_inv] at this
    rw [hydef, this, ← map_pow]; rfl
  rw [hpow]
  change y ^ e ∈ unitaryProductLevel₂ _
  rw [unitaryProductLevel₂, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  split_ifs with hwS
  · trivial
  have hpw : (p : 𝓞 F) ∉ w.asIdeal := fun h => hwS (hy.ovp (show w ∈ UnitaryTraceFormula.ovP F p from h))
  obtain ⟨m1, m2⟩ := pow_mats y u hy1 hu e
  apply SiegelUnipotentPower.component_mem_integralGL_of_norm_le_one
  · intro i j; rw [m1]; exact ent_le w e u (fun a b => hsm w hpw (a, b)) i j
  · intro i j; rw [m2]
    refine ent_le w e (-u) (fun a b => ?_) i j
    rw [Matrix.neg_apply, mul_neg, map_neg, norm_neg]; exact hsm w hpw (a, b)
end IwahoriUnipotentPower
end WeightedShifting
end
end
section
open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriStrongApproximation
open SiegelUnipotentShape SiegelUnipotentPower UnipotentEntryCongruence
theorem principalCongruence_le_iwahori₄ {F : Type} [Field F] [NumberField F] (w : Pl F) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n N ≤ AutomorphicRepresentationsGL.Iw w n := by
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨hg.1, fun a b hab => ?_⟩
  have h := hg.2 a b
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), sub_zero] at h
  have h0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have h1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  exact h.trans_lt ((pow_le_of_le_one h0 h1.le (by omega)).trans_lt h1)
theorem sgDenseW : SiegelIwahoriStatements.SiegelUnipotentStrongApproximation := by
  intro _ iw F _ _ p _ k S wa w₀ m J lam X pr prq hy g hg x hx hpx
  have h11 : (UnitaryLift.mat x).toBlocks₁₁ = 1 := by
    ext i j
    simp only [toBlocks₁₁, of_apply]
    rw [← hy.auxProperty ⟨x, hx⟩ i j, hpx]; rfl
  have h21 : (UnitaryLift.mat x).toBlocks₂₁ = 0 := hx
  obtain ⟨h22, hXs⟩ := unip_shape x h21 h11
  obtain ⟨Xb, hXb⟩ : ∃ Xb, (UnitaryLift.mat x).toBlocks₁₂ = Xb := ⟨_, rfl⟩
  rw [hXb] at hXs
  have hxm : UnitaryLift.mat x = 1 + fromBlocks 0 Xb 0 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat x)]
    rw [h11, h21, h22, hXb]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  obtain ⟨T, C, hC1, hTC⟩ := exists_finset_bound_of_finite_adeles (F := F) (fun q : Bool × UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r =>
    if q.1 then UnitaryLift.mat g q.2.1 q.2.2 else UnitaryLift.mat g⁻¹ q.2.1 q.2.2)
  have hG : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g i j)‖ ≤ if w ∈ T then C else 1 := fun w i j => by
    simpa using hTC w (true, i, j)
  have hG' : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g⁻¹ i j)‖ ≤ if w ∈ T then C else 1 := fun w i j => by
    simpa using hTC w (false, i, j)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (C * C) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨r₁, hr₁⟩ := hy.isCuspidalType₂.deep
  set N := r₁ + ∑ w ∈ S, m w + 1 with hN
  obtain ⟨B, hB, hBS, hBT⟩ := ConjugateApproximation.approx Xb hXs S T (fun w hw => (hy.spl w hw).2) (M + N)
  let f := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  have hBsk : B ∈ skewAdjoint (Matrix (Fin Rank.r) (Fin Rank.r) F) := by
    rw [skewAdjoint.mem_iff]
    show Bᴴ = -B
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hB
  let γ0 : UUq F := UnitaryLift.nH ⟨B, hBsk⟩
  have hγm : UnitaryLift.mat γ0 = fromBlocks 1 B 0 1 := rfl
  have hsg : γ0 ∈ siegel F := by
    show (UnitaryLift.mat γ0).toBlocks₂₁ = 0
    rw [hγm, toBlocks_fromBlocks₂₁]
  let u0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fromBlocks 0 (B.map f) 0 0
  have hr : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ0) = 1 + u0 := by
    show (UnitaryLift.mat γ0).map f = _
    rw [hγm]
    ext (i | i) (j | j) <;> simp [u0, Matrix.one_apply, apply_ite f]
  have hu0 : u0 * u0 = 0 := by simp [u0, fromBlocks_multiply]
  have hq1 : ∀ w : Pl F, 0 ≤ (SymplecticTransfer.qv w)⁻¹ := fun w => inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have hq2 : ∀ w : Pl F, (SymplecticTransfer.qv w)⁻¹ ≤ 1 := fun w => inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
  have hu0b : ∀ w ∈ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (u0 i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ N := by
    intro w hw i j
    have hq : (SymplecticTransfer.qv w)⁻¹ ^ (M + N) ≤ (SymplecticTransfer.qv w)⁻¹ ^ N := pow_le_pow_of_le_one (hq1 w) (hq2 w) (by omega)
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [u0, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, map_zero, norm_zero, Matrix.map_apply]
    · exact pow_nonneg (hq1 w) N
    · exact (hBS w hw i j).trans hq
    · exact pow_nonneg (hq1 w) N
    · exact pow_nonneg (hq1 w) N
  have hcong : γ0 ∈ unitaryCongruenceSubgroup S J := by
    simp only [unitaryCongruenceSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    intro w hw
    have hk := mem_principalCongruence_of_sq_eq_zero w (rationalToAdelicUnitary₂ F γ0) u0 hr hu0 N (hu0b w hw)
    by_cases h0 : w = w₀
    · rw [h0] at hk ⊢
      obtain ⟨h, -⟩ := hr₁ _ (principalCongruence_le_of_level_le w₀ _ (by omega : r₁ ≤ N) hk)
      exact h
    by_cases h1 : w = cP w₀
    · rw [h1] at hk ⊢; rw [hy.top]; exact principalCongruence_le_integralGL₄ _ _ _ hk
    by_cases h2 : w = wa
    · rw [h2] at hk ⊢; rw [hy.jw]; unfold unitaryLocalLevel; split_ifs
      · exact principalCongruence_le_iwahori₄ _ _ (by omega) hk
      · exact principalCongruence_le_integralGL₄ _ _ _ hk
    by_cases h3 : w = cP wa
    · rw [h3] at hk ⊢; rw [hy.level_conjPlace_eq_integral]; exact principalCongruence_le_integralGL₄ _ _ _ hk
    · rw [hy.level_eq_congruence w hw h0 h1 h2 h3]
      have hs := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hw
      exact principalCongruence_le_of_level_le w _ (by omega) hk
  have hpq : prq ⟨γ0, hsg⟩ = 1 := by
    ext i j
    rw [hy.isSiegelProjection_rational, hγm]
    simp [Matrix.one_apply]
  let γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) := ⟨γ0, hcong, hsg⟩
  have hker : γ ∈ SiegelDataStatements.siegelUnipotentKernel S J prq := hpq
  refine ⟨γ, hker, ?_⟩
  let Z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fromBlocks 0 (Xb - B.map f) 0 0
  have hy1 : UnitaryLift.mat ((rationalToAdelicUnitary₂ F γ0)⁻¹ * x) = 1 + Z := by
    have hinv := (pow_mats (rationalToAdelicUnitary₂ F γ0) u0 hr hu0 1).2
    rw [pow_one] at hinv
    rw [mat_mul, hinv, hxm]
    ext (i | i) (j | j) <;>
      simp [u0, Z, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.add_apply, sub_eq_add_neg]
  have hZ : Z * Z = 0 := by simp [Z, fromBlocks_multiply]
  have hgg : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have hgg' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  set V := UnitaryLift.mat g⁻¹ * Z * UnitaryLift.mat g with hVdef
  have hz : UnitaryLift.mat (g⁻¹ * ((rationalToAdelicUnitary₂ F γ0)⁻¹ * x) * g) = 1 + V := by
    rw [mat_mul, mat_mul, hy1, Matrix.mul_add, Matrix.mul_one, add_mul, hgg', hVdef]
  have hV : V * V = 0 := by
    rw [hVdef]
    calc _ = UnitaryLift.mat g⁻¹ * Z * (UnitaryLift.mat g * UnitaryLift.mat g⁻¹) * Z * UnitaryLift.mat g := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgg, Matrix.mul_one, Matrix.mul_assoc (UnitaryLift.mat g⁻¹), hZ]; simp
  have hZb : ∀ w ∉ S, ∀ a b, ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ if w ∈ T then (SymplecticTransfer.qv w)⁻¹ ^ (M + N) else 1 := by
    intro w hw a b
    have h0 : 0 ≤ if w ∈ T then (SymplecticTransfer.qv w)⁻¹ ^ (M + N) else (1 : ℝ) := by
      split_ifs
      · exact pow_nonneg (hq1 w) _
      · exact zero_le_one
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [Z, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, map_zero, norm_zero, Matrix.sub_apply, Matrix.map_apply]
    · exact h0
    · exact hBT w hw i j
    · exact h0
    · exact h0
  change _ ∈ unitaryProductLevel₂ _
  rw [unitaryProductLevel₂, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  split_ifs with hwS
  · trivial
  apply integralGL_unip w _ V hz hV
  intro i j
  by_cases hwT : w ∈ T
  · refine ent_conj w _ Z _ C (by linarith) (fun a b => by simpa [hwT] using hG' w a b)
      (fun a b => by simpa [hwT] using hG w a b) (fun a b => ?_) i j
    have h1 : ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (M + N) := by simpa [hwT] using hZb w hwS a b
    have h2 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w)
    have h3 : (SymplecticTransfer.qv w)⁻¹ ^ (M + N) ≤ (1 / 2) ^ M :=
      (pow_le_pow_of_le_one (hq1 w) (hq2 w) (by omega : M ≤ M + N)).trans (pow_le_pow_left₀ (hq1 w) h2 M)
    calc ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ * (C * C) ≤ (1 / 2) ^ M * 2 ^ M :=
          mul_le_mul (h1.trans h3) hM.le (by positivity) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  · refine ent_conj w _ Z _ 1 zero_le_one (fun a b => by simpa [hwT] using hG' w a b)
      (fun a b => by simpa [hwT] using hG w a b) (fun a b => ?_) i j
    rw [mul_one, mul_one]; simpa [hwT] using hZb w hwS a b
end IwahoriStrongApproximation
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem siegDatW_holds' (hM : SiegelLeviQuotientStatements.SiegelLeviQuotientNormal) (hY : SiegelLeviQuotientStatements.SiegelCrossedHomomorphism) : SiegDatW :=
  SiegelTwoStepAssembly.assemble hM hY SiegelMapSurjectivity.rationalSiegelMapsToAdelic_holds SiegelMapSurjectivity.siegelProjectionCompatible_holds SiegelMapSurjectivity.siegelProjectionSurjective_holds IwahoriUnipotentPower.sgStabW
    IwahoriStrongApproximation.sgDenseW ParabolicLatticeSubgroup.pLatSub_holds
end WeightedShifting
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntermediateIwahoriLevel
open AutomorphicCohomology.CongruenceLevelIdempotent WeightedShifting.LocalHeckeOperators WeightedShifting.GeneralLinearProductLevel WeightedShifting.IwahoriLevelNeat WeightedShifting.IwahoriLevelDatumStatements
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
def levK (e : GLa F n →* GLa F n) (U V : Subgroup (GLa F n)) (hUV : ∀ x ∈ U, ∀ y ∈ V, x * y * x⁻¹ ∈ V)
    (Γ : Subgroup (GLq F n)) (hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ U) : Subgroup (GLa F n) where
  carrier := {g | g ∈ U ∧ ∃ γ ∈ Γ, (e (rationalToAdelicGL₅ F n γ))⁻¹ * e g ∈ V}
  one_mem' := ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, γ, hγ, ha⟩ ⟨hh, γ', hγ', hb⟩
    refine ⟨mul_mem hg hh, γ * γ', mul_mem hγ hγ', ?_⟩
    have e1 : (e (rationalToAdelicGL₅ F n (γ * γ')))⁻¹ * e (g * h) = ((e (rationalToAdelicGL₅ F n γ'))⁻¹ * ((e (rationalToAdelicGL₅ F n γ))⁻¹ * e g) *
        (e (rationalToAdelicGL₅ F n γ'))⁻¹⁻¹) * ((e (rationalToAdelicGL₅ F n γ'))⁻¹ * e h) := by
      simp only [map_mul]; group
    rw [e1]
    exact mul_mem (hUV _ (inv_mem (hΓ γ' hγ')) _ ha) hb
  inv_mem' := by
    rintro g ⟨hg, γ, hγ, ha⟩
    refine ⟨inv_mem hg, γ⁻¹, inv_mem hγ, ?_⟩
    have e1 : (e (rationalToAdelicGL₅ F n γ⁻¹))⁻¹ * e g⁻¹ = e (rationalToAdelicGL₅ F n γ) * ((e (rationalToAdelicGL₅ F n γ))⁻¹ * e g)⁻¹ * (e (rationalToAdelicGL₅ F n γ))⁻¹ := by
      simp only [map_inv]; group
    rw [e1]
    exact hUV _ (hΓ γ hγ) _ (inv_mem ha)
variable {e : GLa F n →* GLa F n} {U V : Subgroup (GLa F n)} {hUV : ∀ x ∈ U, ∀ y ∈ V, x * y * x⁻¹ ∈ V}
  {Γ : Subgroup (GLq F n)} {hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ U}
theorem levK_le : levK e U V hUV Γ hΓ ≤ U := fun _ h => h.1
theorem sPart_levK_of_sPart {Kp : Subgroup (GLa F n)} {Γ₀ : Subgroup (GLq F n)} (sp : IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) U Kp Γ₀ e)
    (hM : ∀ γ, e (rationalToAdelicGL₅ F n γ) ∈ V → γ ∈ Γ) : IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (levK e U V hUV Γ hΓ) Kp Γ e := by
  refine ⟨sp.idem, sp.comm, ?_, ?_, ?_⟩
  · rintro k ⟨hk, γ, hγ, ha⟩
    exact ⟨sp.eK k hk, γ, hγ, by rwa [sp.idem]⟩
  · intro g
    rw [sp.memP g]
    refine ⟨fun h => ⟨h, 1, one_mem _, ?_⟩, fun h => h.1⟩
    simp [sp.idem]
  · intro γ
    refine ⟨fun h => ⟨hΓ γ h, γ, h, by rw [sp.idem, inv_mul_cancel]; exact one_mem _⟩, ?_⟩
    rintro ⟨-, γ₀, hγ₀, ha⟩
    have h1 : γ₀⁻¹ * γ ∈ Γ := hM _ (by rw [sp.idem] at ha; simpa using ha)
    simpa using mul_mem hγ₀ h1
theorem levGL_levK_of_isLev (hU : IntegralDuality.IsGeneralLinearLevel U) {JV : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (hJV : IsLev JV)
    (hV : V = prodGL JV) (hVU : V ≤ U) (heM : ∀ k ∈ V, e k ∈ V) : IntegralDuality.IsGeneralLinearLevel (levK e U V hUV Γ hΓ) := by
  subst hV
  exact ⟨levK_le.trans hU.1, _, hJV, fun k hk => ⟨hVU hk, 1, one_mem _, by simpa using heM k hk⟩⟩
theorem neat_levK_of_neat (hN : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) U) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (levK e U V hUV Γ hΓ) :=
  fun g γ h hf => hN g γ (levK_le h) hf
theorem prod_mixedCongruenceLevel_conj_mem (iw : Prop) (a : Pl F) (S : Finset (Pl F)) (m M : Pl F → ℕ) :
    ∀ x ∈ prodGL (levelHyperspecialOutside n S (mixedCongruenceLevel iw n a m)), ∀ y ∈ prodGL (levelHyperspecialOutside n S (mixedCongruenceLevel iw n a M)),
      x * y * x⁻¹ ∈ prodGL (levelHyperspecialOutside n S (mixedCongruenceLevel iw n a M)) := fun x hx y hy => mem_prod.2 fun w => by
  have hx' := mem_prod.1 hx w
  have hy' := mem_prod.1 hy w
  rw [map_mul, map_mul, map_inv]
  unfold levelHyperspecialOutside at hx' hy' ⊢
  split_ifs at hx' hy' ⊢
  · exact mixedCongruenceLevel_conj_mem iw a m M w hx' hy'
  · exact mul_mem (mul_mem hx' hy') (inv_mem hx')
theorem prod_mixedCongruenceLevel_anti (iw : Prop) (a : Pl F) (S : Finset (Pl F)) {m M : Pl F → ℕ} (h : m ≤ M) :
    prodGL (levelHyperspecialOutside n S (mixedCongruenceLevel iw n a M)) ≤ prodGL (levelHyperspecialOutside n S (mixedCongruenceLevel iw n a m)) := fun g hg => mem_prod.2 fun w => by
  have := mem_prod.1 hg w
  unfold levelHyperspecialOutside at this ⊢
  split_ifs at this ⊢
  · exact mixedCongruenceLevel_anti iw a h w this
  · exact this
end IntermediateIwahoriLevel
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriLevelDatumProof
open WeightedShifting.GeneralLinearProductLevel WeightedShifting.IwahoriLevelNeat WeightedShifting.IntermediateIwahoriLevel WeightedShifting.IwahoriLevelDatumStatements
theorem geometricDatumIntermediateLevel_aux (hGeo : IntegralDuality.GeneralLinearGeometricData) (hSourceGaloisDataForLargePrimes : IntegralDuality.GeometricDatumSLevel) (hPart : IntegralDuality.PartGL) (hyp226 : IntegralDuality.CongruenceTorsionFree) (n : ℕ) : GeometricDatumIntermediateLevel n := by
  intro iw F _ _ p _ S ι a d k m m' Γ hn hk hd hS hov ha hda hm hΓ hΓ'
  obtain ⟨e, he, hidem, hcomm, -⟩ := hPart F n S
  obtain ⟨w, hw, hwa, hwc⟩ := OtherPlaceAboveP.ex_other ι a hd hda
  have spm := sPart_prodGL_levG (n := n) (mixedCongruenceLevel iw n a m) (Ol p) he hidem hcomm
  have spM := sPart_prodGL_levG (n := n) (mixedCongruenceLevel iw n a (m ⊔ m')) (Ol p) he hidem hcomm
  have hΓe : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (levelHyperspecialOutside n S (mixedCongruenceLevel iw n a m)) := fun γ h => (spm.memG γ).1 (hΓ h)
  have hc : arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a (m ⊔ m')) ≤ arithmeticGroupOfLevel n S (mixedCongruenceLevel iw n a m') := fun γ h => by
    simp only [arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap] at h ⊢
    exact fun u hu => mixedCongruenceLevel_anti iw a (le_sup_right : m' ≤ m ⊔ m') u (h u hu)
  have hM : ∀ γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (levelHyperspecialOutside n S (mixedCongruenceLevel iw n a (m ⊔ m'))) → γ ∈ Γ :=
    fun γ h => hΓ' (hc ((spM.memG γ).2 h))
  have sp := sPart_levK_of_sPart (hUV := prod_mixedCongruenceLevel_conj_mem iw a S m (m ⊔ m')) (hΓ := hΓe) spm hM
  have hJw : mixedCongruenceLevel iw n a m w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w) := by
    unfold mixedCongruenceLevel
    rw [if_neg (by rintro (h | h) <;> contradiction)]
  have hN := neat_prodGL_localLevel hyp226 (Fact.out : p.Prime) hw (hov hw) (hS w (hov hw)).1 hJw
    (le_trans (Nat.le_mul_of_pos_left _ hk) (hm w hw hwa hwc))
  have g0 := hGeo F n _ hn (levGL_levK_of_isLev (hUV := prod_mixedCongruenceLevel_conj_mem iw a S m (m ⊔ m')) (Γ := Γ) (hΓ := hΓe) (isLevel_prodGL_localLevel S fun u _ => isOpen_levW_and_le_integralGL iw a m u) (isLevG S fun u _ => isOpen_levW_and_le_integralGL iw a (m ⊔ m') u)
    rfl (prod_mixedCongruenceLevel_anti iw a S le_sup_left) fun k hk => spM.eK k hk) (neat_levK_of_neat (hUV := prod_mixedCongruenceLevel_conj_mem iw a S m (m ⊔ m')) (Γ := Γ) (hΓ := hΓe) hN)
  have g1 := hSourceGaloisDataForLargePrimes (GLq F n) (GLa F n) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (IntegralDuality.RepresentationLines ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype))
    (rationalToAdelicGL₅ F n) _ _ Γ e (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep F (Fin n))).spanDownwardFamily (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    _ id sp Function.bijective_id (fun _ _ => rfl) (fun A => by erw [Set.image_id]; exact Iff.rfl) g0
  rw [← hd, mul_comm]
  exact g1
end IwahoriLevelDatumProof
theorem geometricDatumIntermediateLevel_holds (hGeo : IntegralDuality.GeneralLinearGeometricData) (hSourceGaloisDataForLargePrimes : IntegralDuality.GeometricDatumSLevel) (hPart : IntegralDuality.PartGL) (hyp226 : IntegralDuality.CongruenceTorsionFree) (n : ℕ) :
    IwahoriLevelDatumStatements.GeometricDatumIntermediateLevel n :=
  IwahoriLevelDatumProof.geometricDatumIntermediateLevel_aux hGeo hSourceGaloisDataForLargePrimes hPart hyp226 n
end WeightedShifting
end
end
