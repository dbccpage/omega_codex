import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def KillDiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (P : ι → Prop) (E E' : Cf p) (K N e₁ e₂ K' : ℕ)
  (x : MvPolynomial ι (OE E) →+* Trc E' K) (g a : MvPolynomial ι (OE E)) (I A : Ideal (MvPolynomial ι (Ol p))) (h : K' ≤ K),
  0 < N → N * (K' + e₁ + e₂) ≤ K → (∀ v ∈ g.vars, P v) → (∀ v ∈ a.vars, P v) → a.map (integersInclusion E) ∈ A →
  (∃ o : OE E', NormFunctor.mkT E' K o = x g ∧ ‖(p : Ql p)‖ ^ e₁ ≤ ‖(o : Ql p)‖) →
  (∃ o : OE E', NormFunctor.mkT E' K o = x a ∧ ‖(p : Ql p)‖ ^ e₂ ≤ ‖(o : Ql p)‖) →
  KillP P x ((Ideal.span {g.map (integersInclusion E)} * I * A) ^ N) → KillP P ((truncationReduction₂ E' h).comp x) I
def ProductIdealAnnihilationHalfPrecision : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (P : ι → Prop) (E E' : Cf p) (K K' : ℕ) (h : K' ≤ K)
  (x : MvPolynomial ι (OE E) →+* Trc E' K) (I₁ I₂ : Ideal (MvPolynomial ι (Ol p))), 2 * K' ≤ K →
  KillP P x (I₁ * I₂) → KillP P ((truncationReduction₂ E' h).comp x) I₁ ∨ KillP P ((truncationReduction₂ E' h).comp x) I₂
def SplitVariableAnnihilation : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m q : ℕ) [Fact l.Prime] (E₀ : Fld) (S' : Finset (Pl L))
  (E E' : Cf l) (K : ℕ) (x : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K) (I : Ideal (HeckeRingGLAwayS l m S')) (I' : Ideal (HeckeRingGLTaylorWiles l m q S')),
  (KillsSplitPolynomials E₀ x I' ↔ KillP (SpQ E₀) x I') ∧ (KillsSplitPolynomials E₀ x (I.map (rename Sum.inl)) → KillP (SpV E₀) (x.comp (rename Sum.inl).toRingHom) I)
def UBd : Prop := ∀ (l : ℕ) [Fact l.Prime] (m δ : ℕ), 0 < m → ∃ cU : ℕ → ℕ, ∀ (L : Fld) [NumberField L] [IsCMField L]
  (E₀ : Fld) (q Ew : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) (E E' : Cf l) (K : ℕ) (j : ℤ) (hE : E ≤ E')
  (x : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K) (t : Fin q × Fin m → OE E') (b2 : Fin q × Fin (m + 1) → OE E'),
  IsIntegersAlgebraMap hE x → (∀ z, IsUnit (t z)) → (∀ i, (Ideal.absNorm (w i).asIdeal : Trc E' K) = 1) →
  (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr (Sum.inl z)))) =
    NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b))) →
  (∀ z, x (X (Sum.inr (Sum.inr (Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) →
  (∀ i, ‖(l : Ql l)‖ ^ δ ≤ ‖((xiQ (fun _ => (1 : OE E')) t i * crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : Ql l)‖) →
  ∃ u : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E), u.map (integersInclusion E) = satakeTaylorWiles l m q S' w j (uU l (2 * m) q m Ew S' w) ∧
    (∀ v ∈ u.vars, SpQ (F := L) (S := S') E₀ v) ∧
    ∃ o : OE E', NormFunctor.mkT E' K o = x u ∧ ‖(l : Ql l)‖ ^ (cU q) ≤ ‖(o : Ql l)‖
def XiBd : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (δ₀ : ℝ), 0 < m → 0 < δ₀ → ∃ (δ : ℕ) (r : ℝ), 0 < r ∧
  ∀ (E' : Cf l) (Ew : ℕ) (A B : Polynomial (Ql l)) (t : Fin m → OE E') (b2 : Fin (m + 1) → OE E') (ζ : Ql l),
  A.Monic → B.Monic → A.natDegree = m → B.natDegree = m → δ₀ ≤ ‖A.discr‖ → ‖ζ‖ = 1 →
  (∀ α β, A.IsRoot α → B.IsRoot β → ‖α * β * ζ - 1‖ = 1) →
  (∀ k : Fin m, ‖((NormFunctor.elementarySymmetricValue (fun s => (t s : OE E')) ((k : ℕ) + 1) : OE E') : Ql l) - (-1) ^ ((k : ℕ) + 1) * A.coeff (m - ((k : ℕ) + 1))‖ ≤ r) →
  (∀ k : Fin (m + 1), ‖((-1) ^ (k : ℕ) * ((b2 k : OE E') : Ql l)) - ζ ^ (k : ℕ) * B.coeff (m - k)‖ ≤ r) →
  ‖(l : Ql l)‖ ^ δ ≤ ‖((xiQ (q := 1) (fun _ => (1 : OE E')) (fun z => t z.2) 0 *
      crossQ (q := 1) Ew (fun _ => (1 : (OE E')ˣ)) (fun z => t z.2) (fun z => b2 z.2) 0 : OE E') : Ql l)‖
def ConjugateDualExists : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m a₀ : ℕ) [Fact l.Prime] (E : Cf l) (R' : Rep m (Ol l))
  (S : Finset (Pl L)) (g₁ : Fin m × Fin m → G), 0 < m → OkS l S → IsRep (Gal L) R' → (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') →
  (∀ g ∈ Gal L, ∀ i j, (AutomorphyLiftingStatement.gen R' g).val i j ∈ OE E) → RepGramDetValuationLe L R' a₀ g₁ →
  ∃ (R₂ : Rep m (Ol l)) (g₂ : Fin m × Fin m → G), IsRep (Gal L) R₂ ∧ (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R₂) ∧
    (∀ g ∈ Gal L, ∀ i j, (AutomorphyLiftingStatement.gen R₂ g).val i j ∈ OE E) ∧ RepGramDetValuationLe L R₂ a₀ g₂ ∧
    ∀ (w : Pl L) (P P' : Ideal Zb) (φ φ' : G), w ∉ S → cP w ≠ w → TameTaylorWilesSystems.Ov w P → IsFrob L P φ → TameTaylorWilesSystems.Ov (cP w) P' →
      IsFrob L P' φ' → ∀ k : ℕ, ((AutomorphyLiftingStatement.gen R₂ φ⁻¹).val ^ k).trace =
        (Ideal.absNorm w.asIdeal : Ql l) ^ ((m - 1) * k) * ((AutomorphyLiftingStatement.gen R' φ').val ^ k).trace
def UnrTr : Prop := ∀ (m : ℕ) (F : Fld) (p : ℕ) [Fact p.Prime] (a₀ K : ℕ) (E' : Cf p) (R' : Rep m (Ol p)) (g₁ : Fin m × Fin m → G)
  (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)) (h : G), IsHom (Gal F) ρ → RepGramDetValuationLe F R' a₀ g₁ → RepCongruentModPrimePow F (a₀ + 1) ρ R' → h ∈ Gal F →
  (∀ y ∈ Gal F, (ρ (h * y)).trace = (ρ y).trace) → (ρ h).map (truncationReduction₂ E' (Nat.sub_le K a₀)) = 1
def TwistedTorsionConditionTransfer : Prop := ∀ (m : ℕ) (l : ℕ) [Fact l.Prime] (C : FramedDeformation.LocalRepCondition l (2 * m)) (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop)
  (χ' : G → (Ol l)ˣ) (e : ℤ) (F : Fld) (P : Ideal Zb) (E' : Cf l) (K : ℕ) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)),
  (∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ h ∈ AutomorphyLiftingStatement.loc F P, χ' (g * h) = χ' g * χ' h) → Continuous (fun g => ((χ' g : Ol l) : Ql l)) →
  (∀ r : Rep (2 * m) (Ol l), C F P r → IsRep (AutomorphyLiftingStatement.loc F P) r) →
  (∀ r : Rep (2 * m) (Ol l), C F P r → ∀ σ : Rep (2 * m) (Ol l), IsRep (AutomorphyLiftingStatement.loc F P) σ →
    (∀ g ∈ AutomorphyLiftingStatement.loc F P, (AutomorphyLiftingStatement.gen σ g).val = (((χ' g ^ e : (Ol l)ˣ) : Ol l) : Ql l) • (AutomorphyLiftingStatement.gen r g).val) → Bx (2 * m) F P σ) →
  twistedTorsionCondition C χ' e F P E' K ρ → torsionBoxOf m Bx F P E' K ρ
def FaceAnnihilatorSplitPolynomial : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (E₀ : Fld) (E : Cf p)
  (R' : Rep m (Ol p)) (g₁ : Fin m × Fin m → G) (a₀ c cg B : ℕ) (j₀ : ℤ), UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * m) → IsLargePrimeExponent F p c 2 →
  FiniteDimensional ℚ_[p] E → IsRep (Gal F) R' → RepGramDetValuationLe F R' a₀ g₁ →
  ∃ K₁ : ℕ, ∀ (S : Finset (Pl F)) (m₀ : Pl F → ℕ), OkS p S → (∀ v, m₀ (cP v) = m₀ v) →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (K k : ℕ) (E' : Cf p) (hE : E ≤ E') (m' : Pl F → ℕ)
    (A : (hyperspecialAwayLevel p m S).Act (HeckeRingGLAwayS p m S)) (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K), K₁ ≤ K →
    (∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → m' w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w) → IsSphG p A →
    IsIntegersAlgebraMap hE x → GenericElementValuationLe x ℓ j₀ cg → HeckeValuesNearTrace E₀ c (a₀ + 1) x true R' →
    ∃ t : MvPolynomial (IxG m S) (OE E), (∀ v ∈ t.vars, SpV E₀ v) ∧ t.map (integersInclusion E) ∈ faceAnnihilator A m' k B ∧
      ∃ o : OE E', NormFunctor.mkT E' K o = x t ∧ ‖(p : Ql p)‖ ^ (K₁ * (2 ^ m) * (B + 1)) ≤ ‖(o : Ql p)‖
def ResultantBezoutPrimePower : Prop := ∀ (p : ℕ) [Fact p.Prime] (E' : Cf p) (K m a₂ : ℕ) (P₁ P₂ : Polynomial (FramedDeformation.Trc E' K)) (r : OE E'),
  P₁.Monic → P₂.Monic → P₁.natDegree = m → P₂.natDegree = m → NormFunctor.mkT E' K r = Polynomial.resultant P₁ P₂ m m →
  ‖(p : Ql p)‖ ^ a₂ ≤ ‖(r : Ql p)‖ → ∃ A B : Polynomial (FramedDeformation.Trc E' K), A * P₁ + B * P₂ = Polynomial.C ((p : FramedDeformation.Trc E' K) ^ a₂)
def TwistedTraceTransfer : Prop := ∀ (m : ℕ) (F : Fld) (p : ℕ) [Fact p.Prime] (a₀ K K' : ℕ) (E' : Cf p) (R' : Rep m (Ol p)) (g₁ : Fin m × Fin m → G)
  (ρ ρθ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (θ : G → (FramedDeformation.Trc E' K)ˣ) (h : K' ≤ K), 0 < m →
  (m.factorial ^ m * p ^ a₀ : ℕ) ∣ p ^ (K - K') → IsHom (Gal F) ρ → IsHom (Gal F) ρθ → IsHom (Gal F) θ →
  RepGramDetValuationLe F R' a₀ g₁ → RepCongruentModPrimePow F (a₀ + 1) ρ R' →
  (∀ g ∈ Gal F, truncationReduction₂ E' (Nat.sub_le K a₀) (ρθ g).trace = truncationReduction₂ E' (Nat.sub_le K a₀) ((θ g : FramedDeformation.Trc E' K) * (ρ g).trace)) →
  ∀ g ∈ Gal F, (((θ g : FramedDeformation.Trc E' K) • ρ g).charpoly.map (truncationReduction₂ E' h) = (ρθ g).charpoly.map (truncationReduction₂ E' h)) ∧
    (∀ y ∈ Gal F, truncationReduction₂ E' h (ρθ (g * y)).trace = truncationReduction₂ E' h ((θ (g * y) : FramedDeformation.Trc E' K) * (ρ (g * y)).trace)) ∧
    ((ρθ g).map (truncationReduction₂ E' h) = (Matrix.scalar (Fin m) (θ g : FramedDeformation.Trc E' K)).map (truncationReduction₂ E' h) →
      (ρ g).map (truncationReduction₂ E' (le_trans (Nat.sub_le K' a₀) h)) = 1)
def DisjointRootsBezoutOne : Prop := ∀ (m : ℕ) (F : Fld) (p : ℕ) [Fact p.Prime] (K : ℕ) (E' : Cf p) (R : Rep m (Ol p))
  (ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (t : Fin m → OE E') (g : G), 0 < K → g ∈ Gal F → RepCongruentModPrimePow F 1 ρ R →
  (∀ s β, (AutomorphyLiftingStatement.gen R g).val.charpoly.IsRoot β → ‖((t s : OE E') : Ql p) - β‖ = 1) →
  ∃ U V : Polynomial (FramedDeformation.Trc E' K), U * (∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (t s)))) + V * (ρ g).charpoly = 1
def RootNear : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (E' : Cf p) (A : Polynomial (Ql p)) (t : Fin m → OE E'), 0 < m → A.Monic →
  A.natDegree = m → (∀ i, ‖A.coeff i‖ ≤ 1) →
  (∀ k : Fin m, ‖((NormFunctor.elementarySymmetricValue (fun s => (t s : OE E')) ((k : ℕ) + 1) : OE E') : Ql p) - (-1) ^ ((k : ℕ) + 1) * A.coeff (m - ((k : ℕ) + 1))‖ < 1) →
  ∀ s, ∃ α : Ql p, A.IsRoot α ∧ ‖((t s : OE E') : Ql p) - α‖ < 1
def WeightedPointsKillIdealReduction : Prop := LGp → LGq → LGb → FaceAnnihilatorSplitPolynomial → PairRes → ResultantBezoutPrimePower → TrEq → TwistedTraceTransfer → CycEx → NewtonPowerSumsCharpolyWithLoss → KillDiv → ProductIdealAnnihilationHalfPrecision → SplitVariableAnnihilation →
  UBd → XiBd → ConjugateDualExists → UnrTr → TwistedTorsionConditionTransfer → DisjointRootsBezoutOne → RootNear → HeckePullbackFormalProperties → WeightedPointsKillIdeal
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
section defs
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime]
def twE (m q : ℕ) (S' : Finset (Pl L)) (w : Fin q → Pl L) {E : Cf l} (c : Pl L → (OE E)ˣ) :
    MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) :=
  (aeval (Sum.elim (fun x => C ((c x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)) : (OE E)ˣ) : OE E) *
      X (Sum.inl x))
    (Sum.elim (fun z => X (Sum.inr (Sum.inl z)))
      (Sum.elim (fun z => C ((c (w z.1) ^ ((z.2 : ℕ) + 1) : (OE E)ˣ) : OE E) * X (Sum.inr (Sum.inr (Sum.inl z))))
        fun z => C ((c (cP (w z.1)) ^ (z.2 : ℕ) : (OE E)ˣ) : OE E) * X (Sum.inr (Sum.inr (Sum.inr z))))))).toRingHom
def HasLiftValuationLe {E E' : Cf l} {K : ℕ} {ι : Type} (x : MvPolynomial ι (OE E) →+* Trc E' K) (e : ℕ) (t : MvPolynomial ι (OE E)) : Prop :=
  ∃ o : OE E', NormFunctor.mkT E' K o = x t ∧ ‖(l : Ql l)‖ ^ e ≤ ‖(o : Ql l)‖
end defs
def TwEMap : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m q : ℕ) [Fact l.Prime] (S' : Finset (Pl L)) (w : Fin q → Pl L)
  (E : Cf l) (c : Pl L → (OE E)ˣ) (cv : Pl L → (Ol l)ˣ), (∀ v, integersInclusion E (c v : OE E) = (cv v : Ol l)) →
  ∀ t : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E), (twE m q S' w c t).map (integersInclusion E) = heckeOperatorScaling l m q S' w cv (t.map (integersInclusion E)) ∧
    t.vars = (twE m q S' w c t).vars
def DeepLevelAnnihilation₂ : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m q : ℕ) [Fact l.Prime] (E₀ : Fld) (S' : Finset (Pl L))
  (E E' : Cf l) (K K' N e₁ e₂ : ℕ) (h : K' ≤ K) (x : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K) (g : HeckeRingGLAwayS l m S')
  (V A : Ideal (HeckeRingGLAwayS l m S')), 0 < N → N * (K' + e₁ + e₂) ≤ K →
  KillsSplitPolynomials E₀ x (((Ideal.span {g} * V * A).map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q S')) ^ N) →
  (∃ g' : MvPolynomial (IxG m S') (OE E), g'.map (integersInclusion E) = g ∧ (∀ v ∈ g'.vars, SpV E₀ v) ∧
    HasLiftValuationLe (x.comp (rename Sum.inl).toRingHom) e₁ g') →
  (∃ a : MvPolynomial (IxG m S') (OE E), a.map (integersInclusion E) ∈ A ∧ (∀ v ∈ a.vars, SpV E₀ v) ∧
    HasLiftValuationLe (x.comp (rename Sum.inl).toRingHom) e₂ a) →
  KillP (SpV E₀) ((truncationReduction₂ E' h).comp (x.comp (rename Sum.inl).toRingHom)) V
def ProductFamilyAnnihilation : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m q : ℕ) [Fact l.Prime] (E₀ : Fld) (S' : Finset (Pl L))
  (E E' : Cf l) (K K' N e₁ e₂ : ℕ) (h : K' ≤ K) (x : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K) (g : HeckeRingGLAwayS l m S')
  (V₁ V₂ A : Ideal (HeckeRingGLAwayS l m S')), 0 < N → N * (2 * K' + e₁ + e₂) ≤ K →
  KillsSplitPolynomials E₀ x (((Ideal.span {g} * V₁ * V₂ * A).map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles l m q S')) ^ N) →
  (∃ g' : MvPolynomial (IxG m S') (OE E), g'.map (integersInclusion E) = g ∧ (∀ v ∈ g'.vars, SpV E₀ v) ∧
    HasLiftValuationLe (x.comp (rename Sum.inl).toRingHom) e₁ g') →
  (∃ a : MvPolynomial (IxG m S') (OE E), a.map (integersInclusion E) ∈ A ∧ (∀ v ∈ a.vars, SpV E₀ v) ∧
    HasLiftValuationLe (x.comp (rename Sum.inl).toRingHom) e₂ a) →
  KillP (SpV E₀) ((truncationReduction₂ E' h).comp (x.comp (rename Sum.inl).toRingHom)) V₁ ∨
    KillP (SpV E₀) ((truncationReduction₂ E' h).comp (x.comp (rename Sum.inl).toRingHom)) V₂
def TwistedAnnihilation : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m q : ℕ) [Fact l.Prime] (E₀ : Fld) (S' : Finset (Pl L))
  (w : Fin q → Pl L) (E E' : Cf l) (c : Pl L → (OE E)ˣ) (cv : Pl L → (Ol l)ˣ) (K K' N e₁ e₂ e₃ : ℕ) (h : K' ≤ K)
  (x : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K) (g : HeckeRingGLAwayS l m S') (u : HeckeRingGLTaylorWiles l m q S') (V : Ideal (HeckeRingGLTaylorWiles l m q S'))
  (A : Ideal (HeckeRingGLAwayS l m S')), (∀ v, integersInclusion E (c v : OE E) = (cv v : Ol l)) → 0 < N → N * (K' + e₃ + e₁ + e₂) ≤ K →
  KillsSplitPolynomials E₀ x ((Ideal.span {heckeOperatorScaling l m q S' w cv (rename Sum.inl g)} * (Ideal.span {u} * V).map (heckeOperatorScaling l m q S' w cv) *
    A.map (rename Sum.inl)) ^ N) →
  (∃ g' : MvPolynomial (IxG m S') (OE E), g'.map (integersInclusion E) = g ∧ (∀ v ∈ g'.vars, SpV E₀ v) ∧
    HasLiftValuationLe (x.comp ((twE m q S' w c).comp (rename Sum.inl).toRingHom)) e₁ g') →
  (∃ a : MvPolynomial (IxG m S') (OE E), a.map (integersInclusion E) ∈ A ∧ (∀ v ∈ a.vars, SpV E₀ v) ∧
    HasLiftValuationLe (x.comp (rename Sum.inl).toRingHom) e₂ a) →
  (∃ u' : MvPolynomial (TaylorWilesVariableIndexGL m q S') (OE E), u'.map (integersInclusion E) = u ∧ (∀ v ∈ u'.vars, SpQ (F := L) (S := S') E₀ v) ∧
    HasLiftValuationLe (x.comp (twE m q S' w c)) e₃ u') →
  KillP (SpQ E₀) ((truncationReduction₂ E' h).comp (x.comp (twE m q S' w c))) V
def HeckeResultantValuationBound {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (m : ℕ) {S : Finset (Pl F)} {E E' : Cf p} {K : ℕ}
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (w : Pl F) (u : (FramedDeformation.Trc E' K)ˣ) (j : ℤ) (a₂ : ℕ) : Prop :=
  ∃ r : OE E', NormFunctor.mkT E' K r = Polynomial.resultant (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true))
    ((UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)).comp
      (Polynomial.C ((u ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * Polynomial.X)) m m ∧
    ‖(p : Ql p)‖ ^ a₂ ≤ ‖(r : Ql p)‖
def GaloisPointResultantBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (E : Cf p) (R' R₂ : Rep m (Ol p)) (g₁ g₂ : Fin m × Fin m → G) (χ : G →* ℤ_[p]ˣ) (c : ℕ) (j₀ : ℤ),
  UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 2 → FiniteDimensional ℚ_[p] E → IsCyc F χ → IsRep (Gal F) R' → IsRep (Gal F) R₂ →
  (∀ g ∈ Gal F, ∀ i i', (AutomorphyLiftingStatement.gen R' g).val i i' ∈ OE E ∧ (AutomorphyLiftingStatement.gen R₂ g).val i i' ∈ OE E) → RepGramDetValuationLe F R' a₀ g₁ → RepGramDetValuationLe F R₂ a₀ g₂ →
  ∀ M K' a₂ : ℕ, e + a₀ + 1 ≤ M → ∃ K₀ : ℕ, ∀ (K : ℕ) (hK : K' ≤ K), K₀ ≤ K → ∀ (S : Finset (Pl F)) (E' : Cf p) (hE : E ≤ E')
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : ℤ → Type) (_ : ∀ j, Fintype (J j))
    (Xf : ∀ j, J j → GPt p ι E₀ (2 * m) S), OkS p S → IsIntegersAlgebraMap hE x → (∀ j i, UnrOff S (Xf j i).r) →
    (∀ j, j₀ ≤ j → j ≤ j₀ + 2 * m + 1 → KillP (SpV E₀) x ((galoisPointVanishingIdeal p ι (Xf j)).map (siegelSatake p m S j))) →
    HeckeValuesNearTrace E₀ c M x true R' → HeckeValuesNearTrace E₀ c M x false R₂ →
    (∀ j, j₀ ≤ j → j ≤ j₀ + 2 * m + 1 → ∃ (w : Pl F) (u : (FramedDeformation.Trc E' K)ˣ), w ∈ ComparisonPlaces₃ p c E₀ S ∧
      (∀ k : ℕ, 0 < k → k ≤ m → ¬ p ^ (c + m + 1) ∣ Ideal.absNorm w.asIdeal ^ (2 * k) - 1) ∧
      (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) ∧ HeckeResultantValuationBound m x w u j a₂) →
    ∃ (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K')) (κ : G → (FramedDeformation.Trc E' K')ˣ), Trip F χ ρ ρ₂ κ ∧
      (∀ j, TrId E₀ S (fun w => truncationReduction₂ E' hK (xv x w true 1)) (fun w => truncationReduction₂ E' hK (xv x (cP w) false 1)) ρ ρ₂ κ j) ∧
      (∀ (w : Pl F) (P : Ideal Zb), w ∉ S → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1 ∧ ρ₂ g = 1) ∧
      RepCongruentModPrimePow F (M - e) ρ R' ∧ RepCongruentModPrimePow F (M - e) ρ₂ R₂ ∧
      (∀ w ∈ ComparisonPlaces₃ p c E₀ S, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
        ((ρ φ⁻¹).trace = truncationReduction₂ E' hK (xv x w true 1) ∧ (ρ₂ φ⁻¹).trace = truncationReduction₂ E' hK (xv x (cP w) false 1)) ∧
        ((∀ k : ℕ, 0 < k → k ≤ m → ¬ p ^ (c + m + 1) ∣ Ideal.absNorm w.asIdeal ^ (2 * k) - 1) →
          (ρ φ⁻¹).charpoly = (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)).map (truncationReduction₂ E' hK) ∧
          (ρ₂ φ⁻¹).charpoly = (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)).map (truncationReduction₂ E' hK))) ∧
      ∀ j, j₀ ≤ j → j ≤ j₀ + 2 * m + 1 → TwistedPairSpanContainsPrimePow F (a₀ + a₂) ρ ρ₂ κ j
def TorsionBoxOfKilledFamily : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (C : FramedDeformation.LocalRepCondition p (2 * m)) (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol p) → Prop) (χ : G →* ℤ_[p]ˣ) (χ' : G → (Ol p)ˣ) (a : ℕ)
  (S : Finset (Pl F)) (K : ℕ) (E E' : Cf p) (hE : E ≤ E') (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : Type) [Fintype J]
  (Y : J → GPt p ι E₀ (2 * m) S) (j : ℤ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (P : Ideal Zb),
  0 < m → UnitarySimilitudeShimura.Base F E₀ → FiniteDimensional ℚ_[p] E → IsCyc F χ → (∀ g, ((χ' g : Ol p) : Ql p) = sQ χ g) → OkS p S → IsIntegersAlgebraMap hE x →
  (∀ i, C F P (Y i).r) → KillP (SpV E₀) x ((galoisPointVanishingIdeal p ι Y).map (siegelSatake p m S j)) → Trip F χ ρ ρ₂ κ →
  TrId E₀ S (fun w => xv x w true 1) (fun w => xv x (cP w) false 1) ρ ρ₂ κ j → TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j →
  (∀ r : Rep (2 * m) (Ol p), C F P r → IsRep (AutomorphyLiftingStatement.loc F P) r) →
  (∀ r : Rep (2 * m) (Ol p), C F P r → ∀ σ : Rep (2 * m) (Ol p), IsRep (AutomorphyLiftingStatement.loc F P) σ →
    (∀ g ∈ AutomorphyLiftingStatement.loc F P, (AutomorphyLiftingStatement.gen σ g).val = (((χ' g ^ (-((m : ℤ) + j)) : (Ol p)ˣ) : Ol p) : Ql p) • (AutomorphyLiftingStatement.gen r g).val) →
    Bx (2 * m) F P σ) →
  torsionBoxOf m Bx F P E' (K - a) (fun g => (ρ g).map (truncationReduction₂ E' (Nat.sub_le K a)))
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
structure WeightedPointData (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) where
  ι : Ql l ≃+* ℂ
  J : LvJ L m
  S : Finset (Pl L)
  S₂ : Finset (Pl L)
  E₀ : Fld
  R' : Rep m (Ol l)
  cv : Pl L → (Ol l)ˣ
  θ : G → (Ol l)ˣ
  q₂ : Pl L
  Q₂ : Ideal Zb
  l₂ : ℕ
  cx : G
  m₀ : Pl L → ℕ
  c : ℕ
  E : Cf l
  θ' : IxS m S → OE E
  T : Finset (Ideal Zb)
  one : 1 < m
  mu : ∀ z : Qb, z ^ l = 1 → z ∈ L
  fld : AdmissibleFieldData l m L E₀ S
  good : IsHyperspecialOutsideLevel l J S
  rep : IsRep (Gal L) R'
  unr : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R'
  gram : ChangeOfWeight.CyclotomicGramBound L a R'
  hcx : AutomorphicRepresentationsGL.IsCx cx
  pos : 0 < δ₀ ∧ 0 < l₂
  hq₂ : q₂ ∉ S ∧ cP q₂ ≠ q₂ ∧ TameTaylorWilesSystems.Ov q₂ Q₂ ∧ S₂ = insert q₂ (insert (cP q₂) S)
  sym : ∀ v, m₀ (cP v) = m₀ v
  cvp : ∀ w, cv w ^ l₂ = 1
  cvθ : ∀ w P φ, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → IsFrob L P φ → cv w = θ φ⁻¹
  θm : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h
  θp : ∀ g ∈ Gal L, θ g ^ l₂ = 1
  θs : ∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1
  θu : ∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1
  big : IsLargePrimeExponent L l c 2
  fin : FiniteDimensional ℚ_[l] E
  int : ∀ g ∈ Gal L, ∀ i j, (AutomorphyLiftingStatement.gen R' g).val i j ∈ OE E
  root : ∀ z : Ql l, z ^ l₂ = 1 → z ∈ OE E
  heckeValue₂ : ∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)
  out : ∀ w P, TameTaylorWilesSystems.Ov w P → (PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L) T P ↔ w ∉ S)
section defs
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ}
structure WeightedPointGaloisData (D : WeightedPointData L l m a δ₀) where
  χ : G →* ℤ_[l]ˣ
  g₁ : Fin m × Fin m → G
  g₂ : Fin m × Fin m → G
  R₂ : Rep m (Ol l)
  Rt : Rep m (Ol l)
  R₂t : Rep m (Ol l)
  cE : Pl L → (OE D.E)ˣ
  cyc : IsCyc L χ
  inv : ∀ g, sQ χ g * eps l g = 1
  base : UnitarySimilitudeShimura.Base L D.E₀ ∧ UnitaryTraceFormula.IsLargeCMField L (2 * m) ∧ OkS l D.S ∧ OkS l D.S₂
  conj : D.cx * D.cx = 1 ∧ ∀ g ∈ Gal L, D.cx * g * D.cx ∈ Gal L
  rep : IsRep (Gal L) R₂ ∧ IsRep (Gal L) Rt ∧ IsRep (Gal L) R₂t
  int : ∀ g ∈ Gal L, ∀ i j, (AutomorphyLiftingStatement.gen R₂ g).val i j ∈ OE D.E ∧ (AutomorphyLiftingStatement.gen Rt g).val i j ∈ OE D.E ∧ (AutomorphyLiftingStatement.gen R₂t g).val i j ∈ OE D.E
  gram : RepGramDetValuationLe L D.R' a g₁ ∧ RepGramDetValuationLe L R₂ a g₂ ∧ RepGramDetValuationLe L Rt a g₁ ∧ RepGramDetValuationLe L R₂t a g₂
  dual : ∀ g ∈ Gal L, (AutomorphyLiftingStatement.gen R₂ g).val = sQ χ g ^ (m - 1) • (AutomorphyLiftingStatement.gen D.R' (D.cx * g⁻¹ * D.cx)).val.transpose
  tw1 : ∀ g ∈ Gal L, (AutomorphyLiftingStatement.gen Rt g).val = ((D.θ g : Ol l) : Ql l) • (AutomorphyLiftingStatement.gen D.R' g).val
  tw2 : ∀ g ∈ Gal L, (AutomorphyLiftingStatement.gen R₂t g).val = ((((D.θ (D.cx * g * D.cx))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) • (AutomorphyLiftingStatement.gen R₂ g).val
  hcE : ∀ v, integersInclusion D.E (cE v : OE D.E) = (D.cv v : Ol l)
structure WeightedPointLevelData (D : WeightedPointData L l m a δ₀) (q : ℕ) where
  n : ℕ
  b : ℕ
  Q : TaylorWilesPrimes q
  Y : TaylorWilesLevelData₂ (l := l) D.E D.J D.S q n
  le : b ≤ n
  ok : Q.Ok l n (PolarisedDeformation.kp L) L D.T
  tw : TwOf Y Q (placesOverSplitPrimes D.E₀ L)
  two : IsTaylorWilesData D.S₂ (l ^ n) Y.w Y.ϖ Y.u Q.P Q.φ Q.τ
  sep : ∀ i, Dec (Q.P i) ≤ Gal L ∧ SepAt D.R' D.θ D.cx (Q.φ i) ∧ δ₀ ≤ ‖(AutomorphyLiftingStatement.gen D.R' (Q.φ i)).val.charpoly.discr‖
  spl : ∀ i, UnitarySimilitudeShimura.SplitE D.E₀ (Y.w i) ∧ UnitarySimilitudeShimura.SplitE D.E₀ (cP (Y.w i)) ∧ l ^ (n + 2) ∣ Ideal.absNorm (Y.w i).asIdeal - 1 ∧
    l ^ (n + 2) ∣ Ideal.absNorm (cP (Y.w i)).asIdeal - 1
variable {D : WeightedPointData L l m a δ₀} {q : ℕ}
abbrev WeightedPointLevelData.S1 (V : WeightedPointLevelData D q) : Finset (Pl L) := addTaylorWilesPlaces D.S V.Y.w
abbrev WeightedPointLevelData.S2 (V : WeightedPointLevelData D q) : Finset (Pl L) := addTaylorWilesPlaces D.S₂ V.Y.w
def WeightedPointLevelData.IsAuxiliaryPrime (V : WeightedPointLevelData D q) (ℓ : ℕ) : Prop := ℓ.Prime ∧ MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ ¬ l ^ (D.c + 1) ∣ ℓ ^ 2 - 1 ∧ ∀ v ∈ V.S2, (ℓ : 𝓞 L) ∉ v.asIdeal
structure PP (V : WeightedPointLevelData D q) (r : ℝ) {E' : Cf l} (hE : D.E ≤ E') {K : ℕ} (x : V.Y.T₁ →+* Trc E' K) (t δ : Fin q × Fin m → OE E') : Prop where
  le : K ≤ V.b
  fin : FiniteDimensional ℚ_[l] E'
  lin : ∀ o, x (C o) = mkT E' K (incO hE o)
  unit : ∀ z, IsUnit (t z)
  cen : ∀ u ∈ centralHeckeMonoid V.Y, IsUnit (x u)
  variableValueEq : ∀ z, x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)
  up : ∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr z))) = mkT E' K (∏ s ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), t (z.1, s))
  near : ∀ i, (V.Y.inj i).1.1 ∈ heckeComparisonPlaces₂ l D.c D.E₀ L ∪ Set.range (fun i => cP (V.Y.w i)) →
    HasRepresentativeNear r (x (X (Sum.inl i))) (D.θ' (V.Y.inj i))
  nearT : ∀ z : Fin q × Fin m, ‖((elementarySymmetricValue (fun s => t (z.1, s)) (z.2.val + 1) : OE E') : Ql l) - D.θ' (V.Y.sph z)‖ ≤ r
variable {E' : Cf l} {K : ℕ}
def yP (V : WeightedPointLevelData D q) (S₁ : Finset (Pl L)) (x : V.Y.T₁ →+* Trc E' K) : MvPolynomial (IxG m S₁) (OE D.E) →+* Trc E' K :=
  (extendHeckePoint V.Y S₁ x).comp (rename Sum.inl).toRingHom
def twistedTaylorWilesHeckePoint (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) (x : V.Y.T₁ →+* Trc E' K) : MvPolynomial (TaylorWilesVariableIndexGL m q V.S2) (OE D.E) →+* Trc E' K :=
  (extendHeckePoint V.Y V.S2 x).comp (twE m q V.S2 V.Y.w A.cE)
def twistedSphericalHeckePoint (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) (x : V.Y.T₁ →+* Trc E' K) : MvPolynomial (IxG m V.S2) (OE D.E) →+* Trc E' K :=
  (twistedTaylorWilesHeckePoint A V x).comp (rename Sum.inl).toRingHom
def BlockResultantValuationLe {S₁ : Finset (Pl L)} {E : Cf l} (y : MvPolynomial (IxG m S₁) (OE E) →+* Trc E' K) (w : Pl L) (j : ℤ) (e : ℕ) : Prop :=
  ∀ u : (Trc E' K)ˣ, (u : Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → ∃ o : OE E', mkT E' K o =
    Polynomial.resultant (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y w true))
      ((UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y (cP w) false)).comp
        (Polynomial.C ((u ^ ((m : ℤ) + 2 * j) : (Trc E' K)ˣ) : Trc E' K) * Polynomial.X)) m m ∧ ‖(l : Ql l)‖ ^ e ≤ ‖(o : Ql l)‖
def GenericityValuationBound (E₀ : Fld) {S₁ : Finset (Pl L)} {E : Cf l} (y : MvPolynomial (IxG m S₁) (OE E) →+* Trc E' K) (ℓ : ℕ) (j : ℤ) (e : ℕ) : Prop :=
  (∃ g' : MvPolynomial (IxG m S₁) (OE E), g'.map (integersInclusion E) = twistedSatakeGeneric l m S₁ j ℓ ∧ (∀ v ∈ g'.vars, SpV E₀ v) ∧ HasLiftValuationLe y e g') ∧
  (∃ g' : MvPolynomial (IxG m S₁) (OE E), g'.map (integersInclusion E) = siegelSatake l m S₁ j (gen l (2 * m) S₁ ℓ) ∧ HasLiftValuationLe y e g') ∧
  ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → BlockResultantValuationLe y w j e
def Killed (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) {iw : Prop} {A₀ B' : ℕ}
    (R : GaloisPointFamilies D.ι D.E₀ iw m A₀ B' (2 * m + 1) V.b D.S D.S₂ D.m₀ V.Y.w V.Q.φ V.Q.τ) (x : V.Y.T₁ →+* Trc E' K) : Prop :=
  (∀ j : ℕ, A₀ ≤ j → j ≤ A₀ + 2 * m + 1 → KillP (SpV D.E₀) (yP V V.S1 x) ((galoisPointVanishingIdeal l D.ι R.X₀).map (siegelSatake l m V.S1 j)) ∧
    KillP (SpQ D.E₀) (twistedTaylorWilesHeckePoint A V x) ((vanishingIdealTaylorWiles R.X₁).map (satakeTaylorWiles l m q V.S2 V.Y.w j))) ∧
  ∀ v ∈ UnitaryTraceFormula.ovP L l, ∃ s, KillP (SpV D.E₀) (yP V V.S1 x) ((galoisPointVanishingIdeal l D.ι (R.Xa v s)).map (siegelSatake l m V.S1 (R.ja v s)))
structure NearGaloisTriple (χ : G →* ℤ_[l]ˣ) (E₀ : Fld) (c M : ℕ) {S₁ : Finset (Pl L)} {E : Cf l} (y : MvPolynomial (IxG m S₁) (OE E) →+* Trc E' K)
    (R₁ R₂ : Rep m (Ol l)) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (Trc E' K)) (κ : G → (Trc E' K)ˣ) : Prop where
  smoothHomTriple₂ : Trip L χ ρ ρ₂ κ
  tid : ∀ j, TrId E₀ S₁ (fun w => xv y w true 1) (fun w => xv y (cP w) false 1) ρ ρ₂ κ j
  unr : ∀ (w : Pl L) (P : Ideal Zb), w ∉ S₁ → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal L, ρ g = 1 ∧ ρ₂ g = 1
  near : RepCongruentModPrimePow L M ρ R₁ ∧ RepCongruentModPrimePow L M ρ₂ R₂
  chp : ∀ w ∈ ComparisonPlaces₃ l c E₀ S₁, ∀ (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
    ((ρ φ⁻¹).trace = xv y w true 1 ∧ (ρ₂ φ⁻¹).trace = xv y (cP w) false 1) ∧
    (ρ φ⁻¹).charpoly = UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y w true) ∧
    (ρ₂ φ⁻¹).charpoly = UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv y (cP w) false)
def AtQ (V : WeightedPointLevelData D q) (x : V.Y.T₁ →+* Trc E' K) (t δ : Fin q × Fin m → OE E') (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)) : Prop :=
  ∀ i, (ρ (V.Q.φ i)⁻¹).charpoly = ∏ s, (Polynomial.X - Polynomial.C (mkT E' K (t (i, s)))) ∧
    (∀ k : ℕ, (ρ (V.Q.τ i) * ρ (V.Q.φ i)⁻¹ ^ k).trace = ∑ s, mkT E' K (δ (i, s)) * mkT E' K (t (i, s)) ^ k) ∧
    (∀ h ∈ Ine (V.Q.P i) ⊓ Gal L, ρ (D.cx * h * D.cx) = 1) ∧
    (ρ (D.cx * (V.Q.φ i)⁻¹ * D.cx)).charpoly =
      ∑ k : Fin (m + 1), Polynomial.C ((-1) ^ (k : ℕ) * x (tY V.Y (cP (V.Y.w i)) k)) * Polynomial.X ^ (m - k)
end defs
def ForAllWeightedPointData (Φ : ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ), WeightedPointData L l m a δ₀ → Prop) : Prop :=
  ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀), Φ L l m a δ₀ D
def BigEx : Prop := ∀ (L : Fld) [NumberField L] (l : ℕ), l.Prime → ∃ c₀, ∀ c ≥ c₀, IsLargePrimeExponent L l c 2
def AuxiliaryDataExists : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => Nonempty (WeightedPointGaloisData D)
def ReductionOfPoint : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K K' : ℕ)
  (h : K' ≤ K) (x : V.Y.T₁ →+* Trc E' K) t δ, PP V r hE x t δ → PP V r hE ((truncationReduction₂ E' h).comp x) t δ ∧
    (∀ S₁, yP V S₁ ((truncationReduction₂ E' h).comp x) = (truncationReduction₂ E' h).comp (yP V S₁ x)) ∧ twistedTaylorWilesHeckePoint A V ((truncationReduction₂ E' h).comp x) = (truncationReduction₂ E' h).comp (twistedTaylorWilesHeckePoint A V x) ∧
    OkS l V.S1 ∧ OkS l V.S2
def PointNearRepresentation : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, 0 < M → M ≤ K → r ≤ ‖(l : Ql l)‖ ^ M → PP V r hE x t δ →
    (∀ S₁, V.S1 ⊆ S₁ → OkS l S₁ → IsIntegersAlgebraMap hE (yP V S₁ x) ∧ HeckeValuesNearTrace D.E₀ D.c M (yP V S₁ x) true D.R' ∧ HeckeValuesNearTrace D.E₀ D.c M (yP V S₁ x) false A.R₂) ∧
    IsIntegersAlgebraMap hE (twistedTaylorWilesHeckePoint A V x) ∧ IsIntegersAlgebraMap hE (twistedSphericalHeckePoint A V x) ∧ HeckeValuesNearTrace D.E₀ D.c M (twistedSphericalHeckePoint A V x) true A.Rt ∧ HeckeValuesNearTrace D.E₀ D.c M (twistedSphericalHeckePoint A V x) false A.R₂t
def PointFactorValuationBound : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (A₀ B' ℓ a₂ : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E')
  (K : ℕ) (x : V.Y.T₁ →+* Trc E' K) t δ (g : MvPolynomial V.Y.I (OE D.E)), V.IsAuxiliaryPrime ℓ → IsClearedGenericElement V.Y D.E₀ A₀ B' V.S2 D.cv ℓ g →
  PP V r hE x t δ → a₂ < K → (∃ o : OE E', mkT E' K o = x (rename Sum.inl g) ∧ ‖(l : Ql l)‖ ^ a₂ ≤ ‖(o : Ql l)‖) →
  ∀ j, OkJ m A₀ (B' + A₀ + 3 * m + 1) j → GenericityValuationBound D.E₀ (yP V V.S1 x) ℓ j a₂ ∧ GenericityValuationBound D.E₀ (yP V V.S2 x) ℓ j a₂ ∧ GenericityValuationBound D.E₀ (twistedSphericalHeckePoint A V x) ℓ j a₂
def TwistedPointCriterion : Prop := ∀ (l m : ℕ) [Fact l.Prime] (δ₀ : ℝ), 0 < δ₀ → ∃ (cΞ : ℕ) (r₀ : ℝ), 0 < r₀ ∧ ∀ (L : Fld) [NumberField L] [IsCMField L]
  (a : ℕ) (D : WeightedPointData L l m a δ₀) (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, r ≤ r₀ → ‖(l : Ql l)‖ ^ K ≤ r₀ → PP V r hE x t δ →
  ∃ (t' : Fin q × Fin m → OE E') (b2 : Fin q × Fin (m + 1) → OE E'),
    (∀ z, t' z = incO hE (A.cE (V.Y.w z.1)) * t z) ∧
    (∀ z, mkT E' K (b2 z) = mkT E' K (incO hE (A.cE (cP (V.Y.w z.1)))) ^ (z.2 : ℕ) * x (tY V.Y (cP (V.Y.w z.1)) z.2)) ∧
    (∀ z, twistedTaylorWilesHeckePoint A V x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)) ∧
    (∀ z : Fin q × Fin m, twistedTaylorWilesHeckePoint A V x (X (Sum.inr (Sum.inr (Sum.inl z)))) =
      mkT E' K (∏ s ∈ (Finset.univ : Finset (Fin m)).filter (fun s => s ≤ z.2), t' (z.1, s))) ∧
    (∀ z, twistedTaylorWilesHeckePoint A V x (X (Sum.inr (Sum.inr (Sum.inr z)))) = mkT E' K (b2 z)) ∧
    (∀ i, (Ideal.absNorm (V.Y.w i).asIdeal : Trc E' K) = 1) ∧
    (∀ i s, ∃ α : Ql l, (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.IsRoot α ∧ ‖(t' (i, s) : Ql l) - α‖ < 1) ∧
    ∀ i, ‖(l : Ql l)‖ ^ cΞ ≤ ‖((xiQ (fun _ => (1 : OE E')) t' i * crossQ (2 * m + 1) (fun _ => (1 : (OE E')ˣ)) t' b2 i : OE E') : Ql l)‖
def PointKillsIdeal : Prop := ∀ (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ), 0 < δ₀ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (L : Fld) [NumberField L] [IsCMField L]
  (D : WeightedPointData L l m a δ₀) (A : WeightedPointGaloisData D) (q A₀ B' N₁ : ℕ) (iw : Prop), ∃ K₀ : ℕ → ℕ → ℕ, ∀ V : WeightedPointLevelData D q, ∃ bad : Finset ℕ, ∀ ℓ ∉ bad, V.IsAuxiliaryPrime ℓ →
  ∀ (R : GaloisPointFamilies D.ι D.E₀ iw m A₀ B' (2 * m + 1) V.b D.S D.S₂ D.m₀ V.Y.w V.Q.φ V.Q.τ) (a₂ K K' : ℕ) (h : K' ≤ K) (r : ℝ) (E' : Cf l)
    (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) t δ, K₀ a₂ K' ≤ K → r ≤ r₀ → PP V r hE x t δ →
    (∀ j, OkJ m A₀ (B' + A₀ + 3 * m + 1) j →
      GenericityValuationBound D.E₀ (yP V V.S1 x) ℓ j a₂ ∧ GenericityValuationBound D.E₀ (yP V V.S2 x) ℓ j a₂ ∧ GenericityValuationBound D.E₀ (twistedSphericalHeckePoint A V x) ℓ j a₂) →
    (R.All D.cv (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) ℓ N₁ fun S' I => KillsSplitPolynomials D.E₀ (extendHeckePoint V.Y S' x) I) → Killed A V R ((truncationReduction₂ E' h).comp x)
def PKillOf : Prop := DeepLevelAnnihilation₂ → ProductFamilyAnnihilation → TwistedAnnihilation → FaceAnnihilatorSplitPolynomial → UBd → TwistedPointCriterion → PointNearRepresentation → ReductionOfPoint → PointKillsIdeal
def GalP : Prop := ∀ (l : ℕ) [Fact l.Prime] (m a₀ : ℕ), 0 < m → ∃ e : ℕ, ∀ (L : Fld) [NumberField L] [IsCMField L]
  (ι : Ql l ≃+* ℂ) (E₀ : Fld) (E : Cf l) (R₁ R₂ : Rep m (Ol l)) (g₁ g₂ : Fin m × Fin m → G) (χ : G →* ℤ_[l]ˣ) (c : ℕ) (j₀ : ℤ),
  (∀ z : Qb, z ^ l = 1 → z ∈ L) → UnitarySimilitudeShimura.Base L E₀ → IsLargePrimeExponent L l c 2 → FiniteDimensional ℚ_[l] E → IsCyc L χ → IsRep (Gal L) R₁ →
  IsRep (Gal L) R₂ → (∀ g ∈ Gal L, ∀ i i', (AutomorphyLiftingStatement.gen R₁ g).val i i' ∈ OE E ∧ (AutomorphyLiftingStatement.gen R₂ g).val i i' ∈ OE E) →
  RepGramDetValuationLe L R₁ a₀ g₁ → RepGramDetValuationLe L R₂ a₀ g₂ → ∀ M K' : ℕ, a₀ + 1 ≤ M → ∃ K₀ : ℕ, ∀ (K : ℕ) (h : K' ≤ K), K₀ ≤ K →
  ∀ (S₁ : Finset (Pl L)) (E' : Cf l) (hE : E ≤ E') (y : MvPolynomial (IxG m S₁) (OE E) →+* Trc E' K) (J : Type) [Fintype J]
    (Xf : J → GPt l ι E₀ (2 * m) S₁), OkS l S₁ → IsIntegersAlgebraMap hE y → (∀ i, UnrOffQ S₁ (Xf i).r) →
    (∀ j, j₀ ≤ j → j ≤ j₀ + 2 * m + 1 → KillP (SpV E₀) y ((galoisPointVanishingIdeal l ι Xf).map (siegelSatake l m S₁ j))) →
    HeckeValuesNearTrace E₀ c (M + e) y true R₁ → HeckeValuesNearTrace E₀ c (M + e) y false R₂ →
    ∃ ρ ρ₂ κ, NearGaloisTriple χ E₀ c M ((truncationReduction₂ E' h).comp y) R₁ R₂ ρ ρ₂ κ ∧
      ∀ w ∈ ComparisonPlaces₃ l c E₀ S₁, ∀ (j : ℤ) (a₂ : ℕ), BlockResultantValuationLe y w j a₂ → TwistedPairSpanContainsPrimePow L (a₀ + a₂) ρ ρ₂ κ j
def GalPOf : Prop := LGp → LiftingTheExponentResidueCard → PairRes → ResultantBezoutPrimePower → GalP
def TaylorWilesFamilyAnnihilation : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (E' : Cf l) (K : ℕ) (x : V.Y.T₁ →+* Trc E' K)
  (J : Type) (X₁ : J → TaylorWilesGaloisPoint l D.ι D.E₀ (2 * m) q m (2 * m + 1) V.S2 V.Y.w V.Q.φ V.Q.τ) (j : ℤ),
  KillP (SpQ D.E₀) (twistedTaylorWilesHeckePoint A V x) ((vanishingIdealTaylorWiles X₁).map (satakeTaylorWiles l m q V.S2 V.Y.w j)) →
  KillP (SpV D.E₀) (twistedSphericalHeckePoint A V x) ((galoisPointVanishingIdeal l D.ι fun i => (X₁ i).toGPt).map (siegelSatake l m V.S2 j))
def TwistTransferBoundedLoss : Prop := ∀ (m : ℕ) (F : Fld) (p : ℕ) [Fact p.Prime] (a₀ K K' : ℕ) (E' : Cf p) (R' : Rep m (Ol p)) (g₁ : Fin m × Fin m → G)
  (ρ ρθ : G → Matrix (Fin m) (Fin m) (Trc E' K)) (θ : G → (Trc E' K)ˣ) (h : K' ≤ K), 0 < m →
  K' + m * m + a₀ ≤ K → IsHom (Gal F) ρ → IsHom (Gal F) ρθ → IsHom (Gal F) θ → RepGramDetValuationLe F R' a₀ g₁ → RepCongruentModPrimePow F (a₀ + 1) ρ R' →
  (∀ g ∈ Gal F, truncationReduction₂ E' (Nat.sub_le K a₀) (ρθ g).trace = truncationReduction₂ E' (Nat.sub_le K a₀) ((θ g : Trc E' K) * (ρ g).trace)) →
  ∀ g ∈ Gal F, (((θ g : Trc E' K) • ρ g).charpoly.map (truncationReduction₂ E' h) = (ρθ g).charpoly.map (truncationReduction₂ E' h)) ∧
    (∀ y ∈ Gal F, truncationReduction₂ E' h (ρθ (g * y)).trace = truncationReduction₂ E' h ((θ (g * y) : Trc E' K) * (ρ (g * y)).trace)) ∧
    ((ρθ g).map (truncationReduction₂ E' h) = (Matrix.scalar (Fin m) (θ g : Trc E' K)).map (truncationReduction₂ E' h) →
      (ρ g).map (truncationReduction₂ E' (le_trans (Nat.sub_le K' a₀) h)) = 1)
def WeightedPointUniformExistence : Prop := ∀ (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ), 0 < δ₀ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ a₃ : ℕ, ∃ Lq : ℕ,
  ∀ (L : Fld) [NumberField L] [IsCMField L] (D : WeightedPointData L l m a δ₀) (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M K K' : ℕ) (h : K' ≤ K) (r : ℝ)
    (E' : Cf l) (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) t δ (J : Type) [Fintype J]
    (X₁ : J → TaylorWilesGaloisPoint l D.ι D.E₀ (2 * m) q m (2 * m + 1) V.S2 V.Y.w V.Q.φ V.Q.τ) (j : ℤ) ρ ρ₂ κ σ σ₂ κ',
    K' + Lq ≤ K → a + 1 ≤ M → r ≤ r₀ → PP V r hE x t δ → NearGaloisTriple A.χ D.E₀ D.c M (yP V V.S1 x) D.R' A.R₂ ρ ρ₂ κ →
    NearGaloisTriple A.χ D.E₀ D.c M (twistedSphericalHeckePoint A V x) A.Rt A.R₂t σ σ₂ κ' → TwistedPairSpanContainsPrimePow L a₃ σ σ₂ κ' j →
    KillP (SpQ D.E₀) (twistedTaylorWilesHeckePoint A V x) ((vanishingIdealTaylorWiles X₁).map (satakeTaylorWiles l m q V.S2 V.Y.w j)) →
    AtQ V ((truncationReduction₂ E' h).comp x) t δ fun g => (ρ g).map (truncationReduction₂ E' h)
def TaylorWilesCompatibilityReduction : Prop := LGq → TrEq → TwistTransferBoundedLoss → TwistedPointCriterion → ResultantBezoutPrimePower → DisjointRootsBezoutOne → RootNear → PointNearRepresentation → ReductionOfPoint → WeightedPointUniformExistence
def PointTorsionCondition : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (iw : Prop) (B' : ℕ)
  (Bx : ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop) (M K K' a₃ : ℕ) (h : K' ≤ K) (E' : Cf l) (hE : D.E ≤ E')
  (y : MvPolynomial (IxG m V.S1) (OE D.E) →+* Trc E' K) (v : Pl L) (J : Type) [Fintype J] (Xa : J → GPt l D.ι D.E₀ (2 * m) V.S1)
  (j : ℤ) ρ ρ₂ κ, CyclotomicTwistLocalCondition (L := L) D.ι D.E₀ iw m B' Bx → K' + a₃ ≤ K → OkS l V.S1 → IsIntegersAlgebraMap hE y → v ∈ UnitaryTraceFormula.ovP L l → |j| ≤ B' →
  (∀ i, IsRegAlgConjSelfDualCuspidalPoint D.ι iw B' v (Xa i)) → NearGaloisTriple A.χ D.E₀ D.c M y D.R' A.R₂ ρ ρ₂ κ → TwistedPairSpanContainsPrimePow L a₃ ρ ρ₂ κ j →
  KillP (SpV D.E₀) y ((galoisPointVanishingIdeal l D.ι Xa).map (siegelSatake l m V.S1 j)) →
  ∀ P, TameTaylorWilesSystems.Ov v P → torsionBoxOf m Bx L P E' K' fun g => (ρ g).map (truncationReduction₂ E' h)
def PBoxOf : Prop := LGb → TwistedTorsionConditionTransfer → PointTorsionCondition
def PFin : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (𝒯 : NormFunctor.TorsionLocalCondition l (Fin m)) (ε r : ℝ) (M K K₁ K' : ℕ)
  (h₁ : K₁ ≤ K) (h : K' ≤ K₁) (E' : Cf l) (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) t δ ρ ρ₂ κ, PP V r hE x t δ →
  ‖(l : Ql l)‖ ^ M ≤ ε → NearGaloisTriple A.χ D.E₀ D.c M (yP V V.S1 ((truncationReduction₂ E' h₁).comp x)) D.R' A.R₂ ρ ρ₂ κ →
  AtQ V ((truncationReduction₂ E' h).comp ((truncationReduction₂ E' h₁).comp x)) t δ (fun g => (ρ g).map (truncationReduction₂ E' h)) →
  (∀ v ∈ UnitaryTraceFormula.ovP L l, ∀ P, TameTaylorWilesSystems.Ov v P → 𝒯 L P E' K' fun g => (ρ g).map (truncationReduction₂ E' h)) →
  TorsionRepOfLevel L D.T D.R' 𝒯 V.Q ε (fun z => mkT E' K' (t z)) (fun z => mkT E' K' (δ z)) (fun g => (ρ g).map (truncationReduction₂ E' h)) ∧
    (∀ i P φ, (V.Y.inj i).1.1 ∈ heckeComparisonPlaces₂ l D.c D.E₀ L → (V.Y.inj i).2.val = 0 → TameTaylorWilesSystems.Ov (V.Y.inj i).1.1 P → IsFrob L P φ →
      Cmn (x (X (Sum.inl i))) ((ρ φ⁻¹).map (truncationReduction₂ E' h)).trace) ∧
    ∀ i P φ, (V.Y.inj i).1.1 ∈ heckeComparisonPlaces₂ l D.c D.E₀ L ∪ Set.range (fun i => cP (V.Y.w i)) → TameTaylorWilesSystems.Ov (V.Y.inj i).1.1 P → IsFrob L P φ →
      Cmn (((-1) ^ ((V.Y.inj i).2.val + 1) * (Ideal.absNorm (V.Y.inj i).1.1.asIdeal : Trc E' K) ^
        (((V.Y.inj i).2.val + 1) * (V.Y.inj i).2.val / 2)) * x (X (Sum.inl i)))
        (((ρ φ⁻¹).map (truncationReduction₂ E' h)).charpoly.coeff (m - ((V.Y.inj i).2.val + 1)))
def ComparisonPlacesOverGoodPrime : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q),
  (∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ v ∈ V.S2, (ℓ : 𝓞 L) ∉ v.asIdeal) ∧
  ∀ ℓ, V.IsAuxiliaryPrime ℓ → ∃ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal ∧ w ∈ ComparisonPlaces₃ l D.c D.E₀ V.S1 ∧ w ∈ ComparisonPlaces₃ l D.c D.E₀ V.S2
def TwistedPointCriterionReduction : Prop := XiBd → RootNear → TwistedPointCriterion
def AuxiliaryDataExistsReduction : Prop := GoodOf → AuxiliaryDataExists
def PtWOf2 : Prop := BigEx → ComparisonPlacesOverGoodPrime → AuxiliaryDataExists → ReductionOfPoint → PointNearRepresentation → PointFactorValuationBound → PointKillsIdeal → GalP → TaylorWilesFamilyAnnihilation → WeightedPointUniformExistence → PointTorsionCondition → PFin → TaylorWilesDataComparison → WeightedPointsKillIdeal
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TruncationReductionNearness
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem truncationReduction_mk₅ (E' : Cf p) {K' K : ℕ} (h : K' ≤ K) (o : OE E') : truncationReduction₂ E' h (NormFunctor.mkT E' K o) = NormFunctor.mkT E' K' o :=
  Ideal.Quotient.factor_mk _ _

theorem norm_of_ne {E' : Cf p} {K : ℕ} (o : OE E') (h : NormFunctor.mkT E' K o ≠ 0) : ‖(p : Ql p)‖ ^ K ≤ ‖(o : Ql p)‖ := by
  by_contra hlt
  rw [not_le] at hlt
  apply h
  have hne : (((p : OE E') ^ K : OE E') : Ql p) ≠ 0 := by
    simpa using pow_ne_zero K (LocalLiftingRing.l_ne (l := p))
  have hd : (p : OE E') ^ K ∣ o := LocalLiftingRing.dvd_of_norm hne (by simpa using hlt.le)
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hd)

theorem linear_truncationReduction_comp {E E' : Cf p} (hE : E ≤ E') {K K' : ℕ} (h : K' ≤ K) {ι : Type} (x : MvPolynomial ι (OE E) →+* FramedDeformation.Trc E' K)
    (hx : IsIntegersAlgebraMap hE x) : IsIntegersAlgebraMap hE ((truncationReduction₂ E' h).comp x) := by
  intro o
  rw [RingHom.comp_apply, hx o, truncationReduction_mk₅]

theorem generic_truncationReduction_comp {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (h : K' ≤ K)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (ℓ : ℕ) (j₀ : ℤ) (cg : ℕ) (hx : GenericElementValuationLe x ℓ j₀ cg) :
    GenericElementValuationLe ((truncationReduction₂ E' h).comp x) ℓ j₀ cg := by
  intro j h1 h2
  obtain ⟨g, hg, o, ho, hn⟩ := hx j h1 h2
  exact ⟨g, hg, o, by rw [RingHom.comp_apply, ← ho, truncationReduction_mk₅], hn⟩

theorem xv_comp_rdK_eq {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (h : K' ≤ K)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (w : Pl F) (b : Bool) (i : ℕ) :
    xv ((truncationReduction₂ E' h).comp x) w b i = truncationReduction₂ E' h (xv x w b i) := by
  unfold xv
  split_ifs <;> simp

theorem near_truncationReduction_comp {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (h : K' ≤ K) (E₀ : Fld) (c M : ℕ)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (b : Bool) (R : Rep m (Ol p)) (hx : HeckeValuesNearTrace E₀ c M x b R) :
    HeckeValuesNearTrace E₀ c M ((truncationReduction₂ E' h).comp x) b R := by
  intro w hw P φ hP hφ
  obtain ⟨o, ho, hc⟩ := hx w hw P φ hP hφ
  exact ⟨o, by rw [xv_comp_rdK_eq, ← ho, truncationReduction_mk₅], hc⟩

theorem cong_eq (n : ℕ) (S : Finset (Pl F)) (m m₂ : Pl F → ℕ) (h : ∀ w ∈ S, m w = m₂ w) :
    cong n S m = cong n S m₂ := by
  unfold cong
  refine iInf_congr fun w => iInf_congr fun hw => ?_
  rw [h w hw]

end TruncationReductionNearness
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace FaceIndexCount
def faces (m : ℕ) : Finset (Finset ℕ) := (Finset.range m).powerset.filter (fun σ => σ.Nonempty ∧ ∀ j ∈ σ, 0 < j ∧ j < m)
def idx (m B : ℕ) : Finset (Finset ℕ × ℕ) := faces m ×ˢ Finset.range (B + 1)

theorem card_idx (m B : ℕ) : (idx m B).card ≤ 2 ^ m * (B + 1) := by
  unfold idx faces
  rw [Finset.card_product, Finset.card_range]
  apply Nat.mul_le_mul_right
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem mem_faces {m : ℕ} {σ : Finset ℕ} : σ ∈ faces m ↔ σ.Nonempty ∧ ∀ j ∈ σ, 0 < j ∧ j < m := by
  unfold faces
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun j hj => Finset.mem_range.2 (h.2 j hj).2, h⟩

end FaceIndexCount

open FaceIndexCount in
theorem faceAnnihilatorSplitPolynomial_of (hB : BdEx) : FaceAnnihilatorSplitPolynomial := by
  intro m F _ _ p _ E₀ E R' g₁ a₀ c cg B j₀ h1 h2 h3 h4 h5 h6
  obtain ⟨K₁, hK₁⟩ := hB m F p E₀ E R' g₁ a₀ c cg B j₀ h1 h2 h3 h4 h5 h6
  refine ⟨K₁, fun S m₀ hS hm₀ => ?_⟩
  obtain ⟨bad, hbad⟩ := hK₁ S m₀ hS hm₀
  refine ⟨bad, fun ℓ hℓ hb hsp K k E' hE m' A x hK hmS hmp hA hL hG hN => ?_⟩
  let m'' : Pl F → ℕ := fun w => if w ∈ S then m' w else m₀ w
  have hc : cong m S m'' = cong m S m' := TruncationReductionNearness.cong_eq m S m'' m' (fun w hw => by simp [m'', hw])
  have hoff : ∀ w ∉ UnitaryTraceFormula.ovP F p, m'' w = m₀ w := by
    intro w hw
    by_cases hwS : w ∈ S
    · simp [m'', hwS, hmS w hwS hw]
    · simp [m'', hwS]
  have hon : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m'' w := by
    intro w hw
    have hwS : w ∈ S := hS.2 hw
    simp [m'', hwS, hmp w hw]
  have key : ∀ z ∈ idx m B, ∃ t : MvPolynomial (IxG m S) (OE E), (∀ v ∈ t.vars, SpV E₀ v) ∧
      t.map (integersInclusion E) ∈ Module.annihilator (HeckeRingGLAwayS p m S) (HeckeCohomologyGL p A (cong m S m' ⊓ AutomorphicCohomology.standardParabolic F m z.1) k z.2) ∧
      ∃ o : OE E', NormFunctor.mkT E' K o = x t ∧ ‖(p : Ql p)‖ ^ K₁ ≤ ‖(o : Ql p)‖ := by
    intro z hz
    obtain ⟨hσ, hq⟩ := Finset.mem_product.1 hz
    obtain ⟨hne, hlt⟩ := mem_faces.1 hσ
    have hnk := hbad ℓ hℓ hb hsp K₁ k z.2 E' hE m'' z.1 A ((truncationReduction₂ E' hK).comp x) le_rfl hoff hon hA hne hlt
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)) (TruncationReductionNearness.linear_truncationReduction_comp hE hK x hL) (TruncationReductionNearness.generic_truncationReduction_comp hK x ℓ j₀ cg hG)
      (TruncationReductionNearness.near_truncationReduction_comp hK E₀ c (a₀ + 1) x true R' hN)
    unfold KillP at hnk
    simp only [not_forall] at hnk
    obtain ⟨t, ht, hm, hx⟩ := hnk
    rw [hc] at hm
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (x t)
    refine ⟨t, ht, hm, o, ho, TruncationReductionNearness.norm_of_ne o ?_⟩
    rw [← TruncationReductionNearness.truncationReduction_mk₅ E' hK]
    rw [show NormFunctor.mkT E' K o = x t from ho]
    exact hx
  choose! T hT using key
  choose! O hO using fun z (hz : z ∈ idx m B) => (hT z hz).2.2
  refine ⟨∏ z ∈ idx m B, T z, ?_, ?_, ∏ z ∈ idx m B, O z, ?_, ?_⟩
  · intro v hv
    obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_prod _ hv)
    exact (hT z hz).1 v hvz
  · rw [map_prod]
    unfold faceAnnihilator
    refine le_sSup (s := {I | KillsFaceCohomology A m' k B I}) (a := Ideal.span {∏ z ∈ idx m B, (T z).map (integersInclusion E)}) ?_
      (Ideal.subset_span rfl)
    intro σ hne hlt q hq s hs v
    have hz : (σ, q) ∈ idx m B :=
      Finset.mem_product.2 ⟨mem_faces.2 ⟨hne, hlt⟩, Finset.mem_range.2 (Nat.lt_succ_of_le hq)⟩
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun z => (T z).map (integersInclusion E)) hz
    have hmem : ∏ z ∈ idx m B, (T z).map (integersInclusion E) ∈
        Module.annihilator (HeckeRingGLAwayS p m S) (HeckeCohomologyGL p A (cong m S m' ⊓ AutomorphicCohomology.standardParabolic F m σ) k q) := by
      rw [hd]
      exact Ideal.mul_mem_right _ _ (hT _ hz).2.1
    have hs' := (Ideal.span_singleton_le_iff_mem _).2 hmem hs
    exact Module.mem_annihilator.1 hs' v
  · rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun z hz => (hO z hz).1
  · have hco : ((∏ z ∈ idx m B, O z : OE E') : Ql p) = ∏ z ∈ idx m B, (O z : Ql p) := map_prod (OE E').subtype _ _
    rw [hco, norm_prod]
    calc ‖(p : Ql p)‖ ^ (K₁ * 2 ^ m * (B + 1)) ≤ ‖(p : Ql p)‖ ^ (K₁ * (idx m B).card) :=
          pow_le_pow_of_le_one (norm_nonneg _) (LocalLiftingRing.norm_l (l := p)).le
            (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (card_idx m B))
      _ = ∏ z ∈ idx m B, ‖(p : Ql p)‖ ^ K₁ := by rw [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ ∏ z ∈ idx m B, ‖(O z : Ql p)‖ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun z hz => (hO z hz).2

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace JWpG

theorem norm_l_lt (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ < 1 := by
  have e1 : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [e1, PadicAlgCl.norm_extends (p := l) _, Padic.norm_p]
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

theorem norm_l_pos (l : ℕ) [Fact l.Prime] : 0 < ‖(l : Ql l)‖ :=
  norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

theorem pow_anti (l : ℕ) [Fact l.Prime] {k k' : ℕ} (h : k ≤ k') : ‖(l : Ql l)‖ ^ k' ≤ ‖(l : Ql l)‖ ^ k :=
  pow_le_pow_of_le_one (norm_nonneg _) (norm_l_lt l).le h

def PrecisionBelow (l : ℕ) [Fact l.Prime] (ε : ℝ) : ℕ :=
  if h : 0 < ε then Nat.find (exists_pow_lt_of_lt_one h (norm_l_lt l)) else 0

theorem precisionBelow_spec (l : ℕ) [Fact l.Prime] {ε : ℝ} (h : 0 < ε) : ‖(l : Ql l)‖ ^ PrecisionBelow l ε < ε := by
  unfold PrecisionBelow; rw [dif_pos h]; exact Nat.find_spec (exists_pow_lt_of_lt_one h (norm_l_lt l))

theorem pow_le_eps (l : ℕ) [Fact l.Prime] {ε : ℝ} (h : 0 < ε) {M : ℕ} (hM : PrecisionBelow l ε ≤ M) : ‖(l : Ql l)‖ ^ M ≤ ε :=
  ((pow_anti l hM).trans_lt (precisionBelow_spec l h)).le

theorem truncationReduction_comp_trans {l : ℕ} [Fact l.Prime] (E' : Cf l) {K₁ K₂ K : ℕ} (h₁ : K₁ ≤ K₂) (h₂ : K₂ ≤ K) :
    (truncationReduction₂ E' h₁).comp (truncationReduction₂ E' h₂) = truncationReduction₂ E' (h₁.trans h₂) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem truncationReduction_comp_comp {l : ℕ} [Fact l.Prime] (E' : Cf l) {K₁ K₂ K : ℕ} (h₁ : K₁ ≤ K₂) (h₂ : K₂ ≤ K) {A : Type} [CommRing A]
    (x : A →+* Trc E' K) : (truncationReduction₂ E' h₁).comp ((truncationReduction₂ E' h₂).comp x) = (truncationReduction₂ E' (h₁.trans h₂)).comp x := by
  rw [← RingHom.comp_assoc, truncationReduction_comp_trans]

theorem kills_truncationReduction_comp {l : ℕ} [Fact l.Prime] {E E' : Cf l} {K K' : ℕ} {ι : Type} {P : ι → Prop} (h : K' ≤ K)
    {x : MvPolynomial ι (OE E) →+* Trc E' K} {I : Ideal (MvPolynomial ι (Ol l))} (hx : KillP P x I) :
    KillP P ((truncationReduction₂ E' h).comp x) I := fun t ht hI => by
  rw [RingHom.comp_apply, hx t ht hI, map_zero]

theorem linearPoint_truncationReduction_comp {l : ℕ} [Fact l.Prime] {E E' : Cf l} (hE : E ≤ E') {K K' : ℕ} {ι : Type} (h : K' ≤ K)
    {x : MvPolynomial ι (OE E) →+* Trc E' K} (hx : IsIntegersAlgebraMap hE x) : IsIntegersAlgebraMap hE ((truncationReduction₂ E' h).comp x) := fun o => by
  rw [RingHom.comp_apply, hx o]; rfl

theorem admissibleTwist_enlarge {m A B' : ℕ} {j : ℤ} (h : OkJ m A B' j) : OkJ m A (B' + A + 3 * m + 1) j :=
  ⟨h.1.trans (by push_cast; omega), h.2⟩

theorem admissibleTwist_lowerBound (m A B' : ℕ) : OkJ m A (B' + A + 3 * m + 1) (A : ℤ) :=
  ⟨by rw [abs_of_nonneg (by positivity)]; push_cast; omega, Or.inl le_rfl⟩

end JWpG
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
open JWpG

set_option maxHeartbeats 1600000 in
theorem ptWOf2_holds : PtWOf2 := by
  intro hBig hEll hPA hRed hSmallSpreadSmallDefect hVal hKill hGal hKQS hPQ hBox hFin hTW
  intro m l _ hm
  have hm0 : 0 < m := by omega
  choose eG heG using fun a : ℕ => hGal l m a hm0
  choose rK hrK0 hrK using fun (a : ℕ) (δ₀ : ℝ) (h : 0 < δ₀) => hKill l m a δ₀ h
  choose rQ hrQ0 hrQ using fun (a : ℕ) (δ₀ : ℝ) (h : 0 < δ₀) => hPQ l m a δ₀ h
  let Mf : ℕ → ℝ → ℕ := fun a ε => max (a + 1) (PrecisionBelow l ε)
  let rad : ℕ → ℝ → ℝ → ℝ := fun a δ₀ ε =>
    if h : 0 < δ₀ then min (min (rK a δ₀ h) (rQ a δ₀ h)) (‖(l : Ql l)‖ ^ (Mf a ε + eG a)) else 1
  have hrad : ∀ a δ₀ ε (h : 0 < δ₀), rad a δ₀ ε = min (min (rK a δ₀ h) (rQ a δ₀ h)) (‖(l : Ql l)‖ ^ (Mf a ε + eG a)) :=
    fun a δ₀ ε h => dif_pos h
  have hradp : ∀ a δ₀ ε, 0 < δ₀ → 0 < rad a δ₀ ε := fun a δ₀ ε h => by
    rw [hrad a δ₀ ε h]
    exact lt_min (lt_min (hrK0 a δ₀ h) (hrQ0 a δ₀ h)) (pow_pos (norm_l_pos l) _)
  refine ⟨rad, fun a δ₀ ε hδ _ => hradp a δ₀ ε hδ, ?_⟩
  intro L _ _ ι J S S₂ E₀ R' a δ₀ cv θ q₂ Q₂ l₂ cx m₀ hmu hfld hgood hrep hunr hgram hcx hδ hl₂ hq₂S hq₂c hQ₂ hS₂ hsym
    hcvp hcvθ hθm hθp hθs hθu
  obtain ⟨c₀, hc₀⟩ := hBig L l (Fact.out)
  refine ⟨c₀, fun c hc E θ' T q A₀ B' N₁ iw Bx hfin hint hroot htval hout hAut => ?_⟩
  let D : WeightedPointData L l m a δ₀ :=
    { ι := ι, J := J, S := S, S₂ := S₂, E₀ := E₀, R' := R', cv := cv, θ := θ, q₂ := q₂, Q₂ := Q₂, l₂ := l₂, cx := cx,
      m₀ := m₀, c := c, E := E, θ' := θ', T := T, one := hm, mu := hmu, fld := hfld, good := hgood, rep := hrep,
      unr := hunr, gram := hgram, hcx := hcx, pos := ⟨hδ, hl₂⟩, hq₂ := ⟨hq₂S, hq₂c, hQ₂, hS₂⟩, sym := hsym, cvp := hcvp,
      cvθ := hcvθ, θm := hθm, θp := hθp, θs := hθs, θu := hθu, big := hc₀ c hc, fin := hfin, int := hint, root := hroot,
      heckeValue₂ := htval, out := hout }
  obtain ⟨A⟩ := hPA L l m a δ₀ D
  have G1 := heG a L ι E₀ E R' A.R₂ A.g₁ A.g₂ A.χ c (A₀ : ℤ) hmu A.base.1 (hc₀ c hc) hfin A.cyc hrep A.rep.1
    (fun g hg i i' => ⟨hint g hg i i', (A.int g hg i i').1⟩) A.gram.1 A.gram.2.1
  have G2 := heG a L ι E₀ E A.Rt A.R₂t A.g₁ A.g₂ A.χ c (A₀ : ℤ) hmu A.base.1 (hc₀ c hc) hfin A.cyc A.rep.2.1 A.rep.2.2
    (fun g hg i i' => ⟨(A.int g hg i i').2.1, (A.int g hg i i').2.2⟩) A.gram.2.2.1 A.gram.2.2.2
  choose K0a hK0a using G1
  choose K0b hK0b using G2
  obtain ⟨K0k, hK0k⟩ := hrK a δ₀ hδ L D A q A₀ B' N₁ iw
  choose Lq hLq using hrQ a δ₀ hδ
  have hM : ∀ ε, a + 1 ≤ Mf a ε := fun ε => le_max_left _ _
  refine ⟨fun a₂ ε K' => max (K0k a₂ (max (max (K0a (Mf a ε) (K' + max (Lq (a + a₂)) (a + a₂))
      (hM ε)) (K0b (Mf a ε) (K' + max (Lq (a + a₂)) (a + a₂)) (hM ε)))
      (max (K' + max (Lq (a + a₂)) (a + a₂)) (max (Mf a ε + eG a) (a₂ + 1)))))
      (max (max (K0a (Mf a ε) (K' + max (Lq (a + a₂)) (a + a₂)) (hM ε))
        (K0b (Mf a ε) (K' + max (Lq (a + a₂)) (a + a₂)) (hM ε)))
      (max (K' + max (Lq (a + a₂)) (a + a₂)) (max (Mf a ε + eG a) (a₂ + 1)))), ?_⟩
  intro n b Q Y hbn auxDataAdmissible hTwOf hIsTaylorWilesData hsep
  have hspl := (hTW L m l E J S E₀ q n Q Y hm0 hfin hgood hfld hTwOf T auxDataAdmissible hout (fun i => (hsep i).1)).2
  let V : WeightedPointLevelData D q := { n := n, b := b, Q := Q, Y := Y, le := hbn, ok := auxDataAdmissible, tw := hTwOf, two := hIsTaylorWilesData, sep := hsep, spl := hspl }
  obtain ⟨⟨bad₂, hbad₂⟩, hwex⟩ := hEll L l m a δ₀ D A q V
  obtain ⟨bad₁, hbad₁⟩ := hK0k V
  refine ⟨bad₁ ∪ bad₂, fun ℓ hℓ hℓb hspC hl2 R g hg => ?_⟩
  have hOk : V.IsAuxiliaryPrime ℓ := ⟨hℓ, hspC, hl2, hbad₂ ℓ hℓ (fun h => hℓb (Finset.mem_union_right _ h))⟩
  obtain ⟨w, hwℓ, hw1, hw2⟩ := hwex ℓ hOk
  intro a₂ ε K K' E' hE x t δ hε hKf hKb hfinE' Hx hlin hunit descentField1 hgv hdia hup hnear hδn hesy
  set r := rad a δ₀ ε with hr
  set M := Mf a ε with hMdef
  set K₁ := K' + max (Lq (a + a₂)) (a + a₂) with hK₁
  set K₂ := max (max (K0a M K₁ (hM ε)) (K0b M K₁ (hM ε))) (max K₁ (max (M + eG a) (a₂ + 1))) with hK₂
  have hKf' : max (K0k a₂ K₂) K₂ ≤ K := hKf
  have hK2K : K₂ ≤ K := (le_max_right _ _).trans hKf'
  have hK1K2 : K₁ ≤ K₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hK'K1 : K' ≤ K₁ := Nat.le_add_right _ _
  have hK1K : K₁ ≤ K := hK1K2.trans hK2K
  have hrp : 0 < r := hradp a δ₀ ε hδ
  have hr3 : r = min (min (rK a δ₀ hδ) (rQ a δ₀ hδ)) (‖(l : Ql l)‖ ^ (M + eG a)) := hrad a δ₀ ε hδ
  have hrK' : r ≤ rK a δ₀ hδ := hr3 ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hrQ' : r ≤ rQ a δ₀ hδ := hr3 ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hrM : r ≤ ‖(l : Ql l)‖ ^ (M + eG a) := hr3 ▸ min_le_right _ _
  have hMε : ‖(l : Ql l)‖ ^ M ≤ ε := pow_le_eps l hε (le_max_right _ _)
  have hPP : PP V r hE x t δ := ⟨hKb, hfinE', hlin, hunit, descentField1, hdia, hup, hnear, hesy⟩
  set x₂ := (truncationReduction₂ E' hK2K).comp x with hx₂
  set x₁ := (truncationReduction₂ E' hK1K2).comp x₂ with hx₁
  have hx1 : (truncationReduction₂ E' hK1K).comp x = x₁ := (truncationReduction_comp_comp E' hK1K2 hK2K x).symm
  have hGx := hVal L l m a δ₀ D A q V A₀ B' ℓ a₂ r E' hE K x t δ g hOk hg hPP (by omega) hgv
  have hKd : Killed A V R x₂ := hbad₁ ℓ (fun h => hℓb (Finset.mem_union_left _ h)) hOk R a₂ K K₂ hK2K r E' hE x t δ
    (le_max_left _ _ |>.trans hKf') hrK' hPP hGx Hx
  have hR2 := hRed L l m a δ₀ D A q V r E' hE K K₂ hK2K x t δ hPP
  have hR1 := hRed L l m a δ₀ D A q V r E' hE K₂ K₁ hK1K2 x₂ t δ hR2.1
  have hgv2 : ∃ o : OE E', mkT E' K₂ o = x₂ (rename Sum.inl g) ∧ ‖(l : Ql l)‖ ^ a₂ ≤ ‖(o : Ql l)‖ := by
    obtain ⟨o, ho, hov⟩ := hgv
    exact ⟨o, by rw [hx₂, RingHom.comp_apply, ← ho]; rfl, hov⟩
  have hGx2 := hVal L l m a δ₀ D A q V A₀ B' ℓ a₂ r E' hE K₂ x₂ t δ g hOk hg hR2.1 (by omega) hgv2
  have hMK2 : M + eG a ≤ K₂ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM1 := hM ε
  have hN := hSmallSpreadSmallDefect L l m a δ₀ D A q V (M + eG a) r E' hE K₂ x₂ t δ (by omega) hMK2 hrM hR2.1
  have hN1 := hN.1 V.S1 subset_rfl hR2.2.2.2.1
  have hkill1 : ∀ j : ℤ, (A₀ : ℤ) ≤ j → j ≤ (A₀ : ℤ) + 2 * m + 1 →
      KillP (SpV E₀) (yP V V.S1 x₂) ((galoisPointVanishingIdeal l ι R.X₀).map (siegelSatake l m V.S1 j)) := by
    intro j h1 h2
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j by omega)
    exact (hKd.1 k (by omega) (by omega)).1
  have hkill2 : ∀ j : ℤ, (A₀ : ℤ) ≤ j → j ≤ (A₀ : ℤ) + 2 * m + 1 →
      KillP (SpV E₀) (twistedSphericalHeckePoint A V x₂) ((galoisPointVanishingIdeal l ι fun i => (R.X₁ i).toGPt).map (siegelSatake l m V.S2 j)) := by
    intro j h1 h2
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j by omega)
    exact hKQS L l m a δ₀ D A q V E' K₂ x₂ R.J₁ R.X₁ k (hKd.1 k (by omega) (by omega)).2
  letI := R.f₀
  letI := R.f₁
  obtain ⟨ρ, ρ₂, κ, hT1, hP1⟩ := hK0a M K₁ (hM ε) K₂ hK1K2 ((le_max_left _ _).trans (le_max_left _ _)) V.S1 E' hE
    (yP V V.S1 x₂) R.J₀ R.X₀ hR2.2.2.2.1 hN1.1 (fun i => R.u₀ i) hkill1
    hN1.2.1 hN1.2.2
  obtain ⟨σ, σ₂, κ', hT2, hP2⟩ := hK0b M K₁ (hM ε) K₂ hK1K2 ((le_max_right _ _).trans (le_max_left _ _)) V.S2 E' hE
    (twistedSphericalHeckePoint A V x₂) R.J₁ (fun i => (R.X₁ i).toGPt) hR2.2.2.2.2 hN.2.2.1 (fun i => R.u₁ i) hkill2 hN.2.2.2.1 hN.2.2.2.2
  have ey : yP V V.S1 x₁ = (truncationReduction₂ E' hK1K2).comp (yP V V.S1 x₂) := hR1.2.1 V.S1
  have ez : twistedSphericalHeckePoint A V x₁ = (truncationReduction₂ E' hK1K2).comp (twistedSphericalHeckePoint A V x₂) := by
    simp only [twistedSphericalHeckePoint]; rw [hR1.2.2.1, RingHom.comp_assoc]
  have hT1' : NearGaloisTriple A.χ E₀ c M (yP V V.S1 x₁) R' A.R₂ ρ ρ₂ κ := ey ▸ hT1
  have hT2' : NearGaloisTriple A.χ E₀ c M (twistedSphericalHeckePoint A V x₁) A.Rt A.R₂t σ σ₂ κ' := ez ▸ hT2
  have hPS1 : ∀ j, OkJ m A₀ (B' + A₀ + 3 * m + 1) j → TwistedPairSpanContainsPrimePow L (a + a₂) ρ ρ₂ κ j := fun j hj =>
    hP1 w hw1 j a₂ ((hGx2 j hj).1.2.2 w hwℓ)
  have hPS2 : ∀ j, OkJ m A₀ (B' + A₀ + 3 * m + 1) j → TwistedPairSpanContainsPrimePow L (a + a₂) σ σ₂ κ' j := fun j hj =>
    hP2 w hw2 j a₂ ((hGx2 j hj).2.2.2.2 w hwℓ)
  have hkq : KillP (SpQ E₀) (twistedTaylorWilesHeckePoint A V x₁) ((vanishingIdealTaylorWiles R.X₁).map (satakeTaylorWiles l m q V.S2 V.Y.w (A₀ : ℤ))) := by
    rw [hx₁, hR1.2.2.1]; exact kills_truncationReduction_comp _ (hKd.1 A₀ le_rfl (by omega)).2
  have hAt := hLq (a + a₂) L D A q V M K₁ K' hK'K1 r E' hE x₁ t δ R.J₁ R.X₁ (A₀ : ℤ) ρ ρ₂ κ σ σ₂ κ'
    (by omega) (hM ε) hrQ' hR1.1 hT1' hT2' (hPS2 _ (admissibleTwist_lowerBound m A₀ B')) hkq
  have hbox : ∀ v ∈ UnitaryTraceFormula.ovP L l, ∀ P, TameTaylorWilesSystems.Ov v P → torsionBoxOf m Bx L P E' K' fun g => (ρ g).map (truncationReduction₂ E' hK'K1) := by
    intro v hv P hP
    obtain ⟨s, hs⟩ := hKd.2 v hv
    letI := R.fa v s
    have hk : KillP (SpV E₀) (yP V V.S1 x₁) ((galoisPointVanishingIdeal l ι (R.Xa v s)).map (siegelSatake l m V.S1 (R.ja v s))) := by
      rw [ey]; exact kills_truncationReduction_comp _ hs
    have hlin1 : IsIntegersAlgebraMap hE (yP V V.S1 x₁) := by rw [ey]; exact linearPoint_truncationReduction_comp hE _ hN1.1
    exact hBox L l m a δ₀ D A q V iw B' Bx M K₁ K' (a + a₂) hK'K1 E' hE (yP V V.S1 x₁) v (R.Ja v s) (R.Xa v s) (R.ja v s)
      ρ ρ₂ κ hAut (by omega) hR1.2.2.2.1 hlin1 hv (R.ok v hv s).1.1 (R.ok v hv s).2 hT1'
      (hPS1 _ (admissibleTwist_enlarge (R.ok v hv s).1)) hk P hP
  have hT1'' : NearGaloisTriple A.χ E₀ c M (yP V V.S1 ((truncationReduction₂ E' hK1K).comp x)) R' A.R₂ ρ ρ₂ κ := hx1 ▸ hT1'
  have hAt' : AtQ V ((truncationReduction₂ E' hK'K1).comp ((truncationReduction₂ E' hK1K).comp x)) t δ fun g => (ρ g).map (truncationReduction₂ E' hK'K1) := hx1 ▸ hAt
  have hF := hFin L l m a δ₀ D A q V (torsionBoxOf m Bx) ε r M K K₁ K' hK1K hK'K1 E' hE x t δ ρ ρ₂ κ hPP hMε hT1'' hAt' hbox
  exact ⟨_, hF.1, hF.2.1, hF.2.2⟩
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open NormFunctor (mkT)
noncomputable section
namespace WeightedShifting
namespace ConjugatePlaceNorms
section red
variable {l : ℕ} [Fact l.Prime] (E' : Cf l)

theorem truncationReduction_apply_mk₃ {K K' : ℕ} (h : K' ≤ K) (o : OE E') : truncationReduction₂ E' h (mkT E' K o) = mkT E' K' o := rfl

theorem truncationReduction_comp_mk {K K' : ℕ} (h : K' ≤ K) : (truncationReduction₂ E' h).comp (mkT E' K) = mkT E' K' :=
  RingHom.ext fun o => truncationReduction_apply_mk₃ E' h o

theorem truncationReduction_truncationReduction₅ {K K' K'' : ℕ} (h₁ : K' ≤ K) (h₂ : K'' ≤ K') (z : Trc E' K) :
    truncationReduction₂ E' h₂ (truncationReduction₂ E' h₁ z) = truncationReduction₂ E' (h₂.trans h₁) z := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem truncationReduction_comp_truncationReduction {K K' K'' : ℕ} (h₁ : K' ≤ K) (h₂ : K'' ≤ K') :
    (truncationReduction₂ E' h₂).comp (truncationReduction₂ E' h₁) = truncationReduction₂ E' (h₂.trans h₁) :=
  RingHom.ext fun z => truncationReduction_truncationReduction₅ E' h₁ h₂ z

theorem truncationReduction_self {K : ℕ} (z : Trc E' K) : truncationReduction₂ E' (le_refl K) z = z := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

end red
section xvk
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p}

theorem xv_rdK_comp_apply (h : K' ≤ K) (y : MvPolynomial (IxG m S) (OE E) →+* Trc E' K) (w : Pl F) (b : Bool) (i : ℕ) :
    xv ((truncationReduction₂ E' h).comp y) w b i = truncationReduction₂ E' h (xv y w b i) := by
  unfold xv
  split_ifs <;> simp

theorem killsIdeal_truncationReduction_comp {ι : Type} (P : ι → Prop) (h : K' ≤ K) (y : MvPolynomial ι (OE E) →+* Trc E' K)
    (I : Ideal (MvPolynomial ι (Ol p))) (hk : KillP P y I) : KillP P ((truncationReduction₂ E' h).comp y) I := by
  intro t hv hI
  simp [hk t hv hI]

theorem integersInclusion_injective₂ (E : Cf p) : Function.Injective (integersInclusion E) := by
  intro a b hab
  have : ((integersInclusion E a : Ol p) : Ql p) = ((integersInclusion E b : Ol p) : Ql p) := by rw [hab]
  exact Subtype.ext this

theorem map_integersInclusion_injective {ι : Type} (E : Cf p) :
    Function.Injective (MvPolynomial.map (σ := ι) (integersInclusion E)) :=
  MvPolynomial.map_injective _ (integersInclusion_injective₂ E)

end xvk
section spl
variable {L : Fld} [NumberField L] [IsCMField L]

theorem splitE_ne {E₀ : Fld} {w : Pl L} (h : UnitarySimilitudeShimura.SplitE E₀ w) : cP w ≠ w := by
  obtain ⟨x, hx, -, hx'⟩ := h
  intro e
  have e' : conjPlace L w = w := e
  rw [e'] at hx'; exact hx' hx

theorem split_conjPlace {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base L E₀) {w : Pl L} (h : UnitarySimilitudeShimura.SplitE E₀ w) : UnitarySimilitudeShimura.SplitE E₀ (cP w) :=
  UnitarySimilitudeShimura.E.splitE_c hB.iq h

theorem absNorm_conjPlace₂ (w : Pl L) : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal :=
  ArithmeticGroupCohomology.LatticeHeightProductFormula.absNorm_cPl w

theorem conjPlace_conjPlace₄ (w : Pl L) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w

end spl
end ConjugatePlaceNorms
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear)
open NormFunctor (mkT incO LvJ)
noncomputable section
namespace WeightedShifting
namespace HeckeVariableReduction
section ext
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m} {S : Finset (Pl L)} {q n : ℕ}
  (Y : TaylorWilesLevelData₂ E J S q n)

omit [IsCMField L] in
theorem tY_mem_cenY_or_eq_zero (v : Pl L) : tY Y v m ∈ centralHeckeMonoid Y ∨ tY Y v m = 0 := by
  rcases em (∃ a, ((Y.inj a).1 : Pl L) = v ∧ ((Y.inj a).2 : ℕ) + 1 = m) with ⟨a, ha, -⟩ | h
  · left
    rw [← ha]
    exact Submonoid.subset_closure ⟨a, rfl⟩
  · by_cases h0 : m = 0
    · left
      have e : tY Y v m = 1 := by simp [tY, h0]
      rw [e]
      exact Submonoid.one_mem _
    · right
      simp [tY, h0, h]

theorem inverse_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : A) (hz : IsUnit z ∨ z = 0) :
    f (Ring.inverse z) = Ring.inverse (f z) := by
  rcases hz with ⟨u, rfl⟩ | rfl
  · have e : f (u : A) = ((Units.map (f : A →* B) u : Bˣ) : B) := rfl
    rw [Ring.inverse_unit, e, Ring.inverse_unit]
    rfl
  · simp [Ring.inverse_zero]

theorem pointExtension_comp (S₁ : Finset (Pl L)) {A B : Type} [CommRing A] [CommRing B] (x : NormFunctor.TaylorWilesLevelData.T₁ Y →+* A)
    (hc : ∀ u ∈ centralHeckeMonoid Y, IsUnit (x u)) (f : A →+* B) :
    extendHeckePoint Y S₁ (f.comp x) = f.comp (extendHeckePoint Y S₁ x) := by
  have hinv : ∀ v, f (Ring.inverse (x (tY Y v m))) = Ring.inverse (f (x (tY Y v m))) := fun v => by
    apply inverse_map
    rcases tY_mem_cenY_or_eq_zero Y v with h | h
    · exact Or.inl (hc _ h)
    · right; rw [h, map_zero]
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [extendHeckePoint]
  · intro i
    rcases i with z | z | z | z
    · by_cases hb : z.2.2 = true
      · simp [extendHeckePoint, hb]
      · simp [extendHeckePoint, hb, hinv]
    · simp [extendHeckePoint]
    · simp [extendHeckePoint]
    · simp [extendHeckePoint]

end ext
section oks
variable {F : Fld} [NumberField F] [IsCMField F]

theorem admissibleSet_add_splitPlaces {p : ℕ} {E₀ : Fld} {S : Finset (Pl F)} {q : ℕ} {w : Fin q → Pl F} (hS : OkS p S)
    (hsp : ∀ i, UnitarySimilitudeShimura.SplitE E₀ (w i)) : OkS p (addTaylorWilesPlaces S w) := by
  refine ⟨fun v hv => ?_, fun u hu => ?_⟩
  · simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with (hv | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨(hS.1 v hv).1, Or.inl (Or.inl (hS.1 v hv).2)⟩
    · exact ⟨ConjugatePlaceNorms.splitE_ne (hsp i), Or.inr ⟨i, rfl⟩⟩
    · refine ⟨?_, Or.inl (Or.inr ⟨i, ?_⟩)⟩
      · rw [ConjugatePlaceNorms.conjPlace_conjPlace₄]; exact fun e => ConjugatePlaceNorms.splitE_ne (hsp i) e.symm
      · rw [ConjugatePlaceNorms.conjPlace_conjPlace₄]
  · have h := hS.2 hu
    simp only [addTaylorWilesPlaces, Finset.coe_union, Set.mem_union]
    exact Or.inl (Or.inl h)

end oks

theorem reduction_of_point : ReductionOfPoint := by
  intro L _ _ l m _ a δ₀ D A q V r E' hE K K' h x t δ P
  have hyP : ∀ S₁, yP V S₁ ((truncationReduction₂ E' h).comp x) = (truncationReduction₂ E' h).comp (yP V S₁ x) := fun S₁ => by
    unfold yP
    rw [pointExtension_comp V.Y S₁ x P.cen]
    rfl
  refine ⟨?_, hyP, ?_, admissibleSet_add_splitPlaces A.base.2.2.1 fun i => (V.spl i).1, admissibleSet_add_splitPlaces A.base.2.2.2 fun i => (V.spl i).1⟩
  · refine ⟨h.trans P.le, P.fin, fun o => ?_, P.unit, fun u hu => (P.cen u hu).map (truncationReduction₂ E' h), fun z => ?_, fun z => ?_,
      fun i hi => ?_, P.nearT⟩
    · rw [RingHom.comp_apply, P.lin o]; rfl
    · rw [RingHom.comp_apply, P.variableValueEq z]; rfl
    · rw [RingHom.comp_apply, P.up z]; rfl
    · obtain ⟨o, ho, hn⟩ := P.near i hi
      exact ⟨o, by rw [RingHom.comp_apply, ← ho]; rfl, hn⟩
  · unfold twistedTaylorWilesHeckePoint
    rw [pointExtension_comp V.Y V.S2 x P.cen]
    rfl

end HeckeVariableReduction
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TaylorWilesFamilyRenaming
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem satakeTaylorWiles_comp_rename (m q : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) (j : ℤ) :
    (satakeTaylorWiles p m q S w j).comp (rename Sum.inl) = (rename Sum.inl).comp (siegelSatake p m S j) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [satakeTaylorWiles]

theorem rename_mem_vanishingIdealTaylorWiles {ι : Ql p ≃+* ℂ} {E₀ : Fld} {N q m E : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F}
    {φ τ : Fin q → G} {J : Type} (X₁ : J → TaylorWilesGaloisPoint p ι E₀ N q m E S w φ τ) (Q : HeckeRingUnitaryAwayS p N S)
    (hQ : Q ∈ galoisPointVanishingIdeal p ι (fun i => (X₁ i).toGPt)) :
    (rename Sum.inl Q : HeckeRingUnitaryTaylorWiles p N q m S) ∈ vanishingIdealTaylorWiles X₁ := by
  simp only [vanishingIdealTaylorWiles, galoisPointVanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker] at hQ ⊢
  intro i
  rw [MvPolynomial.eval_rename]
  exact hQ i

theorem map_le (m q : ℕ) {ι : Ql p ≃+* ℂ} {E₀ : Fld} {E : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F}
    {φ τ : Fin q → G} {J : Type} (X₁ : J → TaylorWilesGaloisPoint p ι E₀ (2 * m) q m E S w φ τ) (j : ℤ) :
    ((galoisPointVanishingIdeal p ι (fun i => (X₁ i).toGPt)).map (siegelSatake p m S j)).map (rename (R := Ol p) (Sum.inl (β := Fin q × Fin m ⊕ Fin q × Fin m ⊕ Fin q × Fin (m + 1)))) ≤
      (vanishingIdealTaylorWiles X₁).map (satakeTaylorWiles p m q S w j) := by
  rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro Q hQ
  simp only [Ideal.mem_comap]
  have e := congrArg (fun f => f Q) (satakeTaylorWiles_comp_rename (F := F) (p := p) m q S w j)
  simp only [AlgHom.comp_apply] at e
  rw [← e]
  exact Ideal.mem_map_of_mem _ (rename_mem_vanishingIdealTaylorWiles X₁ Q hQ)

theorem taylorWilesFamilyAnnihilation_main : TaylorWilesFamilyAnnihilation := by
  intro L _ _ l m _ a δ₀ D A q V E' K x J X₁ j hk t hv hI
  show twistedTaylorWilesHeckePoint A V x (rename Sum.inl t) = 0
  apply hk
  · intro v hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ _ hv')
    exact hv u hu
  · rw [MvPolynomial.map_rename]
    exact map_le m q X₁ j (Ideal.mem_map_of_mem _ hI)

end TaylorWilesFamilyRenaming
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem reductionOfPoint_holds : ReductionOfPoint := HeckeVariableReduction.reduction_of_point

theorem taylorWilesFamilyAnnihilation_holds : TaylorWilesFamilyAnnihilation := TaylorWilesFamilyRenaming.taylorWilesFamilyAnnihilation_main

end WeightedShifting

end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SignedVariableStatements
def HeckeValueAtSphericalPoint : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, 0 < M → M ≤ K → r ≤ ‖(l : Ql l)‖ ^ M → PP V r hE x t δ →
    ∀ S₁, V.S1 ⊆ S₁ → OkS l S₁ → HeckeValuesNearTrace D.E₀ D.c M (yP V S₁ x) true D.R'
def MinusY : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, 0 < M → M ≤ K → r ≤ ‖(l : Ql l)‖ ^ M → PP V r hE x t δ →
    ∀ S₁, V.S1 ⊆ S₁ → OkS l S₁ → HeckeValuesNearTrace D.E₀ D.c M (yP V S₁ x) false A.R₂
def HeckeValueAtTwistedPoint : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, 0 < M → M ≤ K → r ≤ ‖(l : Ql l)‖ ^ M → PP V r hE x t δ →
    HeckeValuesNearTrace D.E₀ D.c M (twistedSphericalHeckePoint A V x) true A.Rt
def MinusZ : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (M : ℕ) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, 0 < M → M ≤ K → r ≤ ‖(l : Ql l)‖ ^ M → PP V r hE x t δ →
    HeckeValuesNearTrace D.E₀ D.c M (twistedSphericalHeckePoint A V x) false A.R₂t
section lin
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} {q : ℕ}
  {E' : Cf l} {K : ℕ}
theorem linY (V : WeightedPointLevelData D q) {r : ℝ} (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) {t δ} (hP : PP V r hE x t δ)
    (S₁ : Finset (Pl L)) : IsIntegersAlgebraMap hE (yP V S₁ x) := by
  intro o
  simp [yP, extendHeckePoint, hP.lin]
theorem linear_twistedPoint (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) {r : ℝ} (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) {t δ} (hP : PP V r hE x t δ) :
    IsIntegersAlgebraMap hE (twistedTaylorWilesHeckePoint A V x) := by
  intro o
  simp [twistedTaylorWilesHeckePoint, twE, extendHeckePoint, hP.lin]
theorem linear_twistedPoint₂ (A : WeightedPointGaloisData D) (V : WeightedPointLevelData D q) {r : ℝ} (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) {t δ} (hP : PP V r hE x t δ) :
    IsIntegersAlgebraMap hE (twistedSphericalHeckePoint A V x) := by
  intro o
  simp [twistedSphericalHeckePoint, twistedTaylorWilesHeckePoint, twE, extendHeckePoint, hP.lin]
end lin
theorem pNear_of (h1 : HeckeValueAtSphericalPoint) (h2 : MinusY) (h3 : HeckeValueAtTwistedPoint) (h4 : MinusZ) : PointNearRepresentation := by
  intro L _ _ l m _ a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP
  exact ⟨fun S₁ hS hO => ⟨linY V hE x hP S₁, h1 L l m a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP S₁ hS hO,
      h2 L l m a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP S₁ hS hO⟩,
    linear_twistedPoint A V hE x hP, linear_twistedPoint₂ A V hE x hP, h3 L l m a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP,
    h4 L l m a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP⟩
end SignedVariableStatements
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace HeckeVariableInjection₂
section
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ} {D : WeightedPointData L l m a δ₀} {q : ℕ}
theorem exInj (V : WeightedPointLevelData D q) {S₁ : Finset (Pl L)} (hS : V.S1 ⊆ S₁) {w : Pl L} (hw : w ∈ ComparisonPlaces₃ l D.c D.E₀ S₁) :
    ∃ b : V.Y.I, (V.Y.inj b).1.1 = w ∧ (V.Y.inj b).2.val = 0 := by
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
  have hwS : w ∉ D.S := fun h => hw1 (hS (by simp [WeightedPointLevelData.S1, addTaylorWilesPlaces, h]))
  have hwi : ∀ i, w ≠ V.Y.w i := fun i h => hw1 (hS (by simp [WeightedPointLevelData.S1, addTaylorWilesPlaces, h]))
  have hm : 0 < m := lt_trans Nat.zero_lt_one D.one
  obtain ⟨b, hb⟩ := ((V.tw.rng (⟨w, hwS⟩, ⟨0, hm⟩)).2 ⟨hw3, hwi⟩)
  exact ⟨b, by rw [hb], by rw [hb]⟩
theorem heckeVariable_one_eq_X (V : WeightedPointLevelData D q) (b : V.Y.I) (hb0 : (V.Y.inj b).2.val = 0) : tY V.Y (V.Y.inj b).1.1 1 = X (Sum.inl b) := by
  have h : ∃ c : V.Y.I, (V.Y.inj c).1.1 = (V.Y.inj b).1.1 ∧ (V.Y.inj c).2.val + 1 = 1 := ⟨b, rfl, by omega⟩
  rw [tY, if_neg one_ne_zero, dif_pos h]
  have hc := h.choose_spec
  have : h.choose = b := V.tw.inj (Prod.ext (Subtype.ext hc.1) (Fin.ext (by omega)))
  rw [this]
theorem heckeValueAtSphericalPoint_holds : SignedVariableStatements.HeckeValueAtSphericalPoint := by
  intro L _ _ l m _ a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP S₁ hS hO w hw P φ hOv hF
  obtain ⟨b, hb1, hb0⟩ := exInj V hS hw
  have hm : 1 ≤ m := D.one.le
  obtain ⟨o, ho, hno⟩ := hP.near b (by rw [hb1]; exact Or.inl ⟨hw.2.2.1, hw.2.2.2⟩)
  have hv := D.heckeValue₂ (V.Y.inj b) P φ (by rw [hb1]; exact hOv) hF
  rw [hb0] at hv
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have htr := Matrix.trace_eq_neg_charpoly_coeff (AutomorphyLiftingStatement.gen D.R' φ⁻¹).val
  simp only [Fintype.card_fin] at htr
  refine ⟨o, ?_, ?_⟩
  · have hx : xv (yP V S₁ x) w true 1 = x (tY V.Y (V.Y.inj b).1.1 1) := by
      rw [xv, if_neg one_ne_zero, dif_pos ⟨hw.1, hw.2.1, hm⟩]
      simp [yP, extendHeckePoint, hb1]
    simp only [if_true]
    rw [hx, heckeVariable_one_eq_X V b hb0]
    exact ho
  · unfold Cg
    have : (AutomorphyLiftingStatement.gen D.R' φ⁻¹).val.trace = (D.θ' (V.Y.inj b) : Ql l) := by
      rw [htr]
      simp at hv
      rw [hv]
    rw [this]
    exact le_trans hno hr
theorem olNorm (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := by
  have h := x.2
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe] at h
  simpa using h
theorem firstSet_subset_secondSet (V : WeightedPointLevelData D q) : V.S1 ⊆ V.S2 := by
  intro v hv
  simp only [WeightedPointLevelData.S1, WeightedPointLevelData.S2, addTaylorWilesPlaces, Finset.mem_union] at hv ⊢
  rw [D.hq₂.2.2.2]
  rcases hv with (h | h) | h
  · exact Or.inl (Or.inl (by simp [h]))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
theorem heckeValueAtTwistedPoint_holds : SignedVariableStatements.HeckeValueAtTwistedPoint := by
  intro L _ _ l m _ a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP w hw P φ hOv hF
  obtain ⟨b, hb1, hb0⟩ := exInj V (firstSet_subset_secondSet V) hw
  have hm : 1 ≤ m := D.one.le
  have hq : w ≠ D.q₂ := by
    rintro rfl
    exact hw.1 (by simp [WeightedPointLevelData.S2, addTaylorWilesPlaces, D.hq₂.2.2.2])
  obtain ⟨o, ho, hno⟩ := hP.near b (by rw [hb1]; exact Or.inl ⟨hw.2.2.1, hw.2.2.2⟩)
  have hv := D.heckeValue₂ (V.Y.inj b) P φ (by rw [hb1]; exact hOv) hF
  rw [hb0] at hv
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have htr := Matrix.trace_eq_neg_charpoly_coeff (AutomorphyLiftingStatement.gen D.R' φ⁻¹).val
  simp only [Fintype.card_fin] at htr
  have hcv := D.cvθ w P φ hq hOv hF
  have hcE := A.hcE w
  refine ⟨incO hE (A.cE w : OE D.E) * o, ?_, ?_⟩
  · have hx : xv (twistedSphericalHeckePoint A V x) w true 1 = x (C (A.cE w : OE D.E)) * x (tY V.Y (V.Y.inj b).1.1 1) := by
      rw [xv, if_neg one_ne_zero, dif_pos ⟨hw.1, hw.2.1, hm⟩]
      simp [twistedSphericalHeckePoint, twistedTaylorWilesHeckePoint, twE, extendHeckePoint, hb1]
    simp only [if_true]
    rw [hx, heckeVariable_one_eq_X V b hb0, hP.lin, map_mul, ho]
  · unfold Cg
    have h1 : (AutomorphyLiftingStatement.gen D.R' φ⁻¹).val.trace = (D.θ' (V.Y.inj b) : Ql l) := by
      rw [htr]
      simp at hv
      rw [hv]
    have hφ : φ⁻¹ ∈ Gal L := inv_mem hF.1
    rw [A.tw1 _ hφ, Matrix.trace_smul, h1]
    have hc : ((A.cE w : OE D.E) : Ql l) = ((D.θ φ⁻¹ : Ol l) : Ql l) := by
      rw [← hcv, ← hcE]
      rfl
    have : ((incO hE (A.cE w : OE D.E) * o : OE E') : Ql l) = ((A.cE w : OE D.E) : Ql l) * (o : Ql l) := rfl
    rw [this, hc, smul_eq_mul, ← mul_sub, norm_mul]
    calc _ ≤ 1 * ‖(o : Ql l) - D.θ' (V.Y.inj b)‖ := mul_le_mul_of_nonneg_right (olNorm _) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact le_trans hno hr
end
end HeckeVariableInjection₂
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem pNear_of' (hMY : SignedVariableStatements.MinusY) (hMZ : SignedVariableStatements.MinusZ) : PointNearRepresentation :=
  SignedVariableStatements.pNear_of HeckeVariableInjection₂.heckeValueAtSphericalPoint_holds hMY HeckeVariableInjection₂.heckeValueAtTwistedPoint_holds hMZ
end WeightedShifting
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedPointStatements
def TwistedPointValues : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀)
  (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ (b2 : Fin q × Fin (m + 1) → OE E'), PP V r hE x t δ →
  (∀ z, mkT E' K (b2 z) = mkT E' K (incO hE (A.cE (cP (V.Y.w z.1)))) ^ (z.2 : ℕ) * x (tY V.Y (cP (V.Y.w z.1)) z.2)) →
    (∀ z, twistedTaylorWilesHeckePoint A V x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)) ∧
    (∀ z : Fin q × Fin m, twistedTaylorWilesHeckePoint A V x (X (Sum.inr (Sum.inr (Sum.inl z)))) =
      mkT E' K (∏ s ∈ (Finset.univ : Finset (Fin m)).filter (fun s => s ≤ z.2), incO hE (A.cE (V.Y.w z.1)) * t (z.1, s))) ∧
    (∀ z, twistedTaylorWilesHeckePoint A V x (X (Sum.inr (Sum.inr (Sum.inr z)))) = mkT E' K (b2 z)) ∧
    (∀ i, (Ideal.absNorm (V.Y.w i).asIdeal : Trc E' K) = 1)
def PeN : Prop := ∀ (l m : ℕ) [Fact l.Prime] (δ₀ r₁ : ℝ), 0 < δ₀ → 0 < r₁ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (L : Fld) [NumberField L] [IsCMField L]
  (a : ℕ) (D : WeightedPointData L l m a δ₀) (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, r ≤ r₀ → ‖(l : Ql l)‖ ^ K ≤ r₀ → PP V r hE x t δ →
  ∃ b2 : Fin q × Fin (m + 1) → OE E',
    (∀ z, mkT E' K (b2 z) = mkT E' K (incO hE (A.cE (cP (V.Y.w z.1)))) ^ (z.2 : ℕ) * x (tY V.Y (cP (V.Y.w z.1)) z.2)) ∧
    ∀ i, (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.Monic ∧ (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.Monic ∧
      (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.natDegree = m ∧
      (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.natDegree = m ∧
      δ₀ ≤ ‖(AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.discr‖ ∧ ‖(((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l)‖ = 1 ∧
      (∀ α β, (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.IsRoot α →
        (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.IsRoot β →
        ‖α * β * (((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l) - 1‖ = 1) ∧
      (∀ k, ‖(AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.coeff k‖ ≤ 1) ∧
      (∀ k : Fin m, ‖((elementarySymmetricValue (fun s => incO hE (A.cE (V.Y.w i)) * t (i, s)) ((k : ℕ) + 1) : OE E') : Ql l) -
        (-1) ^ ((k : ℕ) + 1) * (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.coeff (m - ((k : ℕ) + 1))‖ ≤ r₁) ∧
      (∀ k : Fin (m + 1), ‖((-1) ^ (k : ℕ) * ((b2 (i, k) : OE E') : Ql l)) -
        (((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l) ^ (k : ℕ) *
          (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.coeff (m - k)‖ ≤ r₁)
def PeP : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀)
  (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (i : Fin q),
    (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.Monic ∧ (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.Monic ∧
      (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.natDegree = m ∧
      (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.natDegree = m ∧
      δ₀ ≤ ‖(AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.discr‖ ∧ ‖(((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l)‖ = 1 ∧
      (∀ α β, (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.IsRoot α →
        (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.IsRoot β →
        ‖α * β * (((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l) - 1‖ = 1) ∧
      (∀ k, ‖(AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.coeff k‖ ≤ 1)
def PeT : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀)
  (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, PP V r hE x t δ → ∀ (i : Fin q) (k : Fin m),
    ‖((elementarySymmetricValue (fun s => incO hE (A.cE (V.Y.w i)) * t (i, s)) ((k : ℕ) + 1) : OE E') : Ql l) -
        (-1) ^ ((k : ℕ) + 1) * (AutomorphyLiftingStatement.gen A.Rt (V.Q.φ i)⁻¹).val.charpoly.coeff (m - ((k : ℕ) + 1))‖ ≤ max r (‖(l : Ql l)‖ ^ K)
def PeB : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m : ℕ) [Fact l.Prime] (a : ℕ) (δ₀ : ℝ) (D : WeightedPointData L l m a δ₀)
  (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (r : ℝ) (E' : Cf l) (hE : D.E ≤ E') (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ, PP V r hE x t δ →
  ∃ b2 : Fin q × Fin (m + 1) → OE E',
    (∀ z, mkT E' K (b2 z) = mkT E' K (incO hE (A.cE (cP (V.Y.w z.1)))) ^ (z.2 : ℕ) * x (tY V.Y (cP (V.Y.w z.1)) z.2)) ∧
    ∀ (i : Fin q) (k : Fin (m + 1)), ‖((-1) ^ (k : ℕ) * ((b2 (i, k) : OE E') : Ql l)) -
        (((D.θ (D.cx * (V.Q.φ i)⁻¹ * D.cx)) : Ol l) : Ql l) ^ (k : ℕ) *
          (AutomorphyLiftingStatement.gen D.R' (D.cx * (V.Q.φ i)⁻¹ * D.cx)).val.charpoly.coeff (m - k)‖ ≤ max r (‖(l : Ql l)‖ ^ K)
end TwistedPointStatements
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistedPointNearness
open TwistedPointStatements
theorem peN_of (hP : PeP) (hT : PeT) (hB : PeB) : PeN := by
  intro l m _ δ₀ r₁ hδ₀ hr₁
  refine ⟨r₁, hr₁, ?_⟩
  intro L _ _ a D A q V r E' hE K x t δ hr hK hPP
  obtain ⟨b2, hb2, hn⟩ := hB L l m a δ₀ D A q V r E' hE K x t δ hPP
  refine ⟨b2, hb2, fun i => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hP L l m a δ₀ D A q V i
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, fun k => (hT L l m a δ₀ D A q V r E' hE K x t δ hPP i k).trans (max_le hr hK),
    fun k => (hn i k).trans (max_le hr hK)⟩
end TwistedPointNearness
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CharpolyScalarMultiple
open Polynomial
variable {l : ℕ} [Fact l.Prime]
theorem esymm_const_mul₂ {R : Type} [CommRing R] {m : ℕ} (c : R) (t : Fin m → R) (k : ℕ) :
    elementarySymmetricValue (fun s => c * t s) k = c ^ k * elementarySymmetricValue t k := by
  unfold NormFunctor.elementarySymmetricValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hS).2]
theorem charpoly_smul {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (c : F)
    (hc : c ≠ 0) : (c • A).charpoly = C (c ^ n) * (A.charpoly).comp (C c⁻¹ * X) := by
  have hm : Matrix.charmatrix (c • A) =
      (C c : F[X]) • (compRingHom (C c⁻¹ * X)).mapMatrix (Matrix.charmatrix A) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_compRingHom_apply, sub_comp, X_comp,
        C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    · simp only [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.smul_apply, smul_eq_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_compRingHom_apply, neg_comp,
        C_comp, mul_neg, C_mul]
  rw [Matrix.charpoly, hm, Matrix.det_smul, ← RingHom.map_det, Fintype.card_fin, ← C_pow,
    coe_compRingHom_apply, Matrix.charpoly]
theorem coeff_smul {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (c : F) (hc : c ≠ 0) (j : ℕ) (hj : j ≤ n) :
    (c • A).charpoly.coeff (n - j) = c ^ j * A.charpoly.coeff (n - j) := by
  have h1 : c ^ n = c ^ (n - j) * c ^ j := by rw [← pow_add]; congr 1; omega
  rw [charpoly_smul A c hc, coeff_C_mul, comp_C_mul_X_coeff, h1, inv_pow]
  field_simp
theorem mem_integers_iff_norm_le_one₁₀ (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl
theorem nOl (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₀ _).1 x.2
theorem norm_coe_integers_le_one₂ {E : Cf l} (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).2
theorem nInt (c : ℤ) : ‖((c : ℤ) : Ql l)‖ ≤ 1 := by
  have := nOl ((c : ℤ) : Ol l); simpa using this
theorem nPow (N e K : ℕ) (h1 : 1 ≤ N) (hd : l ^ K ∣ N - 1) : ‖((N : Ql l) ^ e - 1)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hz : ((l : ℤ) ^ K) ∣ (N : ℤ) - 1 := by
    have := Int.natCast_dvd_natCast.2 hd; push_cast [Nat.cast_sub h1] at this; exact this
  have hz2 : ((l : ℤ) ^ K) ∣ (N : ℤ) ^ e - 1 := hz.trans (by simpa using sub_dvd_pow_sub_pow (N : ℤ) 1 e)
  obtain ⟨c, hc⟩ := hz2
  have h3 : ((N : Ql l) ^ e - 1) = (l : Ql l) ^ K * ((c : ℤ) : Ql l) := by
    have := congrArg (fun z : ℤ => (z : Ql l)) hc; push_cast at this; exact this
  rw [h3, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (nInt c)
end CharpolyScalarMultiple
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnramifiedConjugateStatements
def UnramifiedOffTaylorWilesPlaces : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (E' : Cf l) (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)),
  (∀ g ∈ Gal L, ∀ h ∈ Gal L, ρ (g * h) = ρ g * ρ h) → ρ 1 = 1 → AtQ V x t δ ρ →
  (∀ (w : Pl L) (P : Ideal Zb), w ∉ V.S1 → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal L, ρ g = 1) →
  ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp L) D.T P → (∀ i, ¬ Same L (V.Q.P i) P) → ∀ g ∈ Ine P ⊓ Gal L, ρ g = 1
def ConjugateFrobeniusCharpoly : Prop := ForAllWeightedPointData fun L _ _ l m _ a δ₀ D => ∀ (A : WeightedPointGaloisData D) (q : ℕ) (V : WeightedPointLevelData D q) (E' : Cf l) (K : ℕ)
  (x : V.Y.T₁ →+* Trc E' K) t δ (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)),
  (∀ g ∈ Gal L, ∀ h ∈ Gal L, ρ (g * h) = ρ g * ρ h) → ρ 1 = 1 → AtQ V x t δ ρ →
  ∀ i (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov (cP (V.Y.w i)) P → IsFrob L P φ →
    (ρ φ⁻¹).charpoly = (ρ (D.cx * (V.Q.φ i)⁻¹ * D.cx)).charpoly
def MaximalIdealLiesOverPlace : Prop := ∀ (L : Fld) [NumberField L] (l : ℕ) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
  ∃ v ∈ UnitaryTraceFormula.ovP L l, TameTaylorWilesSystems.Ov v P
end UnramifiedConjugateStatements
end WeightedShifting
end
end
