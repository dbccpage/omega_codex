import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TwistedCupProduct
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlternatingMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.MonomialCocycle
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
section
open CategoryTheory
open ArithmeticGroupCohomology (Level IsCoc IsCob IsLatticeSubgroup headProd Induces Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def IsSemi {T Γ : Type} [CommRing T] [Group Γ] (M : Rep T Γ) (φ : Γ →* Γ) (u : M.V →ₗ[T] M.V) : Prop :=
  ∀ γ v, u (M.ρ (φ γ) v) = M.ρ γ (u v)
def SemilinearLongExactAnnihilation : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (X : ShortComplex (Rep T Γ)) (hX : X.ShortExact) (φ : Γ →* Γ)
  (u₁ : X.X₁.V →ₗ[T] X.X₁.V) (u₂ : X.X₂.V →ₗ[T] X.X₂.V) (u₃ : X.X₃.V →ₗ[T] X.X₃.V)
  (β₁ : ∀ n, groupCohomology X.X₁ n →ₗ[T] groupCohomology X.X₁ n) (β₃ : ∀ n, groupCohomology X.X₃ n →ₗ[T] groupCohomology X.X₃ n)
  (P : Polynomial T) (n : ℕ), IsSemi X.X₁ φ u₁ → IsSemi X.X₂ φ u₂ → IsSemi X.X₃ φ u₃ →
  (∀ v, X.f.hom (u₁ v) = u₂ (X.f.hom v)) → (∀ v, X.g.hom (u₂ v) = u₃ (X.g.hom v)) →
  (∀ j, Induces φ X.X₁ X.X₁ u₁.toAddMonoidHom j (β₁ j).toAddMonoidHom) →
  (∀ j, Induces φ X.X₃ X.X₃ u₃.toAddMonoidHom j (β₃ j).toAddMonoidHom) →
  ((∀ x : groupCohomology X.X₃ n, Polynomial.aeval (β₃ n) P x = 0) →
    ∀ x : groupCohomology X.X₁ (n + 1), groupCohomology.map (MonoidHom.id Γ) X.f (n + 1) x = 0 →
      Polynomial.aeval (β₁ (n + 1)) P x = 0) ∧
  ((∀ x : groupCohomology X.X₁ (n + 1), Polynomial.aeval (β₁ (n + 1)) P x = 0) →
    ∀ x : groupCohomology X.X₃ n, ∃ y : groupCohomology X.X₂ n,
      groupCohomology.map (MonoidHom.id Γ) X.g n y = Polynomial.aeval (β₃ n) P x)
def WtKill : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R n : ℕ)
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Γ →* Γ) (t : Fin R → Λ) (c : Λ → T) (M : Rep T Q) (e : T)
  (β : groupCohomology (Rep.res π M) n →ₗ[T] groupCohomology (Rep.res π M) n),
  Function.Surjective π → (∀ γ, π (φ γ) = π γ) → (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
  (∀ γ i, y (φ γ) i = t i * y γ i) → HasMonomialCohomologyBasis Λ π.ker y → Via c M.V →
  Induces φ (Rep.res π M) (Rep.res π M) (DistribSMul.toAddMonoidHom M.V e) n β.toAddMonoidHom →
  ∀ x, Polynomial.aeval β (∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ n),
    (Polynomial.X - Polynomial.C (e * c (∏ i ∈ I, t i)))) x = 0
def Pure {T Γ : Type} [CommRing T] [Group Γ] (M : Rep T Γ) (φ : Γ →* Γ) (u : M.V →ₗ[T] M.V) (n : ℕ) (e : T)
    (x : groupCohomology M n) : Prop :=
  ∀ β : groupCohomology M n →+ groupCohomology M n, Induces φ M M u.toAddMonoidHom n β → β x = e • x
def AlphaInj : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R s n p C : ℕ)
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Γ →* Γ) (t : Fin R → Λ) (c : Λ → T) (W : Rep T Q)
  (V : Rep T Γ) (ι₀ : Rep.res π W ⟶ V) (u : V.V →ₗ[T] V.V) (F : ℕ → Submodule T V.V) (e : ℕ → T) (d : T),
  Function.Surjective π → (∀ γ, π (φ γ) = π γ) → (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
  (∀ γ i, y (φ γ) i = t i * y γ i) → HasMonomialCohomologyBasis Λ π.ker y → Via c W.V → Via c V.V → IsSemi V φ u →
  Function.Injective ι₀.hom → F 0 = LinearMap.range ι₀.hom.toLinearMap → F s = ⊤ → Monotone F →
  (∀ i γ, ∀ v ∈ F i, V.ρ γ v ∈ F i) → (∀ i, ∀ v ∈ F (i + 1), u v - e (i + 1) • v ∈ F i) →
  (∀ i, ∀ γ ∈ π.ker, ∀ v ∈ F (i + 1), V.ρ γ v - v ∈ F i) → (∀ v, u (ι₀.hom v) = e 0 • ι₀.hom v) →
  d * (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ n),
    (e 0 - e i * c (∏ j ∈ I, t j))) = (p : T) ^ C →
  ∀ x : groupCohomology (Rep.res π W) n, Pure (Rep.res π W) φ (e 0 • LinearMap.id) n (e 0) x →
    groupCohomology.map (MonoidHom.id Γ) ι₀ n x = 0 → ((p : T) ^ C) • x = 0
def AlphaTop : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R s n p C : ℕ)
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Γ →* Γ) (t : Fin R → Λ) (c : Λ → T) (W : Rep T Γ)
  (V : Rep T Γ) (κ : V ⟶ W) (u : V.V →ₗ[T] V.V) (uW : W.V →ₗ[T] W.V) (F : ℕ → Submodule T V.V) (e : ℕ → T) (d : T),
  Function.Surjective π → (∀ γ, π (φ γ) = π γ) → (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
  (∀ γ i, y (φ γ) i = t i * y γ i) → HasMonomialCohomologyBasis Λ π.ker y → Via c V.V → IsSemi V φ u → IsSemi W φ uW →
  Function.Surjective κ.hom → (∀ v, κ.hom (u v) = uW (κ.hom v)) → F 0 = ⊥ → F s = LinearMap.ker κ.hom.toLinearMap → Monotone F →
  (∀ i γ, ∀ v ∈ F i, V.ρ γ v ∈ F i) → (∀ i, ∀ v ∈ F (i + 1), u v - e (i + 1) • v ∈ F i) →
  (∀ i, ∀ γ ∈ π.ker, ∀ v ∈ F (i + 1), V.ρ γ v - v ∈ F i) →
  d * (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ n + 1),
    (e 0 - e i * c (∏ j ∈ I, t j))) = (p : T) ^ C →
  ∀ x : groupCohomology W n, Pure W φ uW n (e 0) x →
    ∃ z : groupCohomology V n, groupCohomology.map (MonoidHom.id Γ) κ n z = ((p : T) ^ C) • x
def IsTensorCoefficientRep {S Γ : Type} [CommRing S] [Group Γ] (p k d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) S)
    (lam : Γ →* Multiplicative (ZMod (p ^ k))) (ρ : Representation S Γ (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) : Prop :=
  ∀ γ x, ρ γ x = fun i => AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam γ)).val *
    ∑ j, algebraMap S (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)) (W γ i j) * x j
def wRep {S Γ : Type} [CommRing S] [Group Γ] (p k d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) S) :
    Representation S Γ (Fin d → quotientByPow S p k) where
  toFun γ := (Matrix.toLin' ((W γ).map (algebraMap S (quotientByPow S p k)))).restrictScalars S
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Matrix.map_mul]
def lamCupV {T Γ : Type} [CommRing T] [Group Γ] (M : Rep T Γ) (p k : ℕ) (lam : Γ →* Multiplicative (ZMod (p ^ k))) :
    (Fin 1 → Γ) → M.V →+ M.V := fun γ => (Multiplicative.toAdd (lam (γ 0))).val • AddMonoidHom.id M.V
def BocksteinFreeCoefficients : Prop := ∀ (S T 𝒢 Γ Y : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ]
  [MulAction Γ Y] (K : Subgroup 𝒢) (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (p k d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) S)
  (lam : Γ →* Multiplicative (ZMod (p ^ k))) (ρA : Representation S Γ (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ),
  p.Prime → 0 < k → (p : S) ≠ 0 → IsTensorCoefficientRep p k d W lam ρA →
  ∃ (β : coefficientCohomology a (wRep p k d W) ι n →ₗ[T] coefficientCohomology a ρA ι (1 + n))
    (red : coefficientCohomology a ρA ι (1 + n) →ₗ[T] coefficientCohomology a (wRep p k d W) ι (1 + n))
    (α : coefficientCohomology a (wRep p k d W) ι n →+ coefficientCohomology a (wRep p k d W) ι (1 + n)),
    (∀ x ∈ IntegralDuality.InteriorCohomology 𝒜 _ n, β x ∈ IntegralDuality.InteriorCohomology 𝒜 _ (1 + n)) ∧
    IsCupProductAlong (MonoidHom.id Γ) (coefficientModule a (wRep p k d W) ι) (coefficientModule a (wRep p k d W) ι) 1 n (lamCupV _ p k lam) α ∧
    ∀ x, (2 : T) • red (β x) = (2 : T) • α x
def InteriorDegreeShiftWeighted : Prop := ∀ (S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group Γu]
  [Group ΓP] [Group ΓM] [Group 𝔊] [Group 𝔓] [Group 𝔐] [MulAction ΓP YP] [MulAction ΓM YM]
  (i : ΓP →* Γu) (ιu : Γu →* 𝔊) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) (KM : Subgroup 𝔐)
  (au : (Level.triv S K).Act T) (o : T → MonoidAlgebra S 𝔓) (a' : (Level.triv S (K.comap j)).Act T)
  (aM : (Level.triv S KM).Act T) (p k d dM D q C : ℕ) (Wu : Γu →* Matrix (Fin d) (Fin d) S)
  (WM : ΓM →* Matrix (Fin dM) (Fin dM) S) (lam : Γu →* Multiplicative (ZMod (p ^ k)))
  (ρA : Representation S Γu (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (𝒜P : IntegralDuality.InvariantDownwardFamily ΓP YP) (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM) (gS gL Q : T)
  (α : coefficientCohomology aM (wRep p k dM WM) ιM q →ₗ[T] coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1))
  (lc : coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1) →+ coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (1 + (D - 1))),
  p.Prime → 0 < k → (p : S) ≠ 0 → 0 < D → Function.Injective i → Function.Injective j → (∀ γ, j (ιP γ) = ιu (i γ)) →
  (∀ t, au.op t - MonoidAlgebra.mapDomain j (o t) ∈ (Level.triv S K).ideal) →
  (∀ t, a'.op t - o t ∈ (Level.triv S (K.comap j)).ideal) → IsTensorCoefficientRep p k d Wu lam ρA →
  IsCupProductAlong (MonoidHom.id ΓP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) 1 (D - 1)
    (lamCupV _ p k (lam.comp i)) lc →
  (∀ x, lc (α x) = 0 → ((p : T) ^ C) • x = 0) →
  (∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q, α x ∈ IntegralDuality.InteriorCohomology 𝒜P (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (D - 1)) →
  (∀ (𝒜 : IntegralDuality.InvariantDownwardFamily ΓP YP) z, z ∈ IntegralDuality.InteriorCohomology 𝒜 (Rep.res i (coefficientModule au ρA ιu)) D → 𝒜 = 𝒜P →
    ∃ Y : coefficientCohomology au ρA ιu D, gS • z = groupCohomology.map i (𝟙 _) D Y) →
  (∀ Y : coefficientCohomology au ρA ιu D, (gL * Q) • Y = 0) →
  ∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q, ((2 : T) * gS * gL * Q * (p : T) ^ C) • x = 0
section arith
open scoped Classical
open scoped Matrix
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
def OvA {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) (a : Pl F) : Prop :=
  ∀ x : 𝓞 F, x ∈ a.asIdeal ↔ ‖ι.symm (τ (x : F))‖ < 1
def IsLatticeOfWeight {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n d : ℕ} (a : Pl F)
    (lam : (F →+* ℂ) → Fin n → ℤ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (W : Γ →* Matrix (Fin d) (Fin d) (Ol p)) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq F n) V) (e : V ≃ₗ[ℂ] (Fin d → ℂ)),
    AutomorphicCohomology.IsWt (fun τ => if OvA ι τ a ∨ OvA ι τ (cP a) then lam τ else 0) ρC ∧
    ∀ (γ : Γ) v, e (ρC γ v) = (W γ).map (fun o => ι (o : Ql p)) *ᵥ e v
def latticeModPrimePowRep {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] {n d : ℕ} (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k : ℕ)
    (W : Γ →* Matrix (Fin d) (Fin d) (Ol p)) : Representation (Ol p) Γ (Fin d → Ok p k) :=
  wRep p k d W
def iwahoriOrHyperspecialLevel₂ {F : Fld} [NumberField F] (iw : Prop) (n : ℕ) (w : Pl F) : Subgroup (GL (Fin n) (Fv F w)) :=
  if iw then AutomorphicRepresentationsGL.Iw w n else SymplecticTransfer.IntegralGLSubgroup w (Fin n)
def HasIwahoriOrHyperspecialFixedVector {F : Fld} [NumberField F] (iw : Prop) {n : ℕ} (Q : AutomorphicRepresentationsGL.Cusp F (Fin n)) (w : Pl F) : Prop :=
  AutomorphicRepresentationsGL.Fixes (Q.loc w) (iwahoriOrHyperspecialLevel₂ iw n w)
def arithmeticGroupOfLevel {F : Fld} [NumberField F] (n : ℕ) (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) :
    Subgroup (ArithmeticGroupCohomology.GLq F n) := ⨅ w ∈ S, (J w).comap ((ArithmeticGroupCohomology.localComponentGL w).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))
def IsSumOfRACSDCTwists {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (iw : Prop) (B : ℕ) (a : Pl F)
    (lam : Pl F → Multiset ℂ) (N : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (n : I → ℕ) (Q : ∀ i, AutomorphicRepresentationsGL.Cusp F (Fin (n i + 1))) (wt : ∀ i, (F →+* ℂ) → Fin (n i + 1) → ℤ)
    (e : I → ℤ), (∀ i, (Q i).IsRegularAlgebraicConjSelfDual ∧ (Q i).Wt (wt i) ∧ UnitaryTraceFormula.SphIn (Q i) ∧ UnitaryTraceFormula.Coh (wt i) (Q i) ∧ HasIwahoriOrHyperspecialFixedVector iw (Q i) a ∧
      HasIwahoriOrHyperspecialFixedVector iw (Q i) (cP a) ∧ |e i| ≤ B ∧
      n i + 1 ≤ N ∧ ∀ τ, OvA ι τ a ∨ OvA ι τ (cP a) → ∀ j, |wt i τ j| ≤ B) ∧
    ∀ᶠ w in Filter.cofinite, cP w ≠ w → (lam w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2)) =
      ∑ i, (AutomorphicTensorProduct.sat ((Q i).loc w)).map (· * ((SymplecticTransfer.qv w : ℂ) ^ ((n i : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ e i))
def InteriorTorsionGaloisWeighted (n : ℕ) : Prop := ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ d B j : ℕ, B ≤ j → ∃ (N B' : ℕ), ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (a : Pl F) (lam : (F →+* ℂ) → Fin n → ℤ),
  Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S →
  a ∈ UnitaryTraceFormula.ovP F p → 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ d → (∀ τ j, |lam τ j| ≤ B) →
  (∀ τ, Antitone (lam τ)) → ∀ m₀ : Pl F → ℕ, (∀ v, m₀ (cP v) = m₀ v) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, w ≠ a → w ≠ cP a → k * Module.finrank ℚ F ≤ m w) →
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ),
    let J := fun w => if w = a ∨ w = cP a then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w)
    let J' := fun w => if w = a ∨ w = cP a then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m' w)
    Γ ≤ arithmeticGroupOfLevel n S J ∧ (Γ.subgroupOf (arithmeticGroupOfLevel n S J)).Normal ∧ arithmeticGroupOfLevel n S J' ≤ Γ ∧
    (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧
    ∀ (dW : ℕ) (W : Γ →* Matrix (Fin dW) (Fin dW) (Ol p)), IsLatticeOfWeight ι a lam Γ W →
    ∀ (A : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p A →
      ∃ (J : Type) (_ : Fintype J) (x : J → GPt p ι E₀ (2 * n) S),
      (∀ i, IsSumOfRACSDCTwists ι iw (B' + j) a (x i).lam (2 * n)) ∧
      ∀ q, n ^ 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ q → q ≤ B →
        ∀ t ∈ ((gI p ℓ (galoisPointVanishingIdeal p ι x)) ^ N).map (siegelSatake p n S (s * (j : ℤ))),
        ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
          (AutomorphicCohomology.coefficientModule A (wRep p k dW W) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q,
          t • y = 0
def IsWtAll {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n d : ℕ}
    (lam : (F →+* ℂ) → Fin n → ℤ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (W : Γ →* Matrix (Fin d) (Fin d) (Ol p)) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq F n) V) (e : V ≃ₗ[ℂ] (Fin d → ℂ)),
    AutomorphicCohomology.IsWt lam ρC ∧ ∀ (γ : Γ) v, e (ρC γ v) = (W γ).map (fun o => ι (o : Ql p)) *ᵥ e v
def HGw (n : ℕ) : Prop := ∀ d A B : ℕ, ∃ (N B' : ℕ), ∀ (iw : Prop) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ)
  [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (lam : (F →+* ℂ) → Fin n → ℤ),
  Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S →
  (∀ a ∈ UnitaryTraceFormula.ovP F p, 2 * (Finset.univ.filter fun τ => OvA ι τ a).card ≤ d) → (∀ τ j, |lam τ j| ≤ A) →
  (∀ τ, Antitone (lam τ)) → ∀ m₀ : Pl F → ℕ, ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ →
  ∀ (k dW : ℕ) (W : arithmeticGroupOfLevel n S (fun w => if w ∈ UnitaryTraceFormula.ovP F p then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m₀ w)) →*
      Matrix (Fin dW) (Fin dW) (Ol p)),
    IsWtAll ι lam (arithmeticGroupOfLevel n S (fun w => if w ∈ UnitaryTraceFormula.ovP F p then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m₀ w))) W →
    ∀ (A' : (hyperspecialAwayLevel p n S).Act (HeckeRingGLAwayS p n S)), IsSphG p A' → ∀ a ∈ UnitaryTraceFormula.ovP F p,
      ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : Fintype J₂) (_ : Fintype J₃) (x₁ : J₁ → GPt p ι E₀ (2 * n) S)
        (x₂ : J₂ → GPt p ι E₀ (2 * n) S) (x₃ : J₃ → GPt p ι E₀ (2 * n) S) (j₁ j₂ : ℤ),
        |j₁| ≤ B' ∧ |j₂| ≤ B' ∧ (∀ i, IsSumOfRACSDCTwists ι iw B' a (x₁ i).lam (2 * n)) ∧ (∀ i, IsSumOfRACSDCTwists ι iw B' a (x₂ i).lam (2 * n)) ∧
        (∀ (v : Pl F) (P : Ideal Zb), v ∉ S → TameTaylorWilesSystems.Ov v P → (∀ i, Unram F P (x₁ i).r) ∧ ∀ i, Unram F P (x₂ i).r) ∧
        (∀ i, ∃ (a₁ b₁ : ℕ) (z₁ : GPt p ι E₀ (2 * a₁) S) (z₂ : GPt p ι E₀ (2 * b₁) S) (e₁ e₂ : ℤ), 0 < a₁ ∧ 0 < b₁ ∧
          a₁ + b₁ = n ∧ ∀ v, cP v ≠ v → v ∉ S → (x₃ i).lam v =
            (z₁.lam v).map (· * (SymplecticTransfer.qv v : ℂ) ^ e₁) + (z₂.lam v).map (· * (SymplecticTransfer.qv v : ℂ) ^ e₂)) ∧
        ∀ q ≤ B, ∀ t ∈ (Ideal.span {(p : HeckeRingGLAwayS p n S) * siegelSatake p n S 0 (gen p (2 * n) S ℓ) *
            siegelSatake p n S j₁ (gen p (2 * n) S ℓ) * siegelSatake p n S j₂ (gen p (2 * n) S ℓ)} *
            (galoisPointVanishingIdeal p ι x₁).map (siegelSatake p n S j₁) * (galoisPointVanishingIdeal p ι x₂).map (siegelSatake p n S j₂) *
            (galoisPointVanishingIdeal p ι x₃).map (siegelSatake p n S 0)) ^ N,
          ∀ y : AutomorphicCohomology.coefficientCohomology A' (wRep p k dW W)
            ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp (arithmeticGroupOfLevel n S (fun w => if w ∈ UnitaryTraceFormula.ovP F p then iwahoriOrHyperspecialLevel₂ iw n w else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m₀ w))).subtype) q,
            t • y = 0
def ThetaEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (M : Fld) (S : Finset (Pl L)) (N₀ : ℕ)
  (c : G), FiniteDimensional ℚ M → AutomorphicRepresentationsGL.IsCx c → ∃ (l₂ : ℕ) (q₂ : Pl L) (Q₂ : Ideal Zb) (θ : G → (Ol l)ˣ),
    l₂.Prime ∧ N₀ < l₂ ∧ l₂ ≠ l ∧ q₂ ∉ S ∧ cP q₂ ∉ S ∧ cP q₂ ≠ q₂ ∧ TameTaylorWilesSystems.Ov q₂ Q₂ ∧
    (∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) ∧ (∀ g ∈ Gal L, θ g ^ l₂ = 1) ∧
    (∃ K' : Fld, FiniteDimensional ℚ K' ∧ ∀ g ∈ Gal L ⊓ Gal K', θ g = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) ∧
    (∃ τ ∈ Ine Q₂ ⊓ Gal L, θ τ ≠ 1) ∧
    ∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ l₂ = 1 → z₂ ^ l₂ = 1 → ∃ g ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))), θ g = z₁ ∧ θ (c * g * c⁻¹) = z₂
def InParQ {F : Type} [Field F] [NumberField F] (w : Pl F) (m M : ℕ) (g : GL (Fin (m + m)) (Fv F w)) : Prop :=
  g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)) ∧ (∀ i j : Fin m, Valued.v (g.val (Fin.natAdd m i) (Fin.castAdd m j)) < 1) ∧
    ∃ A ∈ NormFunctor.IwahoriPowerSubgroup (v := w) m M, ∀ i j, A.val i j = g.val (Fin.castAdd m i) (Fin.castAdd m j)
def ParQEx : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (m M : ℕ),
  ∃ K : Subgroup (GL (Fin (m + m)) (Fv F w)), ∀ g, g ∈ K ↔ InParQ w m M g
def LocSatQ : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (m M k : ℕ)
  (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w))
  (ϖ : (Fv F w)ˣ), (∀ g, g ∈ K ↔ InParQ w m M g) → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p → TameTaylorWilesSystems.Unif ϖ → k ≤ m →
  (∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F w) (m + m) m),
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) K (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k), 1)) -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (m + m) m).subtype o ∈ (Level.triv S K).ideal ∧
    MonoidAlgebra.mapDomain p o - ((Ideal.absNorm w.asIdeal : S) ^ (k * m)) •
      MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (NormFunctor.IwahoriPowerSubgroup (v := w) m M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k))) ∈
      (Level.triv S ((NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m)))).ideal) ∧
  ∀ (u : (Fv F w)ˣ) (s : Fin m), Valued.v (u : Fv F w) = 1 →
    ∃ h : AutomorphicCohomology.parJ (Fv F w) (m + m) m, h.1 = AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1) ∧ p h = (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1)
end arith
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level IsCoc IsCob headProd Induces Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def CupInjT : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R c b q : ℕ)
  (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (i₀ : Fin R) (f : Fin c → Fin R) (e : Fin b → Fin R) (φ : Λ → T)
  (M M' : Rep.{0} T Q) (j : M.V ≃ₗ[T] M'.V), Function.Surjective π → Function.Injective f → Function.Injective e →
  i₀ ∉ Set.range f → i₀ ∉ Set.range e → Disjoint (Set.range f) (Set.range e) →
  (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
  (∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0) → HasMonomialCohomologyBasis Λ π.ker y → Via φ M.V →
  (∀ x v, M'.ρ x (j v) = φ (A x).det • j (M.ρ x v)) → ∀ z : (Fin q → Q) → M.V, IsCoc M q z →
    IsCob (Rep.res π M') (1 + c + b + q) (fun γ => φ (y (γ ⟨0, by omega⟩) i₀ * (A (π (γ ⟨0, by omega⟩))).det *
      determinantCochain π y A f (fun i => γ ⟨1 + i.val, by omega⟩) * mono y e (fun i => γ ⟨1 + c + i.val, by omega⟩)) •
      j (M.ρ (π (headProd γ (1 + c + b))) (z fun i => π (γ (Fin.natAdd (1 + c + b) i))))) →
    IsCob M q ((c.factorial ^ 2) • z)
structure SiegelCrossedHomData {S T Γu ΓP ΓM 𝔊 𝔓 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γu] [Group ΓP] [Group ΓM]
    [Group 𝔊] [Group 𝔓] [Group 𝔐] (i : ΓP →* Γu) (π : ΓP →* ΓM) (ιu : Γu →* 𝔊) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊)
    (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊) (au : (Level.triv S K).Act T) (o : T → MonoidAlgebra S 𝔓)
    (aM : (Level.triv S ((K.comap j).map pr)).Act T) (p k : ℕ) {R : ℕ} (Ra : ℕ) (y : ΓP → Fin R → ZMod (p ^ k))
    (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (lam : Γu →* Multiplicative (ZMod (p ^ k))) (dd : ΓP) (uI : S) : Prop where
  prime : p.Prime
  pos : 0 < k
  ne : (p : S) ≠ 0
  inj : Function.Injective i ∧ Function.Injective j
  cmp : ∀ γ, j (ιP γ) = ιu (i γ)
  opU : ∀ t, au.op t - MonoidAlgebra.mapDomain j (o t) ∈ (Level.triv S K).ideal
  opM : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (o t) ∈ (Level.triv S ((K.comap j).map pr)).ideal
  crossedHomMul : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)
  blk : ∀ x a b, (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0
  par : ParabolicLeviDatum ιP ιM π pr (K.comap j) p y
  lt : Ra < R
  lam0 : ∀ γ, Multiplicative.toAdd (lam (i γ)) = y γ ⟨0, by omega⟩
  cen : ∀ γ, π (dd⁻¹ * γ * dd) = π γ
  scale₃ : ∀ γ a, y (dd⁻¹ * γ * dd) a = (if R - Ra ≤ a.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ a
  unit : uI * (1 + (p : S)) = 1
def ForallSiegelCrossedHomData (Φ : ∀ (S T ΓP ΓM 𝔐 YM : Type) [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔐] [MulAction ΓM YM]
    (π : ΓP →* ΓM) (ιM : ΓM →* 𝔐) (KM : Subgroup 𝔐) (aM : (Level.triv S KM).Act T) (p k R Ra D d : ℕ)
    (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (V : ΓP →* Matrix (Fin d) (Fin d) S) (dd : ΓP) (uI : S)
    (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM) (g : T), Prop) : Prop :=
  ∀ (S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group Γu] [Group ΓP] [Group ΓM]
    [Group 𝔊] [Group 𝔓] [Group 𝔐] [MulAction ΓP YP] [MulAction ΓM YM] (i : ΓP →* Γu) (π : ΓP →* ΓM) (ιu : Γu →* 𝔊)
    (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊) (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊) (au : (Level.triv S K).Act T)
    (o : T → MonoidAlgebra S 𝔓) (aM : (Level.triv S ((K.comap j).map pr)).Act T) (p k R Ra D d : ℕ)
    (y : ΓP → Fin R → ZMod (p ^ k)) (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (lam : Γu →* Multiplicative (ZMod (p ^ k))) (dd : ΓP) (uI : S) (Wu : Γu →* Matrix (Fin d) (Fin d) S)
    (ρA : Representation S Γu (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (𝒜P : IntegralDuality.InvariantDownwardFamily ΓP YP) (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM)
    (m : IntegralDuality.Mor 𝒜P IntegralDuality.InvariantDownwardFamily.emp 𝒜M IntegralDuality.InvariantDownwardFamily.emp) (gS gL Q : T),
    SiegelCrossedHomData i π ιu ιP ιM j pr K au o aM p k Ra y A lam dd uI → IsTensorCoefficientRep p k d Wu lam ρA → m.φ = π →
    (∀ z ∈ IntegralDuality.InteriorCohomology 𝒜P (Rep.res i (coefficientModule au ρA ιu)) D, ∃ Y : coefficientCohomology au ρA ιu D, gS • z = groupCohomology.map i (𝟙 _) D Y) →
    (∀ Y : coefficientCohomology au ρA ιu D, (gL * Q) • Y = 0) →
    Φ S T ΓP ΓM 𝔐 YM π ιM _ aM p k R Ra D d A (Wu.comp i) dd uI 𝒜M (gS * gL * Q)
structure IsStableFiltrationModPrimePow {S ΓP ΓM : Type} [CommRing S] [Group ΓP] [Group ΓM] (π : ΓP →* ΓM) (p k : ℕ) {d : ℕ}
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (dd : ΓP) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)) (ew : ℕ → S) : Prop where
  mono : Monotone Fl
  stab : ∀ a γ, ∀ v ∈ Fl a, wRep p k d V γ v ∈ Fl a
  triv : ∀ a γ, π γ = 1 → ∀ v ∈ Fl (a + 1), wRep p k d V γ v - v ∈ Fl a
  wt : ∀ a, ∀ v ∈ Fl (a + 1), wRep p k d V dd v - ew (a + 1) • v ∈ Fl a
def tLoss {S : Type} [CommRing S] (uI : S) (n : ℕ) : S := ∏ a ∈ Finset.Icc 1 n, (1 - uI ^ a)
def InteriorDegreeShiftSubmodule : Prop := ForallSiegelCrossedHomData fun S T ΓP ΓM 𝔐 YM _ _ _ _ _ _ _ π ιM KM aM p k R Ra D d A V dd uI 𝒜M g =>
  ∀ (dM s : ℕ) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S) (ι₀ : Matrix (Fin d) (Fin dM) S) (e₀ : Sˣ)
    (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)), (∀ γ, V γ * ι₀ = ι₀ * WM (π γ)) → (∃ σ : Matrix (Fin dM) (Fin d) S, σ * ι₀ = 1) →
    V dd * ι₀ = (e₀ : S) • ι₀ → IsStableFiltrationModPrimePow π p k V dd Fl (fun a => e₀ * uI ^ a) →
    (∀ v, v ∈ Fl 0 ↔ ∃ v', v = ι₀.map (algebraMap S (quotientByPow S p k)) *ᵥ v') → Fl s = ⊤ →
    ∀ q, D ≤ q + (R - Ra) → q < D → ∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q,
      (algebraMap S T (2 * (R.factorial : S) ^ (2 * D + 1) * tLoss uI (s + Ra) ^ (s * 2 ^ R)) * g) • x = 0
def InteriorDegreeShiftQuotient : Prop := ForallSiegelCrossedHomData fun S T ΓP ΓM 𝔐 YM _ _ _ _ _ _ _ π ιM KM aM p k R Ra D d A V dd uI 𝒜M g =>
  ∀ (dM s : ℕ) (WM WM' : ΓM →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S) (e₀ : Sˣ)
    (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)), (∀ γ, κ * V γ = WM' (π γ) * κ) → (∃ σ : Matrix (Fin d) (Fin dM) S, κ * σ = 1) →
    κ * V dd = (e₀ : S) • κ → IsStableFiltrationModPrimePow π p k V dd Fl (fun a => e₀ * (1 + (p : S)) ^ (s + 1 - a)) → Fl 0 = ⊥ →
    (∀ v, v ∈ Fl s ↔ κ.map (algebraMap S (quotientByPow S p k)) *ᵥ v = 0) →
    (∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) →
    ∀ q, D ≤ q + R → q + Ra < D → ∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q,
      (algebraMap S T (2 * (R.factorial : S) ^ 2 * tLoss uI (s + Ra) ^ (s * 2 ^ R)) * g) • x = 0
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TopCupProduct

theorem cupInjT_of_topDegreeLerayHirsch (h1 : TopDegreeLerayHirsch) (h2 : MonoPerm) (h3 : DeterminantCochainIsCocycle) : CupInjT := by
  intro T Λ Γ Q _ _ _ _ π R c b q y A i₀ f e φ M M' j hπ hf he hi0f hi0e hfe hy hA hm hv htw z hz hG
  let E0 : Fin (1 + c + b) → Fin R := Fin.append (Fin.append (fun _ : Fin 1 => i₀) f) e
  have hE0 : Function.Injective E0 := by
    refine Fin.append_injective_iff.2 ⟨Fin.append_injective_iff.2 ⟨fun _ _ _ => Subsingleton.elim _ _, hf,
      fun _ k h => hi0f ⟨k, h.symm⟩⟩, he, fun i k => ?_⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact fun h => hi0e ⟨k, h.symm⟩
    | right i =>
      rw [Fin.append_right]
      exact fun h => Set.disjoint_left.mp hfe ⟨i, rfl⟩ ⟨k, h.symm⟩
  let S : Finset (Fin R) := Finset.univ.image E0
  have hS : S.card = 1 + c + b := by
    rw [Finset.card_image_of_injective _ hE0, Finset.card_univ, Fintype.card_fin]
  have hle : 1 + c + b ≤ R := by
    have := S.card_le_univ
    rw [hS, Fintype.card_fin] at this
    exact this
  have hSc : Sᶜ.card = R - (1 + c + b) := by rw [Finset.card_compl, hS, Fintype.card_fin]
  let e'' : Fin (R - (1 + c + b)) → Fin R := fun k => Sᶜ.orderEmbOfFin hSc k
  have he''S : ∀ k, e'' k ∉ S := fun k => Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ k)
  have he'' : ∀ k, e'' k ∉ Set.range f := fun k ⟨i, hi⟩ => he''S k (Finset.mem_image.2
    ⟨Fin.castAdd b (Fin.natAdd 1 i), Finset.mem_univ _, by simp [E0, hi]⟩)
  have hinj : Function.Injective (Fin.append e'' E0) := Fin.append_injective_iff.2
    ⟨(Sᶜ.orderEmbOfFin hSc).injective, hE0, fun k i h => he''S k (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  exact TopCupSign.coreT h1 h2 h3 T Λ Γ Q π R c b q (R - (1 + c + b)) (by omega) y A i₀ f e e'' φ M M' j hπ hf hi0f hfe
    hy hA hm hv htw he'' hinj z hz hG

end TopCupProduct
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting.LocalOperatorGenerators
theorem mapDomain_dbl {Λ 𝒢 H : Type} [CommRing Λ] [Group 𝒢] [Group H] (j : H →* 𝒢) (K : Subgroup H) (δ : H) :
    MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl Λ (MonoidHom.id H) K δ) = ArithmeticGroupCohomology.dbl Λ j K δ := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hs : (MulAction.orbit K (δ : H ⧸ K)).Finite
  · have hm : ∀ x : MonoidAlgebra Λ H, MonoidAlgebra.mapDomain j x =
        (MonoidAlgebra.mapDomainRingHom (R := Λ) j).toAddMonoidHom x := fun _ => rfl
    rw [hm, AddMonoidHom.map_finsum_mem _ _ hs]
    exact finsum_mem_congr rfl fun h _ => by simp [MonoidAlgebra.mapDomain_single]
  · rcases subsingleton_or_nontrivial Λ with hΛ | hΛ
    · exact Subsingleton.elim _ _
    · have e1 : ∀ {G' : Type} [Group G'] (g : H →* G'), ∑ᶠ h ∈ MulAction.orbit K (δ : H ⧸ K), MonoidAlgebra.single (g h.out) (1 : Λ) = 0 :=
        fun g => finsum_mem_eq_zero_of_infinite (by
          rwa [Set.inter_eq_left.2 fun h _ => by simp [Function.mem_support]])
      rw [e1 (MonoidHom.id H), e1 j]; simp [MonoidAlgebra.mapDomain]
theorem locOp_X [Rank] {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
    {a : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S)} (ha : IsSphU p a) (x : UnitaryTraceFormula.Ix (2 * Rank.r) S) :
    AutomorphicCohomology.LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2))
      (X x) := by
  obtain ⟨j, hj, h⟩ := ha x
  exact ⟨x.1.2.2, j, hj, by rwa [mapDomain_dbl]⟩
theorem prime_eq {F : Fld} [NumberField F] (w : Pl F) {l l' : ℕ} (h : l.Prime) (h' : l'.Prime)
    (hw : (l : 𝓞 F) ∈ w.asIdeal) (hw' : (l' : 𝓞 F) ∈ w.asIdeal) : l = l' := by
  by_contra hne
  have hc : Nat.Coprime l l' := (Nat.coprime_primes h h').2 hne
  have e := Nat.gcd_eq_gcd_ab l l'
  rw [hc.gcd_eq_one] at e
  have e' := congrArg (Int.cast : ℤ → 𝓞 F) e
  push_cast at e'
  have h1 : (1 : 𝓞 F) ∈ w.asIdeal := by
    rw [e']
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw) (w.asIdeal.mul_mem_right _ hw')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
def primesBelowPlaces {F : Fld} [NumberField F] (S : Finset (Pl F)) : Finset ℕ := by
  classical
  exact S.biUnion fun w => if h : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ w.asIdeal then {h.choose} else ∅
theorem natCast_not_mem_of_not_mem_primesBelowPlaces {F : Fld} [NumberField F] {S : Finset (Pl F)} {l : ℕ} (hl : l.Prime) (hb : l ∉ primesBelowPlaces S) :
    ∀ w ∈ S, (l : 𝓞 F) ∉ w.asIdeal := by
  classical
  intro w hw hlw
  have hx : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 F) ∈ w.asIdeal := ⟨l, hl, hlw⟩
  apply hb
  unfold primesBelowPlaces
  refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
  rw [dif_pos hx, Finset.mem_singleton]
  exact prime_eq w hl hx.choose_spec.1 hlw hx.choose_spec.2
theorem isGen_gen [Rank] {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)}
    {a : (hyperspecialUnitaryLevel p S).Act (HeckeRingUnitaryAwayS p (2 * Rank.r) S)} (ha : IsSphU p a) {l : ℕ} (hl : l.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn F l)
    (hS : ∀ w ∈ S, (l : 𝓞 F) ∉ w.asIdeal) : AutomorphicCohomology.IsGen a l (gen p (2 * Rank.r) S l) := by
  refine ⟨tu p (2 * Rank.r) S, rfl, fun w hw => ⟨by simp [tu], fun i h1 h2 => ?_⟩⟩
  have hwS : w ∉ S := fun h => hS w h hw
  have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne F l hl hs w hw
  have e : tu p (2 * Rank.r) S w i = X (⟨w, hwS, hc⟩, ⟨i, by omega⟩) := by
    unfold tu
    rw [if_neg (by omega), dif_pos ⟨hwS, hc, h2⟩]
  rw [e]
  exact locOp_X ha (⟨w, hwS, hc⟩, ⟨i, by omega⟩)
end WeightedShifting.LocalOperatorGenerators
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level IsCoc IsCob headProd Induces Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace WeightedDegreeShifting
def InteriorDegreeShiftAnyMultiplier : Prop := ∀ (S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group Γu]
  [Group ΓP] [Group ΓM] [Group 𝔊] [Group 𝔓] [Group 𝔐] [MulAction ΓP YP] [MulAction ΓM YM]
  (i : ΓP →* Γu) (ιu : Γu →* 𝔊) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) (KM : Subgroup 𝔐)
  (au : (Level.triv S K).Act T) (o : T → MonoidAlgebra S 𝔓) (a' : (Level.triv S (K.comap j)).Act T)
  (aM : (Level.triv S KM).Act T) (p k d dM D q : ℕ) (c : T) (Wu : Γu →* Matrix (Fin d) (Fin d) S)
  (WM : ΓM →* Matrix (Fin dM) (Fin dM) S) (lam : Γu →* Multiplicative (ZMod (p ^ k)))
  (ρA : Representation S Γu (Fin d → ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (𝒜P : IntegralDuality.InvariantDownwardFamily ΓP YP) (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM) (gS gL Q : T)
  (α : coefficientCohomology aM (wRep p k dM WM) ιM q →ₗ[T] coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1))
  (lc : coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1) →+ coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (1 + (D - 1))),
  p.Prime → 0 < k → (p : S) ≠ 0 → 0 < D → Function.Injective i → Function.Injective j → (∀ γ, j (ιP γ) = ιu (i γ)) →
  (∀ t, au.op t - MonoidAlgebra.mapDomain j (o t) ∈ (Level.triv S K).ideal) →
  (∀ t, a'.op t - o t ∈ (Level.triv S (K.comap j)).ideal) → IsTensorCoefficientRep p k d Wu lam ρA →
  IsCupProductAlong (MonoidHom.id ΓP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) 1 (D - 1)
    (lamCupV _ p k (lam.comp i)) lc →
  (∀ x, lc (α x) = 0 → c • x = 0) →
  (∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q, α x ∈ IntegralDuality.InteriorCohomology 𝒜P (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (D - 1)) →
  (∀ (𝒜 : IntegralDuality.InvariantDownwardFamily ΓP YP) z, z ∈ IntegralDuality.InteriorCohomology 𝒜 (Rep.res i (coefficientModule au ρA ιu)) D → 𝒜 = 𝒜P →
    ∃ Y : coefficientCohomology au ρA ιu D, gS • z = groupCohomology.map i (𝟙 _) D Y) →
  (∀ Y : coefficientCohomology au ρA ιu D, (gL * Q) • Y = 0) →
  ∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q, ((2 : T) * gS * gL * Q * c) • x = 0
def DegreeShiftQuotientAlphaMap : Prop :=
  ∀ (S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group Γu] [Group ΓP] [Group ΓM]
    [Group 𝔊] [Group 𝔓] [Group 𝔐] [MulAction ΓP YP] [MulAction ΓM YM] (i : ΓP →* Γu) (π : ΓP →* ΓM) (ιu : Γu →* 𝔊)
    (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊) (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊) (au : (Level.triv S K).Act T)
    (o : T → MonoidAlgebra S 𝔓) (aM : (Level.triv S ((K.comap j).map pr)).Act T) (p k R Ra D d : ℕ)
    (y : ΓP → Fin R → ZMod (p ^ k)) (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (lam : Γu →* Multiplicative (ZMod (p ^ k))) (dd : ΓP) (uI : S) (Wu : Γu →* Matrix (Fin d) (Fin d) S)
    (𝒜P : IntegralDuality.InvariantDownwardFamily ΓP YP) (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM) (m : IntegralDuality.Mor 𝒜P IntegralDuality.InvariantDownwardFamily.emp 𝒜M IntegralDuality.InvariantDownwardFamily.emp)
    (a' : (Level.triv S (K.comap j)).Act T),
    SiegelCrossedHomData i π ιu ιP ιM j pr K au o aM p k Ra y A lam dd uI → m.φ = π → a'.op = o →
  ∀ (dM s : ℕ) (WM WM' : ΓM →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S) (e₀ : Sˣ)
    (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)), (∀ γ, κ * (Wu.comp i) γ = WM' (π γ) * κ) →
    (∃ σ : Matrix (Fin d) (Fin dM) S, κ * σ = 1) → κ * (Wu.comp i) dd = (e₀ : S) • κ →
    IsStableFiltrationModPrimePow π p k (Wu.comp i) dd Fl (fun a => e₀ * (1 + (p : S)) ^ (s + 1 - a)) → Fl 0 = ⊥ →
    (∀ v, v ∈ Fl s ↔ κ.map (algebraMap S (quotientByPow S p k)) *ᵥ v = 0) →
    (∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) →
  ∀ q, D ≤ q + R → q + Ra < D →
  ∃ α : coefficientCohomology aM (wRep p k dM WM) ιM q →ₗ[T] coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1),
    (∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q, α x ∈ IntegralDuality.InteriorCohomology 𝒜P (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (D - 1)) ∧
    ∀ lc : coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1) →+ coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (1 + (D - 1)),
      IsCupProductAlong (MonoidHom.id ΓP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) 1 (D - 1)
        (lamCupV _ p k (lam.comp i)) lc →
      ∀ x, lc (α x) = 0 → algebraMap S T ((R.factorial : S) ^ 2 * tLoss uI (s + Ra) ^ (s * 2 ^ R)) • x = 0
def zmodResidue (S : Type) [CommRing S] (p k : ℕ) (c : ZMod (p ^ k)) : quotientByPow S p k := ((c.val : ℕ) : quotientByPow S p k)
def lastCoordinates (R Ra : ℕ) (h : Ra ≤ R) : Fin Ra → Fin R := fun i => ⟨R - Ra + i.val, by have := i.isLt; omega⟩
def hRep {S Γ Q : Type} [CommRing S] [Group Γ] [Group Q] (π : Γ →* Q) (p k : ℕ) {d dM : ℕ}
    (V : Γ →* Matrix (Fin d) (Fin d) S) (WM : Q →* Matrix (Fin dM) (Fin dM) S) :
    Representation S Γ (Matrix (Fin d) (Fin dM) (quotientByPow S p k)) where
  toFun γ :=
    { toFun := fun X => (V γ).map (algebraMap S (quotientByPow S p k)) * X * (WM (π γ⁻¹)).map (algebraMap S (quotientByPow S p k))
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.map_mul, Matrix.mul_assoc]
def TopLift : Prop :=
  ∀ (S Γ Q : Type) [CommRing S] [Group Γ] [Group Q] (π : Γ →* Q) (p k R Ra d dM s : ℕ) (hR : Ra < R)
    (y : Γ → Fin R → ZMod (p ^ k)) (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dd : Γ) (uI : S)
    (V : Γ →* Matrix (Fin d) (Fin d) S) (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (e₀ : Sˣ) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)),
    p.Prime → 0 < k → Function.Surjective π → (∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) →
    (∀ x a b, (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0) → HasMonomialCohomologyBasis (ZMod (p ^ k)) π.ker y →
    (∀ γ, π (dd⁻¹ * γ * dd) = π γ) →
    (∀ γ a, y (dd⁻¹ * γ * dd) a = (if R - Ra ≤ a.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ a) →
    uI * (1 + (p : S)) = 1 →
    (∀ γ, κ * V γ = WM' (π γ) * κ) → (∃ σ : Matrix (Fin d) (Fin dM) S, κ * σ = 1) → κ * V dd = (e₀ : S) • κ →
    IsStableFiltrationModPrimePow π p k V dd Fl (fun a => e₀ * (1 + (p : S)) ^ (s + 1 - a)) → Fl 0 = ⊥ →
    (∀ v, v ∈ Fl s ↔ κ.map (algebraMap S (quotientByPow S p k)) *ᵥ v = 0) →
    (∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) →
    ∃ ω : (Fin Ra → Γ) → Matrix (Fin d) (Fin dM) (quotientByPow S p k), IsCoc (Rep.of (hRep π p k V WM)) Ra ω ∧
      ∀ γ, κ.map (algebraMap S (quotientByPow S p k)) * ω γ =
        (algebraMap S (quotientByPow S p k) (tLoss uI (s + Ra) ^ (s * 2 ^ R)) * zmodResidue S p k (determinantCochain π y A (lastCoordinates R Ra hR.le) γ)) • 1
def CupAlpha : Prop :=
  ∀ (S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group Γu] [Group ΓP] [Group ΓM]
    [Group 𝔊] [Group 𝔓] [Group 𝔐] [MulAction ΓP YP] [MulAction ΓM YM] (i : ΓP →* Γu) (π : ΓP →* ΓM) (ιu : Γu →* 𝔊)
    (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊) (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊) (au : (Level.triv S K).Act T)
    (o : T → MonoidAlgebra S 𝔓) (aM : (Level.triv S ((K.comap j).map pr)).Act T) (p k R Ra D d : ℕ)
    (y : ΓP → Fin R → ZMod (p ^ k)) (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (lam : Γu →* Multiplicative (ZMod (p ^ k))) (dd : ΓP) (uI : S) (Wu : Γu →* Matrix (Fin d) (Fin d) S)
    (𝒜P : IntegralDuality.InvariantDownwardFamily ΓP YP) (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM) (m : IntegralDuality.Mor 𝒜P IntegralDuality.InvariantDownwardFamily.emp 𝒜M IntegralDuality.InvariantDownwardFamily.emp)
    (a' : (Level.triv S (K.comap j)).Act T),
    SiegelCrossedHomData i π ιu ιP ιM j pr K au o aM p k Ra y A lam dd uI → m.φ = π → a'.op = o →
  ∀ (dM s : ℕ) (WM WM' : ΓM →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S) (e₀ : Sˣ)
    (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)), (∀ γ, κ * (Wu.comp i) γ = WM' (π γ) * κ) →
    (∃ σ : Matrix (Fin d) (Fin dM) S, κ * σ = 1) → κ * (Wu.comp i) dd = (e₀ : S) • κ →
    IsStableFiltrationModPrimePow π p k (Wu.comp i) dd Fl (fun a => e₀ * (1 + (p : S)) ^ (s + 1 - a)) → Fl 0 = ⊥ →
    (∀ v, v ∈ Fl s ↔ κ.map (algebraMap S (quotientByPow S p k)) *ᵥ v = 0) →
    (∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) →
  ∀ (hR : Ra < R) (Lm : S) (ω : (Fin Ra → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k)),
    IsCoc (Rep.of (hRep π p k (Wu.comp i) WM)) Ra ω → (∀ γ, κ.map (algebraMap S (quotientByPow S p k)) * ω γ =
      (algebraMap S (quotientByPow S p k) Lm * zmodResidue S p k (determinantCochain π y A (lastCoordinates R Ra hR.le) γ)) • 1) →
  ∀ q, D ≤ q + R → q + Ra < D →
  ∃ α : coefficientCohomology aM (wRep p k dM WM) ιM q →ₗ[T] coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1),
    (∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q, α x ∈ IntegralDuality.InteriorCohomology 𝒜P (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (D - 1)) ∧
    ∀ lc : coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (D - 1) →+ coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (1 + (D - 1)),
      IsCupProductAlong (MonoidHom.id ΓP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) 1 (D - 1)
        (lamCupV _ p k (lam.comp i)) lc →
      ∀ x, lc (α x) = 0 → algebraMap S T ((Ra.factorial : S) ^ 2 * Lm) • x = 0
end WeightedDegreeShifting
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SupportWeightFiltration
variable {S ΓP ΓM : Type} [CommRing S] [Group ΓP] [Group ΓM] {p k d : ℕ}
def supp (P : Fin d → Prop) : Submodule S (Fin d → quotientByPow S p k) where
  carrier := {v | ∀ i, P i → v i = 0}
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' i _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]
theorem mem_supp {P : Fin d → Prop} {v : Fin d → quotientByPow S p k} : v ∈ supp (S := S) (p := p) (k := k) P ↔ ∀ i, P i → v i = 0 :=
  Iff.rfl
theorem wRep_apply (V : ΓP →* Matrix (Fin d) (Fin d) S) (γ : ΓP) (v : Fin d → quotientByPow S p k) (i : Fin d) :
    wRep p k d V γ v i = ∑ j, algebraMap S (quotientByPow S p k) (V γ i j) * v j := by
  simp [wRep, Matrix.mulVec, dotProduct]
theorem weightFiltration_of_triangular (π : ΓP →* ΓM) (V : ΓP →* Matrix (Fin d) (Fin d) S) (dd : ΓP) (ew : ℕ → S) (m : Fin d → ℕ) (h : ℕ)
    (hV1 : ∀ γ i j, V γ i j ≠ 0 → m i ≤ m j)
    (hV2 : ∀ γ, π γ = 1 → ∀ i j, m i = m j → V γ i j = if i = j then 1 else 0)
    (hoff : ∀ i j, i ≠ j → V dd i j = 0)
    (hw : ∀ i, algebraMap S (quotientByPow S p k) (V dd i i) = algebraMap S (quotientByPow S p k) (ew (m i + h))) :
    IsStableFiltrationModPrimePow π p k V dd (fun c => supp (S := S) (p := p) (k := k) fun i => c < m i + h) ew := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab v hv i hi
    exact hv i (by omega)
  · intro a γ v hv i hi
    rw [wRep_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hz : V γ i j = 0
    · simp [hz]
    · rw [hv j (by have := hV1 γ i j hz; omega), mul_zero]
  · intro a γ hγ v hv i hi
    rw [Pi.sub_apply, wRep_apply, sub_eq_zero, Finset.sum_eq_single i]
    · rw [hV2 γ hγ i i rfl, if_pos rfl, map_one, one_mul]
    · intro j _ hji
      by_cases hv0 : v j = 0
      · rw [hv0, mul_zero]
      · have hmj : m j + h ≤ a + 1 := by
          by_contra hc
          exact hv0 (hv j (by omega))
        by_cases hz : V γ i j = 0
        · simp [hz]
        · have := hV1 γ i j hz
          rw [hV2 γ hγ i j (by omega), if_neg (Ne.symm hji), map_zero, zero_mul]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · intro a v hv i hi
    rw [Pi.sub_apply, wRep_apply, Finset.sum_eq_single i]
    · by_cases hv0 : v i = 0
      · simp [hv0]
      · have hmi : m i + h = a + 1 := by
          have : ¬ (a + 1 < m i + h) := fun hc => hv0 (hv i hc)
          omega
        rw [hw i, hmi, Pi.smul_apply, Algebra.smul_def, sub_self]
    · intro j _ hji
      rw [hoff i j (Ne.symm hji), map_zero, zero_mul]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
end SupportWeightFiltration
end WeightedShifting
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MatrixAnnihilation
open WeightedDegreeShifting
variable {S : Type} [CommRing S]

abbrev reductionModPow₂ (S : Type) [CommRing S] (p k : ℕ) : S →+* quotientByPow S p k := algebraMap S (quotientByPow S p k)

theorem natCast_pow_mem_span_pow (p k : ℕ) : ((p : S) ^ k : S) ∈ Ideal.span {(p : S) ^ k} := Ideal.subset_span rfl

theorem reductionModPow_pow_eq_zero (p k : ℕ) : (reductionModPow₂ S p k) ((p : S) ^ k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (natCast_pow_mem_span_pow p k)

theorem modP_natCast_pow_eq_zero (p k : ℕ) : ((p : quotientByPow S p k)) ^ k = 0 := by
  rw [← map_natCast (reductionModPow₂ S p k), ← map_pow]
  exact reductionModPow_pow_eq_zero p k

theorem castZero (p k : ℕ) : (Int.castRingHom (quotientByPow S p k)) ((p ^ k : ℕ) : ℤ) = 0 := by
  rw [eq_intCast]
  push_cast
  exact modP_natCast_pow_eq_zero p k

def zeta (S : Type) [CommRing S] (p k : ℕ) : ZMod (p ^ k) →+* quotientByPow S p k :=
  (Ideal.Quotient.lift (Ideal.span {((p ^ k : ℕ) : ℤ)}) (Int.castRingHom (quotientByPow S p k)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, castZero, zero_mul])).comp (Int.quotientSpanNatEquivZMod (p ^ k)).symm.toRingHom

theorem zres_eq_zeta (p k : ℕ) (hpk : 0 < p ^ k) (c : ZMod (p ^ k)) : zmodResidue S p k c = zeta S p k c := by
  have : NeZero (p ^ k) := ⟨hpk.ne'⟩
  unfold zmodResidue
  conv_rhs => rw [← ZMod.natCast_zmod_val c]
  rw [map_natCast]

theorem inv_one_add_prime_mul_cancel (p k : ℕ) (hp : p.Prime) : ((1 + p : ZMod (p ^ k)))⁻¹ * (1 + p) = 1 := by
  have hc : Nat.Coprime (1 + p) (p ^ k) := Nat.Coprime.pow_right k (by simp [Nat.coprime_add_self_left])
  have := ZMod.coe_mul_inv_eq_one (1 + p) hc
  push_cast at this
  rw [mul_comm]
  exact this

theorem zeta_inv (p k : ℕ) (hp : p.Prime) (uI : S) (huI : uI * (1 + (p : S)) = 1) :
    zeta S p k ((1 + p : ZMod (p ^ k)))⁻¹ = reductionModPow₂ S p k uI := by
  have h1 := congrArg (zeta S p k) (inv_one_add_prime_mul_cancel p k hp)
  rw [map_mul, map_add, map_one, map_natCast] at h1
  have h2 := congrArg (reductionModPow₂ S p k) huI
  rw [map_mul, map_add, map_one, map_natCast] at h2
  linear_combination (reductionModPow₂ S p k uI) * h1 - (zeta S p k ((1 + p : ZMod (p ^ k)))⁻¹) * h2

def cV (S : Type) [CommRing S] (p k : ℕ) : ZMod (p ^ k) → S := fun a => ((a.val : ℕ) : S)

theorem modCast {X : Type} [AddCommGroup X] [Module S X] (p k : ℕ) (hX : ∀ x : X, ((p : S) ^ k) • x = 0)
    (m : ℕ) (x : X) : ((m % p ^ k : ℕ) : S) • x = (m : S) • x := by
  conv_rhs => rw [← Nat.mod_add_div m (p ^ k)]
  rw [Nat.cast_add, add_smul, Nat.cast_mul, Nat.cast_pow, mul_comm, mul_smul, hX, smul_zero, add_zero]

theorem via_cV_of_pow_smul_eq_zero {X : Type} [AddCommGroup X] [Module S X] (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hX : ∀ x : X, ((p : S) ^ k) • x = 0) : Via (cV S p k) X := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  refine ⟨fun x => by simp [cV, ZMod.val_one], fun a b x => ⟨?_, ?_⟩⟩
  · simp only [cV, ZMod.val_add]
    rw [modCast p k hX, Nat.cast_add, add_smul]
  · simp only [cV, ZMod.val_mul]
    rw [modCast p k hX, Nat.cast_mul, mul_smul]

theorem matKill {m n : Type} (p k : ℕ) (X : Matrix m n (quotientByPow S p k)) : ((p : S) ^ k) • X = 0 := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.zero_apply]
  rw [← algebraMap_smul (quotientByPow S p k), reductionModPow_pow_eq_zero, zero_smul]
end MatrixAnnihilation
end WeightedShifting
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CoordinateSurjection
open WeightedDegreeShifting MatrixAnnihilation
variable {S Γ Q : Type} [CommRing S] [Group Γ] [Group Q]

def conjByInvHom (dd : Γ) : Γ →* Γ where
  toFun γ := dd⁻¹ * γ * dd
  map_one' := by group
  map_mul' a b := by group

theorem conjByInvHom_apply (dd γ : Γ) : conjByInvHom dd γ = dd⁻¹ * γ * dd := rfl

abbrev HomRepModPow (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM : Q →* Matrix (Fin dM) (Fin dM) S) : Rep S Γ := Rep.of (hRep π p k V WM)

abbrev WeightHomRepModPrimePow (π : Γ →* Q) (p k : ℕ) {dM : ℕ} (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) : Rep S Γ :=
  Rep.of (hRep π p k (WM'.comp π) WM)

theorem HV_rho_apply (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM : Q →* Matrix (Fin dM) (Fin dM) S) (γ : Γ) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) :
    (HomRepModPow π p k V WM).ρ γ X = (V γ).map (reductionModPow₂ S p k) * X * (WM (π γ⁻¹)).map (reductionModPow₂ S p k) := rfl

theorem HW_rho_apply (π : Γ →* Q) (p k : ℕ) {dM : ℕ} (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (γ : Γ)
    (X : Matrix (Fin dM) (Fin dM) (quotientByPow S p k)) :
    (WeightHomRepModPrimePow π p k WM WM').ρ γ X = (WM' (π γ)).map (reductionModPow₂ S p k) * X * (WM (π γ⁻¹)).map (reductionModPow₂ S p k) := rfl

def leftMulModPow (p k : ℕ) {d dM : ℕ} (κ : Matrix (Fin dM) (Fin d) S) :
    Matrix (Fin d) (Fin dM) (quotientByPow S p k) →ₗ[S] Matrix (Fin dM) (Fin dM) (quotientByPow S p k) where
  toFun X := κ.map (reductionModPow₂ S p k) * X
  map_add' X Y := Matrix.mul_add _ _ _
  map_smul' c X := Matrix.mul_smul _ c X

def leftMulModPowRepHom (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (hκ : ∀ γ, κ * V γ = WM' (π γ) * κ) : HomRepModPow π p k V WM ⟶ WeightHomRepModPrimePow π p k WM WM' :=
  Rep.ofHom ⟨leftMulModPow p k κ, fun γ => LinearMap.ext fun X => by
    show κ.map (reductionModPow₂ S p k) * ((V γ).map (reductionModPow₂ S p k) * X * (WM (π γ⁻¹)).map (reductionModPow₂ S p k)) =
      (WM' (π γ)).map (reductionModPow₂ S p k) * (κ.map (reductionModPow₂ S p k) * X) * (WM (π γ⁻¹)).map (reductionModPow₂ S p k)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, hκ, Matrix.map_mul,
      Matrix.mul_assoc _ (κ.map _)]⟩

theorem leftMulModPowRepHom_apply (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (hκ : ∀ γ, κ * V γ = WM' (π γ) * κ) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) :
    (leftMulModPowRepHom π p k V WM WM' κ hκ).hom X = κ.map (reductionModPow₂ S p k) * X := rfl

def uV (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S) (dd : Γ) :
    Matrix (Fin d) (Fin dM) (quotientByPow S p k) →ₗ[S] Matrix (Fin d) (Fin dM) (quotientByPow S p k) where
  toFun X := (V dd).map (reductionModPow₂ S p k) * X
  map_add' X Y := Matrix.mul_add _ _ _
  map_smul' c X := Matrix.mul_smul _ c X

theorem isSemi_conjByInvHom_uV (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM : Q →* Matrix (Fin dM) (Fin dM) S) (dd : Γ) (hφ : ∀ γ, π (dd⁻¹ * γ * dd) = π γ) :
    IsSemi (HomRepModPow π p k V WM) (conjByInvHom dd) (uV p k V dd) := by
  intro γ X
  show (V dd).map (reductionModPow₂ S p k) * ((V (dd⁻¹ * γ * dd)).map (reductionModPow₂ S p k) * X *
      (WM (π (dd⁻¹ * γ * dd)⁻¹)).map (reductionModPow₂ S p k)) =
    (V γ).map (reductionModPow₂ S p k) * ((V dd).map (reductionModPow₂ S p k) * X) * (WM (π γ⁻¹)).map (reductionModPow₂ S p k)
  have e1 : π ((dd⁻¹ * γ * dd)⁻¹) = π γ⁻¹ := by
    rw [show (dd⁻¹ * γ * dd)⁻¹ = dd⁻¹ * γ⁻¹ * dd by group, hφ]
  have e2 : (V dd).map (reductionModPow₂ S p k) * (V (dd⁻¹ * γ * dd)).map (reductionModPow₂ S p k) =
      (V γ).map (reductionModPow₂ S p k) * (V dd).map (reductionModPow₂ S p k) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_mul, ← map_mul]
    congr 2
    group
  rw [e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]

theorem isSemi_conjByInvHom_smul_id (π : Γ →* Q) (p k : ℕ) {dM : ℕ} (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (dd : Γ) (e : S)
    (hφ : ∀ γ, π (dd⁻¹ * γ * dd) = π γ) :
    IsSemi (WeightHomRepModPrimePow π p k WM WM') (conjByInvHom dd) (e • LinearMap.id) := by
  intro γ X
  have e1 : π ((dd⁻¹ * γ * dd)⁻¹) = π γ⁻¹ := by
    rw [show (dd⁻¹ * γ * dd)⁻¹ = dd⁻¹ * γ⁻¹ * dd by group, hφ]
  rw [HW_rho_apply, HW_rho_apply, conjByInvHom_apply, hφ, e1]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Matrix.mul_smul, Matrix.smul_mul]

theorem mapSmul {m n : Type} (p k : ℕ) (c : S) (M : Matrix m n S) :
    (c • M).map (reductionModPow₂ S p k) = reductionModPow₂ S p k c • M.map (reductionModPow₂ S p k) := by
  ext i j
  simp

theorem leftMulModPowRepHom_uV (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (hκ : ∀ γ, κ * V γ = WM' (π γ) * κ) (dd : Γ) (e : S) (hdd : κ * V dd = e • κ)
    (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) :
    (leftMulModPowRepHom π p k V WM WM' κ hκ).hom (uV p k V dd X) = (e • LinearMap.id : Matrix (Fin dM) (Fin dM) (quotientByPow S p k) →ₗ[S] _)
      ((leftMulModPowRepHom π p k V WM WM' κ hκ).hom X) := by
  rw [leftMulModPowRepHom_apply, leftMulModPowRepHom_apply]
  show κ.map (reductionModPow₂ S p k) * ((V dd).map (reductionModPow₂ S p k) * X) = e • (κ.map (reductionModPow₂ S p k) * X)
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, hdd, mapSmul, Matrix.smul_mul, algebraMap_smul]

theorem kapSurj (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (hκ : ∀ γ, κ * V γ = WM' (π γ) * κ) (σ : Matrix (Fin d) (Fin dM) S) (hσ : κ * σ = 1) (Y : Matrix (Fin dM) (Fin dM) (quotientByPow S p k)) :
    (leftMulModPowRepHom π p k V WM WM' κ hκ).hom (σ.map (reductionModPow₂ S p k) * Y) = Y := by
  rw [leftMulModPowRepHom_apply, ← Matrix.mul_assoc, ← Matrix.map_mul, hσ, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
end CoordinateSurjection
end WeightedShifting
end
end
section
open CategoryTheory
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ColumnFiltration
open WeightedDegreeShifting MatrixAnnihilation CoordinateSurjection
variable {S Γ Q : Type} [CommRing S] [Group Γ] [Group Q]

def columnsInSubmodule (p k : ℕ) {d : ℕ} (dM : ℕ) (P : Submodule S (Fin d → quotientByPow S p k)) :
    Submodule S (Matrix (Fin d) (Fin dM) (quotientByPow S p k)) where
  carrier := {X | ∀ j, (fun i => X i j) ∈ P}
  add_mem' {X Y} hX hY j := P.add_mem (hX j) (hY j)
  zero_mem' j := P.zero_mem
  smul_mem' c X hX j := P.smul_mem c (hX j)

theorem mem_columnsInSubmodule (p k : ℕ) {d : ℕ} (dM : ℕ) (P : Submodule S (Fin d → quotientByPow S p k))
    (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) : X ∈ columnsInSubmodule p k dM P ↔ ∀ j, (fun i => X i j) ∈ P := Iff.rfl

theorem smulP (p k : ℕ) {d : ℕ} (P : Submodule S (Fin d → quotientByPow S p k)) (m : quotientByPow S p k)
    (v : Fin d → quotientByPow S p k) (hv : v ∈ P) : m • v ∈ P := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
  have : (Ideal.Quotient.mk (Ideal.span {(p : S) ^ k}) s) • v = s • v := algebraMap_smul (quotientByPow S p k) s v
  rw [this]
  exact P.smul_mem s hv

theorem mul_col_eq_mulVec (p k : ℕ) {d' d dM : ℕ} (A : Matrix (Fin d') (Fin d) (quotientByPow S p k))
    (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (j : Fin dM) :
    (fun i => (A * X) i j) = A *ᵥ (fun i => X i j) := by
  funext i
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem col_mul (p k : ℕ) {d dM : ℕ} (A : Matrix (Fin d) (Fin d) (quotientByPow S p k))
    (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (B : Matrix (Fin dM) (Fin dM) (quotientByPow S p k)) (j : Fin dM) :
    (fun i => (A * X * B) i j) = ∑ l, B l j • (A *ᵥ (fun i => X i l)) := by
  funext i
  rw [Finset.sum_apply]
  simp only [Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, ← mul_col_eq_mulVec]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem wRep_apply (p k : ℕ) {d : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S) (γ : Γ) (v : Fin d → quotientByPow S p k) :
    wRep p k d V γ v = (V γ).map (reductionModPow₂ S p k) *ᵥ v := rfl

theorem columnsInSubmodule_mono (p k : ℕ) {d : ℕ} (dM : ℕ) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)) (h : Monotone Fl) :
    Monotone (fun a => columnsInSubmodule p k dM (Fl a)) := fun a b hab X hX j => h hab (hX j)

theorem columnsInSubmodule_stable (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM : Q →* Matrix (Fin dM) (Fin dM) S) (P : Submodule S (Fin d → quotientByPow S p k))
    (hP : ∀ γ, ∀ v ∈ P, wRep p k d V γ v ∈ P) (γ : Γ) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (hX : X ∈ columnsInSubmodule p k dM P) : (HomRepModPow π p k V WM).ρ γ X ∈ columnsInSubmodule p k dM P := by
  intro j
  rw [HV_rho_apply, col_mul]
  exact P.sum_mem fun l _ => smulP p k P _ _ (hP γ _ (hX l))

theorem uV_sub_smul_mem_columnsInSubmodule (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S) (dd : Γ) (e : S)
    (P P' : Submodule S (Fin d → quotientByPow S p k)) (hP : ∀ v ∈ P', wRep p k d V dd v - e • v ∈ P)
    (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (hX : X ∈ columnsInSubmodule p k dM P') :
    uV p k V dd X - e • X ∈ columnsInSubmodule p k dM P := by
  intro j
  have h := hP _ (hX j)
  rw [wRep_apply, ← mul_col_eq_mulVec] at h
  exact h

theorem rho_sub_self_mem_columnsInSubmodule (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM : Q →* Matrix (Fin dM) (Fin dM) S) (P P' : Submodule S (Fin d → quotientByPow S p k)) (γ : Γ) (hγ : π γ = 1)
    (hP : ∀ v ∈ P', wRep p k d V γ v - v ∈ P) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (hX : X ∈ columnsInSubmodule p k dM P') :
    (HomRepModPow π p k V WM).ρ γ X - X ∈ columnsInSubmodule p k dM P := by
  intro j
  have h := hP _ (hX j)
  rw [wRep_apply, ← mul_col_eq_mulVec] at h
  rw [HV_rho_apply, map_inv, hγ, inv_one, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact h

theorem columnsInSubmodule_bot (p k : ℕ) {d : ℕ} (dM : ℕ) (P : Submodule S (Fin d → quotientByPow S p k)) (h : P = ⊥) :
    columnsInSubmodule p k dM P = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  ext i j
  have := hX j
  rw [h, Submodule.mem_bot] at this
  exact congrFun this i

theorem columnsInSubmodule_eq_ker (π : Γ →* Q) (p k : ℕ) {d dM : ℕ} (V : Γ →* Matrix (Fin d) (Fin d) S)
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (hκ : ∀ γ, κ * V γ = WM' (π γ) * κ) (P : Submodule S (Fin d → quotientByPow S p k))
    (hP : ∀ v, v ∈ P ↔ κ.map (reductionModPow₂ S p k) *ᵥ v = 0) :
    columnsInSubmodule p k dM P = LinearMap.ker (leftMulModPowRepHom π p k V WM WM' κ hκ).hom.toLinearMap := by
  ext X
  rw [mem_columnsInSubmodule, LinearMap.mem_ker]
  show (∀ j, _) ↔ κ.map (reductionModPow₂ S p k) * X = 0
  constructor
  · intro h
    ext i j
    have h1 := congrFun ((hP _).1 (h j)) i
    have h2 := congrFun (mul_col_eq_mulVec p k (κ.map (reductionModPow₂ S p k)) X j) i
    rw [← h2] at h1
    exact h1
  · intro h j
    rw [hP, ← mul_col_eq_mulVec p k (κ.map (reductionModPow₂ S p k)) X j, h]
    rfl
end ColumnFiltration
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (headProd)
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DeterminantCochainScaling
open WeightedDegreeShifting
variable {Γ Q : Type} [Group Γ] [Group Q]

theorem headProd_map (φ : Γ →* Γ) {n : ℕ} (γ : Fin n → Γ) (j : ℕ) :
    headProd (fun i => φ (γ i)) j = φ (headProd γ j) := by
  unfold headProd
  rw [map_list_prod, List.map_take, List.map_ofFn]
  rfl

theorem le_lastCoordinates (R Ra : ℕ) (h : Ra ≤ R) (i : Fin Ra) : R - Ra ≤ (lastCoordinates R Ra h i).val := by
  simp [lastCoordinates]

theorem lastCoordinates_injective (R Ra : ℕ) (h : Ra ≤ R) : Function.Injective (lastCoordinates R Ra h) := by
  intro a b hab
  have := congrArg Fin.val hab
  simp [lastCoordinates] at this
  exact Fin.ext this

theorem mem_range_lastCoordinates (R Ra : ℕ) (h : Ra ≤ R) (a : Fin R) (ha : R - Ra ≤ a.val) :
    a ∈ Set.range (lastCoordinates R Ra h) :=
  ⟨⟨a.val - (R - Ra), by omega⟩, Fin.ext (by simp [lastCoordinates]; omega)⟩

theorem entry_scale {Λ : Type} [CommRing Λ] (R Ra : ℕ) (B : Matrix (Fin R) (Fin R) Λ)
    (hB : ∀ a b : Fin R, (a.val < R - Ra ∨ b.val < R - Ra) → B a b = if a = b then 1 else 0)
    (c : Λ) (v w : Fin R → Λ) (hw : ∀ b, w b = (if R - Ra ≤ b.val then c else 1) * v b)
    (a : Fin R) (ha : R - Ra ≤ a.val) : (B *ᵥ w) a = c * (B *ᵥ v) a := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hw]
  by_cases hb : R - Ra ≤ b.val
  · rw [if_pos hb]
    ring
  · have hab : a ≠ b := fun e => hb (e ▸ ha)
    rw [hB a b (Or.inr (by omega)), if_neg hab]
    ring

theorem determinantCochain_comp_eq_pow_mul {Λ : Type} [CommRing Λ] (π : Γ →* Q) (R Ra : ℕ) (hR : Ra ≤ R) (y : Γ → Fin R → Λ)
    (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Γ →* Γ) (c : Λ) (hφ : ∀ γ, π (φ γ) = π γ)
    (hA : ∀ x (a b : Fin R), (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0)
    (hy : ∀ γ (a : Fin R), y (φ γ) a = (if R - Ra ≤ a.val then c else 1) * y γ a) (γ : Fin Ra → Γ) :
    determinantCochain π y A (lastCoordinates R Ra hR) (fun i => φ (γ i)) = c ^ Ra * determinantCochain π y A (lastCoordinates R Ra hR) γ := by
  unfold determinantCochain
  have : (Matrix.of fun i i' : Fin Ra => (A (π (headProd (fun i => φ (γ i)) i'.val))).mulVec (y (φ (γ i')))
      (lastCoordinates R Ra hR i)) = c • Matrix.of fun i i' : Fin Ra => (A (π (headProd γ i'.val))).mulVec (y (γ i'))
      (lastCoordinates R Ra hR i) := by
    ext i i'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [headProd_map, hφ]
    exact entry_scale R Ra _ (hA _) c _ _ (hy _) _ (le_lastCoordinates R Ra hR i)
  rw [this, Matrix.det_smul, Fintype.card_fin]
end DeterminantCochainScaling
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (headProd IsCoc)
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TopDegreeCocycle
open WeightedDegreeShifting MatrixAnnihilation CoordinateSurjection DeterminantCochainScaling
variable {S Γ Q : Type} [CommRing S] [Group Γ] [Group Q]

def om0 (S : Type) [CommRing S] (π : Γ →* Q) (p k R Ra : ℕ) (hR : Ra ≤ R) (y : Γ → Fin R → ZMod (p ^ k))
    (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dM : ℕ) :
    (Fin Ra → Γ) → Matrix (Fin dM) (Fin dM) (quotientByPow S p k) :=
  fun γ => zmodResidue S p k (determinantCochain π y A (lastCoordinates R Ra hR) γ) • 1

theorem map_reductionModPow_eq_det_smul (p k R : ℕ) {dM : ℕ} (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S)
    (hW : ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) (x : Q) :
    (WM' x).map (reductionModPow₂ S p k) = (A x).det.val • (WM x).map (reductionModPow₂ S p k) := by
  ext i j
  have := congrFun (hW x (Pi.single j 1)) i
  rw [show wRep p k dM WM' x (Pi.single j 1) = (WM' x).map (reductionModPow₂ S p k) *ᵥ Pi.single j 1 from rfl,
    show wRep p k dM WM x (Pi.single j 1) = (WM x).map (reductionModPow₂ S p k) *ᵥ Pi.single j 1 from rfl,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  simpa [Matrix.col, Matrix.transpose_apply] using this

theorem map_algP_mul_map_inv_eq_one (π : Γ →* Q) (p k : ℕ) {dM : ℕ} (WM : Q →* Matrix (Fin dM) (Fin dM) S) (g : Γ) :
    (WM (π g)).map (reductionModPow₂ S p k) * (WM (π g⁻¹)).map (reductionModPow₂ S p k) = 1 := by
  rw [← Matrix.map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem equiv_one (π : Γ →* Q) (p k R : ℕ) (hpk : 0 < p ^ k) {dM : ℕ} (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S)
    (hW : ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) (g : Γ) (m : quotientByPow S p k) :
    (WeightHomRepModPrimePow π p k WM WM').ρ g (m • (1 : Matrix (Fin dM) (Fin dM) (quotientByPow S p k))) =
      (zeta S p k (A (π g)).det * m) • 1 := by
  rw [HW_rho_apply, map_reductionModPow_eq_det_smul p k R A WM WM' hW, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
    map_algP_mul_map_inv_eq_one, ← zres_eq_zeta p k hpk, ← Nat.cast_smul_eq_nsmul (quotientByPow S p k), smul_smul, mul_comm]
  rfl

theorem dG_om0_eq_zeta_smul_one (π : Γ →* Q) (p k R Ra : ℕ) (hpk : 0 < p ^ k) (hR : Ra ≤ R) (y : Γ → Fin R → ZMod (p ^ k))
    (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) {dM : ℕ} (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S)
    (hW : ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) (g : Fin (Ra + 1) → Γ) :
    ArithmeticGroupCohomology.LerayHirschCup.dG (WeightHomRepModPrimePow π p k WM WM').ρ Ra (om0 S π p k R Ra hR y A dM) g =
      zeta S p k (ArithmeticGroupCohomology.LerayHirschCup.dG (chRep ((Matrix.detMonoidHom.comp A).comp π)) Ra (determinantCochain π y A (lastCoordinates R Ra hR)) g) • 1 := by
  simp only [ArithmeticGroupCohomology.LerayHirschCup.dG, map_add, add_smul, map_sum, Finset.sum_smul]
  congr 1
  · rw [om0, equiv_one π p k R hpk A WM WM' hW, zres_eq_zeta p k hpk]
    congr 1
    show _ = zeta S p k ((A (π (g 0))).det • determinantCochain π y A (lastCoordinates R Ra hR) fun i => g i.succ)
    rw [smul_eq_mul, map_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [om0, zres_eq_zeta p k hpk, smul_eq_mul, map_mul, map_pow, map_neg, map_one, ← smul_smul]
    rw [← algebraMap_smul (quotientByPow S p k) ((-1 : S) ^ ((j : ℕ) + 1))]
    simp

theorem isCoc_om0 (h3 : DeterminantCochainIsCocycle) (π : Γ →* Q) (p k R Ra : ℕ) (hpk : 0 < p ^ k) (hR : Ra ≤ R)
    (y : Γ → Fin R → ZMod (p ^ k)) (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) {dM : ℕ}
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S)
    (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x (a b : Fin R), (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0)
    (hW : ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) :
    IsCoc (WeightHomRepModPrimePow π p k WM WM') Ra (om0 S π p k R Ra hR y A dM) := by
  have hD := h3 Γ Q (ZMod (p ^ k)) R Ra π y A (lastCoordinates R Ra hR) (lastCoordinates_injective R Ra hR) hy (fun x i i' h => by
    apply hA
    rcases h with h | h
    · left
      by_contra h'
      exact h (mem_range_lastCoordinates R Ra hR i (by omega))
    · right
      by_contra h'
      exact h (mem_range_lastCoordinates R Ra hR i' (by omega)))
  show (inhomogeneousCochains.d _ Ra).hom _ = 0
  rw [ArithmeticGroupCohomology.LerayHirschCup.d_eq]
  funext g
  rw [dG_om0_eq_zeta_smul_one π p k R Ra hpk hR y A WM WM' hW g]
  have := congrFun hD g
  rw [ArithmeticGroupCohomology.LerayHirschCup.d_eq] at this
  rw [show ArithmeticGroupCohomology.LerayHirschCup.dG (chRep ((Matrix.detMonoidHom.comp A).comp π)) Ra (determinantCochain π y A (lastCoordinates R Ra hR)) g = 0
    from this, map_zero, zero_smul]
  rfl
end TopDegreeCocycle
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (headProd IsCoc)
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TopCocyclePullback
open WeightedDegreeShifting MatrixAnnihilation CoordinateSurjection DeterminantCochainScaling TopDegreeCocycle
variable {S Γ Q : Type} [CommRing S] [Group Γ] [Group Q]

theorem om0_conjByInvHom (π : Γ →* Q) (p k R Ra : ℕ) (hp : p.Prime) (hpk : 0 < p ^ k) (hR : Ra ≤ R)
    (y : Γ → Fin R → ZMod (p ^ k)) (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dM : ℕ) (dd : Γ) (uI : S)
    (huI : uI * (1 + (p : S)) = 1) (hφ : ∀ γ, π (dd⁻¹ * γ * dd) = π γ)
    (hA : ∀ x (a b : Fin R), (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0)
    (hyφ : ∀ γ a, y (dd⁻¹ * γ * dd) a = (if R - Ra ≤ a.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ a)
    (γ : Fin Ra → Γ) :
    om0 S π p k R Ra hR y A dM (fun i => conjByInvHom dd (γ i)) = uI ^ Ra • om0 S π p k R Ra hR y A dM γ := by
  unfold om0
  rw [determinantCochain_comp_eq_pow_mul π R Ra hR y A (conjByInvHom dd) ((1 + p : ZMod (p ^ k)))⁻¹ (fun γ => hφ γ) hA (fun γ a => hyφ γ a) γ,
    zres_eq_zeta p k hpk, zres_eq_zeta p k hpk, map_mul, map_pow, zeta_inv p k hp uI huI,
    ← algebraMap_smul (quotientByPow S p k) (uI ^ Ra), smul_smul, map_pow]

theorem om0_pure (h3 : DeterminantCochainIsCocycle) (π : Γ →* Q) (p k R Ra : ℕ) (hp : p.Prime) (hpk : 0 < p ^ k) (hR : Ra ≤ R)
    (y : Γ → Fin R → ZMod (p ^ k)) (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) {dM : ℕ}
    (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (dd : Γ) (uI e : S)
    (huI : uI * (1 + (p : S)) = 1) (hφ : ∀ γ, π (dd⁻¹ * γ * dd) = π γ)
    (hA : ∀ x (a b : Fin R), (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0)
    (hyφ : ∀ γ a, y (dd⁻¹ * γ * dd) a = (if R - Ra ≤ a.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ a)
    (hc : IsCoc (WeightHomRepModPrimePow π p k WM WM') Ra (om0 S π p k R Ra hR y A dM)) :
    Pure (WeightHomRepModPrimePow π p k WM WM') (conjByInvHom dd) (e • LinearMap.id) Ra (e * uI ^ Ra)
      (groupCohomology.π _ Ra (cocyclesMk (A := WeightHomRepModPrimePow π p k WM WM') (om0 S π p k R Ra hR y A dM) hc)) := by
  intro β hβ
  obtain ⟨z', hz', hβz⟩ := hβ (cocyclesMk (A := WeightHomRepModPrimePow π p k WM WM') _ hc)
  rw [hβz]
  have : z' = (e * uI ^ Ra) • cocyclesMk (A := WeightHomRepModPrimePow π p k WM WM') (om0 S π p k R Ra hR y A dM) hc := by
    apply EigenvectorPolynomialAction.iInj
    rw [map_smul]
    funext γ
    rw [hz' γ, iCocycles_mk _ hc, Pi.smul_apply]
    show e • om0 S π p k R Ra hR y A dM (fun i => conjByInvHom dd (γ i)) = _
    rw [om0_conjByInvHom π p k R Ra hp hpk hR y A dM dd uI huI hφ hA hyφ γ, smul_smul]
  rw [this, map_smul]
end TopCocyclePullback
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace FactorDivisibility
open WeightedDegreeShifting MatrixAnnihilation DeterminantCochainScaling
variable {S : Type} [CommRing S]

def eW (e₀ uI : S) (p s Ra : ℕ) : ℕ → S := fun i => if i = 0 then e₀ * uI ^ Ra else e₀ * (1 + (p : S)) ^ (s + 1 - i)

def tW (p k R Ra : ℕ) : Fin R → ZMod (p ^ k) := fun j => if R - Ra ≤ j.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1

theorem zeta_prod_t (p k R Ra : ℕ) (hp : p.Prime) (uI : S) (huI : uI * (1 + (p : S)) = 1) (I : Finset (Fin R)) :
    zeta S p k (∏ j ∈ I, tW p k R Ra j) = reductionModPow₂ S p k uI ^ (I.filter (fun j : Fin R => R - Ra ≤ j.val)).card := by
  rw [map_prod]
  simp only [tW, apply_ite (zeta S p k), map_one, zeta_inv p k hp uI huI]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem card_last (R Ra : ℕ) (hR : Ra ≤ R) (I : Finset (Fin R)) :
    (I.filter (fun j : Fin R => R - Ra ≤ j.val)).card ≤ Ra := by
  calc (I.filter (fun j : Fin R => R - Ra ≤ j.val)).card ≤ (Finset.univ.image (lastCoordinates R Ra hR)).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter] at hj
        obtain ⟨a, ha⟩ := mem_range_lastCoordinates R Ra hR j hj.2
        exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Ra := Finset.card_fin Ra

theorem unitEq {M : Type} [CommRing M] (E Ei u q : M) (Ra m' r a : ℕ) (hRa : Ra = m' + r) (hX : E * Ei = 1)
    (hP : u ^ m' * q ^ m' = 1) (hR : u ^ r * q ^ r = 1) (hT : u ^ (a + r) * q ^ (a + r) = 1) :
    (-(Ei * q ^ m' * q ^ r * u ^ (a + r))) * (E * u ^ Ra - E * q ^ a * u ^ m') = 1 - u ^ (a + r) := by
  subst hRa
  linear_combination (-(u ^ (a + r))) * ((u ^ m' * q ^ m' * (u ^ r * q ^ r)) * hX + (u ^ r * q ^ r) * hP + hR) +
    (u ^ m' * q ^ m' * (u ^ (a + r) * q ^ (a + r))) * hX + (u ^ (a + r) * q ^ (a + r)) * hP + hT

theorem factor_div (p k R Ra s : ℕ) (hp : p.Prime) (hpk : 0 < p ^ k) (hR : Ra ≤ R) (e₀ : Sˣ) (uI : S)
    (huI : uI * (1 + (p : S)) = 1) (i : ℕ) (hi : i ∈ Finset.Icc 1 s) (I : Finset (Fin R)) :
    ∃ g : S, reductionModPow₂ S p k (g * (eW (e₀ : S) uI p s Ra 0 - eW (e₀ : S) uI p s Ra i *
      cV S p k (∏ j ∈ I, tW p k R Ra j))) = reductionModPow₂ S p k (tLoss uI (s + Ra)) := by
  have hm' := card_last R Ra hR I
  set m' := (I.filter (fun j : Fin R => R - Ra ≤ j.val)).card with hm'def
  obtain ⟨r, hr⟩ : ∃ r, Ra = m' + r := ⟨Ra - m', by omega⟩
  have hi1 := Finset.mem_Icc.1 hi
  set a := s + 1 - i with ha
  have hmem : a + r ∈ Finset.Icc 1 (s + Ra) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  obtain ⟨rest, hrest⟩ : (1 - uI ^ (a + r)) ∣ tLoss uI (s + Ra) := Finset.dvd_prod_of_mem _ hmem
  have hc : reductionModPow₂ S p k (cV S p k (∏ j ∈ I, tW p k R Ra j)) = reductionModPow₂ S p k uI ^ m' := by
    rw [show reductionModPow₂ S p k (cV S p k (∏ j ∈ I, tW p k R Ra j)) = zmodResidue S p k (∏ j ∈ I, tW p k R Ra j) from
      map_natCast _ _, zres_eq_zeta p k hpk, zeta_prod_t p k R Ra hp uI huI]
  have hq : reductionModPow₂ S p k uI * (1 + (p : quotientByPow S p k)) = 1 := by
    have := congrArg (reductionModPow₂ S p k) huI
    rw [map_mul, map_add, map_one, map_natCast] at this
    exact this
  have hpow : ∀ n : ℕ, reductionModPow₂ S p k uI ^ n * (1 + (p : quotientByPow S p k)) ^ n = 1 := fun n => by
    rw [← mul_pow, hq, one_pow]
  have hX : reductionModPow₂ S p k (e₀ : S) * reductionModPow₂ S p k ((e₀⁻¹ : Sˣ) : S) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have key := unitEq (reductionModPow₂ S p k (e₀ : S)) (reductionModPow₂ S p k ((e₀⁻¹ : Sˣ) : S)) (reductionModPow₂ S p k uI) (1 + (p : quotientByPow S p k))
    Ra m' r a hr hX (hpow m') (hpow r) (hpow (a + r))
  refine ⟨-(((e₀⁻¹ : Sˣ) : S) * (1 + (p : S)) ^ m' * (1 + (p : S)) ^ r * uI ^ (a + r)) * rest, ?_⟩
  rw [hrest]
  simp only [eW, ↓reduceIte, if_true, if_neg (show i ≠ 0 by omega), map_mul, map_sub, map_neg, map_pow, map_add, map_one,
    map_natCast, hc]
  rw [← ha]
  linear_combination (reductionModPow₂ S p k rest) * key

theorem prod_div (p k : ℕ) {ι : Type} (t : Finset ι) (f : ι → S) (L : S)
    (h : ∀ i ∈ t, ∃ g : S, reductionModPow₂ S p k (g * f i) = reductionModPow₂ S p k L) :
    ∃ g : S, reductionModPow₂ S p k (g * ∏ i ∈ t, f i) = reductionModPow₂ S p k (L ^ t.card) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a t ha ih =>
    obtain ⟨g1, h1⟩ := h a (Finset.mem_insert_self a t)
    obtain ⟨g2, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨g1 * g2, ?_⟩
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, map_mul, map_mul, map_mul, map_mul]
    rw [map_mul] at h1 h2
    linear_combination (reductionModPow₂ S p k g2 * reductionModPow₂ S p k (∏ i ∈ t, f i)) * h1 + (reductionModPow₂ S p k L) * h2
end FactorDivisibility
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ProductDivisibilityCorrection
open WeightedDegreeShifting MatrixAnnihilation FactorDivisibility
variable {S Γ : Type} [CommRing S] [Group Γ]

theorem corr {A B : Rep.{0} S Γ} (f : A ⟶ B) (n : ℕ) (ω' : (Fin n → Γ) → A.V) (hω' : IsCoc A n ω')
    (w : (Fin n → Γ) → B.V) (h : IsCob B n (fun γ => f.hom (ω' γ) - w γ)) (sec : B.V → A.V)
    (hs : ∀ b, f.hom (sec b) = b) : ∃ ω : (Fin n → Γ) → A.V, IsCoc A n ω ∧ ∀ γ, f.hom (ω γ) = w γ := by
  cases n with
  | zero =>
    refine ⟨ω', hω', fun γ => ?_⟩
    have := congrFun (show (fun γ => f.hom (ω' γ) - w γ) = 0 from h) γ
    exact sub_eq_zero.1 this
  | succ n =>
    obtain ⟨b, hb⟩ := h
    have hf : ∀ g a, f.hom (A.ρ g a) = B.ρ g (f.hom a) := fun g a => Rep.hom_comm_apply f g a
    refine ⟨ω' - ArithmeticGroupCohomology.LerayHirschCup.dG A.ρ n (fun γ => sec (b γ)), ?_, fun γ => ?_⟩
    · show ArithmeticGroupCohomology.LerayHirschCup.dG A.ρ (n + 1) _ = 0
      rw [ArithmeticGroupCohomology.LerayHirschCup.cochain_differential_sub, ArithmeticGroupCohomology.LerayHirschCup.dG_dG_eq_zero, sub_zero]
      exact hω'
    · have h1 := congrFun (ArithmeticGroupCohomology.LerayHirschCup.dG_postcomp_equivariant A.ρ B.ρ f.hom.toLinearMap hf n (fun γ => sec (b γ))) γ
      rw [show (fun g => f.hom.toLinearMap (sec (b g))) = b from funext fun g => hs (b g)] at h1
      have h3 : f.hom (ArithmeticGroupCohomology.LerayHirschCup.dG A.ρ n (fun γ => sec (b γ)) γ) = ArithmeticGroupCohomology.LerayHirschCup.dG B.ρ n b γ := h1.symm
      have h2 := congrFun hb γ
      rw [ArithmeticGroupCohomology.LerayHirschCup.d_eq] at h2
      rw [Pi.sub_apply, map_sub, h3, h2]
      simp

theorem fprod_div (p k R Ra s : ℕ) (hp : p.Prime) (hpk : 0 < p ^ k) (hR : Ra ≤ R) (e₀ : Sˣ) (uI : S)
    (huI : uI * (1 + (p : S)) = 1) :
    ∃ g : S, reductionModPow₂ S p k (g * ∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
      (fun I : Finset (Fin R) => I.card ≤ Ra + 1), (eW (e₀ : S) uI p s Ra 0 - eW (e₀ : S) uI p s Ra i *
        cV S p k (∏ j ∈ I, tW p k R Ra j))) = reductionModPow₂ S p k (tLoss uI (s + Ra) ^ (s * 2 ^ R)) := by
  set cf := ((Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ Ra + 1)).card with hcfd
  have hcf : cf ≤ 2 ^ R := (Finset.card_filter_le _ _).trans (by simp [Finset.card_univ, Fintype.card_finset])
  obtain ⟨g, hg⟩ := prod_div p k (Finset.Icc 1 s) _ (tLoss uI (s + Ra) ^ cf) (fun i hi =>
    prod_div p k _ _ _ (fun I _ => factor_div p k R Ra s hp hpk hR e₀ uI huI i hi I))
  rw [Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul] at hg
  have hle : cf * s ≤ s * 2 ^ R := by rw [mul_comm]; exact Nat.mul_le_mul_left s hcf
  refine ⟨tLoss uI (s + Ra) ^ (s * 2 ^ R - cf * s) * g, ?_⟩
  rw [mul_assoc, map_mul, hg, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
end ProductDivisibilityCorrection
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open ArithmeticGroupCohomology.LerayHirschCup (dG)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CoordinateCupCocycleModPow
open WeightedDegreeShifting BilinearCupProduct

section res
variable {S : Type} [CommRing S] (p k : ℕ)

theorem modP_cast_nat_pow_eq_zero : ((p ^ k : ℕ) : quotientByPow S p k) = 0 := GeometricSumRoot.cast_zero p k

theorem cast_mod (m : ℕ) : ((m % p ^ k : ℕ) : quotientByPow S p k) = (m : quotientByPow S p k) := by
  conv_rhs => rw [← Nat.mod_add_div m (p ^ k)]
  rw [Nat.cast_add, Nat.cast_mul, modP_cast_nat_pow_eq_zero, zero_mul, add_zero]

theorem zres_map_add [NeZero (p ^ k)] (u v : ZMod (p ^ k)) : zmodResidue S p k (u + v) = zmodResidue S p k u + zmodResidue S p k v := by
  simp only [zmodResidue, ZMod.val_add, cast_mod, Nat.cast_add]

theorem zres_map_mul [NeZero (p ^ k)] (u v : ZMod (p ^ k)) : zmodResidue S p k (u * v) = zmodResidue S p k u * zmodResidue S p k v := by
  simp only [zmodResidue, ZMod.val_mul, cast_mod, Nat.cast_mul]

theorem zres_map_prod [NeZero (p ^ k)] (hk : 1 < p ^ k) {n : ℕ} (f : Fin n → ZMod (p ^ k)) :
    zmodResidue S p k (∏ j, f j) = ∏ j, zmodResidue S p k (f j) := by
  induction n with
  | zero =>
    have : Fact (1 < p ^ k) := ⟨hk⟩
    simp [zmodResidue, ZMod.val_one]
  | succ n ih => rw [Fin.prod_univ_succ, zres_map_mul, ih, Fin.prod_univ_succ]

end res

section resS
variable {S T Γ V : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [AddCommGroup V] [Module T V] [Module S V]
  [IsScalarTower S T V]

def restrictScalarsRep (ρ : Representation T Γ V) : Representation S Γ V where
  toFun g := (ρ g).restrictScalars S
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

theorem restrictScalarsRep_apply (ρ : Representation T Γ V) (g : Γ) (v : V) : restrictScalarsRep (S := S) ρ g v = ρ g v := rfl

end resS

section bil
variable {S T 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] {K : Subgroup 𝒢}

def bil (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k d dM : ℕ) :
    Matrix (Fin d) (Fin dM) (quotientByPow S p k) →ₗ[S] ArithmeticGroupCohomology.Fn a (Fin dM → quotientByPow S p k) →ₗ[S] ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k) :=
  LinearMap.mk₂ S (fun X f => ReductionKernelSection₂.fnLin a ((Matrix.mulVecLin X).restrictScalars S) f)
    (fun X Y f => ArithmeticGroupCohomology.Fn.ext fun g => by
      show (X + Y) *ᵥ f.val g = X *ᵥ f.val g + Y *ᵥ f.val g
      rw [Matrix.add_mulVec])
    (fun c X f => ArithmeticGroupCohomology.Fn.ext fun g => by
      show (c • X) *ᵥ f.val g = c • (X *ᵥ f.val g)
      rw [Matrix.smul_mulVec])
    (fun X f f' => by rw [map_add])
    (fun c X f => by rw [LinearMap.map_smul_of_tower])

theorem bil_val (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k d dM : ℕ) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (f : ArithmeticGroupCohomology.Fn a (Fin dM → quotientByPow S p k)) (g : 𝒢) : (bil a p k d dM X f).val g = X *ᵥ f.val g := rfl

theorem bil_smul_right (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (p k d dM : ℕ) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (t : T) (f : ArithmeticGroupCohomology.Fn a (Fin dM → quotientByPow S p k)) : bil a p k d dM X (t • f) = t • bil a p k d dM X f :=
  map_smul (ReductionKernelSection₂.fnLin a ((Matrix.mulVecLin X).restrictScalars S)) t f

variable {ΓP ΓM : Type} [Group ΓP] [Group ΓM]

theorem bil_eqv (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (π : ΓP →* ΓM) (ιM : ΓM →* 𝒢) (p k : ℕ) {d dM : ℕ}
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S) (γ : ΓP)
    (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (f : ArithmeticGroupCohomology.Fn a (Fin dM → quotientByPow S p k)) :
    bil a p k d dM (hRep π p k V WM γ X) (coefficientRepresentation a (wRep p k dM WM) ιM (π γ) f) =
      coefficientRepresentation a (wRep p k d V) (ιM.comp π) γ (bil a p k d dM X f) := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  show ((V γ).map (algebraMap S (quotientByPow S p k)) * X * (WM (π γ⁻¹)).map (algebraMap S (quotientByPow S p k))) *ᵥ
      ((WM (π γ)).map (algebraMap S (quotientByPow S p k)) *ᵥ f.val ((ιM (π γ))⁻¹ * g)) =
    (V γ).map (algebraMap S (quotientByPow S p k)) *ᵥ (X *ᵥ f.val ((ιM (π γ))⁻¹ * g))
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one,
    map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, ← Matrix.mulVec_mulVec]

end bil

section infl
variable {S Γ Q V : Type} [CommRing S] [Group Γ] [Group Q] [AddCommGroup V] [Module S V]

theorem dG_inflation (π : Γ →* Q) (ρ : Representation S Q V) (n : ℕ) (z : (Fin n → Q) → V) (δ : Fin (n + 1) → Γ) :
    dG (ρ.comp π) n (fun γ => z fun i => π (γ i)) δ = dG ρ n z (fun i => π (δ i)) := by
  simp only [dG, MonoidHom.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext i
  exact ArithmeticGroupCohomology.LerayHirschCup.map_contractNth_mul π δ j i

end infl

section omega
variable {S Γ Q : Type} [CommRing S] [Group Γ] [Group Q] (p k : ℕ) {d dM : ℕ}

def smulB : Matrix (Fin d) (Fin dM) (quotientByPow S p k) →ₗ[S] quotientByPow S p k →ₗ[S] Matrix (Fin d) (Fin dM) (quotientByPow S p k) :=
  LinearMap.mk₂ S (fun X c => c • X) (fun X Y c => smul_add c X Y) (fun s X c => smul_comm c s X)
    (fun X c c' => add_smul c c' X) (fun s X c => smul_assoc s c X)

theorem smulB_equivariant (π : Γ →* Q) (V : Γ →* Matrix (Fin d) (Fin d) S) (WM : Q →* Matrix (Fin dM) (Fin dM) S)
    (g : Γ) (X : Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (c : quotientByPow S p k) :
    smulB p k (hRep π p k V WM g X) (Representation.trivial S Γ (quotientByPow S p k) g c) = hRep π p k V WM g (smulB p k X c) := by
  show c • ((V g).map (algebraMap S (quotientByPow S p k)) * X * (WM (π g⁻¹)).map (algebraMap S (quotientByPow S p k))) =
    (V g).map (algebraMap S (quotientByPow S p k)) * (c • X) * (WM (π g⁻¹)).map (algebraMap S (quotientByPow S p k))
  rw [Matrix.mul_smul, Matrix.smul_mul]

def cupWithCoordinateCochain {c b : ℕ} (ω : (Fin c → Γ) → Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (yE : (Fin b → Γ) → quotientByPow S p k) :
    (Fin (c + b) → Γ) → Matrix (Fin d) (Fin dM) (quotientByPow S p k) :=
  bilinearCup (Representation.trivial S Γ (quotientByPow S p k)) (smulB p k) ω yE

theorem cupWithCoordinateCochain_apply {c b : ℕ} (ω : (Fin c → Γ) → Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (yE : (Fin b → Γ) → quotientByPow S p k)
    (γ : Fin (c + b) → Γ) : cupWithCoordinateCochain p k ω yE γ = yE (fun i => γ (Fin.natAdd c i)) • ω (fun j => γ (Fin.castAdd b j)) := rfl

theorem isCoc_cupWithCoordinateCochain (π : Γ →* Q) (V : Γ →* Matrix (Fin d) (Fin d) S) (WM : Q →* Matrix (Fin dM) (Fin dM) S) {c b : ℕ}
    (ω : (Fin c → Γ) → Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (hω : IsCoc (Rep.of (hRep π p k V WM)) c ω)
    (yE : (Fin b → Γ) → quotientByPow S p k) (hy : ∀ g, dG (Representation.trivial S Γ (quotientByPow S p k)) b yE g = 0) :
    IsCoc (Rep.of (hRep π p k V WM)) (c + b) (cupWithCoordinateCochain p k ω yE) := by
  have hω' : ∀ g, dG (hRep π p k V WM) c ω g = 0 := fun g => congrFun hω g
  show dG (hRep π p k V WM) (c + b) (cupWithCoordinateCochain p k ω yE) = 0
  funext g
  rw [cupWithCoordinateCochain, dG_bilinearCup (fun g w v => smulB_equivariant p k π V WM g w v) ω hω' yE g]
  have h0 : dG (Representation.trivial S Γ (quotientByPow S p k)) b yE = 0 := funext hy
  rw [h0]
  simp [bilinearCup]

end omega

end CoordinateCupCocycleModPow
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open ArithmeticGroupCohomology.LerayHirschCup (dG)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MonomialCochainCocycle
open WeightedDegreeShifting CoordinateCupCocycleModPow

theorem dG_zres_mono_eq_zero {S Γ Q : Type} [CommRing S] [Group Γ] [Group Q] (π : Γ →* Q) (p k R Ra b : ℕ) (hk : 0 < k)
    (hp : p.Prime) (y : Γ → Fin R → ZMod (p ^ k)) (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x a b, (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0)
    (e : Fin b → Fin R) (he : ∀ j, (e j).val < R - Ra) (g : Fin (b + 1) → Γ) :
    dG (Representation.trivial S Γ (quotientByPow S p k)) b (fun δ => zmodResidue S p k (mono y e δ)) g = 0 := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  haveI : NeZero (p ^ k) := ⟨by omega⟩
  let yR : Γ → Fin R → quotientByPow S p k := fun γ a => if a.val < R - Ra then zmodResidue S p k (y γ a) else 0
  have hyR : ∀ g h, yR (g * h) = yR g + yR h := by
    intro g h
    funext a
    simp only [yR, Pi.add_apply]
    split_ifs with ha
    · rw [hy, Pi.add_apply, zres_map_add]
      congr 2
      simp [Matrix.mulVec, dotProduct, hA _ a _ (Or.inl ha)]
    · simp
  have hm : (fun δ : Fin b → Γ => zmodResidue S p k (mono y e δ)) = mono yR e := by
    funext δ
    simp only [mono, yR, he, if_true]
    exact zres_map_prod p k h1 _
  have hc := ResidueScalarsMonomialCocycle.isCocycle_monomial yR hyR e
  have h2 : dG (Rep.trivial (quotientByPow S p k) Γ (quotientByPow S p k)).ρ b (mono yR e) g = 0 := congrFun hc g
  rw [hm, CoboundaryScalarChange.coboundary_congr₂ (T := quotientByPow S p k) (Representation.trivial S Γ _) (Rep.trivial (quotientByPow S p k) Γ _).ρ
    (fun _ _ => rfl)]
  exact h2

end MonomialCochainCocycle
end WeightedShifting
end
end
