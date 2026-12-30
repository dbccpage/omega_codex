import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.DoubleCosetSums
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.RamificationBound
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriDoubleCosets
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.MinusculeOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
section
namespace AutomorphicCohomology
def EigPiOf : Prop := A2i → CohIso → IntegralDuality.BaseCh → IntegralDuality.FinTop → IntegralDuality.ShP → IntegralDuality.PartGL → IntegralDuality.GeneralLinearGeometricData → IntegralDuality.GeometricDatumSLevel → IntegralDuality.CongruenceTorsionFree → IntegralDuality.ValuationNoetherianCoherent →
  IntegralDuality.ValuationAdicallyClosedSubmodules → IntegralDuality.CohomologyInvertingP → WeightedShifting.EigPi
end AutomorphicCohomology
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
def IwahoriSatakeParabolic : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (a b k : ℕ)
  (p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)), ParabolicLevelStatements.IsLeviProjection a b p → k ≤ a + b →
  ((AutomorphicRepresentationsGL.Iw w (a + b)).comap (parJ (Fv F w) (a + b) a).subtype).map p = (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b) ∧
  ∃ o : MonoidAlgebra S (parJ (Fv F w) (a + b) a),
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw w (a + b)) (UnitaryTraceFormula.tk w (a + b) k) -
      MonoidAlgebra.mapDomain (parJ (Fv F w) (a + b) a).subtype o ∈ (Level.triv S (AutomorphicRepresentationsGL.Iw w (a + b))).ideal ∧
    MonoidAlgebra.mapDomain p o - ((Ideal.absNorm w.asIdeal : S) ^ (min k a * (a + b - max k a))) •
      (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw w a) (UnitaryTraceFormula.tk w a (min k a))) *
        MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw w b) (UnitaryTraceFormula.tk w b (k - a)))) ∈
      (Level.triv S ((AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b))).ideal
def TraceIdentitiesPassToLimit : Prop := UnitaryTraceFormula.AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (S : Finset (Pl k)) (X : Type) lam (a : UnitaryTraceFormula.Ix N S → Ol p) (u : X → Ol p)
  (J : ℕ → Type) [∀ m, Fintype (J m)] (lam' : ∀ m, J m → Pl k → Multiset ℂ) (b : ∀ m, J m → UnitaryTraceFormula.Ix N S → Ol p)
  (u' : ∀ m, J m → X → Ol p) (r' : ∀ m, J m → Rep N (Ol p)), UnitarySimilitudeShimura.Base k E₀ → UnitaryTraceFormula.ovP k p ⊆ S → UnitaryTraceFormula.IsEv ι lam a →
  (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ (∀ x, (a x : Ql p) ∈ E') ∧ ∀ x, (u x : Ql p) ∈ E') →
  (∀ m j, UnitaryTraceFormula.IsEv ι (lam' m j) (b m j) ∧ UnitaryTraceFormula.AtS ι E₀ S (lam' m j) (r' m j)) →
  (∀ m (Q : MvPolynomial (UnitaryTraceFormula.Ix N S ⊕ X) (Ol p)), (∀ j, MvPolynomial.eval (Sum.elim (b m j) (u' m j)) Q = 0) →
    (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim a u) Q) →
  ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ S lam r ∧ ∀ Φ : MvPolynomial (Gal k ⊕ X) (Ol p),
    (∀ m j, MvPolynomial.aeval (Sum.elim (fun g : Gal k => (gen (r' m j) g).val.trace) fun x => (u' m j x : Ql p)) Φ = 0) →
    MvPolynomial.aeval (Sum.elim (fun g : Gal k => (gen r g).val.trace) fun x => (u x : Ql p)) Φ = 0
def TwistsSeparateBlocks : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (s : K) (α : Multiset K)
  (Z : Finset ℤ), s ≠ 0 → (∀ e : ℕ, 0 < e → s ^ e ≠ 1) → α.card = n → 0 ∉ α → n ^ 2 < Z.card →
  (∀ j ∈ Z, (α.map fun x => Polynomial.X - Polynomial.C (x * s ^ j)).prod ∣ ((s ^ j) • A).charpoly * ((s ^ (-j)) • B).charpoly) →
  A.charpoly = (α.map fun x => Polynomial.X - Polynomial.C x).prod
def levelTopAtS {F : Fld} [NumberField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) :
    Level (Ol p) (GLa F n) := Level.triv _ (prodGL fun w => if w ∈ S then ⊤ else J w)
def EigPiJ : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ)
  (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ) (S : Finset (Pl F)) (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w)))
  (y : ∀ w, (P.loc w).Y), 0 < n → P.Wt wt → (∀ w ∈ S, cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → IsLev J →
  (∀ w ∉ S, y w ≠ 0 ∧ ∀ g ∈ J w, (P.loc w).π g (y w) = y w) →
  ∃ (q c : ℕ) (m₀ : Pl F → ℕ), q ≤ n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ (∀ w, m₀ (cP w) = m₀ w) ∧
    ∀ (T X : Type) [CommRing T] [Algebra (Ol p) T] (a : (levelTopAtS p n S J).Act T) (s : X → T) (pl : X → Pl F)
      (z : ∀ x, MonoidAlgebra ℤ (GL (Fin n) (Fv F (pl x)))) (θ : X → Ql p),
      (∀ x, pl x ∉ S ∧ a.op (s x) - MonoidAlgebra.mapDomain (localToAdelicGL (pl x)) (MonoidAlgebra.mapRingHom _ (Int.castRingHom (Ol p)) (z x)) ∈
        (levelTopAtS p n S J).ideal ∧
        (P.loc (pl x)).π.asAlgebraHom (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℂ) (z x)) (y (pl x)) = ι (θ x) • y (pl x)) →
      (∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
        ∀ I : Ideal T, (∀ j ≤ q, WeightedShifting.Kills I (coefficientCohomology a (1 : Representation (Ol p) (WeightedShifting.cong n S m) (WeightedShifting.Ok p k))
          ((rationalToAdelicGL₅ F n).comp (WeightedShifting.cong n S m).subtype) j)) → ∀ Q : MvPolynomial X (Ol p), MvPolynomial.aeval s Q ∈ I →
          ∃ o : Ol p, MvPolynomial.aeval θ Q ^ (q + 1) = ((p : Ql p) ^ (k - c)) * (o : Ql p)) ∧
      ∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ ∀ x, θ x ∈ E'
def EigPiJOf : Prop := A2i → CohIso → IntegralDuality.BaseCh → IntegralDuality.FinTop → IntegralDuality.ShP → IntegralDuality.PartGL → IntegralDuality.GeneralLinearGeometricData → IntegralDuality.GeometricDatumSLevel → IntegralDuality.CongruenceTorsionFree → IntegralDuality.ValuationNoetherianCoherent → EigPiJ
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriSatakeStatements
abbrev ParabolicIwahori {F : Type} [Field F] [NumberField F] (w : Pl F) (a b : ℕ) : Subgroup (parJ (Fv F w) (a + b) a) :=
  (AutomorphicRepresentationsGL.Iw w (a + b)).comap (parJ (Fv F w) (a + b) a).subtype
def IwahoriSurjectsOntoLevi : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (a b : ℕ)
  (p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)), ParabolicLevelStatements.IsLeviProjection a b p →
  (ParabolicIwahori w a b).map p = (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b)
def IwahoriFactorisation : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (a b k : ℕ), k ≤ a + b →
  UnitaryTraceFormula.tk w (a + b) k ∈ parJ (Fv F w) (a + b) a ∧
  ∀ x ∈ AutomorphicRepresentationsGL.Iw w (a + b), ∃ y ∈ AutomorphicRepresentationsGL.Iw w (a + b), y ∈ parJ (Fv F w) (a + b) a ∧ ∃ z ∈ AutomorphicRepresentationsGL.Iw w (a + b),
    (UnitaryTraceFormula.tk w (a + b) k)⁻¹ * z * UnitaryTraceFormula.tk w (a + b) k ∈ AutomorphicRepresentationsGL.Iw w (a + b) ∧ x = y * z
def IwahoriCosetFibers : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (a b k : ℕ)
  (p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)), ParabolicLevelStatements.IsLeviProjection a b p → k ≤ a + b →
  ∀ ht : UnitaryTraceFormula.tk w (a + b) k ∈ parJ (Fv F w) (a + b) a,
  p ⟨_, ht⟩ = (UnitaryTraceFormula.tk w a (min k a), UnitaryTraceFormula.tk w b (k - a)) ∧
  (MulAction.orbit (ParabolicIwahori w a b) ((⟨_, ht⟩ : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b)).Finite ∧
  ∀ y ∈ ParabolicIwahori w a b, Nat.card {d : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b //
    d ∈ MulAction.orbit (ParabolicIwahori w a b) ((⟨_, ht⟩ : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b) ∧
    ((p d.out : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) : _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b)) =
      ((p (y * ⟨_, ht⟩) : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) : _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b))} =
    Ideal.absNorm w.asIdeal ^ (min k a * (a + b - max k a))
def DblRes : Prop := ∀ (S G : Type) [CommRing S] [Group G] (I P : Subgroup G) (t : G) (ht : t ∈ P),
  (MulAction.orbit (I.comap P.subtype) ((⟨t, ht⟩ : P) : P ⧸ I.comap P.subtype)).Finite →
  (∀ x ∈ I, ∃ y ∈ I, y ∈ P ∧ ∃ z ∈ I, t⁻¹ * z * t ∈ I ∧ x = y * z) →
  ArithmeticGroupCohomology.dbl S (MonoidHom.id G) I t - MonoidAlgebra.mapDomain P.subtype (ArithmeticGroupCohomology.dbl S (MonoidHom.id P) (I.comap P.subtype) ⟨t, ht⟩) ∈
    (Level.triv S I).ideal
def FibDbl : Prop := ∀ (S P M : Type) [CommRing S] [Group P] [Group M] (IP : Subgroup P) (IM : Subgroup M) (p : P →* M)
  (t : P) (c : ℕ), IP.map p = IM → (MulAction.orbit IP (t : P ⧸ IP)).Finite →
  (∀ y ∈ IP, Nat.card {d : P ⧸ IP // d ∈ MulAction.orbit IP (t : P ⧸ IP) ∧
    ((p d.out : M) : M ⧸ IM) = ((p (y * t) : M) : M ⧸ IM)} = c) →
  MonoidAlgebra.mapDomain p (ArithmeticGroupCohomology.dbl S (MonoidHom.id P) IP t) - (c : S) • ArithmeticGroupCohomology.dbl S (MonoidHom.id M) IM (p t) ∈
    (Level.triv S IM).ideal
def DblProd : Prop := ∀ (S G₁ G₂ : Type) [CommRing S] [Group G₁] [Group G₂] (I₁ : Subgroup G₁) (I₂ : Subgroup G₂)
  (t₁ : G₁) (t₂ : G₂),
  ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (I₁.prod I₂) (t₁, t₂) - MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂) (ArithmeticGroupCohomology.dbl S (MonoidHom.id G₁) I₁ t₁) *
    MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂) (ArithmeticGroupCohomology.dbl S (MonoidHom.id G₂) I₂ t₂) ∈ (Level.triv S (I₁.prod I₂)).ideal
end IwahoriSatakeStatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace UnipotentTorusConjugation
open UnitaryTraceFormula.UltrametricIntegralMatrices
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n a b : ℕ}

theorem nle (x : TameTaylorWilesSystems.Fv w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem nlt (x : TameTaylorWilesSystems.Fv w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

theorem iwahori_le_iwahori₃ : AutomorphicRepresentationsGL.Iw w n ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w n :=
  (Subgroup.closure_le _).2 fun _ hg => Subgroup.subset_closure
    ⟨fun i j => ⟨(nle _).1 ((SymplecticTransfer.mem_integralGLSubgroup.1 hg.1).1 i j), (nle _).1 ((SymplecticTransfer.mem_integralGLSubgroup.1 hg.1).2 i j)⟩,
      fun i j h => (nlt _).1 (hg.2 i j h)⟩

theorem memI {x : GLv (Fin n) w} : x ∈ AutomorphicRepresentationsGL.Iw w n ↔ (∀ i j, ‖x.val i j‖ ≤ 1 ∧ ‖(x⁻¹).val i j‖ ≤ 1) ∧
    ∀ i j : Fin n, j < i → ‖x.val i j‖ < 1 := by
  constructor
  · intro h
    have h' := (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx).1 (iwahori_le_iwahori₃ h)
    exact ⟨fun i j => ⟨(nle _).2 (h'.1 i j).1, (nle _).2 (h'.1 i j).2⟩, fun i j hij => (nlt _).2 (h'.2 i j hij)⟩
  · intro h
    exact Subgroup.subset_closure ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (h.1 i j).1, fun i j => (h.1 i j).2⟩, h.2⟩

theorem finite_iwahori_doubleCoset₂ (g : GLv (Fin n) w) : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w n) g).Finite := by
  obtain ⟨h1, h2, -⟩ := SimpleTraceFormula.iwahoriBruhat F w n (SymplecticTransfer.unif w) (SymplecticTransfer.norm_unif w)
  exact UnitaryTraceComparison.Gl.finite_doubleCoset_of_compact_open h1 h2 g

theorem key_c (i : Fin a) : decide (a ≤ (Fin.castAdd b i).val) = false := by simp [i.isLt]
theorem key_n (i : Fin b) : decide (a ≤ (Fin.natAdd a i).val) = true := by simp

theorem blockTriangular_bm (x : Matrix (Fin a) (Fin a) (Fv F w)) (y : Matrix (Fin b) (Fin b) (Fv F w)) (u : Matrix (Fin a) (Fin b) (Fv F w)) :
    (bm x y u).BlockTriangular (fun z : Fin (a + b) => decide (a ≤ z.val)) := by
  intro i j h
  simp only at h
  induction i using Fin.addCases with
  | left i => rw [key_c] at h; exact absurd h (by simp)
  | right i => induction j using Fin.addCases with
    | left j => exact blockTriangular_natAdd_castAdd₃ x y u i j
    | right j => rw [key_n, key_n] at h; exact absurd h (by simp)

theorem gB_mem_parJ (A : GLv (Fin a) w) (B : GLv (Fin b) w) (u : Matrix (Fin a) (Fin b) (Fv F w)) :
    gB A B u ∈ parJ (Fv F w) (a + b) a :=
  ⟨blockTriangular_bm _ _ _, by rw [blockTriangularGL_inv₂, val_blockTriangularGL₂]; exact blockTriangular_bm _ _ _⟩

theorem P_blk {g : GLv (Fin (a + b)) w} (hg : g ∈ parJ (Fv F w) (a + b) a) : ∃ A B u, g = gB A B u :=
  UnitaryTraceFormula.HeckeDoubleCosetSums.blk_of g fun i j => hg.1 (by show decide _ < decide _; rw [key_c, key_n]; decide)

theorem intNeg {p q : ℕ} {u : Matrix (Fin p) (Fin q) (Fv F w)} (h : SymplecticTransfer.IsIntegralMatrix₃ w u) : SymplecticTransfer.IsIntegralMatrix₃ w (-u) := fun i j => by
  simpa using h i j

theorem gB_mem_iwahori_iff (A : GLv (Fin a) w) (B : GLv (Fin b) w) (u : Matrix (Fin a) (Fin b) (Fv F w)) :
    gB A B u ∈ AutomorphicRepresentationsGL.Iw w (a + b) ↔ A ∈ AutomorphicRepresentationsGL.Iw w a ∧ B ∈ AutomorphicRepresentationsGL.Iw w b ∧ SymplecticTransfer.IsIntegralMatrix₃ w u := by
  rw [memI, memI, memI, blockTriangularGL_inv₂, val_blockTriangularGL₂, val_blockTriangularGL₂]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩, ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩, fun i j => ?_⟩
    · simpa [blockTriangular_castAdd_castAdd₄] using (h1 (Fin.castAdd b i) (Fin.castAdd b j)).1
    · simpa [blockTriangular_castAdd_castAdd₄] using (h1 (Fin.castAdd b i) (Fin.castAdd b j)).2
    · simpa [blockTriangular_castAdd_castAdd₄] using h2 (Fin.castAdd b i) (Fin.castAdd b j) (Fin.lt_def.2 (by simpa using Fin.lt_def.1 hij))
    · simpa [blockTriangular_natAdd_natAdd₄] using (h1 (Fin.natAdd a i) (Fin.natAdd a j)).1
    · simpa [blockTriangular_natAdd_natAdd₄] using (h1 (Fin.natAdd a i) (Fin.natAdd a j)).2
    · simpa [blockTriangular_natAdd_natAdd₄] using h2 (Fin.natAdd a i) (Fin.natAdd a j) (Fin.lt_def.2 (by simpa using Fin.lt_def.1 hij))
    · simpa [blockTriangular_castAdd_natAdd₂] using (h1 (Fin.castAdd b i) (Fin.natAdd a j)).1
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hu⟩
    have i1 : SymplecticTransfer.IsIntegralMatrix₃ w (bm A.val B.val u) := integralMatrix_blockTriangular_iff.2 ⟨fun i j => (a1 i j).1, fun i j => (b1 i j).1, hu⟩
    have i2 : SymplecticTransfer.IsIntegralMatrix₃ w (bm (A⁻¹).val (B⁻¹).val (-((A⁻¹).val * u * (B⁻¹).val))) :=
      integralMatrix_blockTriangular_iff.2 ⟨fun i j => (a1 i j).2, fun i j => (b1 i j).2,
        intNeg (integralMatrix_mul₆ (integralMatrix_mul₆ (fun i j => (a1 i j).2) hu) fun i j => (b1 i j).2)⟩
    refine ⟨fun i j => ⟨i1 i j, i2 i j⟩, fun i j hij => ?_⟩
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => rw [blockTriangular_castAdd_castAdd₄]; exact a2 i j (Fin.lt_def.2 (by simpa using Fin.lt_def.1 hij))
      | right j => exact absurd hij (by simp [Fin.lt_def]; omega)
    | right i => induction j using Fin.addCases with
      | left j => rw [blockTriangular_natAdd_castAdd₃]; simp
      | right j => rw [blockTriangular_natAdd_natAdd₄]; exact b2 i j (Fin.lt_def.2 (by simpa using Fin.lt_def.1 hij))

theorem heckeDiagonal_val (N k : ℕ) : (UnitaryTraceFormula.tk w N k).val =
    Matrix.diagonal fun i : Fin N => ((SymplecticTransfer.unif w ^ (if (i : ℕ) < k then (1 : ℤ) else 0) : (Fv F w)ˣ) : Fv F w) := rfl

theorem tk_eq_gB {k : ℕ} (hk : k ≤ a + b) : UnitaryTraceFormula.tk w (a + b) k = gB (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a)) 0 := by
  refine Units.ext ?_
  rw [val_blockTriangularGL₂]
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j =>
      rw [blockTriangular_castAdd_castAdd₄]
      simp only [heckeDiagonal_val, Matrix.diagonal_apply, Fin.castAdd_inj, Fin.val_castAdd]
      by_cases h : i = j
      · subst h
        have := i.isLt
        by_cases h2 : (i : ℕ) < k
        · have h3 : (i : ℕ) < min k a := by omega
          simp only [h2, h3, if_true]
        · have h3 : ¬ (i : ℕ) < min k a := by omega
          simp only [h2, h3, if_true, if_false]
      · simp [h]
    | right j =>
      rw [blockTriangular_castAdd_natAdd₂]
      have := i.isLt
      rw [heckeDiagonal_val, Matrix.diagonal_apply_ne _ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      rfl
  | right i => induction j using Fin.addCases with
    | left j =>
      rw [blockTriangular_natAdd_castAdd₃]
      have := j.isLt
      rw [heckeDiagonal_val, Matrix.diagonal_apply_ne _ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
    | right j =>
      rw [blockTriangular_natAdd_natAdd₄]
      simp only [heckeDiagonal_val, Matrix.diagonal_apply, Fin.natAdd_inj, Fin.val_natAdd]
      by_cases h : i = j
      · subst h
        have : (a + (i : ℕ) < k ↔ (i : ℕ) < k - a) := by omega
        simp [this]
      · simp [h]

variable {p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)}

theorem leviProj_blockTriangular₂ (hp : ParabolicLevelStatements.IsLeviProjection a b p) (A : GLv (Fin a) w) (B : GLv (Fin b) w) (u : Matrix (Fin a) (Fin b) (Fv F w))
    (hm : gB A B u ∈ parJ (Fv F w) (a + b) a) : p ⟨gB A B u, hm⟩ = (A, B) :=
  Prod.ext (Units.ext (Matrix.ext fun i j => by rw [(hp _).1]; exact blockTriangular_castAdd_castAdd₄ _ _ _ i j))
    (Units.ext (Matrix.ext fun i j => by rw [(hp _).2]; exact blockTriangular_natAdd_natAdd₄ _ _ _ i j))

theorem pIw (hp : ParabolicLevelStatements.IsLeviProjection a b p) {h : parJ (Fv F w) (a + b) a} (hh : h.1 ∈ AutomorphicRepresentationsGL.Iw w (a + b)) :
    p h ∈ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b) := by
  obtain ⟨A, B, u, e⟩ := P_blk h.2
  have e' : h = ⟨gB A B u, e ▸ h.2⟩ := Subtype.ext e
  rw [e', leviProj_blockTriangular₂ hp]
  rw [e, gB_mem_iwahori_iff] at hh
  exact Subgroup.mem_prod.2 ⟨hh.1, hh.2.1⟩

theorem block_levi_conj (X A : GLv (Fin a) w) (Y B : GLv (Fin b) w) (u : Matrix (Fin a) (Fin b) (Fv F w)) :
    (gB X Y 0)⁻¹ * gB A B u * gB X Y 0 = gB (X⁻¹ * A * X) (Y⁻¹ * B * Y) ((X⁻¹).val * u * Y.val) := by
  rw [blockTriangularGL_inv₂, blockTriangularGL_mul₂, blockTriangularGL_mul₂]
  congr 1
  simp [Matrix.mul_assoc]

theorem unipotent_inv_mul_blockTriangular (c : Matrix (Fin a) (Fin b) (Fv F w)) (A : GLv (Fin a) w) (B : GLv (Fin b) w) (u) :
    (gB 1 1 c)⁻¹ * gB A B u = gB A B (u - c * B.val) := by
  rw [blockTriangularGL_inv₂, blockTriangularGL_mul₂]
  congr 1 <;> simp [sub_eq_add_neg, Matrix.neg_mul]

end UnipotentTorusConjugation
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriSatakeAssembly
open IwahoriSatakeStatements

theorem iwahoriSatakeParabolic_of (hL : IwahoriSurjectsOntoLevi) (hF : IwahoriFactorisation) (hB : IwahoriCosetFibers) (hR : DblRes) (hD : FibDbl) (hP : DblProd) : IwahoriSatakeParabolic := by
  intro F _ _ w S _ a b k p hp hk
  refine ⟨hL F w a b p hp, ?_⟩
  obtain ⟨ht, hfact⟩ := hF F w a b k hk
  obtain ⟨himg, hfin, hcard⟩ := hB F w a b k p hp hk ht
  refine ⟨ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (ParabolicIwahori w a b) ⟨_, ht⟩, hR S _ _ _ _ ht hfin hfact, ?_⟩
  have h1 := hD S _ _ (ParabolicIwahori w a b) ((AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b)) p ⟨_, ht⟩ _ (hL F w a b p hp) hfin hcard
  rw [himg] at h1
  have h2 := hP S _ _ (AutomorphicRepresentationsGL.Iw w a) (AutomorphicRepresentationsGL.Iw w b) (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a))
  have h3 := add_mem h1 (Submodule.smul_of_tower_mem _
    ((Ideal.absNorm w.asIdeal ^ (min k a * (a + b - max k a)) : ℕ) : S) h2)
  convert h3 using 1
  rw [smul_sub, Nat.cast_pow]
  abel

end IwahoriSatakeAssembly
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology

theorem twistsSeparateBlocks_holds : TwistsSeparateBlocks := by
  intro K _ _ n A B s α Z hs hr hcard h0 hZ hdiv
  exact TwistsSeparateBlocksProof.twistsSeparateBlocks_main n A B s α Z hs hr hcard h0 hZ hdiv

namespace IwahoriSatakeFromLocal

theorem dblRes_holds : IwahoriSatakeStatements.DblRes := fun S G _ _ I P t ht hfin hfact => GroupAlgebraOrbitSums.dblRes I P t ht hfin hfact

theorem fibDbl_holds : IwahoriSatakeStatements.FibDbl := fun S P M _ _ _ IP IM p t c hle hfin hc => GroupAlgebraOrbitSums.fibDbl IP IM p hle t c hfin hc

theorem dblProd_holds : IwahoriSatakeStatements.DblProd := fun S G₁ G₂ _ _ _ I₁ I₂ t₁ t₂ => DoubleCosetProduct.dblProd I₁ I₂ t₁ t₂

theorem iwahoriSatakeParabolic_of_loc (hL : IwahoriSatakeStatements.IwahoriSurjectsOntoLevi) (hF : IwahoriSatakeStatements.IwahoriFactorisation) (hB : IwahoriSatakeStatements.IwahoriCosetFibers) : IwahoriSatakeParabolic :=
  IwahoriSatakeAssembly.iwahoriSatakeParabolic_of hL hF hB dblRes_holds fibDbl_holds dblProd_holds

end IwahoriSatakeFromLocal
end AutomorphicCohomology
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LowerTriangularConjugation
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ}
theorem tk_eq_permGL_mul_tG (k : ℕ) : UnitaryTraceFormula.tk w n k =
    SymplecticTransfer.permGL (Fv F w) 1 * LocalHarmonicAnalysis.Jac.tG w (fun i : Fin n => if (i : ℕ) < k then (1 : ℤ) else 0) := by
  refine Units.ext ?_
  rw [Units.val_mul, LocalHarmonicAnalysis.Jac.uniformizerTorus_val]
  show _ = (1 : Matrix (Fin n) (Fin n) (Fv F w)).submatrix id id * _
  rw [Matrix.submatrix_id_id, Matrix.one_mul]
  rfl
theorem conj_low (k : ℕ) {l : GLv (Fin n) w} (hl : l ∈ AutomorphicRepresentationsGL.Iw w n) (hp : l ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL w (-SimpleTraceFormula.Iw.mu n)) :
    (UnitaryTraceFormula.tk w n k)⁻¹ * l * UnitaryTraceFormula.tk w n k ∈ AutomorphicRepresentationsGL.Iw w n := by
  rw [tk_eq_permGL_mul_tG]
  refine SimpleTraceFormula.Iw.cj 1 _ (UnitaryTraceFormula.HeckeDoubleCosetSums.nK (SimpleTraceFormula.Iw.I_le hl)) fun a b => ?_
  simp only [Equiv.Perm.coe_one, id]
  rcases lt_or_ge a b with h | h
  · left
    exact hp a b (by simp only [Pi.neg_apply, SimpleTraceFormula.Iw.mu, neg_neg]; exact_mod_cast h)
  · right
    refine ⟨_, SimpleTraceFormula.Iw.I_bd hl a b, ?_⟩
    have hba : (b : ℕ) ≤ a := h
    show (if (a : ℕ) < k then (1 : ℤ) else 0) - (if (b : ℕ) < k then 1 else 0) + _ ≤ _
    split_ifs <;> omega
end LowerTriangularConjugation
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriLeviSurjection
open UnitaryTraceFormula.UltrametricIntegralMatrices
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {a b : ℕ}
theorem blockTriangular_of_lowerLeft_eq_zero {g : GL (Fin (a + b)) (Fv F w)} (hg : ∀ i j, g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) :
    g.val.BlockTriangular (fun x => decide (a ≤ x.val)) := by
  intro i j h₀
  have h : decide (a ≤ j.val) < decide (a ≤ i.val) := h₀
  have hi : a ≤ i.val := by
    by_contra q
    rw [decide_eq_false q] at h
    exact absurd h (by cases decide (a ≤ j.val) <;> decide)
  have hj : j.val < a := by
    by_contra q
    have q' : a ≤ j.val := by omega
    rw [decide_eq_true q'] at h
    exact absurd h (by cases decide (a ≤ i.val) <;> decide)
  have ei : i = Fin.natAdd a ⟨i.val - a, by omega⟩ := Fin.ext (by simp; omega)
  have ej : j = Fin.castAdd b ⟨j.val, hj⟩ := Fin.ext (by simp)
  rw [ei, ej]
  exact hg _ _
theorem gB_mem_parabolic (A : GLv (Fin a) w) (B : GLv (Fin b) w) (u : Matrix (Fin a) (Fin b) (Fv F w)) :
    gB A B u ∈ parJ (Fv F w) (a + b) a := by
  refine ⟨blockTriangular_of_lowerLeft_eq_zero fun i j => ?_, ?_⟩
  · rw [val_blockTriangularGL₂, blockTriangular_natAdd_castAdd₃]
  · rw [blockTriangularGL_inv₂]
    exact blockTriangular_of_lowerLeft_eq_zero fun i j => by rw [val_blockTriangularGL₂, blockTriangular_natAdd_castAdd₃]
theorem leviProj_eq_of_eq_blockTriangular (p : parJ (Fv F w) (a + b) a →* GLv (Fin a) w × GLv (Fin b) w) (hp : ParabolicLevelStatements.IsLeviProjection a b p)
    (g : parJ (Fv F w) (a + b) a) (A : GLv (Fin a) w) (B : GLv (Fin b) w) (u : Matrix (Fin a) (Fin b) (Fv F w))
    (hg : g.1 = gB A B u) : p g = (A, B) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp g).1 i j, hg, val_blockTriangularGL₂, blockTriangular_castAdd_castAdd₄]
  · rw [(hp g).2 i j, hg, val_blockTriangularGL₂, blockTriangular_natAdd_natAdd₄]
theorem gB_zero_mem_iwahori {A : GLv (Fin a) w} {B : GLv (Fin b) w} (hA : A ∈ AutomorphicRepresentationsGL.Iw w a) (hB : B ∈ AutomorphicRepresentationsGL.Iw w b) :
    gB A B 0 ∈ AutomorphicRepresentationsGL.Iw w (a + b) := by
  have hA' := SimpleTraceFormula.Iw.mem_I.1 hA
  have hB' := SimpleTraceFormula.Iw.mem_I.1 hB
  refine SimpleTraceFormula.Iw.mem_I.2 ⟨blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨hA'.1, hB'.1, fun i j => by simp⟩, fun i j e => ?_⟩
  rw [val_blockTriangularGL₂]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => rw [blockTriangular_castAdd_castAdd₄]; exact hA'.2 i j (Fin.lt_def.2 (by have h := Fin.lt_def.1 e; simp at h; omega))
    | right j => rw [blockTriangular_castAdd_natAdd₂]; simp
  | right i => induction j using Fin.addCases with
    | left j => rw [blockTriangular_natAdd_castAdd₃]; simp
    | right j => rw [blockTriangular_natAdd_natAdd₄]; exact hB'.2 i j (Fin.lt_def.2 (by have h := Fin.lt_def.1 e; simp at h; omega))
theorem levi_mem (p : parJ (Fv F w) (a + b) a →* GLv (Fin a) w × GLv (Fin b) w) (hp : ParabolicLevelStatements.IsLeviProjection a b p)
    (g : parJ (Fv F w) (a + b) a) (hg : g.1 ∈ AutomorphicRepresentationsGL.Iw w (a + b)) : (p g).1 ∈ AutomorphicRepresentationsGL.Iw w a ∧ (p g).2 ∈ AutomorphicRepresentationsGL.Iw w b := by
  have h := SimpleTraceFormula.Iw.mem_I.1 hg
  have hK := SymplecticTransfer.mem_integralGLSubgroup.1 h.1
  have hi : (p g)⁻¹ = p g⁻¹ := (map_inv p g).symm
  refine ⟨SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun i j e => ?_⟩,
    SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩, fun i j e => ?_⟩⟩
  · rw [(hp g).1 i j]; exact hK.1 _ _
  · rw [← Prod.fst_inv, hi, (hp g⁻¹).1 i j]; exact hK.2 _ _
  · rw [(hp g).1 i j]; exact h.2 _ _ (Fin.lt_def.2 (by have h := Fin.lt_def.1 e; simp; omega))
  · rw [(hp g).2 i j]; exact hK.1 _ _
  · rw [← Prod.snd_inv, hi, (hp g⁻¹).2 i j]; exact hK.2 _ _
  · rw [(hp g).2 i j]; exact h.2 _ _ (Fin.lt_def.2 (by have h := Fin.lt_def.1 e; simp; omega))
end IwahoriLeviSurjection
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
theorem iwahoriFactorisation_holds : IwahoriSatakeStatements.IwahoriFactorisation := by
  intro F _ _ w a b k hk
  refine ⟨AdelicIwasawaDecomposition.torusElement_mem_maximalParabolic a w _, fun x hx => ?_⟩
  obtain ⟨u, hu, huI, l, hlI, hlp, e⟩ := SimpleTraceFormula.Iw.fact hx
  exact ⟨u, huI, AdelicIwasawaDecomposition.uni_par a (SimpleTraceFormula.Iw.mem_N.1 hu), l, hlI, LowerTriangularConjugation.conj_low k hlI hlp, e⟩
theorem iwahoriSurjectsOntoLevi_holds : IwahoriSatakeStatements.IwahoriSurjectsOntoLevi := by
  intro F _ _ w a b p hp
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact Subgroup.mem_prod.2 (IwahoriLeviSurjection.levi_mem p hp g hg)
  · intro hx
    obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hx
    refine ⟨⟨_, IwahoriLeviSurjection.gB_mem_parabolic x.1 x.2 0⟩, IwahoriLeviSurjection.gB_zero_mem_iwahori h1 h2, ?_⟩
    exact IwahoriLeviSurjection.leviProj_eq_of_eq_blockTriangular p hp _ x.1 x.2 0 rfl
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FiberResidueCardinality
open UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.UnipotentTorusConjugation
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {a b k : ℕ}

def ea (a k : ℕ) (i : Fin a) : ℤ := if (i : ℕ) < min k a then 1 else 0
def eb (a k b : ℕ) (j : Fin b) : ℤ := if (j : ℕ) < k - a then 1 else 0

theorem heckeDiagonal_inv_val₂ (N m : ℕ) : ((UnitaryTraceFormula.tk w N m)⁻¹).val =
    Matrix.diagonal fun i : Fin N => (((SymplecticTransfer.unif w ^ (if (i : ℕ) < m then (1 : ℤ) else 0))⁻¹ : (Fv F w)ˣ) : Fv F w) := rfl

theorem sc_norm (x : Matrix (Fin a) (Fin b) (Fv F w)) (i : Fin a) (j : Fin b) :
    ‖((UnitaryTraceFormula.tk w a (min k a))⁻¹.val * x * (UnitaryTraceFormula.tk w b (k - a)).val) i j‖ = SymplecticTransfer.qv w ^ (ea a k i - eb a k b j) * ‖x i j‖ := by
  rw [heckeDiagonal_inv_val₂, heckeDiagonal_val, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, ← zpow_neg, SymplecticTransfer.norm_unif_zpow,
    SymplecticTransfer.norm_unif_zpow, zpow_sub₀ (SymplecticTransfer.residueCard_ne_zero₄ w), neg_neg, zpow_neg, ea, eb]
  ring

abbrev Pos (a b k : ℕ) : Type := {q : Fin a × Fin b // (q.1 : ℕ) < k ∧ k ≤ a + q.2}

theorem ex_pos {i : Fin a} {j : Fin b} : ea a k i - eb a k b j ≤ 0 ∨ ((i : ℕ) < k ∧ k ≤ a + j) := by
  unfold ea eb; split_ifs <;> omega

theorem pos_ex {i : Fin a} {j : Fin b} (h : (i : ℕ) < k ∧ k ≤ a + j) : ea a k i - eb a k b j = 1 := by
  unfold ea eb; split_ifs <;> omega

theorem int_sc {x : Matrix (Fin a) (Fin b) (Fv F w)} (hx : SymplecticTransfer.IsIntegralMatrix₃ w x)
    (hp : ∀ (i : Fin a) (j : Fin b), (i : ℕ) < k ∧ k ≤ a + (j : ℕ) → ‖x i j‖ < 1) :
    SymplecticTransfer.IsIntegralMatrix₃ w ((UnitaryTraceFormula.tk w a (min k a))⁻¹.val * x * (UnitaryTraceFormula.tk w b (k - a)).val) := fun i j => by
  rw [sc_norm]
  rcases ex_pos (i := i) (j := j) (k := k) with h | h
  · have h1 : SymplecticTransfer.qv w ^ (ea a k i - eb a k b j) ≤ 1 := zpow_le_one_of_nonpos₀ (SymplecticTransfer.one_lt_residueCard₇ w).le h
    exact mul_le_one₀ h1 (norm_nonneg _) (hx i j)
  · rw [pos_ex h, zpow_one]
    have h2 := (SymplecticTransfer.norm_lt_one_iff _).1 (hp i j h)
    calc SymplecticTransfer.qv w * ‖x i j‖ ≤ SymplecticTransfer.qv w * (SymplecticTransfer.qv w)⁻¹ := mul_le_mul_of_nonneg_left h2 (SymplecticTransfer.residueCard_pos₃ w).le
      _ = 1 := mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ w)

theorem sc_int {x : Matrix (Fin a) (Fin b) (Fv F w)}
    (hx : SymplecticTransfer.IsIntegralMatrix₃ w ((UnitaryTraceFormula.tk w a (min k a))⁻¹.val * x * (UnitaryTraceFormula.tk w b (k - a)).val)) {i : Fin a} {j : Fin b}
    (h : (i : ℕ) < k ∧ k ≤ a + (j : ℕ)) : ‖x i j‖ < 1 := by
  have := hx i j
  rw [sc_norm, pos_ex h, zpow_one] at this
  have h2 : ‖x i j‖ ≤ 1 / SymplecticTransfer.qv w := (le_div_iff₀' (SymplecticTransfer.residueCard_pos₃ w)).2 this
  exact h2.trans_lt (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))

theorem card_pos (hk : k ≤ a + b) : Nat.card (Pos a b k) = min k a * (a + b - max k a) := by
  classical
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun i : Fin a => (i : ℕ) < k) (q := fun j : Fin b => k ≤ a + (j : ℕ))), Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have e1 : (Finset.univ.filter fun i : Fin a => (i : ℕ) < k) = Finset.univ.filter fun i : Fin a => (i : ℕ) < min k a :=
    Finset.filter_congr fun i _ => by have := i.isLt; omega
  have e2 : (Finset.univ.filter fun j : Fin b => k ≤ a + (j : ℕ)) = Finset.univ.filter fun j : Fin b => ¬ (j : ℕ) < k - a :=
    Finset.filter_congr fun j _ => by omega
  have c2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
    (fun j : Fin b => (j : ℕ) < k - a)
  rw [e1, e2, UnitaryTraceFormula.HeckeDoubleCosetSums.card_lt (min_le_right k a)]
  rw [UnitaryTraceFormula.HeckeDoubleCosetSums.card_lt (by omega : k - a ≤ b), Finset.card_univ, Fintype.card_fin] at c2
  rw [show (Finset.univ.filter fun j : Fin b => ¬ (j : ℕ) < k - a).card = b - (k - a) by omega]
  congr 1
  omega

end FiberResidueCardinality
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicOrbitFiniteness
open UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.UnipotentTorusConjugation AutomorphicCohomology.FiberResidueCardinality
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {a b k : ℕ}
variable {p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)}

theorem out_p (hp : ParabolicLevelStatements.IsLeviProjection a b p) (x : parJ (Fv F w) (a + b) a) :
    ((p ((x : parJ (Fv F w) (a + b) a ⧸ IwahoriSatakeStatements.ParabolicIwahori w a b).out) : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) :
      _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b)) = ((p x : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) : _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b)) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (IwahoriSatakeStatements.ParabolicIwahori w a b) x
  rw [e, map_mul, QuotientGroup.eq]
  have : p h ∈ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b) := pIw hp h.2
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem this

theorem orbit_fin (ht : UnitaryTraceFormula.tk w (a + b) k ∈ parJ (Fv F w) (a + b) a) :
    (MulAction.orbit (IwahoriSatakeStatements.ParabolicIwahori w a b) ((⟨_, ht⟩ : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ IwahoriSatakeStatements.ParabolicIwahori w a b)).Finite := by
  set ψ : parJ (Fv F w) (a + b) a ⧸ IwahoriSatakeStatements.ParabolicIwahori w a b → GLv (Fin (a + b)) w ⧸ AutomorphicRepresentationsGL.Iw w (a + b) :=
    fun d => ((d.out.1 : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ AutomorphicRepresentationsGL.Iw w (a + b)) with hψ
  refine Set.Finite.of_finite_image (f := ψ) ((finite_iwahori_doubleCoset₂ (UnitaryTraceFormula.tk w (a + b) k)).subset ?_) ?_
  · rintro _ ⟨d, ⟨g, rfl⟩, rfl⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (IwahoriSatakeStatements.ParabolicIwahori w a b) (g.1 * ⟨_, ht⟩)
    refine ⟨g.1.1, g.2, ?_⟩
    show (((g • ((⟨_, ht⟩ : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ IwahoriSatakeStatements.ParabolicIwahori w a b)).out.1 :
      GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ AutomorphicRepresentationsGL.Iw w (a + b)) = _
    have hs : g • ((⟨_, ht⟩ : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ IwahoriSatakeStatements.ParabolicIwahori w a b) =
      ((g.1 * ⟨_, ht⟩ : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ IwahoriSatakeStatements.ParabolicIwahori w a b) := rfl
    rw [hs, e, QuotientGroup.eq]
    have : (h.1.1)⁻¹ ∈ AutomorphicRepresentationsGL.Iw w (a + b) := inv_mem h.2
    simpa [mul_assoc] using this
  · intro d _ d' _ e
    have e' := QuotientGroup.eq.1 e
    rw [← Quotient.out_eq d, ← Quotient.out_eq d']
    exact QuotientGroup.eq.2 (by show (d.out⁻¹ * d'.out).1 ∈ AutomorphicRepresentationsGL.Iw w (a + b); simpa using e')

end ParabolicOrbitFiniteness
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FiberCosetBijection
open UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.UnipotentTorusConjugation AutomorphicCohomology.FiberResidueCardinality AutomorphicCohomology.ParabolicOrbitFiniteness
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {a b k : ℕ}
variable {p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)}

def cm (R : Finset (Fv F w)) (f : Pos a b k → R) : Matrix (Fin a) (Fin b) (Fv F w) := fun i j =>
  if h : (i : ℕ) < k ∧ k ≤ a + (j : ℕ) then (f ⟨(i, j), h⟩).1 else 0

theorem cm_int {R : Finset (Fv F w)} (hR : ∀ r ∈ R, ‖r‖ ≤ 1) (f : Pos a b k → R) : SymplecticTransfer.IsIntegralMatrix₃ w (cm R f) := fun i j => by
  unfold cm; split_ifs
  · exact hR _ (f _).2
  · simp

def nP (R : Finset (Fv F w)) (f : Pos a b k → R) : parJ (Fv F w) (a + b) a := ⟨gB 1 1 (cm R f), gB_mem_parJ _ _ _⟩

theorem nP_mem_IP {R : Finset (Fv F w)} (hR : ∀ r ∈ R, ‖r‖ ≤ 1) (f : Pos a b k → R) : nP R f ∈ IwahoriSatakeStatements.ParabolicIwahori w a b :=
  (gB_mem_iwahori_iff 1 1 _).2 ⟨one_mem _, one_mem _, cm_int hR f⟩

theorem leviProj_unipotentRep (hp : ParabolicLevelStatements.IsLeviProjection a b p) (R : Finset (Fv F w)) (f : Pos a b k → R) : p (nP R f) = 1 := by
  rw [nP, leviProj_blockTriangular₂ hp]; rfl

theorem inj_key (hk : k ≤ a + b) {R : Finset (Fv F w)} (hRd : ∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ < 1 → r = r') {f f' : Pos a b k → R}
    (h : (gB (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a)) 0)⁻¹ * ((gB 1 1 (cm R f))⁻¹ * gB 1 1 (cm R f')) *
      gB (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a)) 0 ∈ AutomorphicRepresentationsGL.Iw w (a + b)) : f = f' := by
  rw [unipotent_inv_mul_blockTriangular, block_levi_conj, gB_mem_iwahori_iff] at h
  funext q
  have h2 := sc_int h.2.2 (i := q.1.1) (j := q.1.2) q.2
  rw [Units.val_one, Matrix.mul_one, Matrix.sub_apply] at h2
  simp only [cm, dif_pos q.2] at h2
  exact Subtype.ext (hRd _ (f q).2 _ (f' q).2 (by rw [norm_sub_rev]; exact h2))

theorem surj_key (hk : k ≤ a + b) {R : Finset (Fv F w)} (hR1 : ∀ r ∈ R, ‖r‖ ≤ 1) {A : GLv (Fin a) w} {B : GLv (Fin b) w}
    {u : Matrix (Fin a) (Fin b) (Fv F w)} (hL1 : (UnitaryTraceFormula.tk w a (min k a))⁻¹ * A * UnitaryTraceFormula.tk w a (min k a) ∈ AutomorphicRepresentationsGL.Iw w a)
    (hL2 : (UnitaryTraceFormula.tk w b (k - a))⁻¹ * B * UnitaryTraceFormula.tk w b (k - a) ∈ AutomorphicRepresentationsGL.Iw w b) (hB : B ∈ AutomorphicRepresentationsGL.Iw w b) (hu : SymplecticTransfer.IsIntegralMatrix₃ w u)
    (f : Pos a b k → R) (hf : ∀ q : Pos a b k, ‖(u * (B⁻¹).val) q.1.1 q.1.2 - (f q).1‖ < 1) :
    (gB (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a)) 0)⁻¹ * ((gB 1 1 (cm R f))⁻¹ * gB A B u) *
      gB (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a)) 0 ∈ AutomorphicRepresentationsGL.Iw w (a + b) := by
  rw [unipotent_inv_mul_blockTriangular, block_levi_conj, gB_mem_iwahori_iff]
  refine ⟨hL1, hL2, ?_⟩
  set e := u * (B⁻¹).val with he_def
  have hu' : u = e * B.val := by
    rw [he_def, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have he : SymplecticTransfer.IsIntegralMatrix₃ w e := integralMatrix_mul₆ hu (fun i j => ((memI.1 hB).1 i j).2)
  have key : ((UnitaryTraceFormula.tk w a (min k a))⁻¹).val * (u - cm R f * B.val) * (UnitaryTraceFormula.tk w b (k - a)).val =
      (((UnitaryTraceFormula.tk w a (min k a))⁻¹).val * (e - cm R f) * (UnitaryTraceFormula.tk w b (k - a)).val) *
        ((UnitaryTraceFormula.tk w b (k - a))⁻¹ * B * UnitaryTraceFormula.tk w b (k - a)).val := by
    rw [hu', ← Matrix.sub_mul]
    simp only [Units.val_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (UnitaryTraceFormula.tk w b (k - a)).val, Units.mul_inv, Matrix.one_mul]
  rw [key]
  refine integralMatrix_mul₆ (int_sc (fun i j => ?_) (fun i j h => ?_)) (fun i j => ((memI.1 hL2).1 i j).1)
  · rw [Matrix.sub_apply]; exact SymplecticTransfer.norm_sub_le_of_le_local (he i j) (cm_int hR1 f i j)
  · have := hf ⟨(i, j), h⟩
    rw [Matrix.sub_apply]
    simp only [cm, dif_pos h]
    exact this

end FiberCosetBijection
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FiberCosetCount
open UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.UnipotentTorusConjugation AutomorphicCohomology.FiberResidueCardinality AutomorphicCohomology.ParabolicOrbitFiniteness AutomorphicCohomology.FiberCosetBijection AutomorphicCohomology.IwahoriSatakeStatements
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {a b k : ℕ}
variable {p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)}

theorem fib_count (hp : ParabolicLevelStatements.IsLeviProjection a b p) (hk : k ≤ a + b) (ht : UnitaryTraceFormula.tk w (a + b) k ∈ parJ (Fv F w) (a + b) a)
    (y : parJ (Fv F w) (a + b) a) (hy : y ∈ ParabolicIwahori w a b) :
    Nat.card {d : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b //
    d ∈ MulAction.orbit (ParabolicIwahori w a b) ((⟨_, ht⟩ : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b) ∧
    ((p d.out : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) : _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b)) =
      ((p (y * ⟨_, ht⟩) : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) : _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b))} =
    Ideal.absNorm w.asIdeal ^ (min k a * (a + b - max k a)) := by
  obtain ⟨R, hRc, hR1, hRd, hRs⟩ := SymplecticTransfer.exists_reps w
  have htv : UnitaryTraceFormula.tk w (a + b) k = gB (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a)) 0 := tk_eq_gB hk
  set tP : parJ (Fv F w) (a + b) a := ⟨_, ht⟩ with htP
  let φ : (Pos a b k → R) → {d : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b //
    d ∈ MulAction.orbit (ParabolicIwahori w a b) ((tP : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b) ∧
    ((p d.out : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) : _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b)) =
      ((p (y * tP) : GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) : _ ⧸ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b))} := fun f =>
    ⟨((y * nP R f * tP : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b),
      ⟨⟨y * nP R f, mul_mem hy (nP_mem_IP hR1 f)⟩, rfl⟩, by
        rw [out_p hp]; congr 1; rw [map_mul, map_mul, map_mul, leviProj_unipotentRep hp, mul_one]⟩
  have hinj : Function.Injective φ := by
    intro f f' e
    have e1 := QuotientGroup.eq.1 (congrArg Subtype.val e)
    apply inj_key hk hRd
    have e3 : (y * nP R f * tP)⁻¹ * (y * nP R f' * tP) = tP⁻¹ * ((nP R f)⁻¹ * nP R f') * tP := by group
    rw [e3] at e1
    have e4 : (UnitaryTraceFormula.tk w (a + b) k)⁻¹ * ((gB 1 1 (cm R f))⁻¹ * gB 1 1 (cm R f')) * UnitaryTraceFormula.tk w (a + b) k ∈ AutomorphicRepresentationsGL.Iw w (a + b) := e1
    rwa [htv] at e4
  have hs : ∀ g : ParabolicIwahori w a b, g • ((tP : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b) =
      ((g.1 * tP : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b) := fun g => rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨d, ⟨g, rfl⟩, hc⟩
    beta_reduce at hc ⊢
    rw [hs, out_p hp, QuotientGroup.eq] at hc
    set jj : parJ (Fv F w) (a + b) a := y⁻¹ * g.1 with hjj
    have hj : jj ∈ ParabolicIwahori w a b := mul_mem (inv_mem hy) g.2
    obtain ⟨A, B, u, ej⟩ := P_blk jj.2
    have hj' : jj.1 ∈ AutomorphicRepresentationsGL.Iw w (a + b) := hj
    rw [ej, gB_mem_iwahori_iff] at hj'
    have hc2 : p (tP⁻¹ * jj * tP) ∈ (AutomorphicRepresentationsGL.Iw w a).prod (AutomorphicRepresentationsGL.Iw w b) := by
      have e3 : tP⁻¹ * jj * tP = ((g.1 * tP)⁻¹ * (y * tP))⁻¹ := by rw [hjj]; group
      rw [e3, map_inv, map_mul, map_inv]; exact inv_mem hc
    have e5 : tP⁻¹ * jj * tP = ⟨gB ((UnitaryTraceFormula.tk w a (min k a))⁻¹ * A * UnitaryTraceFormula.tk w a (min k a))
        ((UnitaryTraceFormula.tk w b (k - a))⁻¹ * B * UnitaryTraceFormula.tk w b (k - a)) (((UnitaryTraceFormula.tk w a (min k a))⁻¹).val * u * (UnitaryTraceFormula.tk w b (k - a)).val),
        gB_mem_parJ _ _ _⟩ := Subtype.ext (by
      show (UnitaryTraceFormula.tk w (a + b) k)⁻¹ * jj.1 * UnitaryTraceFormula.tk w (a + b) k = _
      rw [ej, htv, block_levi_conj])
    rw [e5, leviProj_blockTriangular₂ hp] at hc2
    obtain ⟨hL1, hL2⟩ := Subgroup.mem_prod.1 hc2
    have hch : ∀ q : Pos a b k, ∃ r : R, ‖(u * (B⁻¹).val) q.1.1 q.1.2 - r.1‖ < 1 := fun q => by
      obtain ⟨r, hr, h⟩ := hRs _ (integralMatrix_mul₆ hj'.2.2 (fun i' j' => ((memI.1 hj'.2.1).1 i' j').2) q.1.1 q.1.2)
      exact ⟨⟨r, hr⟩, h⟩
    choose f hf using hch
    refine ⟨f, Subtype.ext ?_⟩
    show ((y * nP R f * tP : parJ (Fv F w) (a + b) a) : parJ (Fv F w) (a + b) a ⧸ ParabolicIwahori w a b) = g • _
    rw [hs, QuotientGroup.eq]
    have e6 : (y * nP R f * tP)⁻¹ * (g.1 * tP) = tP⁻¹ * ((nP R f)⁻¹ * jj) * tP := by rw [hjj]; group
    rw [e6]
    show (UnitaryTraceFormula.tk w (a + b) k)⁻¹ * ((gB 1 1 (cm R f))⁻¹ * jj.1) * UnitaryTraceFormula.tk w (a + b) k ∈ AutomorphicRepresentationsGL.Iw w (a + b)
    rw [ej, htv]
    exact surj_key hk hR1 hL1 hL2 hj'.2.1 hj'.2.2 f hf
  have hRn : R.card = Ideal.absNorm w.asIdeal := by
    have := hRc; unfold SymplecticTransfer.qv at this; exact_mod_cast this
  rw [← Nat.card_eq_of_bijective φ ⟨hinj, hsurj⟩, Nat.card_fun, card_pos hk, Nat.card_eq_fintype_card,
    Fintype.card_coe, hRn]

end FiberCosetCount
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IwahoriFiberAssembly
open UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.UnipotentTorusConjugation

theorem leviProj_heckeDiagonal {F : Type} [Field F] [NumberField F] {w : Pl F} {a b k : ℕ}
    {p : parJ (Fv F w) (a + b) a →* GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)} (hp : ParabolicLevelStatements.IsLeviProjection a b p) (hk : k ≤ a + b)
    (ht : UnitaryTraceFormula.tk w (a + b) k ∈ parJ (Fv F w) (a + b) a) :
    p ⟨_, ht⟩ = (UnitaryTraceFormula.tk w a (min k a), UnitaryTraceFormula.tk w b (k - a)) := by
  have e : (⟨_, ht⟩ : parJ (Fv F w) (a + b) a) = ⟨gB (UnitaryTraceFormula.tk w a (min k a)) (UnitaryTraceFormula.tk w b (k - a)) 0, gB_mem_parJ _ _ _⟩ :=
    Subtype.ext (tk_eq_gB hk)
  rw [e, leviProj_blockTriangular₂ hp]

end IwahoriFiberAssembly

theorem iwahoriCosetFibers_holds : IwahoriSatakeStatements.IwahoriCosetFibers := by
  intro F _ _ w a b k p hp hk ht
  exact ⟨IwahoriFiberAssembly.leviProj_heckeDiagonal hp hk ht, ParabolicOrbitFiniteness.orbit_fin ht, fun y hy => FiberCosetCount.fib_count hp hk ht y hy⟩

end AutomorphicCohomology

end
end
section
namespace AutomorphicCohomology
theorem iwahoriSatakeParabolic_holds : IwahoriSatakeParabolic := IwahoriSatakeFromLocal.iwahoriSatakeParabolic_of_loc iwahoriSurjectsOntoLevi_holds iwahoriFactorisation_holds iwahoriCosetFibers_holds
end AutomorphicCohomology
end
