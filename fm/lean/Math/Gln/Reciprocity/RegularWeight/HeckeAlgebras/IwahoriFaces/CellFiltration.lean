import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriSatake
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.QuadraticCuspidal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CupInjective
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalCosetSum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientCohomology)
open WeightedShifting (Kills Via ParabolicLeviDatum)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
section abs
variable {S 𝔊 𝔓 : Type} [CommRing S] [Group 𝔊] [Group 𝔓]
structure Cells (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) {m : ℕ} (w : Fin m → 𝔊) : Prop where
  cov : ∀ g, ∃ i h, (j h * w i)⁻¹ * g ∈ K
  dis : ∀ i i' h, (j h * w i)⁻¹ * w i' ∈ K → i = i'
def cellLevel₂ (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) (g : 𝔊) : Subgroup 𝔓 := K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp j)
def After (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) {m : ℕ} (w : Fin m → 𝔊) (i : Fin m) (g : 𝔊) : Prop :=
  ∃ i', i < i' ∧ ∃ h, (j h * w i')⁻¹ * g ∈ K
def Upto (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) {m : ℕ} (w : Fin m → 𝔊) (i : Fin m) (x : MonoidAlgebra S 𝔊)
    (o : MonoidAlgebra S 𝔓) : Prop :=
  ∃ r : MonoidAlgebra S 𝔊, (∀ g ∈ r.coeff.support, After j K w i g) ∧
    MonoidAlgebra.single (w i) 1 * x - MonoidAlgebra.mapDomain j o * MonoidAlgebra.single (w i) 1 - r ∈
      (Level.triv S K).ideal
end abs
def FaceKillF : Prop := ∀ (S T Λ ΓP ΓM 𝔊 𝔓 𝔐 N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ] [Group ΓP]
  [Group ΓM] [Group 𝔊] [Group 𝔓] [Group 𝔐] [AddCommGroup N] [Module S N] (π : ΓP →* ΓM) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐)
  (j : 𝔓 →* 𝔊) (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊) (a : (Level.triv S K).Act T) (m : ℕ) (w : Fin m → 𝔊) (G : Set T)
  (KM : Fin m → Subgroup 𝔐) (aM : ∀ i, (Level.triv S (KM i)).Act T) (p k R : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S)
  (I : Ideal T) (n : ℕ), p.Prime → (p : Λ) ^ k = 0 → Via φ N → Function.Injective j → Cells j K w →
  Algebra.adjoin S G = ⊤ → (∀ i, (cellLevel₂ j K (w i)).map pr = KM i) →
  (∀ i, ∀ t ∈ G, ∃ o : MonoidAlgebra S 𝔓, Upto j K w i (a.op t) o ∧
    (aM i).op t - MonoidAlgebra.mapDomain pr o ∈ (Level.triv S (KM i)).ideal) →
  (∀ g h, y (g * h) = y g + y h) → (∀ i, ParabolicLeviDatum ιP ιM π pr (cellLevel₂ j K (w i)) p y) →
  (∀ i, ∀ q ≤ n, Kills I (coefficientCohomology (aM i) (1 : Representation S ΓM N) ιM q)) →
  Kills (I ^ ((n + 1) * m)) (coefficientCohomology a (1 : Representation S ΓP N) (j.comp ιP) n)
section loc
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
def IsShuffleMatrix {a b : ℕ} (A : Finset (Fin (a + b))) (g : GL (Fin (a + b)) (Fv F v)) : Prop :=
  ∃ σ : Equiv.Perm (Fin (a + b)), (∀ x y, g.val x y = if x = σ y then 1 else 0) ∧ (∀ x, x ∈ A ↔ (σ x).val < a) ∧
    ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y
def iwahoriDoubleCosetOperator (S : Type) [CommRing S] (N k : ℕ) : MonoidAlgebra S (GL (Fin N) (Fv F v)) :=
  ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N k)
end loc
def LocGeo : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (a b : ℕ)
  (p : AutomorphicCohomology.parJ (Fv F v) (a + b) a →* GL (Fin a) (Fv F v) × GL (Fin b) (Fv F v)), AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p →
  ∃ (m : ℕ) (A : Fin m → Finset (Fin (a + b))) (w : Fin m → GL (Fin (a + b)) (Fv F v)), m ≤ 2 ^ (a + b) ∧
    (∀ i, (A i).card = a ∧ IsShuffleMatrix v (A i) (w i)) ∧ Cells (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w ∧
    (∀ i, (cellLevel₂ (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) (w i)).map p = (AutomorphicRepresentationsGL.Iw v a).prod (AutomorphicRepresentationsGL.Iw v b)) ∧
    ∀ i (k : ℕ) (u : GL (Fin (a + b)) (Fv F v)),
      (∀ r s, (u.val - 1) r s ≠ 0 → r.val < k ∧ k ≤ s.val ∧ r ∉ A i ∧ s ∈ A i) →
      (∀ r s, ‖(SymplecticTransfer.unif v : Fv F v) * (u.val - 1) r s‖ ≤ 1) → (∃ r s, 1 < ‖(u.val - 1) r s‖) →
      After (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w i (w i * u)
def LocCos : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (S : Type) [CommRing S] (N k : ℕ)
  (ρ : Finset (Fv F v)) (U : Finset (GL (Fin N) (Fv F v))), k ≤ N → (∀ x ∈ ρ, ‖x‖ ≤ 1) →
  (∀ x : Fv F v, ‖x‖ ≤ 1 → ∃! y, y ∈ ρ ∧ ‖x - y‖ < 1) →
  (∀ u, u ∈ U ↔ ∀ r s, if r.val < k ∧ k ≤ s.val then u.val r s ∈ ρ else u.val r s = if r = s then 1 else 0) →
  iwahoriDoubleCosetOperator v S N k - ∑ u ∈ U, MonoidAlgebra.single (u * UnitaryTraceFormula.tk v N k) 1 ∈ (Level.triv S (AutomorphicRepresentationsGL.Iw v N)).ideal
def IwahoriCellAction : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (a b : ℕ)
  (p : AutomorphicCohomology.parJ (Fv F v) (a + b) a →* GL (Fin a) (Fv F v) × GL (Fin b) (Fv F v)), AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p →
  ∃ (m : ℕ) (A : Fin m → Finset (Fin (a + b))) (w : Fin m → GL (Fin (a + b)) (Fv F v)), m ≤ 2 ^ (a + b) ∧
    (∀ i, (A i).card = a ∧ IsShuffleMatrix v (A i) (w i)) ∧ Cells (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w ∧
    (∀ i, (cellLevel₂ (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) (w i)).map p = (AutomorphicRepresentationsGL.Iw v a).prod (AutomorphicRepresentationsGL.Iw v b)) ∧
    ∀ (S : Type) [CommRing S] i (k : ℕ), k ≤ a + b → ∃ o : MonoidAlgebra S (AutomorphicCohomology.parJ (Fv F v) (a + b) a),
      Upto (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w i (iwahoriDoubleCosetOperator v S (a + b) k) o ∧
      MonoidAlgebra.mapDomain p o - ((Ideal.absNorm v.asIdeal : S) ^ (((A i).filter fun x => x.val < k).card *
          (b - (k - ((A i).filter fun x => x.val < k).card)))) •
        (MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (iwahoriDoubleCosetOperator v S a ((A i).filter fun x => x.val < k).card) *
          MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (iwahoriDoubleCosetOperator v S b (k - ((A i).filter fun x => x.val < k).card))) ∈
        (Level.triv S ((AutomorphicRepresentationsGL.Iw v a).prod (AutomorphicRepresentationsGL.Iw v b))).ideal
end UnitaryCusps.Face
namespace UnitaryCusps.Face
open MvPolynomial CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL IsLev)
open WeightedShifting (IxG HeckeRingGLAwayS cong faceCongruenceSubgroup Ok qu parabolicSatake)
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
def iwahoriAtConjugatePair (v : Pl F) (n : ℕ) (w : Pl F) : Subgroup (GL (Fin n) (Fv F w)) :=
  if w = v ∨ w = cP v then AutomorphicRepresentationsGL.Iw w n else SymplecticTransfer.IntegralGLSubgroup w (Fin n)
abbrev iwahoriPairLevel (n : ℕ) (S : Finset (Pl F)) (v : Pl F) : Level (Ol p) (GLa F n) := AutomorphicCohomology.levelTopAtS p n S (iwahoriAtConjugatePair v n)
def sPlus (S : Finset (Pl F)) (v : Pl F) : Finset (Pl F) := insert v (insert (cP v) S)
abbrev IxI (n : ℕ) (S : Finset (Pl F)) (v : Pl F) : Type := IxG n (sPlus S v) ⊕ Fin (n + 1)
abbrev TIw (n : ℕ) (S : Finset (Pl F)) (v : Pl F) : Type := MvPolynomial (IxI n S v) (Ol p)
def IsIwahoriOperatorAction {n : ℕ} {S : Finset (Pl F)} {v : Pl F} (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) : Prop :=
  (∀ x : IxG n (sPlus S v), a.op (X (Sum.inl x)) - ArithmeticGroupCohomology.dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
    (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹) ∈ (iwahoriPairLevel p n S v).ideal) ∧
  ∀ k : Fin (n + 1), a.op (X (Sum.inr k)) - ArithmeticGroupCohomology.dbl (Ol p) (localToAdelicGL v) (AutomorphicRepresentationsGL.Iw v n) (UnitaryTraceFormula.tk v n k) ∈ (iwahoriPairLevel p n S v).ideal
def uVar (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (k : ℕ) : TIw p n S v :=
  if h : k < n + 1 then X (Sum.inr ⟨k, h⟩) else 0
def satI (a b : ℕ) (S : Finset (Pl F)) (v : Pl F) (A : Finset (Fin (a + b))) :
    TIw p (a + b) S v →ₐ[Ol p] MvPolynomial (IxI a S v ⊕ IxI b S v) (Ol p) :=
  aeval (Sum.elim (fun x => rename (Sum.map Sum.inl Sum.inl) (parabolicSatake p a b (sPlus S v) (X x))) fun k =>
    C ((qu p v : Ol p) ^ ((A.filter fun x => x.val < k.val).card * (b - (k.val - (A.filter fun x => x.val < k.val).card)))) *
      rename Sum.inl (uVar p a S v (A.filter fun x => x.val < k.val).card) *
      rename Sum.inr (uVar p b S v (k.val - (A.filter fun x => x.val < k.val).card)))
abbrev HIw {n : ℕ} {S : Finset (Pl F)} {v : Pl F} (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (Γ : Subgroup (GLq F n))
    (k q : ℕ) := AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Ok p k)) ((rationalToAdelicGL₅ F n).comp Γ.subtype) q
def IwahoriOperatorsAct : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (v : Pl F),
  v ∉ S → cP v ≠ v → ∃ a : (iwahoriPairLevel p n S v).Act (TIw p n S v), IsIwahoriOperatorAction p a
def ParabolicCellDescent : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b k : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (σ : Finset ℕ) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b), 0 < a → 0 < b → 0 < k →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj → ∃ (R : ℕ) (ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a)
    (π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ))
    (y : ↥(faceCongruenceSubgroup a b S m σ) → Fin R → ZMod (p ^ k)), (∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) ∧
    (∀ g h, y (g * h) = y g + y h) ∧
    ∀ (J : ∀ w : Pl F, Subgroup (GL (Fin (a + b)) (Fv F w))) (g : GLa F (a + b)), IsLev J →
      ParabolicLeviDatum ιP (((rationalToAdelicGL₅ F a).comp (cong a S m).subtype).prodMap ((rationalToAdelicGL₅ F b).comp (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ).subtype))
        π pj (cellLevel₂ (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (AutomorphicCohomology.levelTopAtS p (a + b) S J).K g) p y
def SatakeIwahoriGlobalCells : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) (v : Pl F)
  (A : (iwahoriPairLevel p (a + b) S v).Act (TIw p (a + b) S v))
  (B : (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).Act (MvPolynomial (IxI a S v ⊕ IxI b S v) (Ol p)))
  (A₁ : (iwahoriPairLevel p a S v).Act (TIw p a S v)) (A₂ : (iwahoriPairLevel p b S v).Act (TIw p b S v))
  (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b), UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ∉ S → cP v ≠ v →
  AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj → IsIwahoriOperatorAction p A → IsIwahoriOperatorAction p A₁ → IsIwahoriOperatorAction p A₂ →
  (∀ t, B.op (rename Sum.inl t) - MonoidAlgebra.mapDomain (MonoidHom.inl _ _) (A₁.op t) ∈
    (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal) →
  (∀ t, B.op (rename Sum.inr t) - MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (A₂.op t) ∈
    (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal) →
  ∃ (m : ℕ) (c : Fin m → Finset (Fin (a + b))) (w : Fin m → GLa F (a + b)), m ≤ 4 ^ (a + b) ∧ (∀ i, (c i).card = a) ∧
    Cells (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (iwahoriPairLevel p (a + b) S v).K w ∧
    (∀ i, (cellLevel₂ (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (iwahoriPairLevel p (a + b) S v).K (w i)).map pj =
      (iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K) ∧
    ∀ i x, ∃ o : MonoidAlgebra (Ol p) (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a),
      Upto (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (iwahoriPairLevel p (a + b) S v).K w i (A.op (X x)) o ∧
      B.op (satI p a b S v (c i) (X x)) - MonoidAlgebra.mapDomain pj o ∈
        (Level.triv (Ol p) ((iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K)).ideal
def ParKillI : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F))
  (v : Pl F) (m : Pl F → ℕ) (σ : Finset ℕ) (A : (iwahoriPairLevel p (a + b) S v).Act (TIw p (a + b) S v))
  (A₁ : (iwahoriPairLevel p a S v).Act (TIw p a S v)) (A₂ : (iwahoriPairLevel p b S v).Act (TIw p b S v)) (k q : ℕ) (I₁ : Ideal (TIw p a S v))
  (I₂ : Ideal (TIw p b S v)), 0 < a → 0 < b → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → IsIwahoriOperatorAction p A → IsIwahoriOperatorAction p A₁ → IsIwahoriOperatorAction p A₂ →
  (∀ j ≤ q, Kills I₁ (HIw p A₁ (cong a S m) k j)) → (∀ j ≤ q, Kills I₂ (HIw p A₂ (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) k j)) →
  Kills ((⨅ c : {c : Finset (Fin (a + b)) // c.card = a},
      (I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)).comap (satI p a b S v c.1)) ^ ((2 * q + 2) * (q + 1) * 4 ^ (a + b)))
    (HIw p A (faceCongruenceSubgroup a b S m σ) k q)
end UnitaryCusps.Face
end
end
section
open scoped NumberField Topology
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriOpenLevel
variable {F : Fld} [NumberField F] [IsCMField F]
theorem iwahori_le_integralGL₁₁ (w : Pl F) (n : ℕ) : AutomorphicRepresentationsGL.Iw w n ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  (Subgroup.closure_le _).2 fun g hg => hg.1
theorem entry_open (w : Pl F) (n : ℕ) (a b : Fin n) :
    IsOpen {g : GL (Fin n) (Fv F w) | b < a → ‖g.val a b‖ < 1} := by
  by_cases h : b < a
  · simp only [h, forall_const]
    exact isOpen_lt (continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp
      (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Fv F w)))))) continuous_const
  · simp only [h, false_implies, Set.ofPred_true]
    exact isOpen_univ
theorem isOpen_iwahori₅ (w : Pl F) (n : ℕ) : IsOpen (AutomorphicRepresentationsGL.Iw w n : Set (GL (Fin n) (Fv F w))) := by
  let U : Set (GL (Fin n) (Fv F w)) := {g | g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ∀ a b : Fin n, b < a → ‖g.val a b‖ < 1}
  have hU : IsOpen U := by
    have e : U = (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (GL (Fin n) (Fv F w))) ∩
        ⋂ a : Fin n, ⋂ b : Fin n, {g : GL (Fin n) (Fv F w) | b < a → ‖g.val a b‖ < 1} := by
      ext g; simp [U]
    rw [e]
    exact (SymplecticTransfer.integralGLSubgroup_open (v := w) (ι := Fin n)).inter
      (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => entry_open w n a b)
  have h1 : (1 : GL (Fin n) (Fv F w)) ∈ U :=
    ⟨one_mem _, fun a b h => by simp [Matrix.one_apply_ne (ne_of_lt h).symm]⟩
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (hU.mem_nhds h1) fun g hg => Subgroup.subset_closure hg)
theorem jIw_lev (v : Pl F) (n : ℕ) : IsLev (UnitaryCusps.Face.iwahoriAtConjugatePair v n) := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold UnitaryCusps.Face.iwahoriAtConjugatePair
    split_ifs
    · exact ⟨isOpen_iwahori₅ w n, iwahori_le_integralGL₁₁ w n⟩
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
  · refine (Set.toFinite ({v, cP v} : Set (Pl F))).subset fun w hw => ?_
    by_contra h
    apply hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    simp only [UnitaryCusps.Face.iwahoriAtConjugatePair]
    rw [if_neg h]
theorem conjPlace_not_mem_of_stable {S : Finset (Pl F)} {v : Pl F} (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hv : v ∉ S) :
    cP v ∉ S := fun h => hv (by simpa [UnitaryLift.conjPlace_conjPlace₆] using (hS _ h).2)
end IwahoriOpenLevel
end UnitaryCusps
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa)
open WeightedShifting (cong faceCongruenceSubgroup Kills Ok)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace Face
theorem parKillI_of (hF : FaceKillF) (hP : ParabolicCellDescent) (hS : SatakeIwahoriGlobalCells) : ParKillI := by
  intro F _ _ p _ a b S v m σ A A₁ A₂ k q I₁ I₂ ha hb hSS hp hv hcv hm hA hA₁ hA₂ h₁ h₂
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := WeightedShifting.AnnihilationModPrimePower.subsingleton_integersMod_zero p
    exact WeightedShifting.AnnihilationModPrimePower.kills_triv _ _ _ _ _
  let B := WeightedShifting.ProductHeckeAction.prodAct (K₁ := (iwahoriPairLevel p a S v).K) (K₂ := (iwahoriPairLevel p b S v).K) A₁ A₂
  have hcS := IwahoriOpenLevel.conjPlace_not_mem_of_stable hSS hv
  obtain ⟨M, c, w, hM, hc, hCells, hlev, hup⟩ := hS F p a b S v A B A₁ A₂ (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ a b) hp hv hcS hcv
    (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ a b) hA hA₁ hA₂
    (fun t => WeightedShifting.ProductHeckeAction.prodAct_inl (K₁ := (iwahoriPairLevel p a S v).K) (K₂ := (iwahoriPairLevel p b S v).K) A₁ A₂ t)
    (fun t => WeightedShifting.ProductHeckeAction.prodAct_inr (K₁ := (iwahoriPairLevel p a S v).K) (K₂ := (iwahoriPairLevel p b S v).K) A₁ A₂ t)
  obtain ⟨R, ιP, π, y, hιP, hy, hPD⟩ :=
    hP F p a b k S m σ (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ a b) ha hb hk hSS hp hm (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks_spec _ a b)
  let J : Ideal (MvPolynomial (IxI a S v ⊕ IxI b S v) (Ol p)) := I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)
  let I0 : Ideal (TIw p (a + b) S v) := ⨅ i, (J ^ (2 * q + 2)).comap (satI p a b S v (c i))
  have kill : ∀ i, ∀ j ≤ q, Kills I0 (AutomorphicCohomology.coefficientCohomology (WeightedShifting.AnnihilationModPrimePower.compAct B (satI p a b S v (c i)))
      (1 : Representation (Ol p) (↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)) (Ok p k))
      (((ArithmeticGroupCohomology.rationalToAdelicGL₅ F a).comp (cong a S m).subtype).prodMap ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F b).comp (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ).subtype)) j) := by
    intro i j hj
    refine WeightedShifting.AnnihilationModPrimePower.kills_mono (iInf_le _ i) (WeightedShifting.AnnihilationModPrimePower.kills_comp _ _ _ _ _ _ ?_)
    have hP' := WeightedShifting.prodI_holds (Ol p) (TIw p a S v) (TIw p b S v) (MvPolynomial (IxI a S v ⊕ IxI b S v) (Ol p))
      (GLa F a) (GLa F b) ↥(cong a S m) ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) (Ok p k) (iwahoriPairLevel p a S v).K (iwahoriPairLevel p b S v).K
      ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F a).comp (cong a S m).subtype) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F b).comp (cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ).subtype) A₁ A₂ B
      (rename Sum.inl).toRingHom (rename Sum.inr).toRingHom I₁ I₂ j
      (fun t => WeightedShifting.ProductHeckeAction.prodAct_inl (K₁ := (iwahoriPairLevel p a S v).K) (K₂ := (iwahoriPairLevel p b S v).K) A₁ A₂ t)
      (fun t => WeightedShifting.ProductHeckeAction.prodAct_inr (K₁ := (iwahoriPairLevel p a S v).K) (K₂ := (iwahoriPairLevel p b S v).K) A₁ A₂ t)
      (fun j' hj' X => WeightedShifting.piKill_holds _ _ _ _ _ _ A₁ _ I₁ j' (h₁ j' (hj'.trans hj)) X (X → Ok p k) LinearMap.id
        LinearMap.id (fun _ => rfl))
      (fun j' hj' X => WeightedShifting.piKill_holds _ _ _ _ _ _ A₂ _ I₂ j' (h₂ j' (hj'.trans hj)) X (X → Ok p k) LinearMap.id
        LinearMap.id (fun _ => rfl))
    exact WeightedShifting.AnnihilationModPrimePower.kills_mono (Ideal.pow_le_pow_right (by omega)) hP'
  have hFk := hF (Ol p) (TIw p (a + b) S v) (ZMod (p ^ k)) _ _ (GLa F (a + b)) _ (GLa F a × GLa F b) (Ok p k) π ιP _
    (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype (AutomorphicCohomology.RationalParabolicEmbedding.parabolicDiagonalBlocks _ a b) (iwahoriPairLevel p (a + b) S v).K A M w (Set.range X)
    (fun _ => (iwahoriPairLevel p a S v).K.prod (iwahoriPairLevel p b S v).K) (fun i => WeightedShifting.AnnihilationModPrimePower.compAct B (satI p a b S v (c i))) p k R y
    (fun z => (z.val : Ol p)) I0 q Fact.out (WeightedShifting.AnnihilationModPrimePower.pow_zmod p k) (WeightedShifting.AnnihilationModPrimePower.via_zmod_val_Ok p k) Subtype.val_injective
    hCells (MvPolynomial.adjoin_range_X) hlev (by rintro i _ ⟨x, rfl⟩; exact hup i x) hy
    (fun i => hPD _ (w i) (IwahoriOpenLevel.jIw_lev v (a + b))) kill
  have hι : (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype.comp ιP = (ArithmeticGroupCohomology.rationalToAdelicGL₅ F (a + b)).comp (faceCongruenceSubgroup a b S m σ).subtype :=
    MonoidHom.ext fun γ => hιP γ
  refine WeightedShifting.AnnihilationModPrimePower.kills_mono ?_ (WeightedShifting.AnnihilationModPrimePower.kills_eq A _ hι _ q hFk)
  let X0 : Ideal (TIw p (a + b) S v) := ⨅ c : {c : Finset (Fin (a + b)) // c.card = a}, J.comap (satI p a b S v c.1)
  have h0 : X0 ^ (2 * q + 2) ≤ I0 := le_iInf fun i =>
    (Ideal.pow_right_mono (iInf_le (fun c : {c : Finset (Fin (a + b)) // c.card = a} => J.comap (satI p a b S v c.1))
      ⟨c i, hc i⟩) _).trans (Ideal.le_comap_pow _ _)
  calc X0 ^ ((2 * q + 2) * (q + 1) * 4 ^ (a + b)) ≤ X0 ^ ((2 * q + 2) * ((q + 1) * M)) :=
        Ideal.pow_le_pow_right (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hM)
    _ = (X0 ^ (2 * q + 2)) ^ ((q + 1) * M) := pow_mul _ _ _
    _ ≤ I0 ^ ((q + 1) * M) := Ideal.pow_right_mono h0 _
end Face
end UnitaryCusps
end
end
section
open ArithmeticGroupCohomology (Level transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriCellFiltration
open Classical
section A
variable {S 𝔊 𝔓 : Type} [CommRing S] [Group 𝔊] [Group 𝔓]

theorem memSub {K : Subgroup 𝔊} {N : Type} [AddCommGroup N] [Module S N] {f : 𝔊 → N} :
    f ∈ (Level.triv S K).sub N ↔ ∀ k ∈ K, ∀ g, f (g * k) = f g := by
  constructor
  · intro h k hk g
    have := (h : ∀ (k : K) g, f (g * k) = ((1 : K →* Sˣ) k).val • f g) ⟨k, hk⟩ g
    rw [this]; exact one_smul S _
  · intro h k g
    show f (g * k.1) = ((1 : K →* Sˣ) k).val • f g
    rw [h k.1 k.2 g]; exact (one_smul S _).symm

theorem mem_cellLevel (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) (g : 𝔊) (l : 𝔓) : l ∈ cellLevel₂ j K g ↔ g⁻¹ * j l * g ∈ K := by
  simp [cellLevel₂]

theorem transl_mul {N : Type} [AddCommGroup N] [Module S N] (x y : MonoidAlgebra S 𝔊) (f : 𝔊 → N) :
    transl N (x * y) f = transl N x (transl N y f) := by
  rw [map_mul, Module.End.mul_apply]

theorem transl_one_single {N : Type} [AddCommGroup N] [Module S N] (w : 𝔊) (f : 𝔊 → N) :
    transl N (MonoidAlgebra.single w (1 : S)) f = fun g => f (g * w) := by
  funext g; rw [ArithmeticGroupCohomology.transl_single, one_smul]

theorem transl_alg {N : Type} [AddCommGroup N] [Module S N] (s : S) (f : 𝔊 → N) :
    transl N (algebraMap S (MonoidAlgebra S 𝔊) s) f = s • f := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

theorem transl_mapDomain {N : Type} [AddCommGroup N] [Module S N] (j : 𝔓 →* 𝔊) (o : MonoidAlgebra S 𝔓) (F : 𝔊 → N)
    (h : 𝔓) : transl N (MonoidAlgebra.mapDomain j o) F (j h) = transl N o (fun h' => F (j h')) h := by
  induction o using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [MonoidAlgebra.mapDomain_add, hx, hy]
  | single m c => simp [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single]

theorem transl_eq_sum {N : Type} [AddCommGroup N] [Module S N] (x : MonoidAlgebra S 𝔊) (f : 𝔊 → N) (g : 𝔊) :
    transl N x f g = x.coeff.sum fun h c => c • f (g * h) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, MonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index' (by simp) (by intros; exact add_smul _ _ _)]
  | single m c =>
    rw [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem transl_zero_of {N : Type} [AddCommGroup N] [Module S N] (x : MonoidAlgebra S 𝔊) (f : 𝔊 → N) (g : 𝔊)
    (h : ∀ h ∈ x.coeff.support, f (g * h) = 0) : transl N x f g = 0 := by
  rw [transl_eq_sum, Finsupp.sum]; exact Finset.sum_eq_zero fun y hy => by rw [h y hy, smul_zero]

def leftCosetIndicator₃ (L : Subgroup 𝔓) (g : 𝔓) : 𝔓 → S := fun h => if g⁻¹ * h ∈ L then 1 else 0

theorem ind_sub (L : Subgroup 𝔓) (g : 𝔓) : leftCosetIndicator₃ (S := S) L g ∈ (Level.triv S L).sub S :=
  memSub.2 fun k hk h => by simp only [leftCosetIndicator₃, ← mul_assoc, Subgroup.mul_mem_cancel_right L hk]

theorem transl_ind (L : Subgroup 𝔓) (g : 𝔓) (x : MonoidAlgebra S 𝔓) :
    transl S x (leftCosetIndicator₃ L g) 1 = WeightedShifting.LeftCosetSum.leftCosetCoeffSum L g x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [WeightedShifting.LeftCosetSum.csum_map_zero]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, WeightedShifting.LeftCosetSum.csum_map_add]
  | single m c =>
    rw [ArithmeticGroupCohomology.transl_single, WeightedShifting.LeftCosetSum.csum_single_eq_ite, one_mul, leftCosetIndicator₃]
    split_ifs <;> simp

theorem mem_ideal_of (L : Subgroup 𝔓) (x : MonoidAlgebra S 𝔓)
    (h : ∀ φ ∈ (Level.triv S L).sub S, transl S x φ 1 = 0) : x ∈ (Level.triv S L).ideal :=
  (WeightedShifting.LeftCosetSum.mem_iff L x).2 fun g => by rw [← transl_ind]; exact h _ (ind_sub L g)
end A

section G
variable {S 𝔊 𝔓 : Type} [CommRing S] [Group 𝔊] [Group 𝔓] (j : 𝔓 →* 𝔊) (K : Subgroup 𝔊) {m : ℕ} (w : Fin m → 𝔊)

def VanishesOnCell {N : Type} [Zero N] (f : 𝔊 → N) (i : Fin m) : Prop := ∀ h, f (j h * w i) = 0

def Good (i : Fin m) (x : MonoidAlgebra S 𝔊) (o : MonoidAlgebra S 𝔓) : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module S N] (f : 𝔊 → N), f ∈ (Level.triv S K).sub N → (∀ i', i < i' → VanishesOnCell j w f i') →
    ∀ h, transl N x f (j h * w i) = transl N o (fun h' => f (j h' * w i)) h

def extendByZeroFromCell {N : Type} [Zero N] (i : Fin m) (φ : 𝔓 → N) : 𝔊 → N :=
  fun g => if hg : ∃ h, (j h * w i)⁻¹ * g ∈ K then φ hg.choose else 0

variable {j K w}
theorem van_at {N : Type} [AddCommGroup N] [Module S N] {f : 𝔊 → N} (hf : f ∈ (Level.triv S K).sub N) {i : Fin m}
    (hv : VanishesOnCell j w f i) {g : 𝔊} {h : 𝔓} (hg : (j h * w i)⁻¹ * g ∈ K) : f g = 0 := by
  have := (memSub.1 hf) _ hg (j h * w i)
  rw [mul_inv_cancel_left] at this
  rw [this]; exact hv h

theorem good_of_upto {i : Fin m} {x : MonoidAlgebra S 𝔊} {o : MonoidAlgebra S 𝔓} (hu : Upto j K w i x o) :
    Good j K w i x o := by
  obtain ⟨r, hr, hmem⟩ := hu
  intro N _ _ f hf hv h
  have hr0 : transl N r f (j h) = 0 := transl_zero_of r f (j h) fun g hg => by
    obtain ⟨i', hi', h', hh'⟩ := hr g hg
    refine van_at hf (hv i' hi') (h := h * h') ?_
    have e : (j (h * h') * w i')⁻¹ * (j h * g) = (j h' * w i')⁻¹ * g := by rw [map_mul]; group
    rw [e]; exact hh'
  have e := congrFun ((Level.triv S K).mem_sub.1 hf _ hmem) (j h)
  simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, transl_mul, transl_one_single, transl_mapDomain, hr0, sub_zero,
    sub_eq_zero, Pi.zero_apply] at e
  exact e

theorem good_congr {i : Fin m} {x x' : MonoidAlgebra S 𝔊} {o : MonoidAlgebra S 𝔓} (hx : x - x' ∈ (Level.triv S K).ideal)
    (h : Good j K w i x o) : Good j K w i x' o := by
  intro N _ _ f hf hv g
  rw [← ArithmeticGroupCohomology.Level.Act.congr N hx hf]; exact h N f hf hv g

theorem good_add {i : Fin m} {x x' : MonoidAlgebra S 𝔊} {o o' : MonoidAlgebra S 𝔓} (h : Good j K w i x o)
    (h' : Good j K w i x' o') : Good j K w i (x + x') (o + o') := by
  intro N _ _ f hf hv g
  simp only [map_add, LinearMap.add_apply, Pi.add_apply, h N f hf hv g, h' N f hf hv g]

theorem good_alg (i : Fin m) (s : S) : Good j K w i (algebraMap S (MonoidAlgebra S 𝔊) s) (algebraMap S (MonoidAlgebra S 𝔓) s) := by
  intro N _ _ f hf hv g
  simp only [transl_alg, Pi.smul_apply]

theorem van_step {i : Fin m} {x : MonoidAlgebra S 𝔊} {o : MonoidAlgebra S 𝔓} (hg : Good j K w i x o) {N : Type}
    [AddCommGroup N] [Module S N] {f : 𝔊 → N} (hf : f ∈ (Level.triv S K).sub N) (hv : ∀ i', i < i' → VanishesOnCell j w f i')
    (h0 : VanishesOnCell j w f i) : VanishesOnCell j w (transl N x f) i := by
  intro h
  rw [hg N f hf hv h]
  have : (fun h' => f (j h' * w i)) = 0 := funext h0
  rw [this, map_zero]; rfl

theorem good_mul {i : Fin m} {x x' : MonoidAlgebra S 𝔊} {o o' : MonoidAlgebra S 𝔓} (hx' : x' ∈ (Level.triv S K).hecke)
    (hall : ∀ i', ∃ o'', Good j K w i' x' o'') (h : Good j K w i x o) (h' : Good j K w i x' o') :
    Good j K w i (x * x') (o * o') := by
  intro N _ _ f hf hv g
  have hF := (Level.triv S K).transl_mem hx' hf
  have hvF : ∀ i', i < i' → VanishesOnCell j w (transl N x' f) i' := fun i' hi' => by
    obtain ⟨o'', h''⟩ := hall i'
    exact van_step h'' hf (fun i'' hi'' => hv i'' (hi'.trans hi'')) (hv i' hi')
  rw [transl_mul, h N _ hF hvF g, transl_mul]
  have e : (fun h'' => transl N x' f (j h'' * w i)) = transl N o' (fun h'' => f (j h'' * w i)) :=
    funext fun h'' => h' N f hf hv h''
  rw [e]

theorem extendByZeroFromCell_eq_of_mem {N : Type} [AddCommGroup N] [Module S N] {i : Fin m} {φ : 𝔓 → N}
    (hφ : φ ∈ (Level.triv S (cellLevel₂ j K (w i))).sub N) {g : 𝔊} {h : 𝔓} (hg : (j h * w i)⁻¹ * g ∈ K) :
    extendByZeroFromCell j K w i φ g = φ h := by
  have hex : ∃ h, (j h * w i)⁻¹ * g ∈ K := ⟨h, hg⟩
  rw [extendByZeroFromCell, dif_pos hex]
  have hc := hex.choose_spec
  have hl : hex.choose⁻¹ * h ∈ cellLevel₂ j K (w i) := by
    rw [mem_cellLevel]
    have := mul_mem hc (inv_mem hg)
    have e : (w i)⁻¹ * j (hex.choose⁻¹ * h) * w i = (j hex.choose * w i)⁻¹ * g * ((j h * w i)⁻¹ * g)⁻¹ := by
      rw [map_mul, map_inv]; group
    rw [e]; exact this
  have := (memSub.1 hφ) _ hl hex.choose
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem extendByZeroFromCell_mem_sub {N : Type} [AddCommGroup N] [Module S N] {i : Fin m} {φ : 𝔓 → N}
    (hφ : φ ∈ (Level.triv S (cellLevel₂ j K (w i))).sub N) : extendByZeroFromCell j K w i φ ∈ (Level.triv S K).sub N := by
  refine memSub.2 fun k hk g => ?_
  by_cases hg : ∃ h, (j h * w i)⁻¹ * g ∈ K
  · obtain ⟨h, hh⟩ := hg
    rw [extendByZeroFromCell_eq_of_mem hφ hh, extendByZeroFromCell_eq_of_mem hφ (h := h) (by rw [← mul_assoc]; exact mul_mem hh hk)]
  · have hg' : ¬ ∃ h, (j h * w i)⁻¹ * (g * k) ∈ K := fun ⟨h, hh⟩ => hg ⟨h, by
      have := mul_mem hh (inv_mem hk)
      rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one] at this⟩
    rw [extendByZeroFromCell, extendByZeroFromCell, dif_neg hg, dif_neg hg']

theorem extendByZeroFromCell_apply_cell {N : Type} [AddCommGroup N] [Module S N] {i : Fin m} {φ : 𝔓 → N}
    (hφ : φ ∈ (Level.triv S (cellLevel₂ j K (w i))).sub N) (h : 𝔓) : extendByZeroFromCell j K w i φ (j h * w i) = φ h :=
  extendByZeroFromCell_eq_of_mem hφ (by rw [inv_mul_cancel]; exact one_mem K)

theorem vanishesOnCell_extendByZeroFromCell (hc : Cells j K w) {N : Type} [AddCommGroup N] {i i' : Fin m} (hne : i' ≠ i)
    (φ : 𝔓 → N) : VanishesOnCell j w (extendByZeroFromCell j K w i φ) i' := by
  intro h
  rw [extendByZeroFromCell, dif_neg]
  rintro ⟨h', hh'⟩
  apply hne
  refine (hc.dis i i' (h⁻¹ * h') ?_).symm
  have e : (j (h⁻¹ * h') * w i)⁻¹ * w i' = (j h' * w i)⁻¹ * (j h * w i') := by rw [map_mul, map_inv]; group
  rw [e]; exact hh'

theorem restrictToCell_mem_sub {N : Type} [AddCommGroup N] [Module S N] (i : Fin m) {F : 𝔊 → N} (hF : F ∈ (Level.triv S K).sub N) :
    (fun h => F (j h * w i)) ∈ (Level.triv S (cellLevel₂ j K (w i))).sub N := by
  refine memSub.2 fun l hl h => ?_
  have := (memSub.1 hF) _ ((mem_cellLevel j K (w i) l).1 hl) (j h * w i)
  rw [← this]
  congr 1
  rw [map_mul]; group

theorem transl_eq_transl_extendByZeroFromCell (hc : Cells j K w) {i : Fin m} {x : MonoidAlgebra S 𝔊} {o : MonoidAlgebra S 𝔓} (hg : Good j K w i x o)
    {N : Type} [AddCommGroup N] [Module S N] {φ : 𝔓 → N} (hφ : φ ∈ (Level.triv S (cellLevel₂ j K (w i))).sub N) :
    transl N o φ = fun h => transl N x (extendByZeroFromCell j K w i φ) (j h * w i) := by
  funext h
  rw [hg N _ (extendByZeroFromCell_mem_sub hφ) (fun i' hi' => vanishesOnCell_extendByZeroFromCell hc (ne_of_gt hi') φ) h]
  have : (fun h' => extendByZeroFromCell j K w i φ (j h' * w i)) = φ := funext fun h' => extendByZeroFromCell_apply_cell hφ h'
  rw [this]
end G
end IwahoriCellFiltration
end UnitaryCusps.Face
end
end
section
open ArithmeticGroupCohomology (Level transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriCellFiltration
open Classical
section B
variable {S T 𝔊 𝔓 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝔊] [Group 𝔓] [Group 𝔐]
  {j : 𝔓 →* 𝔊} {K : Subgroup 𝔊} (a : (Level.triv S K).Act T) {m : ℕ} {w : Fin m → 𝔊} {pr : 𝔓 →* 𝔐}
  {KM : Fin m → Subgroup 𝔐} (aM : ∀ i, (Level.triv S (KM i)).Act T)

def IsGoodWitness (j : 𝔓 →* 𝔊) (w : Fin m → 𝔊) (pr : 𝔓 →* 𝔐) (i : Fin m) (t : T) (o : MonoidAlgebra S 𝔓) : Prop :=
  Good j K w i (a.op t) o ∧ (aM i).op t - MonoidAlgebra.mapDomain pr o ∈ (Level.triv S (KM i)).ideal

theorem okW_algebraMap (i : Fin m) (s : S) : IsGoodWitness a aM j w pr i (algebraMap S T s) (algebraMap S _ s) := by
  refine ⟨good_congr (by rw [← neg_sub]; exact neg_mem (a.alg s)) (good_alg i s), ?_⟩
  rw [MonoidAlgebra.mapDomain_algebraMap]; exact (aM i).alg s

theorem isGoodWitness_add {i : Fin m} {s t : T} {o o' : MonoidAlgebra S 𝔓} (h : IsGoodWitness a aM j w pr i s o) (h' : IsGoodWitness a aM j w pr i t o') :
    IsGoodWitness a aM j w pr i (s + t) (o + o') := by
  refine ⟨good_congr (by rw [← neg_sub]; exact neg_mem (a.add s t)) (good_add h.1 h'.1), ?_⟩
  have := add_mem (add_mem ((aM i).add s t) h.2) h'.2
  rw [MonoidAlgebra.mapDomain_add]
  convert this using 1; abel

theorem isGoodWitness_mul {i : Fin m} {s t : T} {o o' : MonoidAlgebra S 𝔓} (hall : ∀ i', ∃ o'', Good j K w i' (a.op t) o'')
    (h : IsGoodWitness a aM j w pr i s o) (h' : IsGoodWitness a aM j w pr i t o') : IsGoodWitness a aM j w pr i (s * t) (o * o') := by
  refine ⟨good_congr (by rw [← neg_sub]; exact neg_mem (a.mul s t)) (good_mul (a.mem t) hall h.1 h'.1), ?_⟩
  have := add_mem (add_mem ((aM i).mul s t) ((aM i).mem t _ h.2))
    (Ideal.mul_mem_left _ (MonoidAlgebra.mapDomain pr o) h'.2)
  rw [MonoidAlgebra.mapDomain_mul]
  convert this using 1; noncomm_ring

theorem exists_isGoodWitness {G : Set T} (hG : Algebra.adjoin S G = ⊤)
    (hgen : ∀ i, ∀ t ∈ G, ∃ o : MonoidAlgebra S 𝔓, Upto j K w i (a.op t) o ∧
      (aM i).op t - MonoidAlgebra.mapDomain pr o ∈ (Level.triv S (KM i)).ideal) :
    ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o := by
  intro t
  have ht : t ∈ Algebra.adjoin S G := by rw [hG]; trivial
  induction ht using Algebra.adjoin_induction with
  | mem x hx => intro i; obtain ⟨o, h1, h2⟩ := hgen i x hx; exact ⟨o, good_of_upto h1, h2⟩
  | algebraMap s => intro i; exact ⟨_, okW_algebraMap a aM i s⟩
  | add x y _ _ hx hy => intro i; obtain ⟨o, ho⟩ := hx i; obtain ⟨o', ho'⟩ := hy i; exact ⟨_, isGoodWitness_add a aM ho ho'⟩
  | mul x y _ _ hx hy =>
    intro i; obtain ⟨o, ho⟩ := hx i; obtain ⟨o', ho'⟩ := hy i
    exact ⟨_, isGoodWitness_mul a aM (fun i' => (hy i').imp fun _ h => h.1) ho ho'⟩
end B

section C
variable {S T 𝔊 𝔓 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝔊] [Group 𝔓] [Group 𝔐]
  {j : 𝔓 →* 𝔊} {K : Subgroup 𝔊} {a : (Level.triv S K).Act T} {m : ℕ} {w : Fin m → 𝔊} {pr : 𝔓 →* 𝔐}
  {KM : Fin m → Subgroup 𝔐} {aM : ∀ i, (Level.triv S (KM i)).Act T}

def opCell (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o) (i : Fin m) (t : T) : MonoidAlgebra S 𝔓 := (hok t i).choose

theorem okW_opCell (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o) (i : Fin m) (t : T) : IsGoodWitness a aM j w pr i t (opCell hok i t) :=
  (hok t i).choose_spec

theorem van_from (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o) {c : ℕ} {N : Type} [AddCommGroup N] [Module S N] {f : 𝔊 → N}
    (hf : f ∈ (Level.triv S K).sub N) (hv : ∀ i : Fin m, c ≤ i.val → VanishesOnCell j w f i) (t : T) :
    ∀ i : Fin m, c ≤ i.val → VanishesOnCell j w (transl N (a.op t) f) i := fun i hi =>
  van_step (okW_opCell hok i t).1 hf (fun i' hi' => hv i' (by have := Fin.lt_def.1 hi'; omega)) (hv i hi)

theorem vanC_transl_ext0_of_lt (hc : Cells j K w) (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o) {i : Fin m} {N : Type} [AddCommGroup N]
    [Module S N] {φ : 𝔓 → N} (hφ : φ ∈ (Level.triv S (cellLevel₂ j K (w i))).sub N) (t : T) :
    ∀ i', i < i' → VanishesOnCell j w (transl N (a.op t) (extendByZeroFromCell j K w i φ)) i' := fun i' hi' =>
  van_from hok (c := i.val + 1) (extendByZeroFromCell_mem_sub hφ) (fun i'' h'' => vanishesOnCell_extendByZeroFromCell hc (by intro e; subst e; omega) φ) t i'
    (Fin.lt_def.1 hi')

def cellAction₂ (hc : Cells j K w) (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o) (i : Fin m) :
    (Level.triv S (cellLevel₂ j K (w i))).Act T where
  op := opCell hok i
  mem t := by
    intro x hx
    refine mem_ideal_of _ _ fun φ hφ => ?_
    rw [transl_mul, transl_eq_transl_extendByZeroFromCell hc (okW_opCell hok i t).1 hφ]
    exact congrFun ((Level.triv S _).mem_sub.1
      (restrictToCell_mem_sub i ((Level.triv S K).transl_mem (a.mem t) (extendByZeroFromCell_mem_sub hφ))) x hx) 1
  add s t := by
    refine mem_ideal_of _ _ fun φ hφ => ?_
    have hz := congrFun ((Level.triv S K).mem_sub.1 (extendByZeroFromCell_mem_sub hφ) _ (a.add s t)) (j 1 * w i)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply,
      Pi.zero_apply] at hz ⊢
    rw [transl_eq_transl_extendByZeroFromCell hc (okW_opCell hok i (s + t)).1 hφ, transl_eq_transl_extendByZeroFromCell hc (okW_opCell hok i s).1 hφ,
      transl_eq_transl_extendByZeroFromCell hc (okW_opCell hok i t).1 hφ]
    exact hz
  mul s t := by
    refine mem_ideal_of _ _ fun φ hφ => ?_
    have hz := congrFun ((Level.triv S K).mem_sub.1 (extendByZeroFromCell_mem_sub hφ) _ (a.mul s t)) (j 1 * w i)
    simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply, transl_mul] at hz ⊢
    rw [transl_eq_transl_extendByZeroFromCell hc (okW_opCell hok i (s * t)).1 hφ, transl_eq_transl_extendByZeroFromCell hc (okW_opCell hok i t).1 hφ,
      ← (okW_opCell hok i s).1 S _ ((Level.triv S K).transl_mem (a.mem t) (extendByZeroFromCell_mem_sub hφ)) (vanC_transl_ext0_of_lt hc hok hφ t) 1]
    exact hz
  alg s := by
    refine mem_ideal_of _ _ fun φ hφ => ?_
    have hz := congrFun ((Level.triv S K).mem_sub.1 (extendByZeroFromCell_mem_sub hφ) _ (a.alg s)) (j 1 * w i)
    simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply, transl_alg, Pi.smul_apply] at hz ⊢
    rw [transl_eq_transl_extendByZeroFromCell hc (okW_opCell hok i (algebraMap S T s)).1 hφ]
    rw [extendByZeroFromCell_apply_cell hφ] at hz
    exact hz

theorem cellAction_op (hc : Cells j K w) (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o) (i : Fin m) :
    (cellAction₂ hc hok i).op = opCell hok i := rfl
end C
end IwahoriCellFiltration
end UnitaryCusps.Face
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level transl)
open AutomorphicCohomology (coefficientModule)
open WeightedShifting (Kills)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriCellFiltration
open Classical
section D
variable {S T 𝔊 𝔓 𝔐 ΓP N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝔊] [Group 𝔓] [Group 𝔐] [Group ΓP]
  [AddCommGroup N] [Module S N]
  {j : 𝔓 →* 𝔊} {K : Subgroup 𝔊} {a : (Level.triv S K).Act T} {m : ℕ} {w : Fin m → 𝔊} {pr : 𝔓 →* 𝔐}
  {KM : Fin m → Subgroup 𝔐} {aM : ∀ i, (Level.triv S (KM i)).Act T} (ιP : ΓP →* 𝔓)
  (hc : Cells j K w) (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o)

variable (N) in
def filt (c : ℕ) : Submodule T (ArithmeticGroupCohomology.Fn a N) where
  carrier := {f | ∀ i : Fin m, c ≤ i.val → VanishesOnCell j w f.val i}
  add_mem' {f g} hf hg i hi h := by
    show f.val _ + g.val _ = 0; rw [hf i hi h, hg i hi h, add_zero]
  zero_mem' i hi h := rfl
  smul_mem' t f hf i hi h := van_from hok f.2 hf t i hi h

theorem filt_mono {c : ℕ} : filt N hok c ≤ filt N hok (c + 1) := fun f hf i hi => hf i (by omega)

theorem filt_stab (c : ℕ) (γ : ΓP) (f : ArithmeticGroupCohomology.Fn a N) (hf : f ∈ filt N hok c) :
    (coefficientModule a (1 : Representation S ΓP N) (j.comp ιP)).ρ γ f ∈ filt N hok c := by
  intro i hi h
  show (1 : Representation S ΓP N) γ (f.val ((j (ιP γ))⁻¹ * (j h * w i))) = 0
  rw [← map_inv, ← mul_assoc, ← map_mul, hf i hi]
  exact map_zero _

def cellFiltrationRepresentation (c : ℕ) : Representation T ΓP (filt N hok c) where
  toFun γ := ((coefficientModule a (1 : Representation S ΓP N) (j.comp ιP)).ρ γ).restrict (filt_stab ιP hok c γ)
  map_one' := LinearMap.ext fun f => Subtype.ext (by
    show (coefficientModule a (1 : Representation S ΓP N) (j.comp ιP)).ρ 1 f.1 = f.1
    rw [map_one]; rfl)
  map_mul' x y := LinearMap.ext fun f => Subtype.ext (by
    show (coefficientModule a (1 : Representation S ΓP N) (j.comp ιP)).ρ (x * y) f.1 =
      (coefficientModule a (1 : Representation S ΓP N) (j.comp ιP)).ρ x ((coefficientModule a (1 : Representation S ΓP N) (j.comp ιP)).ρ y f.1)
    rw [map_mul]; rfl)

variable (N) in
abbrev cellFiltrationRep (c : ℕ) : Rep T ΓP := Rep.of (cellFiltrationRepresentation ιP hok (N := N) c)

def cellFiltrationInclusion (c : ℕ) : cellFiltrationRep N ιP hok c ⟶ cellFiltrationRep N ιP hok (c + 1) :=
  Rep.ofHom { toLinearMap := Submodule.inclusion (filt_mono hok), isIntertwining' := fun γ => LinearMap.ext fun f => rfl }

def cellRestrictionLinear (i : Fin m) : filt N hok (i.val + 1) →ₗ[T] ArithmeticGroupCohomology.Fn (cellAction₂ hc hok i) N where
  toFun f := ⟨fun h => f.1.val (j h * w i), restrictToCell_mem_sub i f.1.2⟩
  map_add' f g := rfl
  map_smul' t f := ArithmeticGroupCohomology.Fn.ext (a := cellAction₂ hc hok i) fun h => by
    show transl N (a.op t) f.1.val (j h * w i) = transl N (opCell hok i t) (fun h' => f.1.val (j h' * w i)) h
    exact (okW_opCell hok i t).1 N f.1.val f.1.2 (fun i' hi' => f.2 i' (Fin.lt_def.1 hi')) h

theorem cellRestrictionLinear_intertwines (i : Fin m) (γ : ΓP) (f : filt N hok (i.val + 1)) :
    cellRestrictionLinear hc hok i (cellFiltrationRepresentation ιP hok (i.val + 1) γ f) =
      (coefficientModule (cellAction₂ hc hok i) (1 : Representation S ΓP N) ιP).ρ γ (cellRestrictionLinear hc hok i f) := by
  refine ArithmeticGroupCohomology.Fn.ext (a := cellAction₂ hc hok i) fun h => ?_
  show (1 : Representation S ΓP N) γ (f.1.val ((j (ιP γ))⁻¹ * (j h * w i))) =
    (1 : Representation S ΓP N) γ (f.1.val (j ((ιP γ)⁻¹ * h) * w i))
  rw [map_mul, map_inv, mul_assoc]

def cellRestrictionHom (i : Fin m) : cellFiltrationRep N ιP hok (i.val + 1) ⟶ coefficientModule (cellAction₂ hc hok i) (1 : Representation S ΓP N) ιP :=
  Rep.ofHom { toLinearMap := cellRestrictionLinear hc hok i,
              isIntertwining' := fun γ => LinearMap.ext fun f => cellRestrictionLinear_intertwines ιP hc hok i γ f }
end D

section E
variable {S T 𝔊 𝔓 𝔐 ΓP N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝔊] [Group 𝔓] [Group 𝔐] [Group ΓP]
  [AddCommGroup N] [Module S N]
  {j : 𝔓 →* 𝔊} {K : Subgroup 𝔊} {a : (Level.triv S K).Act T} {m : ℕ} {w : Fin m → 𝔊} {pr : 𝔓 →* 𝔐}
  {KM : Fin m → Subgroup 𝔐} {aM : ∀ i, (Level.triv S (KM i)).Act T} (ιP : ΓP →* 𝔓)
  (hc : Cells j K w) (hok : ∀ t i, ∃ o, IsGoodWitness a aM j w pr i t o)

theorem cellFiltrationInclusion_comp_cellRestrictionHom (i : Fin m) : cellFiltrationInclusion ιP hok (N := N) i.val ≫ cellRestrictionHom ιP hc hok i = 0 := by
  ext f
  exact ArithmeticGroupCohomology.Fn.ext (a := cellAction₂ hc hok i) fun h => f.2 i le_rfl h

theorem cellFiltration_shortExact (i : Fin m) : (ShortComplex.mk _ _ (cellFiltrationInclusion_comp_cellRestrictionHom ιP hc hok (N := N) i)).ShortExact := by
  refine AutomorphicCohomology.FunctionModuleExactness.shortExact_of _ (fun f f' h => Subtype.ext (by have := congrArg Subtype.val h; exact this)) (fun y hy => ?_) (fun φ => ?_)
  · refine ⟨⟨y.1, fun i' hi' => ?_⟩, rfl⟩
    by_cases e : i'.val = i.val
    · have e' : i' = i := Fin.ext e
      subst e'
      intro h
      exact congrArg (fun E : ArithmeticGroupCohomology.Fn (cellAction₂ hc hok i') N => E.val h) hy
    · exact y.2 i' (by omega)
  · refine ⟨⟨⟨extendByZeroFromCell j K w i φ.1, extendByZeroFromCell_mem_sub φ.2⟩, fun i' hi' => vanishesOnCell_extendByZeroFromCell hc (by intro e; subst e; omega) φ.1⟩, ?_⟩
    exact ArithmeticGroupCohomology.Fn.ext (a := cellAction₂ hc hok i) fun h => extendByZeroFromCell_apply_cell φ.2 h

include hc in
theorem kill_zero (n : ℕ) : Kills (⊤ : Ideal T) (groupCohomology (cellFiltrationRep N ιP hok 0) n) := by
  refine NonPolarizableAndCovers.J.ShortExactAnnihilation.kill_sub _ (fun v v' => ?_) n
  have key : ∀ f : filt N hok 0, f = 0 := fun f => Subtype.ext (ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
    obtain ⟨i, h, hk⟩ := hc.cov g
    exact van_at f.1.2 (f.2 i (Nat.zero_le _)) hk)
  exact (key v).trans (key v').symm

theorem kill_filt (B : Ideal T) (n : ℕ)
    (hB : ∀ i : Fin m, Kills B (groupCohomology (coefficientModule (cellAction₂ hc hok i) (1 : Representation S ΓP N) ιP) n)) :
    ∀ c, c ≤ m → Kills (B ^ c) (groupCohomology (cellFiltrationRep N ιP hok c) n) := by
  intro c
  induction c with
  | zero => intro _; rw [pow_zero, Ideal.one_eq_top]; exact kill_zero ιP hc hok n
  | succ c ih =>
    intro hcm
    have := NonPolarizableAndCovers.J.ShortExactAnnihilation.kills_mul_of_shortExact (cellFiltration_shortExact ιP hc hok (N := N) ⟨c, by omega⟩) n (B ^ c) B (ih (by omega)) (hB _)
    rw [pow_succ]; exact this

def toTopCellFiltration : coefficientModule a (1 : Representation S ΓP N) (j.comp ιP) ⟶ cellFiltrationRep N ιP hok m :=
  Rep.ofHom { toLinearMap := LinearMap.codRestrict (filt N hok m) LinearMap.id (fun f i hi => absurd i.2 (by omega)),
              isIntertwining' := fun γ => LinearMap.ext fun f => rfl }

theorem kill_top (B : Ideal T) (n : ℕ)
    (hB : ∀ i : Fin m, Kills B (groupCohomology (coefficientModule (cellAction₂ hc hok i) (1 : Representation S ΓP N) ιP) n)) :
    Kills (B ^ m) (groupCohomology (coefficientModule a (1 : Representation S ΓP N) (j.comp ιP)) n) := by
  have : IsIso (toTopCellFiltration ιP hok (N := N)) := WeightedShifting.AnnihilationUnderIso.isIso_rep _
    ⟨fun f f' h => congrArg Subtype.val h, fun g => ⟨g.1, rfl⟩⟩
  exact WeightedShifting.AnnihilationUnderIso.kills_of_iso ((groupCohomology.functor T ΓP n).map (toTopCellFiltration ιP hok (N := N))) _
    (kill_filt ιP hc hok B n hB m le_rfl)
end E
end IwahoriCellFiltration
end UnitaryCusps.Face
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open WeightedShifting (Kills Via ParabolicLeviDatum)
noncomputable section
namespace UnitaryCusps.Face
namespace IwahoriCellFiltration
theorem mapDomain_monoidHom_id {S 𝔓 : Type} [CommRing S] [Group 𝔓] (x : MonoidAlgebra S 𝔓) :
    MonoidAlgebra.mapDomain (MonoidHom.id 𝔓) x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, hx, hy]
  | single h c => rw [MonoidAlgebra.mapDomain_single]; rfl

theorem kill_piece {S T Λ ΓP ΓM 𝔓 𝔐 N : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ] [Group ΓP]
    [Group ΓM] [Group 𝔓] [Group 𝔐] [AddCommGroup N] [Module S N] (π : ΓP →* ΓM) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐)
    (pr : 𝔓 →* 𝔐) (L : Subgroup 𝔓) (a' : (Level.triv S L).Act T) (K' : Subgroup 𝔐) (aM : (Level.triv S K').Act T)
    (p k R : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S) (I : Ideal T) (n : ℕ) (hp : p.Prime) (hpk : (p : Λ) ^ k = 0)
    (hφ : Via φ N) (hK' : L.map pr = K')
    (hoM : ∀ t, aM.op t - MonoidAlgebra.mapDomain pr (a'.op t) ∈ (Level.triv S K').ideal)
    (hy : ∀ g h, y (g * h) = y g + y h) (hPar : ParabolicLeviDatum ιP ιM π pr L p y)
    (hkill : ∀ q ≤ n, Kills I (coefficientCohomology aM (1 : Representation S ΓM N) ιM q)) :
    Kills (I ^ (n + 1)) (coefficientCohomology a' (1 : Representation S ΓP N) ιP n) := by
  have hK2 : (L.comap (MonoidHom.id 𝔓)).map pr = K' := by rw [Subgroup.comap_id]; exact hK'
  subst hK2
  have h := WeightedShifting.faceKill_proved S T Λ ΓP ΓM 𝔓 𝔓 𝔐 N π ιP ιM (MonoidHom.id 𝔓) pr L a' a'.op aM p k R y φ I n hp hpk hφ
    (fun _ _ h => h) (fun g => ⟨g, by simp⟩) (fun t => by rw [mapDomain_monoidHom_id, sub_self]; exact zero_mem _) hoM hy
    (by rw [Subgroup.comap_id]; exact hPar) hkill
  rwa [MonoidHom.id_comp] at h
end IwahoriCellFiltration

theorem faceKillF : FaceKillF := by
  intro S T Λ ΓP ΓM 𝔊 𝔓 𝔐 N _ _ _ _ _ _ _ _ _ _ _ π ιP ιM j pr K a m w G KM aM p k R y φ I n hp hpk hφ hj hc hG hKM hgen
    hy hPar hkill
  have hok := IwahoriCellFiltration.exists_isGoodWitness a aM hG hgen
  have hB : ∀ i : Fin m, Kills (I ^ (n + 1))
      (groupCohomology (coefficientModule (IwahoriCellFiltration.cellAction₂ hc hok i) (1 : Representation S ΓP N) ιP) n) := fun i =>
    IwahoriCellFiltration.kill_piece π ιP ιM pr _ (IwahoriCellFiltration.cellAction₂ hc hok i) (KM i) (aM i) p k R y φ I n hp hpk hφ (hKM i)
      (fun t => (IwahoriCellFiltration.okW_opCell hok i t).2) hy (hPar i) (hkill i)
  have h := IwahoriCellFiltration.kill_top ιP hc hok (I ^ (n + 1)) n hB
  rwa [← pow_mul] at h
end UnitaryCusps.Face
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace LeviBlockHecke
section gen
variable {R : Type} [CommRing R] {N : ℕ}
def mask (P : Fin N → Fin N → Prop) (X : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  fun r s => if P r s then X r s else 0
def blk (k : ℕ) (r s : Fin N) : Prop := r.val < k ∧ k ≤ s.val
theorem mask_apply (P : Fin N → Fin N → Prop) (X : Matrix (Fin N) (Fin N) R) (r s : Fin N) :
    mask P X r s = if P r s then X r s else 0 := rfl
theorem mask_add (P : Fin N → Fin N → Prop) (X Y : Matrix (Fin N) (Fin N) R) :
    mask P (X + Y) = mask P X + mask P Y := by
  funext r s
  simp only [mask, Matrix.add_apply]
  split_ifs <;> simp
theorem mask_mul (k : ℕ) (X Y : Matrix (Fin N) (Fin N) R) : mask (blk k) X * mask (blk k) Y = 0 := by
  funext r s
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  simp only [mask]
  by_cases h1 : blk k r z
  · by_cases h2 : blk k z s
    · exact absurd h2.1 (by unfold blk at h1; omega)
    · rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]
def uM (k : ℕ) (X : Matrix (Fin N) (Fin N) R) : GL (Fin N) R :=
  ⟨1 + mask (blk k) X, 1 - mask (blk k) X,
    by rw [add_mul, one_mul, mul_sub, mul_one, mask_mul, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, mask_mul, add_zero, add_sub_cancel_right]⟩
theorem maskedUnipotent_val (k : ℕ) (X : Matrix (Fin N) (Fin N) R) : (uM k X).val = 1 + mask (blk k) X := rfl
theorem uM_inv_val_eq_one_sub_mask (k : ℕ) (X : Matrix (Fin N) (Fin N) R) : ((uM k X)⁻¹).val = 1 - mask (blk k) X := rfl
theorem maskedUnipotent_mul (k : ℕ) (X Y : Matrix (Fin N) (Fin N) R) : uM k X * uM k Y = uM k (X + Y) := by
  refine Units.ext ?_
  show (1 + mask (blk k) X) * (1 + mask (blk k) Y) = 1 + mask (blk k) (X + Y)
  rw [mask_add, add_mul, one_mul, mul_add, mul_one, mask_mul]
  abel
def fill (ρ : Finset R) (P : Fin N → Fin N → Prop) : Finset (Matrix (Fin N) (Fin N) R) :=
  Fintype.piFinset fun r => Fintype.piFinset fun s => if P r s then ρ else {0}
theorem mem_fill {ρ : Finset R} {P : Fin N → Fin N → Prop} {X : Matrix (Fin N) (Fin N) R} :
    X ∈ fill ρ P ↔ ∀ r s, (P r s → X r s ∈ ρ) ∧ (¬ P r s → X r s = 0) := by
  have e : X ∈ fill ρ P ↔ ∀ r, ∀ s, X r s ∈ (if P r s then ρ else {0}) := by
    unfold fill; exact Fintype.mem_piFinset.trans (forall_congr' fun r => Fintype.mem_piFinset)
  rw [e]
  refine forall_congr' fun r => forall_congr' fun s => ?_
  split_ifs with h <;> simp [h]
theorem mask_fill {ρ : Finset R} {P : Fin N → Fin N → Prop} {X : Matrix (Fin N) (Fin N) R} (h : X ∈ fill ρ P) :
    mask P X = X := by
  funext r s
  simp only [mask]
  split_ifs with hp
  · rfl
  · exact ((mem_fill.1 h r s).2 hp).symm
theorem sum_split {M : Type} [AddCommMonoid M] (ρ : Finset R) (P P₁ P₂ : Fin N → Fin N → Prop)
    (h : ∀ r s, P r s ↔ P₁ r s ∨ P₂ r s) (hd : ∀ r s, P₁ r s → ¬ P₂ r s) (f : Matrix (Fin N) (Fin N) R → M) :
    ∑ X ∈ fill ρ P, f X = ∑ X₁ ∈ fill ρ P₁, ∑ X₂ ∈ fill ρ P₂, f (X₁ + X₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun q => q.1 + q.2) (fun X => (mask P₁ X, mask P₂ X)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    rw [Finset.mem_product] at hq
    refine mem_fill.2 fun r s => ?_
    have a1 := mem_fill.1 hq.1 r s
    have a2 := mem_fill.1 hq.2 r s
    rw [Matrix.add_apply]
    by_cases p1 : P₁ r s
    · have p2 := hd r s p1
      rw [a2.2 p2, add_zero]
      exact ⟨fun _ => a1.1 p1, fun hn => absurd ((h r s).2 (Or.inl p1)) hn⟩
    · by_cases p2 : P₂ r s
      · rw [a1.2 p1, zero_add]
        exact ⟨fun _ => a2.1 p2, fun hn => absurd ((h r s).2 (Or.inr p2)) hn⟩
      · rw [a1.2 p1, a2.2 p2, add_zero]
        exact ⟨fun hp => absurd ((h r s).1 hp) (by tauto), fun _ => rfl⟩
  · intro X hX
    rw [Finset.mem_product]
    refine ⟨mem_fill.2 fun r s => ?_, mem_fill.2 fun r s => ?_⟩
    · dsimp only; rw [mask_apply]
      exact ⟨fun p => by rw [if_pos p]; exact (mem_fill.1 hX r s).1 ((h r s).2 (Or.inl p)), fun p => by rw [if_neg p]⟩
    · dsimp only; rw [mask_apply]
      exact ⟨fun p => by rw [if_pos p]; exact (mem_fill.1 hX r s).1 ((h r s).2 (Or.inr p)), fun p => by rw [if_neg p]⟩
  · intro q hq
    rw [Finset.mem_product] at hq
    refine Prod.ext ?_ ?_
    · funext r s
      show mask P₁ (q.1 + q.2) r s = q.1 r s
      rw [mask_apply, Matrix.add_apply]
      split_ifs with p1
      · rw [(mem_fill.1 hq.2 r s).2 (hd r s p1), add_zero]
      · exact ((mem_fill.1 hq.1 r s).2 p1).symm
    · funext r s
      show mask P₂ (q.1 + q.2) r s = q.2 r s
      rw [mask_apply, Matrix.add_apply]
      split_ifs with p2
      · rw [(mem_fill.1 hq.1 r s).2 (fun p1 => hd r s p1 p2), zero_add]
      · exact ((mem_fill.1 hq.2 r s).2 p2).symm
  · intro X hX
    funext r s
    show mask P₁ X r s + mask P₂ X r s = X r s
    rw [mask_apply, mask_apply]
    by_cases p1 : P₁ r s
    · rw [if_pos p1, if_neg (hd r s p1), add_zero]
    · by_cases p2 : P₂ r s
      · rw [if_neg p1, if_pos p2, zero_add]
      · rw [if_neg p1, if_neg p2, add_zero]
        exact ((mem_fill.1 hX r s).2 fun hp => by rcases (h r s).1 hp with q | q <;> contradiction).symm
theorem card_fill (ρ : Finset R) (P : Fin N → Fin N → Prop) :
    (fill ρ P).card = ρ.card ^ (Finset.univ.filter fun q : Fin N × Fin N => P q.1 q.2).card := by
  have e : (fill ρ P).card = (Fintype.piFinset fun r : Fin N => Fintype.piFinset fun s : Fin N =>
      if P r s then ρ else ({0} : Finset R)).card := rfl
  rw [e, Fintype.card_piFinset]
  simp_rw [Fintype.card_piFinset, apply_ite Finset.card, Finset.card_singleton]
  rw [← Finset.prod_product' (s := Finset.univ) (t := Finset.univ) (f := fun r s => if P r s then ρ.card else 1),
    Finset.univ_product_univ, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
theorem zero_fill {ρ : Finset R} (h0 : (0 : R) ∈ ρ) (P : Fin N → Fin N → Prop) : (0 : Matrix (Fin N) (Fin N) R) ∈ fill ρ P :=
  mem_fill.2 fun r s => ⟨fun _ => h0, fun _ => rfl⟩
end gen
end LeviBlockHecke
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace LeviBlockHecke
section shuf
variable {N a : ℕ} {A : Finset (Fin N)} {σ : Equiv.Perm (Fin N)}
theorem ltB {B : Finset (Fin N)} {r : Fin N} (hr : r ∈ B) (k : ℕ) :
    r.val < k ↔ (B.filter (· < r)).card < (B.filter fun x => x.val < k).card := by
  constructor
  · intro h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨r, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans (Fin.lt_def.1 hx.2) h⟩
    · exact Finset.mem_filter.2 ⟨hr, h⟩
    · simp
  · intro h
    by_contra h'
    have hs : (B.filter fun x => x.val < k) ⊆ B.filter (· < r) := fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, Fin.lt_def.2 (by omega)⟩
    exact absurd (Finset.card_le_card hs) (by omega)
theorem mono_iff (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y) {x y : Fin N} (h : x ∈ A ↔ y ∈ A) :
    σ x < σ y ↔ x < y := by
  refine ⟨fun e => ?_, fun e => hm x y e h⟩
  by_contra q
  rcases lt_or_eq_of_le (not_lt.1 q) with q | q
  · exact absurd (hm y x q h.symm) (not_lt.2 e.le)
  · rw [q] at e; exact lt_irrefl _ e
theorem cnt (r : Fin N) : (σ r).val = (Finset.univ.filter fun x => σ x < σ r).card := by
  rw [← Fin.card_Iio (σ r)]
  symm
  refine Finset.card_nbij' (fun x => σ x) (fun y => σ.symm y) ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro y hy; simpa using hy
  · intro x _; simp
  · intro y _; simp
theorem rankA (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y)
    {r : Fin N} (hr : r ∈ A) : (σ r).val = (A.filter (· < r)).card := by
  rw [cnt r, ← Finset.card_filter_add_card_filter_not (fun x => x ∈ A)]
  have e1 : ((Finset.univ.filter fun x => σ x < σ r).filter fun x => x ∈ A) = A.filter (· < r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h.2, (mono_iff hm (iff_of_true h.2 hr)).1 h.1⟩
    · intro h; exact ⟨(mono_iff hm (iff_of_true h.1 hr)).2 h.2, h.1⟩
  have e2 : ((Finset.univ.filter fun x => σ x < σ r).filter fun x => ¬ x ∈ A) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro h hx
    have := (hA r).1 hr
    have := (hA x).not.1 hx
    exact absurd (Fin.lt_def.1 h) (by omega)
  rw [e1, e2, Finset.card_empty, add_zero]
theorem rankC (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y)
    (hc : A.card = a) {r : Fin N} (hr : r ∉ A) : (σ r).val = a + (Aᶜ.filter (· < r)).card := by
  rw [cnt r, ← Finset.card_filter_add_card_filter_not (fun x => x ∈ A)]
  have e1 : ((Finset.univ.filter fun x => σ x < σ r).filter fun x => x ∈ A) = A := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hx
    have := (hA x).1 hx
    have := (hA r).not.1 hr
    exact Fin.lt_def.2 (by omega)
  have e2 : ((Finset.univ.filter fun x => σ x < σ r).filter fun x => ¬ x ∈ A) = Aᶜ.filter (· < r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · intro h; exact ⟨h.2, (mono_iff hm (iff_of_false h.2 hr)).1 h.1⟩
    · intro h; exact ⟨(mono_iff hm (iff_of_false h.1 hr)).2 h.2, h.1⟩
  rw [e1, e2, hc]
theorem cardLow {k : ℕ} (hk : k ≤ N) :
    (A.filter fun x => x.val < k).card + (Aᶜ.filter fun x => x.val < k).card = k := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun x : Fin N => x.val < k)
    (fun x => x ∈ A)
  rw [Fin.card_filter_val_lt, min_eq_right hk] at h
  have e1 : ((Finset.univ.filter fun x : Fin N => x.val < k).filter fun x => x ∈ A) = A.filter fun x => x.val < k := by
    ext x; simp [and_comm]
  have e2 : ((Finset.univ.filter fun x : Fin N => x.val < k).filter fun x => ¬ x ∈ A) = Aᶜ.filter fun x => x.val < k := by
    ext x; simp [and_comm]
  rw [e1, e2] at h
  exact h
theorem ltA (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y)
    {r : Fin N} (hr : r ∈ A) (k : ℕ) : r.val < k ↔ (σ r).val < (A.filter fun x => x.val < k).card := by
  rw [rankA hA hm hr]; exact ltB hr k
theorem ltC (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y)
    (hc : A.card = a) {r : Fin N} (hr : r ∉ A) {k : ℕ} (hk : k ≤ N) :
    r.val < k ↔ (σ r).val - a < k - (A.filter fun x => x.val < k).card := by
  rw [rankC hA hm hc hr, Nat.add_sub_cancel_left, ltB (Finset.mem_compl.2 hr) k]
  have := cardLow (A := A) hk
  constructor <;> intro h <;> omega
end shuf
section perm
variable {R : Type} [CommRing R] {N : ℕ} {w : GL (Fin N) R} {σ : Equiv.Perm (Fin N)}
theorem permMatrix_mul_apply₉ (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (M : Matrix (Fin N) (Fin N) R) (x y : Fin N) :
    (w.val * M) x y = M (σ.symm x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm x)]
  · rw [hw, if_pos (by simp), one_mul]
  · intro z _ hz
    rw [hw, if_neg (fun e => hz (by rw [e]; simp)), zero_mul]
  · simp
theorem inv_val_apply_of_permMatrix (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (x y : Fin N) :
    (w⁻¹).val x y = if y = σ x then 1 else 0 := by
  have e : (w⁻¹).val = Matrix.of fun x y => if y = σ x then (1 : R) else 0 := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    ext x y
    rw [permMatrix_mul_apply₉ hw, Matrix.of_apply, Matrix.one_apply]
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> simp_all
  rw [e, Matrix.of_apply]
theorem mul_inv_permMatrix_apply (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (M : Matrix (Fin N) (Fin N) R) (x y : Fin N) :
    (M * (w⁻¹).val) x y = M x (σ.symm y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm y)]
  · rw [inv_val_apply_of_permMatrix hw, if_pos (by simp), mul_one]
  · intro z _ hz
    rw [inv_val_apply_of_permMatrix hw, if_neg (fun e => hz (by rw [e]; simp)), mul_zero]
  · simp
theorem conj_val (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (g : GL (Fin N) R) (x y : Fin N) :
    (w * g * w⁻¹).val x y = g.val (σ.symm x) (σ.symm y) := by
  rw [Units.val_mul, mul_inv_permMatrix_apply hw, Units.val_mul, permMatrix_mul_apply₉ hw]
end perm
section tk
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
theorem uniformizerTorus_val_eq_diagonal (N k : ℕ) : (UnitaryTraceFormula.tk v N k).val = Matrix.diagonal fun i => if i.val < k then (SymplecticTransfer.unif v).val else 1 := by
  unfold UnitaryTraceFormula.tk SymplecticTransfer.tμ
  rw [SymplecticTransfer.diagonalGL_val]
  congr 1
  funext i
  split_ifs with h <;> simp [h]
theorem uM_mul_tk (N k : ℕ) (X : Matrix (Fin N) (Fin N) (Fv F v)) :
    uM k X * UnitaryTraceFormula.tk v N k = UnitaryTraceFormula.tk v N k * uM k (((SymplecticTransfer.unif v).val)⁻¹ • X) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, uniformizerTorus_val_eq_diagonal, maskedUnipotent_val, maskedUnipotent_val]
  ext r s
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.add_apply, mask_apply, mask_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have hu : (SymplecticTransfer.unif v).val ≠ 0 := (SymplecticTransfer.unif v).ne_zero
  by_cases h : blk k r s
  · have hrs : r ≠ s := fun e => by unfold blk at h; rw [e] at h; omega
    rw [if_pos h, if_pos h, if_neg hrs, if_pos h.1, if_neg (by unfold blk at h; omega)]
    rw [zero_add, zero_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  · rw [if_neg h, if_neg h]
    by_cases e : r = s
    · subst e; simp
    · simp [e]
end tk
end LeviBlockHecke
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (After Upto iwahoriDoubleCosetOperator)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace LeviBlockHecke
theorem supp_sum {S G ι : Type} [CommRing S] [Group G] (s : Finset ι) (f : ι → G) (P : G → Prop)
    (h : ∀ i ∈ s, P (f i)) : ∀ g ∈ (∑ i ∈ s, MonoidAlgebra.single (f i) (1 : S)).coeff.support, P g := by
  intro g hg
  rw [MonoidAlgebra.coeff_sum] at hg
  obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
  rw [MonoidAlgebra.coeff_single] at hgi
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hgi)]
  exact h i hi
theorem after_left {𝔊 𝔓 : Type} [Group 𝔊] [Group 𝔓] {j : 𝔓 →* 𝔊} {K : Subgroup 𝔊} {m : ℕ} {w : Fin m → 𝔊}
    {i : Fin m} {g : 𝔊} (h : 𝔓) (hg : After j K w i g) : After j K w i (j h * g) := by
  obtain ⟨i', hi, h', hk⟩ := hg
  refine ⟨i', hi, h * h', ?_⟩
  rw [map_mul, mul_assoc, mul_inv_rev, mul_inv_rev, mul_assoc, ← mul_assoc (j h)⁻¹, inv_mul_cancel, one_mul,
    ← mul_inv_rev]
  exact hk
theorem blockTriangular_of_lowerLeft_eq_zero₂ {R : Type} [CommRing R] {a b : ℕ} {M : Matrix (Fin (a + b)) (Fin (a + b)) R}
    (h : ∀ i j : Fin (a + b), a ≤ i.val → j.val < a → M i j = 0) : M.BlockTriangular (fun x => decide (a ≤ x.val)) := by
  intro i j h₀
  have h' : decide (a ≤ j.val) < decide (a ≤ i.val) := h₀
  have hi : a ≤ i.val := by
    by_contra q
    rw [decide_eq_false q] at h'
    exact absurd h' (by cases decide (a ≤ j.val) <;> decide)
  have hj : j.val < a := by
    by_contra q
    have q' : a ≤ j.val := by omega
    rw [decide_eq_true q'] at h'
    exact absurd h' (by cases decide (a ≤ i.val) <;> decide)
  exact h i j hi hj
section cell
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {a b : ℕ} (A : Finset (Fin (a + b)))
  {w : GL (Fin (a + b)) (Fv F v)} {σ : Equiv.Perm (Fin (a + b))}
def bTwo (k : ℕ) (r s : Fin (a + b)) : Prop := blk k r s ∧ r ∉ A ∧ s ∈ A
def bOne (k : ℕ) (r s : Fin (a + b)) : Prop := blk k r s ∧ ¬ (r ∉ A ∧ s ∈ A)
theorem conj_mem_parabolic_of_entries_eq_zero (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (hA : ∀ x, x ∈ A ↔ (σ x).val < a)
    (G : GL (Fin (a + b)) (Fv F v)) (hG : ∀ r s, r ∉ A → s ∈ A → G.val r s = 0)
    (hG' : ∀ r s, r ∉ A → s ∈ A → (G⁻¹).val r s = 0) : w * G * w⁻¹ ∈ AutomorphicCohomology.parJ (Fv F v) (a + b) a := by
  have key : ∀ H : GL (Fin (a + b)) (Fv F v), (∀ r s, r ∉ A → s ∈ A → H.val r s = 0) →
      (w * H * w⁻¹).val.BlockTriangular (fun x => decide (a ≤ x.val)) := fun H hH => blockTriangular_of_lowerLeft_eq_zero₂ fun i j hi hj => by
    rw [conj_val hw]
    refine hH _ _ (fun m => ?_) ((hA _).2 (by simpa using hj))
    have := (hA _).1 m
    simp at this
    omega
  refine ⟨key G hG, ?_⟩
  have e : (w * G * w⁻¹)⁻¹ = w * G⁻¹ * w⁻¹ := by group
  rw [e]
  exact key _ hG'
def conjMaskedUnipotentTorus (k : ℕ) (X : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v)) (w : GL (Fin (a + b)) (Fv F v)) :
    GL (Fin (a + b)) (Fv F v) :=
  w * (uM k (mask (bOne A k) X) * UnitaryTraceFormula.tk v (a + b) k) * w⁻¹
theorem conjMaskedUnipotentTorus_mem_parabolic (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (k : ℕ)
    (X : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v)) : conjMaskedUnipotentTorus v A k X w ∈ AutomorphicCohomology.parJ (Fv F v) (a + b) a := by
  have hz : ∀ r s, r ∉ A → s ∈ A → mask (blk k) (mask (bOne A k) X) r s = 0 := fun r s hr hs => by
    rw [mask_apply, mask_apply]
    split_ifs with h1 h2
    · exact absurd ⟨hr, hs⟩ h2.2
    · rfl
    · rfl
  have hne : ∀ r s, r ∉ A → s ∈ A → r ≠ s := fun r s hr hs e => hr (e ▸ hs)
  refine conj_mem_parabolic_of_entries_eq_zero v A hw hA _ (fun r s hr hs => ?_) (fun r s hr hs => ?_)
  · rw [Units.val_mul, uniformizerTorus_val_eq_diagonal, Matrix.mul_diagonal, maskedUnipotent_val, Matrix.add_apply, hz r s hr hs, Matrix.one_apply,
      if_neg (hne r s hr hs)]
    simp
  · rw [mul_inv_rev, Units.val_mul, uM_inv_val_eq_one_sub_mask]
    obtain ⟨d, hd⟩ : ∃ d, ((UnitaryTraceFormula.tk v (a + b) k)⁻¹).val = Matrix.diagonal d := ⟨_, rfl⟩
    rw [hd, Matrix.diagonal_mul, Matrix.sub_apply, hz r s hr hs, Matrix.one_apply, if_neg (hne r s hr hs)]
    simp
def pe (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (k : ℕ)
    (X : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v)) : AutomorphicCohomology.parJ (Fv F v) (a + b) a :=
  ⟨conjMaskedUnipotentTorus v A k X w, conjMaskedUnipotentTorus_mem_parabolic v A hw hA k X⟩
theorem maskedUnipotent_zero {R : Type} [CommRing R] {N : ℕ} (k : ℕ) : uM k (0 : Matrix (Fin N) (Fin N) R) = 1 := by
  refine Units.ext ?_
  rw [maskedUnipotent_val]
  have : mask (blk k) (0 : Matrix (Fin N) (Fin N) R) = 0 := by funext r s; simp [mask]
  rw [this, add_zero]; rfl
theorem mul_uM_add_mul_tk (hw : ∀ x y, w.val x y = if x = σ y then 1 else 0) (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (k : ℕ)
    (ρ : Finset (Fv F v)) {X₁ X₂ : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F v)} (h₁ : X₁ ∈ fill ρ (bOne A k)) :
    w * (uM k (X₁ + X₂) * UnitaryTraceFormula.tk v (a + b) k) =
      (pe v A hw hA k X₁).1 * (w * uM k (((SymplecticTransfer.unif v).val)⁻¹ • X₂)) := by
  show _ = conjMaskedUnipotentTorus v A k X₁ w * _
  rw [conjMaskedUnipotentTorus, mask_fill h₁, ← maskedUnipotent_mul]
  have e := uM_mul_tk v (a + b) k X₂
  calc w * (uM k X₁ * uM k X₂ * UnitaryTraceFormula.tk v (a + b) k)
      = w * uM k X₁ * (uM k X₂ * UnitaryTraceFormula.tk v (a + b) k) := by group
    _ = w * uM k X₁ * (UnitaryTraceFormula.tk v (a + b) k * uM k (((SymplecticTransfer.unif v).val)⁻¹ • X₂)) := by rw [e]
    _ = _ := by group
end cell
section up
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {a b : ℕ} (A : Finset (Fin (a + b)))
theorem uM_val_sub_one {R : Type} [CommRing R] {N : ℕ} (k : ℕ) (Y : Matrix (Fin N) (Fin N) R) :
    (uM k Y).val - 1 = mask (blk k) Y := by rw [maskedUnipotent_val, add_sub_cancel_left]
theorem memU {R : Type} [CommRing R] {N : ℕ} (ρ : Finset R) (k : ℕ) (u : GL (Fin N) R) :
    u ∈ (fill ρ (blk k)).image (uM k) ↔
      ∀ r s : Fin N, if r.val < k ∧ k ≤ s.val then u.val r s ∈ ρ else u.val r s = if r = s then 1 else 0 := by
  constructor
  · intro h r s
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 h
    rw [maskedUnipotent_val, Matrix.add_apply, mask_apply, Matrix.one_apply]
    by_cases hb : r.val < k ∧ k ≤ s.val
    · have hrs : r ≠ s := fun e => by rw [e] at hb; omega
      rw [if_pos hb, if_pos (show blk k r s from hb), if_neg hrs, zero_add]
      exact (mem_fill.1 hX r s).1 hb
    · rw [if_neg hb, if_neg (show ¬ blk k r s from hb), add_zero]
  · intro h
    refine Finset.mem_image.2 ⟨mask (blk k) u.val, mem_fill.2 fun r s => ⟨fun hb => ?_, fun hb => ?_⟩, ?_⟩
    · have := h r s
      rw [mask_apply, if_pos hb]
      rwa [if_pos (show r.val < k ∧ k ≤ s.val from hb)] at this
    · rw [mask_apply, if_neg hb]
    · refine Units.ext ?_
      rw [maskedUnipotent_val]
      ext r s
      rw [Matrix.add_apply, mask_apply, mask_apply, Matrix.one_apply]
      have := h r s
      by_cases hb : r.val < k ∧ k ≤ s.val
      · have hrs : r ≠ s := fun e => by rw [e] at hb; omega
        rw [if_pos (show blk k r s from hb), if_pos (show blk k r s from hb), if_neg hrs, zero_add]
      · rw [if_neg (show ¬ blk k r s from hb), add_zero]
        rw [if_neg hb] at this
        exact this.symm
theorem sum_image_maskedUnipotent {R M : Type} [CommRing R] [AddCommMonoid M] {N : ℕ} (ρ : Finset R) (k : ℕ) (f : GL (Fin N) R → M) :
    ∑ u ∈ (fill ρ (blk k)).image (uM k), f u = ∑ X ∈ fill ρ (blk k), f (uM k X) :=
  Finset.sum_image fun X hX Y hY e => by
    have := congrArg Units.val e
    rw [maskedUnipotent_val, maskedUnipotent_val] at this
    rw [← mask_fill hX, ← mask_fill hY]
    exact add_left_cancel this
theorem upto_cell {m : ℕ} (w : Fin m → GL (Fin (a + b)) (Fv F v)) (i : Fin m) {σ : Equiv.Perm (Fin (a + b))}
    (hw : ∀ x y, (w i).val x y = if x = σ y then 1 else 0) (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (k : ℕ)
    (hAf : ∀ (u : GL (Fin (a + b)) (Fv F v)),
      (∀ r s, (u.val - 1) r s ≠ 0 → r.val < k ∧ k ≤ s.val ∧ r ∉ A ∧ s ∈ A) →
      (∀ r s, ‖(SymplecticTransfer.unif v : Fv F v) * (u.val - 1) r s‖ ≤ 1) → (∃ r s, 1 < ‖(u.val - 1) r s‖) →
      After (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w i (w i * u))
    (ρ : Finset (Fv F v)) (hρ : ∀ y ∈ ρ, ‖y‖ ≤ 1) (hρ0 : (0 : Fv F v) ∈ ρ) (hρ1 : ∀ y ∈ ρ, y ≠ 0 → ‖y‖ = 1)
    (S : Type) [CommRing S]
    (hU : iwahoriDoubleCosetOperator v S (a + b) k - ∑ u ∈ (fill ρ (blk k)).image (uM k),
      MonoidAlgebra.single (u * UnitaryTraceFormula.tk v (a + b) k) (1 : S) ∈ (Level.triv S (AutomorphicRepresentationsGL.Iw v (a + b))).ideal) :
    Upto (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype (AutomorphicRepresentationsGL.Iw v (a + b)) w i (iwahoriDoubleCosetOperator v S (a + b) k)
      (∑ X ∈ fill ρ (bOne A k), MonoidAlgebra.single (pe v A hw hA k X) (1 : S)) := by
  have hu : (SymplecticTransfer.unif v).val ≠ 0 := (SymplecticTransfer.unif v).ne_zero
  have hsplit : ∀ r s, blk k r s ↔ bOne A k r s ∨ bTwo A k r s := fun r s => by unfold bOne bTwo; tauto
  have hdisj : ∀ r s, bOne A k r s → ¬ bTwo A k r s := fun r s => by unfold bOne bTwo; tauto
  let rr : MonoidAlgebra S (GL (Fin (a + b)) (Fv F v)) := ∑ q ∈ fill ρ (bOne A k) ×ˢ (fill ρ (bTwo A k)).erase 0,
    MonoidAlgebra.single (w i * (uM k (q.1 + q.2) * UnitaryTraceFormula.tk v (a + b) k)) 1
  refine ⟨rr, ?_, ?_⟩
  · refine supp_sum _ _ _ fun q hq => ?_
    rw [Finset.mem_product, Finset.mem_erase] at hq
    have h2 := hq.2.2
    rw [mul_uM_add_mul_tk v A hw hA k ρ hq.1]
    have f1 : ∀ r s, ((uM k (((SymplecticTransfer.unif v).val)⁻¹ • q.2)).val - 1) r s ≠ 0 → r.val < k ∧ k ≤ s.val ∧ r ∉ A ∧ s ∈ A := by
      intro r s hne
      rw [uM_val_sub_one, mask_apply] at hne
      split_ifs at hne with hb
      · rw [Matrix.smul_apply, smul_eq_mul] at hne
        by_cases h22 : bTwo A k r s
        · exact ⟨h22.1.1, h22.1.2, h22.2.1, h22.2.2⟩
        · rw [(mem_fill.1 h2 r s).2 h22, mul_zero] at hne
          exact absurd rfl hne
      · exact absurd rfl hne
    have f2 : ∀ r s, ‖(SymplecticTransfer.unif v : Fv F v) * ((uM k (((SymplecticTransfer.unif v).val)⁻¹ • q.2)).val - 1) r s‖ ≤ 1 := by
      intro r s
      rw [uM_val_sub_one, mask_apply]
      split_ifs
      · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
        by_cases h22 : bTwo A k r s
        · exact hρ _ ((mem_fill.1 h2 r s).1 h22)
        · rw [(mem_fill.1 h2 r s).2 h22, norm_zero]; exact zero_le_one
      · rw [mul_zero, norm_zero]; exact zero_le_one
    have f3 : ∃ r s, 1 < ‖((uM k (((SymplecticTransfer.unif v).val)⁻¹ • q.2)).val - 1) r s‖ := by
      obtain ⟨r, s, hrs⟩ : ∃ r s, q.2 r s ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hq.2.1 (funext fun r => funext fun s => hc r s)
      have hb2 : bTwo A k r s := by
        by_contra hn
        exact hrs ((mem_fill.1 h2 r s).2 hn)
      refine ⟨r, s, ?_⟩
      rw [uM_val_sub_one, mask_apply, if_pos hb2.1, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, SymplecticTransfer.norm_unif,
        inv_inv, hρ1 _ ((mem_fill.1 h2 r s).1 hb2) hrs, mul_one]
      exact SymplecticTransfer.one_lt_residueCard₇ v
    exact after_left (j := (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype) (pe v A hw hA k q.1) (hAf _ f1 f2 f3)
  · have e : MonoidAlgebra.single (w i) 1 * ∑ u ∈ (fill ρ (blk k)).image (uM k),
        MonoidAlgebra.single (u * UnitaryTraceFormula.tk v (a + b) k) (1 : S) =
        MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype
          (∑ X ∈ fill ρ (bOne A k), MonoidAlgebra.single (pe v A hw hA k X) (1 : S)) * MonoidAlgebra.single (w i) 1 + rr := by
      simp only [rr]
      rw [sum_image_maskedUnipotent, sum_split ρ (blk k) (bOne A k) (bTwo A k) hsplit hdisj, Finset.mul_sum, WeightedShifting.LocalCosetSum.mapSumS,
        Finset.sum_mul, Finset.sum_product, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X₁ h₁ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (zero_fill hρ0 _)]
      congr 1
      · rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, add_zero]
        congr 1
        have e0 := mul_uM_add_mul_tk v A hw hA k ρ h₁ (X₂ := 0)
        rw [smul_zero, maskedUnipotent_zero, mul_one, add_zero] at e0
        exact e0
      · refine Finset.sum_congr rfl fun X₂ _ => ?_
        rw [MonoidAlgebra.single_mul_single, one_mul]
    have e2 : MonoidAlgebra.single (w i) (1 : S) * iwahoriDoubleCosetOperator v S (a + b) k - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F v) (a + b) a).subtype
          (∑ X ∈ fill ρ (bOne A k), MonoidAlgebra.single (pe v A hw hA k X) (1 : S)) * MonoidAlgebra.single (w i) 1 - rr =
        MonoidAlgebra.single (w i) 1 * (iwahoriDoubleCosetOperator v S (a + b) k - ∑ u ∈ (fill ρ (blk k)).image (uM k),
          MonoidAlgebra.single (u * UnitaryTraceFormula.tk v (a + b) k) (1 : S)) := by
      rw [mul_sub, e]; abel
    rw [e2]
    exact Ideal.mul_mem_left _ _ hU
end up
end LeviBlockHecke
end UnitaryCusps
end
end
section
open scoped Matrix Classical
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
namespace LeviBlockHecke
section blocks
variable {R : Type} [CommRing R] {a b : ℕ} (A : Finset (Fin (a + b))) {σ : Equiv.Perm (Fin (a + b))}
def isBlockPairSameSide (k : ℕ) (r s : Fin (a + b)) : Prop := blk k r s ∧ ((r ∈ A ∧ s ∈ A) ∨ (r ∉ A ∧ s ∉ A))
def isBlockPairMixed (k : ℕ) (r s : Fin (a + b)) : Prop := blk k r s ∧ r ∈ A ∧ s ∉ A
def yOne (σ : Equiv.Perm (Fin (a + b))) (X : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin a) (Fin a) R :=
  fun i j => X (σ.symm (Fin.castAdd b i)) (σ.symm (Fin.castAdd b j))
def yTwo (σ : Equiv.Perm (Fin (a + b))) (X : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin b) (Fin b) R :=
  fun i j => X (σ.symm (Fin.natAdd a i)) (σ.symm (Fin.natAdd a j))
def eBack (σ : Equiv.Perm (Fin (a + b))) (Z₁ : Matrix (Fin a) (Fin a) R) (Z₂ : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  fun r s => Matrix.fromBlocks Z₁ 0 0 Z₂ (finSumFinEquiv.symm (σ r)) (finSumFinEquiv.symm (σ s))
theorem blk_iff {N N' k k' : ℕ} {r s : Fin N} {i j : Fin N'} (h1 : r.val < k ↔ i.val < k') (h2 : s.val < k ↔ j.val < k') :
    blk k r s ↔ blk k' i j := by
  unfold blk; rw [h1, ← not_lt, h2, not_lt]
theorem mem_and_lt_iff_of_eq_castAdd (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y) (k : ℕ)
    {r : Fin (a + b)} {i : Fin a} (h : σ r = Fin.castAdd b i) :
    r ∈ A ∧ (r.val < k ↔ i.val < (A.filter fun x => x.val < k).card) := by
  have hr : r ∈ A := (hA r).2 (by rw [h]; simp)
  refine ⟨hr, ?_⟩
  rw [ltA hA hm hr k, h]
  simp
theorem not_mem_and_lt_iff_of_eq_natAdd (hA : ∀ x, x ∈ A ↔ (σ x).val < a) (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y)
    (hc : A.card = a) {k : ℕ} (hk : k ≤ a + b) {r : Fin (a + b)} {i : Fin b} (h : σ r = Fin.natAdd a i) :
    r ∉ A ∧ (r.val < k ↔ i.val < k - (A.filter fun x => x.val < k).card) := by
  have hr : r ∉ A := fun m => by have := (hA r).1 m; rw [h] at this; simp at this
  refine ⟨hr, ?_⟩
  rw [ltC hA hm hc hr hk, h]
  simp
theorem cases_side (x : Fin (a + b)) : (∃ i : Fin a, x = Fin.castAdd b i) ∨ ∃ i : Fin b, x = Fin.natAdd a i := by
  rcases h : finSumFinEquiv.symm x with i | i
  · left; exact ⟨i, by simpa using congrArg finSumFinEquiv h⟩
  · right; exact ⟨i, by simpa using congrArg finSumFinEquiv h⟩
theorem sum_blocks {M : Type} [AddCommMonoid M] (hA : ∀ x, x ∈ A ↔ (σ x).val < a)
    (hm : ∀ x y, x < y → (x ∈ A ↔ y ∈ A) → σ x < σ y) (hc : A.card = a) {k : ℕ} (hk : k ≤ a + b) (ρ : Finset R)
    (f : Matrix (Fin a) (Fin a) R → Matrix (Fin b) (Fin b) R → M) :
    ∑ X ∈ fill ρ (isBlockPairSameSide A k), f (yOne σ X) (yTwo σ X) =
      ∑ Z₁ ∈ fill ρ (blk (A.filter fun x => x.val < k).card),
        ∑ Z₂ ∈ fill ρ (blk (k - (A.filter fun x => x.val < k).card)), f Z₁ Z₂ := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun X => (yOne σ X, yTwo σ X)) (fun Z => eBack σ Z.1 Z.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro X hX
    rw [Finset.mem_product]
    refine ⟨mem_fill.2 fun i j => ?_, mem_fill.2 fun i j => ?_⟩
    · have si := mem_and_lt_iff_of_eq_castAdd A hA hm k (r := σ.symm (Fin.castAdd b i)) (i := i) (by simp)
      have sj := mem_and_lt_iff_of_eq_castAdd A hA hm k (r := σ.symm (Fin.castAdd b j)) (i := j) (by simp)
      have hb := blk_iff (k := k) si.2 sj.2
      have hac : isBlockPairSameSide A k (σ.symm (Fin.castAdd b i)) (σ.symm (Fin.castAdd b j)) ↔ blk (A.filter fun x => x.val < k).card i j := by
        unfold isBlockPairSameSide; rw [hb]; tauto
      exact ⟨fun h => (mem_fill.1 hX _ _).1 (hac.2 h), fun h => (mem_fill.1 hX _ _).2 (fun q => h (hac.1 q))⟩
    · have si := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk (r := σ.symm (Fin.natAdd a i)) (i := i) (by simp)
      have sj := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk (r := σ.symm (Fin.natAdd a j)) (i := j) (by simp)
      have hb := blk_iff (k := k) si.2 sj.2
      have hac : isBlockPairSameSide A k (σ.symm (Fin.natAdd a i)) (σ.symm (Fin.natAdd a j)) ↔ blk (k - (A.filter fun x => x.val < k).card) i j := by
        unfold isBlockPairSameSide; rw [hb]; tauto
      exact ⟨fun h => (mem_fill.1 hX _ _).1 (hac.2 h), fun h => (mem_fill.1 hX _ _).2 (fun q => h (hac.1 q))⟩
  · intro Z hZ
    rw [Finset.mem_product] at hZ
    refine mem_fill.2 fun r s => ?_
    rcases cases_side (σ r) with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases cases_side (σ s) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have si := mem_and_lt_iff_of_eq_castAdd A hA hm k hi
      have sj := mem_and_lt_iff_of_eq_castAdd A hA hm k hj
      have hac : isBlockPairSameSide A k r s ↔ blk (A.filter fun x => x.val < k).card i j := by unfold isBlockPairSameSide; rw [blk_iff si.2 sj.2]; tauto
      simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
      exact ⟨fun h => (mem_fill.1 hZ.1 i j).1 (hac.1 h), fun h => (mem_fill.1 hZ.1 i j).2 (fun q => h (hac.2 q))⟩
    · have si := mem_and_lt_iff_of_eq_castAdd A hA hm k hi
      have sj := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk hj
      have hac : ¬ isBlockPairSameSide A k r s := by unfold isBlockPairSameSide; tauto
      simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact ⟨fun h => absurd h hac, fun _ => trivial⟩
    · have si := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk hi
      have sj := mem_and_lt_iff_of_eq_castAdd A hA hm k hj
      have hac : ¬ isBlockPairSameSide A k r s := by unfold isBlockPairSameSide; tauto
      simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact ⟨fun h => absurd h hac, fun _ => trivial⟩
    · have si := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk hi
      have sj := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk hj
      have hac : isBlockPairSameSide A k r s ↔ blk (k - (A.filter fun x => x.val < k).card) i j := by unfold isBlockPairSameSide; rw [blk_iff si.2 sj.2]; tauto
      simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
      exact ⟨fun h => (mem_fill.1 hZ.2 i j).1 (hac.1 h), fun h => (mem_fill.1 hZ.2 i j).2 (fun q => h (hac.2 q))⟩
  · intro X hX
    funext r s
    rcases cases_side (σ r) with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases cases_side (σ s) with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁, yOne]
      rw [← hi, ← hj]; simp
    · have si := mem_and_lt_iff_of_eq_castAdd A hA hm k hi
      have sj := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk hj
      simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact ((mem_fill.1 hX r s).2 (by unfold isBlockPairSameSide; tauto)).symm
    · have si := not_mem_and_lt_iff_of_eq_natAdd A hA hm hc hk hi
      have sj := mem_and_lt_iff_of_eq_castAdd A hA hm k hj
      simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact ((mem_fill.1 hX r s).2 (by unfold isBlockPairSameSide; tauto)).symm
    · simp only [eBack, hi, hj, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, yTwo]
      rw [← hi, ← hj]; simp
  · intro Z _
    refine Prod.ext ?_ ?_
    · funext i j
      simp [yOne, eBack]
    · funext i j
      simp [yTwo, eBack]
end blocks
end LeviBlockHecke
end UnitaryCusps
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps.Face
namespace UnipotentConjugateLevel
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation WeightedShifting.UnipotentCoordinateStatements
variable {F : Fld} [NumberField F]
theorem lev_den [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (hJ : IsLev J) :
    ∃ (e : Pl F → ℕ) (nJ : ℕ), nJ ≠ 0 ∧ nJ.Coprime p ∧
      ∀ w ∉ S, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) (e w) ≤ J w ∧ ‖(nJ : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ e w := by
  have hloc : ∀ w, ∃ e : ℕ, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) e ≤ J w := fun w => by
    obtain ⟨e, he⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := w) (ι := Fin n)
      ((hJ.1 w).1.mem_nhds (Subgroup.one_mem (J w)))
    exact ⟨e, fun k hk => he k hk⟩
  choose e₀ he₀ using hloc
  let e : Pl F → ℕ := fun w => if J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n) then 0 else e₀ w
  have he : ∀ w, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) (e w) ≤ J w := fun w => by
    by_cases h : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)
    · simp only [e, if_pos h, SymplecticTransfer.principalCongruenceSubgroupGL_zero]; exact h.ge
    · simp only [e, if_neg h]; exact he₀ w
  let T : Finset (Pl F) := hJ.2.toFinset
  obtain ⟨nJ, hn0, hnc, -, hnS⟩ := WeightedShifting.PrimeToPPart.unipotentCoordinateA_holds F p (S ∪ T) (hp.trans Finset.subset_union_left) e 0
  refine ⟨e, nJ, hn0, hnc, fun w hw => ⟨he w, ?_⟩⟩
  by_cases hT : w ∈ T
  · exact hnS w (Finset.mem_union_right _ hT) fun h => hw (hp h)
  · have h0 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
      by_contra h; exact hT (hJ.2.mem_toFinset.2 h)
    simp only [e, if_pos h0, pow_zero]
    exact AutomorphicCohomology.DenominatorNormBounds.natNorm_le w nJ
end UnipotentConjugateLevel
end UnitaryCusps.Face
end
end
