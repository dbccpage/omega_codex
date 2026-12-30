import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Statement

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI SphI)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric Compact UnitaryRep IsLift IsCompletion Satake PrimeSum radius psiAt expImaginaryMul₂)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

variable {k : Fld} [NumberField k]

def Same (P : Isobaric k) (A : Isob k) : Prop := AutomorphicTensorProduct.Unit A ∧ satI A =ᶠ[cofinite] P.roots

structure OneRepresentation (π : CuspidalRep k) (σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n)) : Prop where
  vectors : (∃ e : RamanujanSelberg.G k π.n ≃ₜ* RamanujanSelberg.GK k π.n, RamanujanSelberg.IsAdelicModelComparison e) ∧ (∃ ψ ∈ σ.fin, ψ ≠ 0) ∧
    ∀ e : RamanujanSelberg.G k π.n ≃ₜ* RamanujanSelberg.GK k π.n, RamanujanSelberg.IsAdelicModelComparison e → ∀ ψ ∈ σ.fin, ψ ≠ 0 → (fun g => ψ (e g)) ∈ π.forms
  component (v : RamanujanSelberg.Pl k) : Nonempty (π.Component v) ∧ ∀ c : π.Component v, AutomorphicRepresentationsGL.IsIsomorphicRep ⟨c.V, c.σ⟩ (σ.loc v)
  newform (v : RamanujanSelberg.Pl k) (l : ℕ) : π.conductor v ≤ l ↔ ∃ y : (σ.loc v).Y, y ≠ 0 ∧
    ∀ g ∈ RamanujanSelberg.KO v π.n, (∀ a b : Fin π.n, a.val + 1 = π.n → ‖(g.val - 1) a b‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ l) → (σ.loc v).π g y = y
  ramanujan : GeneralLinearForms.MainStatements₂.Ramanujan π ∧ TemperedFin {AutomorphicTensorProduct.cf σ π.pos} ∧ TemperedInf {AutomorphicTensorProduct.cf σ π.pos}

structure SameLocalInvariants (P : Isobaric k) (A : Isob k) : Prop where
  rank : AutomorphicTensorProduct.rank A = P.rank
  exponents (τ) : isobaricInfinityType₂ A τ = P.exponents τ
  unramified (v a) : Satake P v a ↔ SphI A v ∧ satI A v = a
  factor (v s) : localLFactorInv A v s = eulerFactorPolynomial (P.roots v) (qs v s) ∧ dualLFactorInv A v s = eulerFactorPolynomial ((P.roots v).map conj) (qs v s)
  epsilon (v s) : localEpsilonFactor A v s = P.rootNumber v * ((RamanujanSelberg.q v ^ P.conductor v * radius v ^ P.rank : ℝ) : ℂ) ^ (1 / 2 - s)
  conductor (v) : (∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptV k v) A) ∧
    ∀ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), V.par = finiteParameter (ptV k v) A → IsArtinExponent V (P.conductor v)
  level : IsConductor A P.level
  pole (u) : (poles A).count u = P.isobaricPoleOrder u
  completion : (∃ μ T Λ, IsCompletion P μ T Λ) ∧ ∀ μ T Λ, IsCompletion P μ T Λ →
    μ = shifts A ∧ T = poles A ∧ Completes (localLFactorInv A) μ T P.level (MainClauses.ArithmeticGeometry.epsilon A (1 / 2)) Λ

variable (k)

def Characters : Prop := ∀ v : RamanujanSelberg.Pl k, (∀ x, psiAt v x = psi (ptV k v) x) ∧ radius v = RamanujanSelberg.q v ^ nPsi (ptV k v) (psi (ptV k v))

def Products : Prop := Same (GeneralLinearForms.MainStatements₂.one k) {normPower k 0} ∧ ∀ (P : Isobaric k) A, Same P A → Same (GeneralLinearForms.MainStatements₂.dual P) (AutomorphicTensorProduct.dualI A) ∧
  ∀ Q B Y, Same Q B → Same (GeneralLinearForms.MainStatements₂.tensor P Q) Y →
    (∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v) ∧ (∀ w, realParameter Y w = tensorParameterReal A B w) ∧ ∀ w, complexParameter Y w = tensorParameterComplex A B w

def Lifts : Prop := ∀ (s m : ℕ) (π : Fin s → CuspidalRep k) (r : UnitaryRep (Compact π) m) (P : Isobaric k) (A : Fin s → Isob k) (Y : Isob k),
  (∀ i, Same {π i} (A i)) → IsLift π r P → Same P Y →
    (∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → ∃ l : WW k 𝔓 × SU2 →* Compact π, ∀ g,
      (∀ i, (l g i).val.trace = finiteParameterCharacter (A i) 𝔓 g.1 g.2) ∧ (r (l g)).val.trace = finiteParameterCharacter Y 𝔓 g.1 g.2) ∧
    ∀ τ : k →+* ℂ, ∃ l : ℂˣ →* Compact π, (∀ u, (∀ i, (l u i).val.trace = characterOnComplexUnits (A i) τ u) ∧ (r (l u)).val.trace = characterOnComplexUnits Y τ u) ∧
      (ComplexEmbedding.IsReal τ → ∃ J, J * J = l (-1) ∧ (∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → J * l u = l u' * J) ∧
        ∀ u, (∀ i, ((J * l u) i).val.trace = characterOnNontrivialCoset (A i) τ u) ∧ (r (J * l u)).val.trace = characterOnNontrivialCoset Y τ u)

def BaseChange : Prop := ∀ (K : Fld) [NumberField K] [Algebra k K], RamanujanSelberg.Inc k K → ∀ (P : Isobaric k) (A : Isob k) (B : Isob K),
  Same P A → Same (GeneralLinearForms.MainStatements₂.baseChange K P) B →
    (∀ (𝔓 : Ideal (𝓞 Qb)) c, ∀ σ ∈ WW K 𝔓, finiteParameterCharacter B 𝔓 σ c = finiteParameterCharacter A 𝔓 σ c) ∧ ∀ (e : Qb →+* ℂ) u, characterOnComplexUnits B (along e 1 K) u = characterOnComplexUnits A (along e 1 k) u ∧
      (ComplexEmbedding.IsReal (along e 1 K) → characterOnNontrivialCoset B (along e 1 K) u = characterOnNontrivialCoset A (along e 1 k) u)

def Induction : Prop := ∀ (K : Fld) [NumberField K] [Algebra k K], RamanujanSelberg.Inc k K → ∀ (Q : Isobaric K) (B : Isob K) (A : Isob k),
  Same Q B → Same (GeneralLinearForms.MainStatements₂.induce k Q) A →
    (∀ (𝔓 : Ideal (𝓞 Qb)) c, ∀ σ ∈ WW k 𝔓, finiteParameterCharacter A 𝔓 σ c = ∑ᶠ t : Emb k K, finiteParameterCharacter B ((t.out : GQ)⁻¹ • 𝔓) ((t.out : GQ)⁻¹ * σ * t.out) c) ∧ ∀ (e : Qb →+* ℂ) u,
      characterOnComplexUnits A (along e 1 k) u = ∑ᶠ t : Emb k K, characterOnComplexUnits B (along e t.out K) u ∧ characterOnNontrivialCoset A (along e 1 k) u = ∑ᶠ t : Emb k K, characterOnNontrivialCoset B (along e t.out K) u

def Primes : Prop := ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∀ a : RamanujanSelberg.Pl k → ℂ, (a =ᶠ[cofinite] fun v => (satI A v).sum) →
  PrimeSum a fun x => ((poles A).map fun u : ℝ => x * expImaginaryMul₂ u (Real.log x) / (1 + u * I)).sum

structure OverField : Prop where
  chosen : GeneralLinearForms.MainStatements₂.Foundations k ∧ GeneralLinearForms.MainStatements₂.Lifts k ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], GeneralLinearForms.MainStatements₂.Extension k K
  bijection : (∀ P : Isobaric k, ∃! A, Same P A) ∧ ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃! P, Same P A
  members (P : Isobaric k) (A : Isob k) : Same P A ↔ Multiset.Rel (fun π ρ => Same {π} {ρ}) P A
  cuspidal (π : CuspidalRep k) (ρ : CF k) : Same {π} {ρ} ↔ ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n), ρ = AutomorphicTensorProduct.cf σ π.pos ∧ σ.Unitary ∧ OneRepresentation π σ
  isobaric (P : Isobaric k) (A : Isob k) : Same P A → SameLocalInvariants P A
  characters : Characters k
  products : Products k
  lifts : Lifts k
  baseChange : BaseChange k
  induction : Induction k
  primes : Primes k

end Dict

def AutomorphicFormDictionary : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Dict.OverField k

end MainClauses.ArithmeticGeometry
