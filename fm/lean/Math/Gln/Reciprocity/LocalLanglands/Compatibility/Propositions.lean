import Gln.Reciprocity.LocalLanglands.Compatibility.Statement
import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf oneI)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

structure CompatibilityPrerequisites : Prop where
  supercuspidalCorrespondence₅ : SupercuspidalCorrespondenceExists
  inn : AutomorphicTensorProduct.In
  galA : GaloisWeilCharacterProperties
  galB : GaloisDeligneFactorProperties
  iso : LocalLanglandsCorrespondence.Iso
  corE : IrreducibleCharSingleClass
  spanL : BrauerInductionSpan₂
  mLoc : InducedLocalCharSum
  mEul : InducedEulerFactors
  preG : GlobalFamilyGammaProperty
  recI : SpanMemReciprocityFamily
  recS : RecS
  recT : ReciprocityTransport
  exP : ExP
  uniP : UnitaryCuspidalParameters
  finitePlaceGammaComparison₂ : FinitePlaceGammaComparison
  glob : SimpleTraceFormula.SupercuspidalGlobalises
  ms : RankinSelbergTheory.ArchimedeanComponentProperty
  mbX : TotallyRealFunctoriality.MbX
  hInd : ArchimedeanWhittakerTheory.HeckeCharacterCuspInduced
  tate : TateG
  stdS : RamanujanSelberg.KFiniteSpannedByStandardModules
  up : RamanujanSelberg.Up
  upS : RamanujanSelberg.UpS
  dn : RamanujanSelberg.Dn
  parU : RamanujanSelberg.UnramifiedParameterSatakeMatch

section
variable {k : Fld} [NumberField k]
abbrev isobaricOfHecke (χ : Hecke k) : Isob k := {cf χ.cusp one_pos}
def isobaricInfinityType₂ (A : Isob k) (τ : k →+* ℂ) : Multiset ℂ := A.bind fun π => π.f.inf τ
def NN (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℕ := FF (AutomorphicTensorProduct.isobaricSupport A v) {BaseChangeAndInduction.ch 1} s
def Eqn (A : Isob k) (b : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ)) (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) : Prop :=
  Completes (fun v => euler (RamanujanSelberg.q v) (b v)) μ T C η Λ ∧ Λ ≠ 0 ∧ (∀ v, ∀ y ∈ b v, ‖y.1‖ = 1) ∧ ∀ v, SphI A v → b v = (satI A v).map fun z => (z, 0)
end

structure AttachedParameterLaws (D : Datum) (k : Fld) [NumberField k] : Prop where
  par : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ ρ : D.Z → Mat (AutomorphicTensorProduct.rank A), IsAttachedParameter A D ρ
  aut : ∀ n (ρ : D.Z → Mat n), D.IsRep (inc k) ρ → ∃ A : Isob k, IsAttachedParameter A D ρ
  dim : ∀ n (ρ : D.Z → Mat n) (A : Isob k), IsAttachedParameter A D ρ → n = AutomorphicTensorProduct.rank A
  good : ∀ n (ρ : D.Z → Mat n) (A : Isob k), IsAttachedParameter A D ρ → ∀ v, SphI A v → D.Unr (inc k) ρ v (satI A v)
  inj : ∀ n n' (ρ : D.Z → Mat n) (ρ' : D.Z → Mat n') (A A' : Isob k), IsAttachedParameter A D ρ → IsAttachedParameter A' D ρ' → (A = A' ↔ ∀ g, D.H (inc k) g → (ρ g).trace = (ρ' g).trace)
  add : ∀ n n' m (ρ : D.Z → Mat n) (ρ' : D.Z → Mat n') (r : D.Z → Mat m) (A A' : Isob k), IsAttachedParameter A D ρ → IsAttachedParameter A' D ρ' → D.IsRep (inc k) r →
    (∀ g, D.H (inc k) g → (r g).trace = (ρ g).trace + (ρ' g).trace) → IsAttachedParameter (A + A') D r
  ten : ∀ n n' m (ρ : D.Z → Mat n) (ρ' : D.Z → Mat n') (r : D.Z → Mat m) (A A' B : Isob k), IsAttachedParameter A D ρ → IsAttachedParameter A' D ρ' → D.IsRep (inc k) r →
    (∀ g, D.H (inc k) g → (r g).trace = (ρ g).trace * (ρ' g).trace) → AutomorphicTensorProduct.Unit B → (IsAttachedParameter B D r ↔ AutomorphicTensorProduct.IsWeakTensorProduct₂ A A' B)
  dual : ∀ n (ρ r : D.Z → Mat n) (A : Isob k), IsAttachedParameter A D ρ → D.IsRep (inc k) r → (∀ g, D.H (inc k) g → (r g).trace = conj (ρ g).trace) → IsAttachedParameter (dualI A) D r
  inf : ∀ n (ρ : D.Z → Mat n) (A : Isob k), IsAttachedParameter A D ρ → ∀ x (u : ℂˣ) ζ, (u : ℂ) = exp ζ →
    (ρ (x⁻¹ * D.ι u * x)).trace = ((isobaricInfinityType₂ A (D.emb (inc k) x)).map fun z => exp (z * ζ - conj z * conj ζ)).sum
  artin : ∀ n (ρ : D.Z → Mat n) (π : CF k), IsAttachedParameter {π} D ρ → (∀ τ, π.f.inf τ = Multiset.replicate π.rk 0) →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g, D.H (inc k) g → D.gal g ∈ Gal N → ρ g = 1
  sep : ∃ (χ : Hecke k) (z : (k →+* ℂ) → ℂ), UH χ ∧ Function.Injective z ∧ ∀ τ, χ.cusp.inf τ = {z τ}
def LawsTranslation : Prop := CompatibilityPrerequisites → ∀ D : Datum, WeilFacts D → ∀ (k : Fld) [NumberField k], D.Laws (inc k) → AttachedParameterLaws D k
def St_bridge : Prop := ∀ (k : Fld) [NumberField k], (∀ v : AutomorphicTensorProduct.Pl k, RamanujanSelberg.q v = (ptV k v).q ∧ SymplecticTransfer.qv v = RamanujanSelberg.q v ∧ 1 < RamanujanSelberg.q v) ∧ ∀ D : Datum, (∀ g, D.H (inc k) g ↔ D.gal g ∈ Gal k) ∧
  ∀ p x (hP : (D.prime p x).IsMaximal) v σ m, D.Weil (inc k) v p x σ m ↔ v = (PolarisedDeformation.pt k _ hP).v ∧ σ ∈ WW k (D.prime p x) ∧ deg k (D.prime p x) σ = m
def St_chars : Prop := CompatibilityPrerequisites → (∀ (k : Fld) [NumberField k] (χ : Hecke k) (A : Isob k), UH χ → AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit (isobaricOfHecke χ) ∧ AutomorphicTensorProduct.Unit (twI χ A) ∧ AutomorphicTensorProduct.Unit (dualI A) ∧
    AutomorphicTensorProduct.IsWeakTensorProduct₂ A (isobaricOfHecke χ) (twI χ A) ∧ (∀ η : Hecke k, twI χ (isobaricOfHecke η) = isobaricOfHecke (η.mul χ)) ∧ ∀ v, AutomorphicTensorProduct.isobaricSupport (twI χ A) v = (AutomorphicTensorProduct.isobaricSupport A v).map (tw (lch χ v)) ∧
      AutomorphicTensorProduct.isobaricSupport (dualI A) v = (AutomorphicTensorProduct.isobaricSupport A v).map LocalHarmonicAnalysis.ClassTwistDual.mirrorClass ∧ AllCuspidal (AutomorphicTensorProduct.isobaricSupport A v) ∧ rk (AutomorphicTensorProduct.isobaricSupport A v) = AutomorphicTensorProduct.rank A ∧
      ∀ z, lch χ v = nu _ z → SphI (isobaricOfHecke χ) v ∧ satI (isobaricOfHecke χ) v = {(RamanujanSelberg.q v : ℂ) ^ (-z)}) ∧
  (∀ (k : Fld) [NumberField k] (χ : Hecke k), ∀ᶠ v in cofinite, ∃ z, lch χ v = nu _ z) ∧
  (∀ (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (ω : ∀ w : AutomorphicTensorProduct.Pl k, Chr (ptV k w)), (∀ w ∈ S, Continuous (ω w) ∧ IsOfFinOrder (ω w)) →
    ∃ ξ : Hecke k, UH ξ ∧ IsOfFinOrder ξ.χ ∧ ∀ w ∈ S, lch ξ w = ω w) ∧
  ∀ (x : Pt), (∀ ω : Chr x, Continuous ω → ∃ (ξ : Chr x) (z : ℂ), Continuous ξ ∧ IsOfFinOrder ξ ∧ ω = ξ * nu x z) ∧
    ∀ z, chQ x (nu x z) = WeilDeligneTheory.triv x.W * nrm x.k x.P z

def IsWt (x : Pt) (F : GQ → SU2 → ℂ) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℤ)) : Prop := ∀ σ ∈ x.W, ∀ c t, Diag c t → F σ c = (M.map fun a => a.1.1 σ * t ^ a.2).sum
def thW (x : Pt) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℤ)) : GQ → ℂ := (M.map fun a => a.1.1 * nrm x.k x.P ((a.2 : ℂ) / 2)).sum
def IsLaurentEvaluation (x : Pt) (F : GQ → SU2 → ℂ) (θ : GQ → ℂ) : Prop := (∀ σ ∉ x.W, θ σ = 0) ∧ ∀ σ ∈ x.W, ∃ L : Multiset (ℂ × ℤ),
  (∀ c t, Diag c t → F σ c = (L.map fun a => a.1 * t ^ a.2).sum) ∧ θ σ = (L.map fun a => a.1 * nrm x.k x.P ((a.2 : ℂ) / 2) σ).sum
def St_wt : Prop := St_circle → St_bridge → ∀ D : Datum, WeilFacts D → ∀ (k : Fld) [NumberField k] n (ρ : D.Z → Mat n) p x hP, D.IsRep (inc k) ρ →
  ∃ M, IsWt (PolarisedDeformation.pt k (D.prime p x) hP) (fun σ c => (ρ (D.loc p x σ c)).trace) M ∧ IC (PolarisedDeformation.pt k _ hP) n (thW _ M)
def St_seven : Prop := St_circle → ∀ (x : Pt) (F : GQ → SU2 → ℂ) M (φ : Par x), IsWt x F M → (∀ σ ∈ x.W, ∀ b c, F σ (b * c * b⁻¹) = F σ c) → SmP φ → thW x M = chP x φ →
  (∀ a ∈ φ, a.2 = 0) ∧ ∀ σ ∈ x.W, ∀ c, F σ c = boundedParameterCharacter x φ σ c
def St_factor : Prop := St_reps → St_circle → St_seg → St_bridge → St_chars → CompatibilityPrerequisites → ∀ D : Datum, WeilFacts D → ∀ (k : Fld) [NumberField k] n (ρ : D.Z → Mat n) v b, D.IsRep (inc k) ρ →
  D.Factor (inc k) ρ v b → (∀ a : Multiset ℂ, 0 ∉ a → D.Unr (inc k) ρ v a → b = a.map fun z => (z, 0)) ∧
    ∀ p x hP M, v = (PolarisedDeformation.pt k (D.prime p x) hP).v → IsWt (PolarisedDeformation.pt k _ hP) (fun σ c => (ρ (D.loc p x σ c)).trace) M →
      ∀ s, m1 (PolarisedDeformation.pt k _ hP) (thW _ M * chQ (PolarisedDeformation.pt k _ hP) (nu _ s)) = segmentPointCount (RamanujanSelberg.q v) b s
def St_fac : Prop := St_seg → St_bridge → St_chars → CompatibilityPrerequisites → ∀ (x : Pt) (φ : Par x) (b : Multiset (ℂ × ℕ)), (∀ a ∈ φ, a.2 = 0) → (∀ y ∈ b, ‖y.1‖ = 1) →
  (∀ s, m1 x (chP x φ * chQ x (nu x s)) = segmentPointCount x.q b s) → ∀ s, euler x.q b s = ParameterLFactorInv φ s ∧ conj (euler x.q b (conj s)) = ParameterLFactorInv (dualP φ) s

structure Family : Type 1 where
  I : Type
  P : I → Ideal (𝓞 Qb)
  max : ∀ i, (P i).IsMaximal
  onto : ∀ Q : Ideal (𝓞 Qb), Q.IsMaximal → ∃ i, P i = Q
  Θ : ∀ (k : Fld) [NumberField k], Isob k → I → GQ → ℂ
abbrev Family.pt (F : Family) (k : Fld) [NumberField k] (i : F.I) : Pt := PolarisedDeformation.pt k (F.P i) (F.max i)
structure Family.Laws (F : Family) (k : Fld) [NumberField k] : Prop where
  ic : ∀ A i, AutomorphicTensorProduct.Unit A → IC (F.pt k i) (AutomorphicTensorProduct.rank A) (F.Θ k A i)
  add : ∀ A B i, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → F.Θ k (A + B) i = F.Θ k A i + F.Θ k B i
  sph : ∀ A i, AutomorphicTensorProduct.Unit A → SphI A (F.pt k i).v → ∀ g ∈ (F.pt k i).W, F.Θ k A i g = ((satI A (F.pt k i).v).map (· ^ (-deg k (F.P i) g))).sum
  ten : ∀ A B, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → (∃ Z, AutomorphicTensorProduct.Unit Z ∧ AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Z) ∧ ∀ Z i, AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.IsWeakTensorProduct₂ A B Z → F.Θ k Z i = F.Θ k A i * F.Θ k B i
  dual : ∀ A i, AutomorphicTensorProduct.Unit A → F.Θ k (dualI A) i = dv (F.Θ k A i)
  gal : ∀ (l : Gal k →* ℂˣ) (N : Fld), FiniteDimensional ℚ N → (∀ g : Gal k, (g : GQ) ∈ Gal N → l g = 1) →
    ∃ X, AutomorphicTensorProduct.Unit X ∧ ∀ i, F.Θ k X i = restrictConjCharacter (F.pt k i).W 1 (subgroupExtendByZero₃ fun g => (l g : ℂ))
  ind : ∀ c : UnitaryHeckeCharacterOver k, ∃ A, AutomorphicTensorProduct.Unit A ∧ ∀ i, ∃ y : Emb k c.K → F.I, (∀ t, F.P (y t) = (t.out : GQ)⁻¹ • F.P i) ∧
    ∀ g, F.Θ k A i g = ∑ᶠ t : Emb k c.K, F.Θ c.K (isobaricOfHecke c.χ) (y t) ((t.out : GQ)⁻¹ * g * t.out)
  temperedAtInfinity : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → TemperedInf A
  eqn : ∀ A, AutomorphicTensorProduct.Unit A → ∃ b μ T C η Λ, Eqn A b μ T C η Λ ∧ ∀ i (v : AutomorphicTensorProduct.Pl k) s, v = (F.pt k i).v → m1 (F.pt k i) (F.Θ k A i * chQ (F.pt k i) (nu _ s)) = segmentPointCount (RamanujanSelberg.q v) (b v) s
def Family.All (F : Family) (Q : ∀ (k : Fld) [NumberField k], Prop) : Prop := ∀ (k : Fld) [NumberField k], Q k
structure Base (D : Datum) : Prop where
  prerequisites₃ : CompatibilityPrerequisites
  laws : D.IsLanglands
  weil : WeilFacts D
  reps : ∀ (k : Fld), RepFacts D (inc k)
  repsAll : St_reps
  lawsA : ∀ (k : Fld) [NumberField k], AttachedParameterLaws D k
  circle : St_circle
  seg : St_seg
  bridge : St_bridge
  chars : St_chars
  wt : St_wt
  factor : St_factor
def fam (D : Datum) (h : WeilFacts D) : Family where
  I := Nat.Primes × D.Z
  P i := D.prime i.1 i.2
  max i := (h.max i.1 i.2).1
  onto Q hQ := let ⟨p, x, e⟩ := h.onto Q hQ; ⟨(p, x), e⟩
  Θ k _ A i := Classical.epsilon fun θ => ∀ n (ρ : D.Z → Mat n), IsAttachedParameter A D ρ → IsLaurentEvaluation (PolarisedDeformation.pt k _ (h.max i.1 i.2).1) (fun σ c => (ρ (D.loc i.1 i.2 σ c)).trace) θ
def St_ev : Prop := St_circle → (∀ x F θ θ', IsLaurentEvaluation x F θ → IsLaurentEvaluation x F θ' → θ = θ') ∧ (∀ x F M, IsWt x F M → IsLaurentEvaluation x F (thW x M)) ∧
  ∀ D (B : Base D) (k : Fld) [NumberField k] (A : Isob k) n (ρ : D.Z → Mat n) i, IsAttachedParameter A D ρ →
    IsLaurentEvaluation ((fam D B.weil).pt k i) (fun σ c => (ρ (D.loc i.1 i.2 σ c)).trace) ((fam D B.weil).Θ k A i)
def St_inner : Prop := ∀ D (_ : Base D) (k : Fld) [NumberField k] (A : Isob k), (AutomorphicTensorProduct.Unit A → TemperedInf A) ∧
  ∀ n (ρ : D.Z → Mat n), IsAttachedParameter A D ρ → ∀ x u, (ρ (x⁻¹ * D.ι u * x)).trace = characterOnComplexUnits A (D.emb (inc k) x) u
def St_indRep : Prop := ∀ D (_ : Base D) (k K : Fld) [NumberField k] [NumberField K], k ≤ K → Finite (Emb k K) ∧ ∃ y : Emb k K → D.Z, (∀ t, D.gal (y t) = t.out) ∧
  ∀ n (ρ : D.Z → Mat n), D.IsRep (inc K) ρ → ∃ (m : ℕ) (r : D.Z → Mat m), D.IsRep (inc k) r ∧ ∀ g, D.H (inc k) g →
    (r g).trace = ∑ᶠ t, if D.H (inc K) ((y t)⁻¹ * g * y t) then (ρ ((y t)⁻¹ * g * y t)).trace else 0
def St_ind : Prop := St_ev → St_indRep → ∀ D (B : Base D) (k : Fld) [NumberField k] (c : UnitaryHeckeCharacterOver k), ∃ A, AutomorphicTensorProduct.Unit A ∧ ∀ i, ∃ y : Emb k c.K → (fam D B.weil).I,
  (∀ t, (fam D B.weil).P (y t) = (t.out : GQ)⁻¹ • (fam D B.weil).P i) ∧
    ∀ g, (fam D B.weil).Θ k A i g = ∑ᶠ t : Emb k c.K, (fam D B.weil).Θ c.K (isobaricOfHecke c.χ) (y t) ((t.out : GQ)⁻¹ * g * t.out)
def St_family : Prop := St_ev → St_inner → St_indRep → St_ind → ∀ D (B : Base D) (k : Fld) [NumberField k], (fam D B.weil).Laws k

def St_arch : Prop := St_gamma → CompatibilityPrerequisites → ∀ (k : Fld) [NumberField k], (∀ (π : CF k) a b, π.f.Unitary → TemperedInf ({π} : Isob k) → RankinSelbergTheory.Gam π.f (Hecke.one k).cusp a b →
    MeromorphicEq (a / b) fun s => epsInf ({π} : Isob k) * GammaRealQuotient (shifts ({π} : Isob k)) s) ∧ ∀ A : Isob k,
  epsInf A = (A.map fun π => epsInf ({π} : Isob k)).prod ∧ epsInf A ≠ 0 ∧ shifts A = (A.bind fun π => shifts ({π} : Isob k)) ∧ (TemperedInf A → ∀ x ∈ shifts A, 0 ≤ x.re) ∧
  ∀ s, ((shifts A).map fun x => (Gammaℝ (s + x))⁻¹).prod = inverseArchimedeanLFactor A s
def dualLFactorInv {k : Fld} [NumberField k] (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := ParameterLFactorInv (dualP (finiteParameter (ptV k v) A)) s
def St_local : Prop := St_chars → St_bridge → CompatibilityPrerequisites → ∀ (k : Fld) [NumberField k],
  (∀ π : CF k, ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors π.f (Hecke.one k).cusp P Pd ε ∧ ∀ v s, evq v (P v) s = localLFactorInv {π} v s ∧ evq v (Pd v) s = dualLFactorInv {π} v s ∧ ε v s = localEpsilonFactor {π} v s) ∧
  ∀ A : Isob k, AutomorphicTensorProduct.Unit A → (∀ᶠ v in cofinite, localEpsilonFactor A v = 1 ∧ SphI A v) ∧ ∀ v,
    (Differentiable ℂ (localLFactorInv A v) ∧ Differentiable ℂ (dualLFactorInv A v) ∧ Differentiable ℂ (localEpsilonFactor A v) ∧ localLFactorInv A v ≠ 0 ∧ dualLFactorInv A v ≠ 0) ∧
    HasDiv (fun s => localEpsilonFactor A v s * (localLFactorInv A v s / dualLFactorInv A v (1 - s))) (fun s => NN A v s - NN A v (s - 1)) ∧ (∃ B : ℝ, ∀ s, NN A v s ≠ 0 → |s.re| ≤ B) ∧
    (∀ p f : ℕ, p.Prime → 0 < f → RamanujanSelberg.q v = p ^ f → Per p fun s => NN A v s) ∧
    (SphI A v → 0 ∉ satI A v ∧ ∀ s, localLFactorInv A v s = euler (RamanujanSelberg.q v) ((satI A v).map fun z => (z, 0)) s ∧ dualLFactorInv A v s = conj (localLFactorInv A v (conj s)))
def Cmp : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k) b μ T C η Λ, AutomorphicTensorProduct.Unit A → TemperedInf A → Eqn A b μ T C η Λ →
  ∀ S : Finset (AutomorphicTensorProduct.Pl k), (∀ v ∉ S, localEpsilonFactor A v = 1 ∧ SphI A v) →
    MeromorphicEq (fun s => η * (C : ℂ) ^ (1 / 2 - s) * GammaRealQuotient μ s * ∏ v ∈ S, ratio (euler (RamanujanSelberg.q v) (b v)) s)
      fun s => epsInf A * GammaRealQuotient (shifts A) s * ∏ v ∈ S, localEpsilonFactor A v s * (localLFactorInv A v s / dualLFactorInv A v (1 - s))
def St_cmp : Prop := St_two → St_gamma → St_arch → St_chars → St_bridge → St_local → CompatibilityPrerequisites → Cmp
def Div : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k) b μ T C η Λ, AutomorphicTensorProduct.Unit A → TemperedInf A → Eqn A b μ T C η Λ → μ = shifts A ∧
  ∀ (p : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)), p.Prime → (∀ v, v ∈ S ↔ (p : 𝓞 k) ∈ v.asIdeal) → ∀ s,
    ∑ v ∈ S, (((NN A v s : ℤ) - NN A v (s - 1)) - ((segmentPointCount (RamanujanSelberg.q v) (b v) s : ℤ) - segmentPointCount (RamanujanSelberg.q v) (b v) (s - 1))) = 0
def St_div : Prop := St_seg → St_sep → St_gamma → St_arch → St_chars → St_bridge → St_local → CompatibilityPrerequisites → Cmp → Div

def Family.Two (F : Family) : Prop := F.All fun k _ => ∀ A i s, AutomorphicTensorProduct.Unit A → NN A (F.pt k i).v s = m1 (F.pt k i) (F.Θ k A i * chQ (F.pt k i) (nu _ s))
def DeligneSerreDivisorComparison : Prop := St_seg → St_sep → St_chars → St_bridge → St_local → CompatibilityPrerequisites → Div → ∀ F : Family, F.All F.Laws → F.Two
def Family.Three (F : Family) : Prop := F.All fun k _ => (∀ (χ : Hecke k) i, UH χ → F.Θ k (isobaricOfHecke χ) i = hq χ (F.P i)) ∧
  (∀ c : UnitaryHeckeCharacterOver k, ∃ A : Isob k, LocalLanglandsCorrespondence.Real A c.R) ∧ ∀ (A : Isob k) (G : Multiset (UnitaryHeckeCharacterOver k)), LocalLanglandsCorrespondence.Real A (RR G) → ∀ i, F.Θ k A i = RR G (F.P i)
def RankOneCompatibility : Prop := St_chars → St_bridge → CompatibilityPrerequisites → ∀ F : Family, F.All F.Laws → F.Three
def Family.Four (F : Family) : Prop := F.All fun k _ => ∀ A B i (ω : Chr (F.pt k i)), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → Continuous ω →
  ip (sP A (F.P i) (F.max i)) ((sP B (F.P i) (F.max i)).map (tw ω)) = m1 (F.pt k i) (F.Θ k A i * dv (F.Θ k B i * chQ _ ω))
def HenniartIsometry : Prop := St_sep → St_chars → CompatibilityPrerequisites → ∀ F : Family, F.All F.Laws → F.Two → F.Three → F.Four
def BrauerInductionReduction : Prop := St_chars → CompatibilityPrerequisites → (∀ (k : Fld) [NumberField k] (c : UnitaryHeckeCharacterOver k), ∃ A : Isob k, LocalLanglandsCorrespondence.Real A c.R) → ∀ (k : Fld) [NumberField k] P hP, Span (LocalLanglandsCorrespondence.Fam k P hP)
def Family.Six (F : Family) : Prop := F.All fun k _ => ∀ A i, AutomorphicTensorProduct.Unit A → F.Θ k A i = chP (F.pt k i) (finiteParameter (F.pt k i) A)
def CuspidalSupportCharacter : Prop := St_chars → CompatibilityPrerequisites → (∀ (k : Fld) [NumberField k] P hP, Span (LocalLanglandsCorrespondence.Fam k P hP)) → ∀ F : Family, F.All F.Laws → F.Three → F.Four → F.Six
def St_small : Prop := CompatibilityPrerequisites → ∀ (k : Fld) [NumberField k] (A : Isob k), (AutomorphicTensorProduct.Unit A → ∀ P hP, SmP (finiteParameter (PolarisedDeformation.pt k P hP) A)) ∧
  ∀ v : AutomorphicTensorProduct.Pl k, ptV k v = PolarisedDeformation.pt k (ptV k v).P (ptV k v).max ∧ finiteParameterCharacter A (ptV k v).P = boundedParameterCharacter (ptV k v) (finiteParameter (ptV k v) A) ∧ (TemperedFin A → ∀ a ∈ finiteParameter (ptV k v) A, a.2 = 0)

def FinPart (D : Datum) : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k) n (ρ : D.Z → Mat n), IsAttachedParameter A D ρ → TemperedFin A ∧
  ∀ p x c, ∀ σ ∈ WW k (D.prime p x), (ρ (D.loc p x σ c)).trace = finiteParameterCharacter A (D.prime p x) σ c
def St_fin : Prop := St_ev → St_seven → St_small → ∀ D (B : Base D), (fam D B.weil).Six → FinPart D
def St_outer : Prop := St_inner → St_local → Div → ∀ D (_ : Base D) (k : Fld) [NumberField k] (A : Isob k) n (ρ : D.Z → Mat n), IsAttachedParameter A D ρ →
  ∀ x u, D.H (inc k) (x⁻¹ * D.j * x) → (ρ (x⁻¹ * (D.j * D.ι u) * x)).trace = characterOnNontrivialCoset A (D.emb (inc k) x) u
def St_root : Prop := St_two → St_gamma → St_arch → St_local → St_ev → St_fac → St_small → Cmp → Div → ∀ D (B : Base D), (fam D B.weil).Six → Compatibility D → RootNumber ∧ GrandRiemann
def CorrespondenceOfCompatibility : Prop := St_small → ∀ D (_ : Base D), Compatibility D → Correspondence D ∧ Ramanujan ∧ Locality
def St_transfers : Prop := St_indRep → ∀ D (_ : Base D), Compatibility D → Correspondence D → BaseChange ∧ Induction ∧ StrongArtin ∧ ArtinType
def St_functoriality : Prop := St_indRep → ∀ D (_ : Base D), Compatibility D → Functoriality

theorem glue (K : CompatibilityPrerequisites) (weil : St_weil) (reps : St_reps) (circle : St_circle) (seg : St_seg) (sep : St_sep) (gamma : St_gamma) (two : St_two) (dict : LawsTranslation)
    (bridge : St_bridge) (chars : St_chars) (wt : St_wt) (seven : St_seven) (factor : St_factor) (fac : St_fac) (ev : St_ev) (inner : St_inner) (indRep : St_indRep)
    (ind : St_ind) (family : St_family) (arch : St_arch) (loc : St_local) (cmp : St_cmp) (div : St_div) (l2 : DeligneSerreDivisorComparison) (l3 : RankOneCompatibility) (l4 : HenniartIsometry) (l5 : BrauerInductionReduction)
    (l6 : CuspidalSupportCharacter) (small : St_small) (fin : St_fin) (outer : St_outer) (root : St_root) (corr : CorrespondenceOfCompatibility) (tr : St_transfers) (fu : St_functoriality) : LocalGlobal := by
  refine ⟨LocalCoefficients.recs K.supercuspidalCorrespondence₅, fun D hD => ?_⟩
  have B : Base D := ⟨K, hD, weil D, fun k => reps D k _, reps, fun k _ => dict K D (weil D) k (hD k _), circle, seg, bridge, chars, wt, factor⟩
  have c := cmp two gamma arch chars bridge loc K
  have d := div seg sep gamma arch chars bridge loc K c
  have L : (fam D B.weil).All (fam D B.weil).Laws := fun k _ => family ev inner indRep ind D B k
  have h3 := l3 chars bridge K _ L
  have h6 := l6 chars K (l5 chars K fun k _ => (h3 k).2.1) _ L h3 (l4 sep chars K _ L (l2 seg sep chars bridge loc K d _ L) h3)
  have cA : Compatibility D := fun k _ A n ρ h =>
    ⟨(fin ev seven small D B h6 k A n ρ h).1, (inner D B k A).1 h.1, (fin ev seven small D B h6 k A n ρ h).2, (inner D B k A).2 n ρ h, outer inner loc d D B k A n ρ h⟩
  obtain ⟨c1, c2, c3⟩ := corr small D B cA
  obtain ⟨t1, t2, t3, t4⟩ := tr indRep D B cA c1
  obtain ⟨r1, r2⟩ := root two gamma arch loc ev fac small c d D B h6 cA
  exact ⟨cA, c1, c2, c3, fu indRep D B cA, t1, t2, t3, t4, r1, r2⟩

end LocalLanglandsTheory
