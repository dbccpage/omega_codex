import Gln.Results.AllFields.NonSemisimple.Statement
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.FinitePlaces
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF lf)
open AutomorphicRepresentation (Fam Rep)
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry.Model (Geometric Isobaric Matching)
open SymmetricPowerDeduction.Loc (sup parameterDim Unlinked)
open AutomorphicComparison (Rp GLv Quo IsSubquotientRep)
open SymplecticTransfer (rt)
open RamanujanSelberg (GK)
open InducedModule (globalInducedModule localInducedModule finitePlaceProjection ForAllCuspidalTuples)

section
variable {x : WeilDeligneTheory.Pt}
def cut (j : ℕ) (φ : WeilDeligneTheory.Par x) : WeilDeligneTheory.Par x := φ.bind fun a => (Multiset.range (a.1.2 + 1 - j)).map fun i : ℕ => ((a.1.1, 0), a.2 + (a.1.2 : ℝ) / 2 - i)
def Below (φ φ' : WeilDeligneTheory.Par x) : Prop := sup φ = sup φ' ∧ ∀ j, cut j φ ≤ cut j φ'
def Step (φ φ' : WeilDeligneTheory.Par x) : Prop :=
  ∃ (c d : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Sg x) (u t : WeilDeligneTheory.Par x), LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ Unlinked u ∧ sup u = sup (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ml [c, d]) ∧ φ = LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ml [c, d] + t ∧ φ' = u + t
end

def St_order : Prop := ∀ (x : WeilDeligneTheory.Pt) (φ φ' : WeilDeligneTheory.Par x), ((∀ j, cut j φ = cut j φ') → φ = φ') ∧
  (Below φ φ' → Relation.ReflTransGen Step φ φ' ∧ (∀ j, parameterDim (cut j φ) ≤ parameterDim (cut j φ')) ∧ ((∀ j, parameterDim (cut j φ) = parameterDim (cut j φ')) → φ = φ'))

def St_cut : Prop := ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n),
  (∀ j, (V.N ^ j).rank = parameterDim (cut (x := x) j V.par) ∧ ∀ V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n,
    (∀ w, WeilDeligneTheory.trOn (V.ρ w) (LinearMap.range (V.N ^ j).mulVecLin) = WeilDeligneTheory.trOn (V'.ρ w) (LinearMap.range (V'.N ^ j).mulVecLin)) → cut (x := x) j V.par = cut j V'.par) ∧
  ∀ (s : ℕ) (d : Fin s → ℕ) (e : (Σ i, Fin (d i)) ≃ Fin n) (U : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ (d i)),
    Blocks e V.N (fun i => (U i).N) → (∀ w, Blocks e (V.ρ w) fun i => (U i).ρ w) → Below (x := x) (∑ i, (U i).par) V.par

def St_subquotient : Prop := AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → ForAllCuspidalTuples fun K _ _ _ m h π => ∀ v (τ : Rp (GLv (Fin (∑ i, m i)) v)), τ.Good →
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* K) (π' : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (m i))) c, (∀ i, AutomorphicRepresentationsGL.IsConj σ (π' i) (π i)) → AutomorphicRepComparison.ExtendsToCompletion σ v c →
    Relation.ReflTransGen Step (∑ i, (π' i).par (WeilDeligneDictionary.ptOf σ v)) (AutomorphicRepresentationsGL.rec' (WeilDeligneDictionary.ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c τ)) → IsSubquotientRep (localInducedModule π h v) τ

def St_factor : Prop := ForAllCuspidalTuples fun K _ _ _ m h π => ∃ H : ∀ v, Module.End ℂ (localInducedModule π h v) →ₐ[ℂ] Module.End ℂ (globalInducedModule π),
  (∀ v g t, (∀ F, (t F).1 = rt g F.1) → ∀ f, (H v t f).1 = rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) f.1) ∧
  (∀ v t (f f' : globalInducedModule π), (AutomorphicRepComparison.AtI fun _ _ j => ∀ X, f'.1 = AutomorphicRepresentationsGL.lieDerivativeAlong j X f.1 → (H v t f').1 = AutomorphicRepresentationsGL.lieDerivativeAlong j X (H v t f).1) ∧
    (∀ k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K _, f'.1 = rt ((k, 1) : GK K _) f.1 → (H v t f').1 = rt ((k, 1) : GK K _) (H v t f).1) ∧
    ∀ g, finitePlaceProjection v ((1, g) : GK K (∑ i, m i)) = 1 → f'.1 = rt ((1, g) : GK K _) f.1 → (H v t f').1 = rt ((1, g) : GK K _) (H v t f).1) ∧
  (∀ v w s t, v ≠ w → Commute (H v s) (H w t)) ∧ ∀ v f, ∃ t, FiniteDimensional ℂ (LinearMap.range t) ∧ H v t f = f

def St_constituent : Prop := AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → ForAllCuspidalTuples fun K _ _ r m h π => ∀ y : Fin r → ℝ, (∀ i, AutomorphicRepComparison.HasDeterminantExponent (π i) (y i)) → Antitone y →
  ∀ (S : Finset (RamanujanSelberg.Pl K)) (τ : ∀ v, Rp (GLv (Fin (∑ i, m i)) v)), (∀ v ∈ S, (τ v).Good ∧ IsSubquotientRep (localInducedModule π h v) (τ v)) →
    ∃ V₀ V₁, AutomorphicRepComparison.IsIrreducibleAdelicSubquotient V₀ V₁ ∧ V₁ ≤ globalInducedModule π ∧ (∀ v ∈ S, AutomorphicRepComparison.IsSubquotientLocalComponent V₀ V₁ v (τ v).π) ∧
      (∀ v ∉ S, ∃ ρ : Rp (GLv (Fin (∑ i, m i)) v), ρ.Good ∧ AutomorphicRepComparison.IsSubquotientLocalComponent V₀ V₁ v ρ.π ∧ Quo (localInducedModule π h v) ρ) ∧ ∀ w, AutomorphicRepComparison.InfinitePlaceQuotientCondition π V₀ V₁ w

def St_realise : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ψ φ : Fam F r), Isobaric rec ψ .univ →
  (∀ τ, Nonempty ((ψ.inf τ).Equiv (φ.inf τ))) → (∀ᶠ v in cofinite, (ψ.fin v).Iso (φ.fin v)) →
  (∀ v (M : LocalCorrespondence.LocalFieldModel (lf v)), Below (M.par (ψ.fin v)) (M.par (φ.fin v))) → ∃ P : Rep F r, P.Rec rec φ

def St_support : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (m : Fin s → ℕ) (σ : ∀ i, Rep F (m i)),
  ((∀ i, (σ i).Cuspidal) → ∃ ψ : Fam F (∑ i, m i), ψ.Sum rec σ) ∧ ∀ ψ : Fam F (∑ i, m i), ψ.Sum rec σ → Isobaric rec ψ .univ ∧ (∀ ψ', ψ.Iso ψ' → ψ'.Sum rec σ) ∧
    ∀ (P : Rep F (∑ i, m i)) φ, P.Constituent σ → P.Rec rec φ → (∀ v, (φ.fin v).tr = (ψ.fin v).tr) ∧ ∀ᶠ v in cofinite, (φ.fin v).Iso (ψ.fin v)

def St_exact : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)),
  (∃ (s : ℕ) (d : Fin s → ℕ) (e : _) (τ : ∀ i, _ →* GL (Fin (d i)) _), HasPieces e ρ τ ∧ ∀ i, IsIrreducible (τ i) ∧ IsSemisimple (τ i)) ∧
  ∀ (s : ℕ) (d : Fin s → ℕ) (e) (τ : ∀ i, _ →* GL (Fin (d i)) _), HasPieces e ρ τ → (∀ g, (ρ g).val.charpoly = ∏ i, (τ i g).val.charpoly) ∧
    (Geometric ρ → (∀ i, Geometric (τ i)) ∧ ∀ v V, IsWeilDeligneAt ρ v V → ∃ U, (∀ i, IsWeilDeligneAt (τ i) v (U i)) ∧ Filtered e V U)

def St_models : Prop := ∀ (x : LF) (n : ℕ) (U : LocalCorrespondence.WD x n) (E : IntermediateField ℚ ℂ), (∀ L, E ≤ L → HasModel E U → HasModel L U) ∧
  (FiniteDimensional ℚ E → (∀ w, U.tr w ∈ E) → (∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ HasModel L U) ∧ (U.Unr → HasModel E U))

def St_iwahori : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (x : LF) (n : ℕ) (π : LocalCorrespondence.Irr x n), AutomorphicRepresentationsGL.Fixes π.rp (AutomorphicRepresentationsGL.Iw x.v n) ↔ (rec x n π).inv = ⊤

def St_rational : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
  (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r), Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ →
  (∀ (P : Rep F r) φ, P.Rec rec φ → Matching ι ρ φ → ∀ v, (φ.fin v).tr = (ψ.fin v).tr) → IsRational rec ι ρ ψ

end SectionsAndComplements.Close.Gs
