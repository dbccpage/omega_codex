import Gln.Reciprocity.RegularWeight.Families.Classicality.Statements
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.Integrality
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.Classicality.Lemmas
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Module
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PolynomialActionHighestWeight
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N d : ℕ}
def PolyAct (v : L.V) (μ : L.Emb → Fin N → ℤ) (δ : L.G N) (P : Fin d → MvPolynomial (L.Var N) O)
    (A : Matrix (Fin d) (Fin d) O) : Prop :=
  ∀ y y' u, LocalDataAtPrime.Dec δ y y' u → ∀ b, ((∏ e ∈ Finset.univ.filter (L.pl · = v), ∏ i, u e i ^ μ e i : Oˣ) : O) *
    MvPolynomial.eval y' (P b) = ∑ b', A b b' * MvPolynomial.eval y (P b')
def IsPolynomialLattice (v : L.V) (k : ℕ) (P : Fin d → MvPolynomial (L.Var N) O) : Prop :=
  (∀ b, ∀ x ∈ (P b).vars, L.pl x.1 = v) ∧ LinearIndependent O P ∧
    ∀ j : L.MonomialExponent N, (∀ x ∈ j.support, L.pl x.1 = v) → LocalDataAtPrime.deg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range P)
end
def Rep : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N k : ℕ) (v : L.V) (ιc : E →+* ℂ) (μ : L.Emb → Fin N → ℤ),
  (∀ e, L.pl e = v → ∀ i j : Fin N, i < j → μ e i + k ≤ μ e j) →
  ∃ (d : ℕ) (W : L.G N →* Matrix (Fin d) (Fin d) E) (W₀ : L.IwahoriDominantMonoid N →* Matrix (Fin d) (Fin d) O)
    (P : Fin d → MvPolynomial (L.Var N) O), IsAlgW ιc v μ W ∧
    (∀ (δ : L.IwahoriDominantMonoid N) (a : L.V → Fin N → ℤ), (∀ w, Antitone (a w)) → ∀ x ∈ L.SemilocalIwahoriSubgroup N, ∀ y ∈ L.SemilocalIwahoriSubgroup N, (δ : L.G N) = x * L.tor a * y →
      W δ = (∏ e ∈ Finset.univ.filter (L.pl · = v), L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ ∑ i, μ e i * a v i) •
        (W₀ δ).map (algebraMap O E)) ∧
    (∀ x : L.G N, (∀ i j, (x v).val i j ∈ L.Ov v ∧ (x v)⁻¹.val i j ∈ L.Ov v) → ∀ a b, W x a b ∈ (algebraMap O E).range) ∧
    IsPolynomialLattice v k P ∧ ∀ δ : L.IwahoriDominantMonoid N, PolyAct v μ (δ : L.G N) P (W₀ δ)
def Mod : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Γ σ : Type) [Group Γ] (P : HeckeMonoidDatum Γ (L.G N) σ) β η
  (𝔞 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (B : Type) [CommRing B] [IsLocalRing B] [Algebra O B]
  (ev : PowerSeries O →ₐ[O] O) (r k : ℕ) (v : L.V) (a₀ : σ) (ex : L.V → Fin N → ℤ) (M : ProfiniteCoefficientModule B P.Δ),
  P.K = L.SemilocalIwahoriSubgroup N → P.Δ = L.IwahoriDominantMonoid N → LocalDataAtPrime.Pts β η 𝔞 → ev PowerSeries.X = p * r → CompleteLocalCoefficient B (algebraMap O B ϖ) →
  IsMono 𝔞 ((algebraMap O B).comp (ev : PowerSeries O →+* O)) Set.univ M → (P.t a₀ : L.G N) = L.tor ex → (∀ w, StrictAnti (ex w)) →
  (∀ e, L.pl e = v → ∀ i j : Fin N, i < j → (β e i + p * r * η e i) + k ≤ β e j + p * r * η e j) →
  ∀ (d : ℕ) (W₀ : P.Δ →* Matrix (Fin d) (Fin d) O) (Pb : Fin d → MvPolynomial (L.Var N) O), IsPolynomialLattice v k Pb →
  (∀ δ : P.Δ, PolyAct v (fun e i => β e i + p * r * η e i) (δ : L.G N) Pb (W₀ δ)) →
  ∃ (M' : ProfiniteCoefficientModule B P.Δ) (g : M.X →ₗ[B] (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X)
    (hg : ∀ δ x, g (M.act δ x) = ProfiniteCoefficientModule.act _ δ (g x)),
    (∀ δ : P.Δ, (∀ w ≠ v, (δ : L.G N) w = 1) → M'.act δ = 1) ∧ IsTopologicallyNilpotentOn (maximalIdeal B) M' ∧
    (∀ i, ∃ j, ∀ δ : P.Δ, LocalDataAtPrime.Deep {w | w ≠ v} j (δ : L.G N) → (δ : L.G N) ∈ L.SemilocalIwahoriSubgroup N → ∀ x, M'.act δ x - x ∈ M'.F i) ∧
    (∃ c : ℕ, ∀ y : (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X, ∃ x, g x = (p : B) ^ c • y) ∧ (∀ i, ∃ j, M.F j ≤ (ProfiniteCoefficientModule.F _ i).comap g) ∧
    (∀ i, ∃ j, (ProfiniteCoefficientModule.F _ j).comap g ≤ M.F i ⊔ LinearMap.ker g) ∧
    SmP P a₀ (algebraMap O B ϖ) k (filteredSubmodule₂ M (LinearMap.ker g) fun δ x hx => by
      rw [LinearMap.mem_ker, hg, LinearMap.mem_ker.1 hx, map_zero])
def MinorModelIrreducible : Prop := ∀ (n d : ℕ) (lam : Fin n → ℤ) (Q : Fin d → (MinorMonomialLattice.UpperUnitriangularMatrix n ℂ → ℂ)) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ), Antitone lam →
  LinearIndependent ℂ Q → Submodule.span ℂ (Set.range Q) = MinorMonomialLattice.MinorMonomialSpan (F := ℂ) ℂ (MinorMonomialLattice.wMult lam) →
  (∀ (g : GL (Fin n) ℂ) (m m' : MinorMonomialLattice.UpperUnitriangularMatrix n ℂ) (b : Matrix (Fin n) (Fin n) ℂ), b.IsLowerTriangular → (∀ i, b i i ≠ 0) →
    g.val * m.1 = m'.1 * b → ∀ c, (∏ i, b i i ^ lam i.rev) * Q c m' = ∑ c', ξ g c c' * Q c' m) → DefiniteUnitaryGroup.IsHighestWeightRep lam ξ
end PolynomialActionHighestWeight
end Classicality
namespace Classicality
namespace PolynomialActionHighestWeight
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N d : ℕ}
abbrev OffPlaceMonomial (L : LocalDataAtPrime p O E) (N : ℕ) (v : L.V) : Type := {j : L.MonomialExponent N // ∀ x ∈ j.support, L.pl x.1 ≠ v}
def vPt (v : L.V) (j : L.MonomialExponent N) : L.MonomialExponent N := j.filter fun x => L.pl x.1 = v
def offPt (v : L.V) (j : L.MonomialExponent N) : OffPlaceMonomial L N v :=
  ⟨j.filter fun x => L.pl x.1 ≠ v, fun x hx => by rw [Finsupp.support_filter, Finset.mem_filter] at hx; exact hx.2⟩
def ActionFactorisationAtPlace {Δ : Type} (v : L.V) (a : Δ → L.MonomialExponent N → L.MonomialExponent N → PowerSeries O) (b : Δ → OffPlaceMonomial L N v → OffPlaceMonomial L N v → PowerSeries O)
    (ev : PowerSeries O →+* O) (W₀ : Δ → Matrix (Fin d) (Fin d) O) (P : Fin d → MvPolynomial (L.Var N) O) : Prop :=
  ∀ δ c (j' : OffPlaceMonomial L N v) (l : L.MonomialExponent N), ∑ jv ∈ (P c).support, MvPolynomial.coeff jv (P c) * ev (a δ (jv + j'.1) l) =
    ∑ c', W₀ δ c c' * MvPolynomial.coeff (vPt v l) (P c') * ev (b δ j' (offPt v l))
end
def Off : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Γ σ : Type) [Group Γ] (P : HeckeMonoidDatum Γ (L.G N) σ) β η
  (𝔞 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (B : Type) [CommRing B] [IsLocalRing B] [Algebra O B]
  (ev : PowerSeries O →ₐ[O] O) (r k : ℕ) (v : L.V) (a₀ : σ) (ex : L.V → Fin N → ℤ),
  P.K = L.SemilocalIwahoriSubgroup N → P.Δ = L.IwahoriDominantMonoid N → LocalDataAtPrime.Pts β η 𝔞 → ev PowerSeries.X = p * r → CompleteLocalCoefficient B (algebraMap O B ϖ) →
  (P.t a₀ : L.G N) = L.tor ex → (∀ w, StrictAnti (ex w)) →
  (∀ e, L.pl e = v → ∀ i j : Fin N, i < j → (β e i + p * r * η e i) + k ≤ β e j + p * r * η e j) →
  ∀ (d : ℕ) (W₀ : P.Δ →* Matrix (Fin d) (Fin d) O) (Pb : Fin d → MvPolynomial (L.Var N) O), IsPolynomialLattice v k Pb →
  (∀ δ : P.Δ, PolyAct v (fun e i => β e i + p * r * η e i) (δ : L.G N) Pb (W₀ δ)) →
  ∃ (𝔟 : MonoidActionMatrices (PowerSeries O) P.Δ (OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C) (M' : ProfiniteCoefficientModule B P.Δ),
    IsMono 𝔟 ((algebraMap O B).comp (ev : PowerSeries O →+* O)) Set.univ M' ∧
    (∀ δ : P.Δ, (∀ w ≠ v, (δ : L.G N) w = 1) → M'.act δ = 1) ∧ IsTopologicallyNilpotentOn (maximalIdeal B) M' ∧
    (∀ i, ∃ j, ∀ δ : P.Δ, LocalDataAtPrime.Deep {w | w ≠ v} j (δ : L.G N) → (δ : L.G N) ∈ L.SemilocalIwahoriSubgroup N → ∀ x, M'.act δ x - x ∈ M'.F i) ∧
    ActionFactorisationAtPlace v 𝔞.a 𝔟.a (ev : PowerSeries O →+* O) W₀ Pb ∧
    (∀ j l, j ≠ l → 𝔞.a (P.t a₀) j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a (P.t a₀) j j
def Res : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Γ σ : Type) [Group Γ] (P : HeckeMonoidDatum Γ (L.G N) σ)
  (𝔞 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (B : Type) [CommRing B] [IsLocalRing B] [Algebra O B]
  (ev : PowerSeries O →ₐ[O] O) (k : ℕ) (v : L.V) (a₀ : σ) (M : ProfiniteCoefficientModule B P.Δ), CompleteLocalCoefficient B (algebraMap O B ϖ) →
  IsMono 𝔞 ((algebraMap O B).comp (ev : PowerSeries O →+* O)) Set.univ M →
  ∀ (d : ℕ) (W₀ : P.Δ →* Matrix (Fin d) (Fin d) O) (Pb : Fin d → MvPolynomial (L.Var N) O)
    (𝔟 : MonoidActionMatrices (PowerSeries O) P.Δ (OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C) (M' : ProfiniteCoefficientModule B P.Δ),
  IsPolynomialLattice v k Pb → IsMono 𝔟 ((algebraMap O B).comp (ev : PowerSeries O →+* O)) Set.univ M' →
  ActionFactorisationAtPlace v 𝔞.a 𝔟.a (ev : PowerSeries O →+* O) W₀ Pb →
  (∀ j l, j ≠ l → 𝔞.a (P.t a₀) j l = 0) → (∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a (P.t a₀) j j) →
  ∃ (g : M.X →ₗ[B] (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X)
    (hg : ∀ δ x, g (M.act δ x) = ProfiniteCoefficientModule.act _ δ (g x)),
    (∃ c : ℕ, ∀ y : (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X, ∃ x, g x = (p : B) ^ c • y) ∧
    (∀ i, ∃ j, M.F j ≤ (ProfiniteCoefficientModule.F _ i).comap g) ∧ (∀ i, ∃ j, (ProfiniteCoefficientModule.F _ j).comap g ≤ M.F i ⊔ LinearMap.ker g) ∧
    SmP P a₀ (algebraMap O B ϖ) k (filteredSubmodule₂ M (LinearMap.ker g) fun δ x hx => by
      rw [LinearMap.mem_ker, hg, LinearMap.mem_ker.1 hx, map_zero])
end PolynomialActionHighestWeight
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
def eraseComponent₂ (v : L.V) (g : L.G N) : L.G N := Function.update g v 1
end
def OffPlaceMemMonoid : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : LocalDataAtPrime p O E) (N : ℕ) (v : L.V), ∀ g ∈ L.IwahoriDominantMonoid N, eraseComponent₂ v g ∈ L.IwahoriDominantMonoid N
def ResEx : Prop := ∀ (B₀ Δ Mo : Type) [CommRing B₀] [Monoid Δ] (ϖ : B₀) (deg : Mo → ℕ) (C : ℕ) (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C)
  (φ : Δ →* Δ) (Q : Mo → Prop), (∀ δ j l, Q j → ¬ Q l → 𝔞.a (φ δ) j l = 0) →
  ∃ 𝔟 : MonoidActionMatrices B₀ Δ {j // Q j} ϖ (fun j => deg j.1) C, ∀ δ j l, 𝔟.a δ j l = 𝔞.a (φ δ) j.1 l.1
def DeepRes : Prop := ∀ (B₀ B Δ Mo : Type) [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] (ϖ : B₀) (deg : Mo → ℕ)
  (C : ℕ) (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (φ : Δ →* Δ) (Q : Mo → Prop)
  (𝔟 : MonoidActionMatrices B₀ Δ {j // Q j} ϖ (fun j => deg j.1) C) (M₀ M' : ProfiniteCoefficientModule B Δ), CompleteLocalCoefficient B (f ϖ) →
  (∀ δ j l, Q j → ¬ Q l → 𝔞.a (φ δ) j l = 0) → (∀ δ j l, 𝔟.a δ j l = 𝔞.a (φ δ) j.1 l.1) →
  IsMono 𝔞 f Set.univ M₀ → IsMono 𝔟 f Set.univ M' → ∀ δ i, (∀ x, M₀.act (φ δ) x - x ∈ M₀.F i) → ∀ x, M'.act δ x - x ∈ M'.F i
def ActOne : Prop := ∀ (B₀ B Δ Mo : Type) [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] (ϖ : B₀) (deg : Mo → ℕ)
  (C : ℕ) (𝔟 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* B) (M : ProfiniteCoefficientModule B Δ) (δ : Δ), CompleteLocalCoefficient B (f ϖ) → IsMono 𝔟 f Set.univ M →
  (∀ j l, 𝔟.a δ j l = 𝔟.a 1 j l) → M.act δ = 1
def Vanish : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Δ : Submonoid (L.G N)) β η
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (v : L.V), LocalDataAtPrime.Pts β η 𝔞 → T.PtsId →
  ∀ δ : Δ, (δ : L.G N) v = 1 → ∀ j l, (∀ x ∈ j.support, L.pl x.1 ≠ v) → ¬ (∀ x ∈ l.support, L.pl x.1 ≠ v) → 𝔞.a δ j l = 0
def Fac : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C d : ℕ) (Δ : Submonoid (L.G N)) β η
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (v : L.V) (ev : PowerSeries O →ₐ[O] O) (r : ℕ)
  (Pb : Fin d → MvPolynomial (L.Var N) O) (δ δ' : Δ) (A : Matrix (Fin d) (Fin d) O), LocalDataAtPrime.Pts β η 𝔞 → T.PtsId →
  ev PowerSeries.X = p * r → (∀ b, ∀ x ∈ (Pb b).vars, L.pl x.1 = v) →
  PolynomialActionHighestWeight.PolyAct v (fun e i => β e i + p * r * η e i) (δ : L.G N) Pb A → (δ' : L.G N) = eraseComponent₂ v δ →
  ∀ c (j' : PolynomialActionHighestWeight.OffPlaceMonomial L N v) (l : L.MonomialExponent N),
    ∑ jv ∈ (Pb c).support, MvPolynomial.coeff jv (Pb c) * (ev : PowerSeries O →+* O) (𝔞.a δ (jv + j'.1) l) =
      ∑ c', A c c' * MvPolynomial.coeff (PolynomialActionHighestWeight.vPt v l) (Pb c') * (ev : PowerSeries O →+* O) (𝔞.a δ' j'.1 (PolynomialActionHighestWeight.offPt v l).1)
def DominantTorusDiagonal : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Δ : Submonoid (L.G N)) β η
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (t : Δ) (ex : L.V → Fin N → ℤ),
  Δ = L.IwahoriDominantMonoid N → LocalDataAtPrime.Pts β η 𝔞 → T.PtsId → T.LocalIwahoriFactorisation → (t : L.G N) = L.tor ex → (∀ w, StrictAnti (ex w)) →
  (∀ j l, j ≠ l → 𝔞.a t j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a t j j
section asm
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
theorem eraseComponent_one (v : L.V) : eraseComponent₂ v (1 : L.G N) = 1 := by
  funext w
  rcases eq_or_ne w v with rfl | h
  · simp [eraseComponent₂]
  · simp [eraseComponent₂, Function.update_of_ne h]
theorem eraseComponent_mul (v : L.V) (g h : L.G N) : eraseComponent₂ v (g * h) = eraseComponent₂ v g * eraseComponent₂ v h := by
  funext w
  rcases eq_or_ne w v with rfl | hw
  · simp [eraseComponent₂]
  · simp [eraseComponent₂, Function.update_of_ne hw]
theorem eraseComponent_self (v : L.V) (g : L.G N) : eraseComponent₂ v g v = 1 := by simp [eraseComponent₂]
theorem eraseComponent_eq_one (v : L.V) (g : L.G N) (h : ∀ w ≠ v, g w = 1) : eraseComponent₂ v g = 1 := by
  funext w
  rcases eq_or_ne w v with rfl | hw
  · simp [eraseComponent₂]
  · simp [eraseComponent₂, Function.update_of_ne hw, h w hw]
theorem eraseComponent_deep (v : L.V) (g : L.G N) (k : ℕ) (h : LocalDataAtPrime.Deep {w | w ≠ v} k g) : LocalDataAtPrime.Deep Set.univ k (eraseComponent₂ v g) := by
  intro w _ i j
  rcases eq_or_ne w v with rfl | hw
  · simp [eraseComponent₂]
  · simpa [eraseComponent₂, Function.update_of_ne hw] using h w hw i j
end asm
theorem off_of (hDl : OffPlaceMemMonoid) (hRes : ResEx) (hDeepLevelStatement : DeepRes) (hOne : ActOne) (hVan : Vanish) (hFac : Fac) (hTor : DominantTorusDiagonal)
    (hPts : T.PtsId) (hIw : T.LocalIwahoriFactorisation) (hMC : T.MonomialModuleContinuity) : PolynomialActionHighestWeight.Off := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C Γ σ _ P β η 𝔞 B _ _ _ ev r k v a₀ ex hK hΔ hP hev hB ht hex hgap d W₀ Pb hLat hAct
  have hmem : ∀ δ : P.Δ, eraseComponent₂ v (δ : L.G N) ∈ P.Δ := fun δ => by
    have h0 : (δ : L.G N) ∈ L.IwahoriDominantMonoid N := by rw [← hΔ]; exact δ.2
    have h1 := hDl p O E L N v _ h0
    rw [← hΔ] at h1
    exact h1
  let φ : P.Δ →* P.Δ :=
    { toFun := fun δ => ⟨eraseComponent₂ v (δ : L.G N), hmem δ⟩
      map_one' := Subtype.ext (eraseComponent_one v)
      map_mul' := fun a b => Subtype.ext (eraseComponent_mul v _ _) }
  have hφ : ∀ δ, ((φ δ : P.Δ) : L.G N) = eraseComponent₂ v (δ : L.G N) := fun δ => rfl
  have hvan : ∀ δ (j l : L.MonomialExponent N), (∀ x ∈ j.support, L.pl x.1 ≠ v) → ¬ (∀ x ∈ l.support, L.pl x.1 ≠ v) → 𝔞.a (φ δ) j l = 0 :=
    fun δ j l hj hl => hVan p O E ϖ L hO N C P.Δ β η 𝔞 v hP hPts (φ δ) (by rw [hφ]; exact eraseComponent_self v _) j l hj hl
  obtain ⟨𝔟, h𝔟⟩ := hRes (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C 𝔞 φ _ hvan
  let f : PowerSeries O →+* B := (algebraMap O B).comp (ev : PowerSeries O →+* O)
  have hf : f (PowerSeries.C ϖ) = algebraMap O B ϖ := by
    show algebraMap O B (ev (PowerSeries.C ϖ)) = _
    congr 1
    exact ev.commutes ϖ
  have hG : CompleteLocalCoefficient B (f (PowerSeries.C ϖ)) := hf ▸ hB
  obtain ⟨M₀, hM₀⟩ := (monoA_holds (PowerSeries O) B P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C 𝔞 f hG).1
  have hA' := monoA_holds (PowerSeries O) B P.Δ _ (PowerSeries.C ϖ) _ C 𝔟 f hG
  obtain ⟨M', hM'⟩ := hA'.1
  refine ⟨𝔟, M', hM', ?_, (hA'.2.2.1 Set.univ M' hM').1, ?_, ?_, hTor p O E ϖ L hO N C P.Δ β η 𝔞 (P.t a₀) ex hΔ hP hPts hIw ht hex⟩
  · intro δ hδ
    refine hOne _ B P.Δ _ _ _ C 𝔟 f M' δ hG hM' fun j l => ?_
    rw [h𝔟, h𝔟, map_one]
    congr 1
    exact Subtype.ext ((hφ δ).trans (eraseComponent_eq_one v _ hδ))
  · intro i
    obtain ⟨j, hj⟩ := hMC p O E ϖ L hO N C P.Δ β η 𝔞 B f M₀ hP hG hM₀ i
    refine ⟨j, fun δ hD _ x => hDeepLevelStatement _ B P.Δ _ _ _ C 𝔞 f φ _ 𝔟 M₀ M' hG hvan h𝔟 hM₀ hM' δ i (fun y => hj (φ δ) ?_ y) x⟩
    rw [hφ]
    exact eraseComponent_deep v _ j hD
  · intro δ c j' l
    have := hFac p O E ϖ L hO N C d P.Δ β η 𝔞 v ev r Pb δ (φ δ) (W₀ δ) hP hPts hev hLat.1 (hAct δ) rfl c j' l
    rw [this]
    simp only [h𝔟]
end OffPlaceComponent
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace DecompositionUniqueness
section mat
variable {E : Type} [Field E] {N : ℕ}
theorem uniq_mat {A A' b b' : Matrix (Fin N) (Fin N) E} (hA : A.IsUpperTriangular) (hA1 : ∀ i, A i i = 1)
    (hA' : A'.IsUpperTriangular) (hA1' : ∀ i, A' i i = 1) (hb : b.IsLowerTriangular) (hb0 : ∀ i, b i i ≠ 0)
    (hb' : b'.IsLowerTriangular) (h : A * b = A' * b') : A = A' ∧ b = b' := by
  have dA' : IsUnit A'.det := by
    rw [Matrix.det_of_isUpperTriangular hA']
    simp [hA1']
  have db : IsUnit b.det := by
    rw [Matrix.det_of_isLowerTriangular b hb]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hb0 i).isUnit
  letI := A'.invertibleOfIsUnitDet dA'
  letI := b.invertibleOfIsUnitDet db
  set U := A'⁻¹ * A with hU
  have hUu : U.IsUpperTriangular := (Matrix.blockTriangular_inv_of_blockTriangular hA').mul hA
  have hUb : U * b = b' := by
    rw [hU, Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hUl : U.IsLowerTriangular := by
    have : U = b' * b⁻¹ := by rw [← hUb, Matrix.mul_inv_cancel_right_of_invertible]
    rw [this]
    exact hb'.mul (Matrix.blockTriangular_inv_of_blockTriangular hb)
  have hoff : ∀ i j, i ≠ j → U i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hUl (show OrderDual.toDual j < OrderDual.toDual i from h1)
    · exact hUu (show id j < id i from h1)
  have hAU : A = A' * U := by rw [hU, Matrix.mul_inv_cancel_left_of_invertible]
  have hent : ∀ i j, (A' * U) i j = A' i j * U j j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk
      rw [hoff k j hk, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hU1 : U = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · have := hent i i
      rw [← hAU, hA1, hA1', one_mul] at this
      rw [Matrix.one_apply_eq, ← this]
    · rw [hoff i j hij, Matrix.one_apply_ne hij]
  refine ⟨by rw [hAU, hU1, Matrix.mul_one], by rw [← hUb, hU1, Matrix.one_mul]⟩
end mat
section loc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
theorem embedding_uniformizer_ne_zero₂ (e : L.Emb) : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ≠ 0 := by
  intro h
  exact (L.ϖ (L.pl e)).ne_zero ((L.τ e : L.K (L.pl e) →+* E).injective (by rw [map_zero]; exact h))
theorem unit_ne (w : Oˣ) : algebraMap O E (w : O) ≠ 0 := (w.isUnit.map (algebraMap O E)).ne_zero
theorem zpow_unit (hinj : Function.Injective (algebraMap O E)) (e : L.Emb) (m : ℤ) (w : Oˣ)
    (h : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ m = algebraMap O E w) : m = 0 := by
  obtain ⟨y₀, hy₀⟩ := L.τint e _ (L.mem (L.pl e)).1
  have hnu := L.τϖ e y₀ hy₀
  have ht := embedding_uniformizer_ne_zero₂ (L := L) e
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, ← hy₀, ← map_pow] at h
    have h1 := hinj h
    rcases n with _ | n
    · rfl
    · exact absurd ((isUnit_pow_iff (Nat.succ_ne_zero n)).1 (h1 ▸ w.isUnit)) hnu
  · rw [zpow_neg, zpow_natCast] at h
    have h2 : algebraMap O E (y₀ ^ n * w) = 1 := by
      rw [map_mul, map_pow, hy₀, ← h, mul_inv_cancel₀ (pow_ne_zero _ ht)]
    rw [← map_one (algebraMap O E)] at h2
    have h3 : IsUnit (y₀ ^ n) := IsUnit.of_mul_eq_one _ (hinj h2)
    rcases n with _ | n
    · rfl
    · exact absurd ((isUnit_pow_iff (Nat.succ_ne_zero n)).1 h3) hnu
theorem pow_unit_eq (hinj : Function.Injective (algebraMap O E)) (e : L.Emb) {k k' : ℤ} {u u' : Oˣ}
    (h : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k * algebraMap O E u = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k' * algebraMap O E u') :
    u = u' := by
  have ht := embedding_uniformizer_ne_zero₂ (L := L) e
  have hU := unit_ne (E := E) u
  have hinv : algebraMap O E ((u⁻¹ : Oˣ) : O) = (algebraMap O E u)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have e1 : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k =
      L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k' * algebraMap O E u' * (algebraMap O E u)⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ hU, mul_one]
  have key : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ (k - k') = algebraMap O E ((u' * u⁻¹ : Oˣ) : O) := by
    rw [zpow_sub₀ ht, e1, Units.val_mul, map_mul, hinv, mul_assoc, mul_div_cancel_left₀ _ (zpow_ne_zero _ ht)]
  have hk : k = k' := by have := zpow_unit hinj e _ _ key; omega
  subst hk
  exact Units.ext (hinj (mul_left_cancel₀ (zpow_ne_zero _ ht) h))
end loc
section dec
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
theorem uni_up (z : L.Var N → O) (e : L.Emb) : ((upperUnipotentMatrix fun x => z (e, x)).map (algebraMap O E)).IsUpperTriangular := by
  intro i j hji
  have h1 : ¬ i < j := not_lt.2 (le_of_lt hji)
  have h2 : i ≠ j := ne_of_gt hji
  simp [upperUnipotentMatrix, h1, h2]
theorem uni_one (z : L.Var N → O) (e : L.Emb) (i : Fin N) : ((upperUnipotentMatrix fun x => z (e, x)).map (algebraMap O E)) i i = 1 := by
  simp [upperUnipotentMatrix]
theorem dec_uniq (hinj : Function.Injective (algebraMap O E)) {δ δ' : L.G N} {y ŷ y' ŷ' : L.Var N → O}
    {u û : L.Emb → Fin N → Oˣ} (e : L.Emb) (hδ : δ (L.pl e) = δ' (L.pl e)) (hy : ∀ x, y (e, x) = ŷ (e, x))
    (hD : LocalDataAtPrime.Dec δ y y' u) (hD' : LocalDataAtPrime.Dec δ' ŷ ŷ' û) : (∀ x, y' (e, x) = ŷ' (e, x)) ∧ u e = û e := by
  obtain ⟨b, k, hb, hbd, hbe⟩ := hD e
  obtain ⟨b', k', hb', hbd', hbe'⟩ := hD' e
  have hn : (upperUnipotentMatrix fun x => y (e, x)) = upperUnipotentMatrix fun x => ŷ (e, x) := by simp only [hy]
  have h : (upperUnipotentMatrix fun x => y' (e, x)).map (algebraMap O E) * b = (upperUnipotentMatrix fun x => ŷ' (e, x)).map (algebraMap O E) * b' := by
    rw [← hbe, ← hbe', hδ, hn]
  have hb0 : ∀ i, b i i ≠ 0 := fun i => by
    rw [hbd]
    exact mul_ne_zero (zpow_ne_zero _ (embedding_uniformizer_ne_zero₂ e)) (unit_ne _)
  obtain ⟨hA, hB⟩ := uniq_mat (uni_up y' e) (uni_one y' e) (uni_up ŷ' e) (uni_one ŷ' e) (fun i j hij => hb i j hij) hb0
    (fun i j hij => hb' i j hij) h
  refine ⟨fun x => hinj ?_, funext fun i => pow_unit_eq hinj e (k := k i) (k' := k' i) ?_⟩
  · have := congrFun (congrFun hA x.1.1) x.1.2
    simpa [upperUnipotentMatrix, x.2] using this
  · rw [← hbd, ← hbd', hB]
theorem dec_triv (y : L.Var N → O) : LocalDataAtPrime.Dec (1 : L.G N) y y (fun _ _ => 1) := fun e =>
  ⟨1, fun _ => 0, fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), fun i => by simp, by simp⟩
theorem dec_one (hinj : Function.Injective (algebraMap O E)) {δ : L.G N} {y y' : L.Var N → O}
    {u : L.Emb → Fin N → Oˣ} (e : L.Emb) (hδ : δ (L.pl e) = 1) (hD : LocalDataAtPrime.Dec δ y y' u) :
    (∀ x, y' (e, x) = y (e, x)) ∧ u e = fun _ => 1 :=
  dec_uniq hinj e hδ (fun _ => rfl) hD (dec_triv y)
end dec
end DecompositionUniqueness
end OffPlaceComponent
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace PlaceMonomialVanishing
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
def mv (y : L.Var N → O) (l : L.MonomialExponent N) : O := l.prod fun x k => y x ^ k
theorem mv_off {v : L.V} {y z : L.Var N → O} {l : L.MonomialExponent N} (hl : ∀ x ∈ l.support, L.pl x.1 ≠ v)
    (hyz : ∀ x : L.Var N, L.pl x.1 ≠ v → y x = z x) : mv y l = mv z l :=
  Finsupp.prod_congr fun x hx => by rw [hyz x (hl x hx)]
theorem mv_zero {v : L.V} {z : L.Var N → O} {l : L.MonomialExponent N} (hl : ¬ ∀ x ∈ l.support, L.pl x.1 ≠ v)
    (hz : ∀ x : L.Var N, L.pl x.1 = v → z x = 0) : mv z l = 0 := by
  push_neg at hl
  obtain ⟨x, hx, hxv⟩ := hl
  exact Finset.prod_eq_zero hx (by show z x ^ l x = 0; rw [hz x hxv, zero_pow (Finsupp.mem_support_iff.1 hx)])
end
theorem vanish_holds : Vanish := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C Δ β η 𝔞 v hP hPts δ hδ j l hj hl
  have hinj : Function.Injective (algebraMap O E) := by
    have := hO.frac
    exact IsFractionRing.injective O E
  let c : L.MonomialExponent N → PowerSeries O := fun l => if ∀ x ∈ l.support, L.pl x.1 ≠ v then 0 else 𝔞.a δ j l
  have hfin : ∀ R : ℕ, {l | ¬ PowerSeries.C ϖ ^ R ∣ c l}.Finite := by
    intro R
    refine (𝔞.fin (LocalDataAtPrime.deg j + C * R)).subset fun l hl' => ?_
    by_contra hd
    apply hl'
    simp only [c]
    split_ifs
    · exact dvd_zero _
    · exact PhiModuleTheory.AdicSeparatedExtensionality.dvd_far 𝔞 δ hd
  have hpt : ∀ (y : L.Var N → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ,
      ∃ S₀ : Finset (L.MonomialExponent N), ∀ S ⊇ S₀, ϖ ^ R ∣ ∑ l ∈ S, ev (c l) * l.prod fun x k => y x ^ k := by
    intro y ev r hev R
    let y0 : L.Var N → O := fun x => if L.pl x.1 = v then 0 else y x
    obtain ⟨y', u, hD, hc⟩ := hP δ y
    obtain ⟨y0', u0, hD0, hc0⟩ := hP δ y0
    refine ⟨(𝔞.fin (LocalDataAtPrime.deg j + C * R)).toFinset, fun S hS => ?_⟩
    have hball : ∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R → l ∈ S := fun l hl => hS ((Set.Finite.mem_toFinset _).2 hl)
    have h1 := hc ev r hev j R S hball
    have h2 := hc0 ev r hev j R S hball
    have hu : u = u0 := funext fun e => by
      by_cases he : L.pl e = v
      · have he' : (δ : L.G N) (L.pl e) = 1 := by rw [he]; exact hδ
        rw [(DecompositionUniqueness.dec_one hinj e he' hD).2, (DecompositionUniqueness.dec_one hinj e he' hD0).2]
      · exact (DecompositionUniqueness.dec_uniq hinj e rfl (fun x => by simp [y0, he]) hD hD0).2
    have hyj : (j.prod fun x k => y' x ^ k) = j.prod fun x k => y0' x ^ k := Finsupp.prod_congr fun x hx => by
      rw [(DecompositionUniqueness.dec_uniq hinj x.1 rfl (fun z => by simp [y0, hj x hx]) hD hD0).1 x.2]
    have hsplit : ∑ l ∈ S, ev (c l) * (l.prod fun x k => y x ^ k) =
        (∑ l ∈ S, ev (𝔞.a δ j l) * (l.prod fun x k => y x ^ k)) - ∑ l ∈ S, ev (𝔞.a δ j l) * (l.prod fun x k => y0 x ^ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : ∀ x ∈ l.support, L.pl x.1 ≠ v
      · have hm : mv y l = mv y0 l := mv_off hl fun x hx => by simp [y0, hx]
        simp only [mv] at hm
        simp only [c, if_pos hl, map_zero, zero_mul]
        rw [hm, sub_self]
      · have hm : mv y0 l = 0 := mv_zero hl fun x hx => by simp [y0, hx]
        simp only [mv] at hm
        simp only [c, if_neg hl, hm, mul_zero, sub_zero]
    rw [hsplit]
    have := dvd_sub h1 h2
    rw [hu, hyj, sub_sub_sub_cancel_right] at this
    exact this
  have key := hPts p O E ϖ L hO (L.Var N) c hfin hpt l
  simp only [c] at key
  rwa [if_neg hl] at key
end PlaceMonomialVanishing
end OffPlaceComponent
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace PlaceMonomialSplitting
open PlaceMonomialVanishing
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
theorem deg_add (a b : L.MonomialExponent N) : LocalDataAtPrime.deg (a + b) = LocalDataAtPrime.deg a + LocalDataAtPrime.deg b := by
  unfold LocalDataAtPrime.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
theorem mv_add (y : L.Var N → O) (a b : L.MonomialExponent N) : mv y (a + b) = mv y a * mv y b := by
  unfold mv
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
theorem split (v : L.V) (l : L.MonomialExponent N) : PolynomialActionHighestWeight.vPt v l + (PolynomialActionHighestWeight.offPt v l).1 = l :=
  Finsupp.filter_pos_add_filter_neg l _
theorem vPt_add {v : L.V} {m lo : L.MonomialExponent N} (hm : ∀ x ∈ m.support, L.pl x.1 = v) (hlo : ∀ x ∈ lo.support, L.pl x.1 ≠ v) :
    PolynomialActionHighestWeight.vPt v (m + lo) = m := by
  unfold PolynomialActionHighestWeight.vPt
  rw [Finsupp.filter_add, (Finsupp.filter_eq_self_iff _ _).2 fun x hx => hm x (Finsupp.mem_support_iff.2 hx),
    (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => by
      by_contra h
      exact hlo x (Finsupp.mem_support_iff.2 h) hx, add_zero]
theorem offPt_add {v : L.V} {m lo : L.MonomialExponent N} (hm : ∀ x ∈ m.support, L.pl x.1 = v) (hlo : ∀ x ∈ lo.support, L.pl x.1 ≠ v) :
    (PolynomialActionHighestWeight.offPt v (m + lo)).1 = lo := by
  have h := split v (m + lo)
  rw [vPt_add hm hlo] at h
  exact add_left_cancel h
theorem deg_split (v : L.V) (l : L.MonomialExponent N) : LocalDataAtPrime.deg l = LocalDataAtPrime.deg (PolynomialActionHighestWeight.vPt v l) + LocalDataAtPrime.deg (PolynomialActionHighestWeight.offPt v l).1 := by
  conv_lhs => rw [← split v l]
  exact deg_add _ _
theorem mv_split (v : L.V) (y : L.Var N → O) (l : L.MonomialExponent N) : mv y l = mv y (PolynomialActionHighestWeight.vPt v l) * mv y (PolynomialActionHighestWeight.offPt v l).1 := by
  conv_lhs => rw [← split v l]
  exact mv_add _ _ _
end
end PlaceMonomialSplitting
end OffPlaceComponent
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace PointwiseInnerDivisibility
open PlaceMonomialVanishing PlaceMonomialSplitting
theorem ptsC (hPts : T.PtsId) {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field E] [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : LocalDataAtPrime p O E} (hO : CoefficientRingConditions p O E ϖ) {N : ℕ}
    (hfinD : ∀ D : ℕ, {l : L.MonomialExponent N | LocalDataAtPrime.deg l ≤ D}.Finite) (c : L.MonomialExponent N → O)
    (hfin : ∀ R : ℕ, ∃ D, ∀ l, ¬ ϖ ^ R ∣ c l → LocalDataAtPrime.deg l ≤ D)
    (hpt : ∀ (y : L.Var N → O) (R : ℕ), ∃ S₀ : Finset (L.MonomialExponent N), ∀ S ⊇ S₀, ϖ ^ R ∣ ∑ l ∈ S, c l * mv y l) :
    ∀ l, c l = 0 := by
  intro l
  have key := hPts p O E ϖ L hO (L.Var N) (fun l => PowerSeries.C (c l)) (fun R => ?_) (fun y ev r _ R => ?_) l
  · have h2 := congrArg (PowerSeries.coeff 0) key
    simpa using h2
  · obtain ⟨D, hD⟩ := hfin R
    refine (hfinD D).subset fun l hl => hD l fun h => hl ?_
    rw [← map_pow]
    exact map_dvd _ h
  · obtain ⟨S₀, h⟩ := hpt y R
    refine ⟨S₀, fun S hS => ?_⟩
    have hev : ∀ x : O, ev (PowerSeries.C x) = x := fun x => ev.commutes x
    simp only [hev]
    exact h S hS
section inner
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
theorem inner_dvd {Δ : Submonoid (L.G N)} {C : ℕ} {ϖ : O}
    (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (v : L.V) (ev : PowerSeries O →ₐ[O] O) (δ' : Δ)
    (j' : L.MonomialExponent N) (hvan : ∀ lo, ¬ (∀ x ∈ lo.support, L.pl x.1 ≠ v) → 𝔞.a δ' j' lo = 0)
    (y : L.Var N → O) (X : O) (R : ℕ)
    (hc : ∀ S : Finset (L.MonomialExponent N), (∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j' + C * R → l ∈ S) →
      ϖ ^ R ∣ ∑ l ∈ S, ev (𝔞.a δ' j' l) * mv y l - X)
    (P : MvPolynomial (L.Var N) O) (hPv : ∀ m ∈ P.support, ∀ x ∈ m.support, L.pl x.1 = v)
    (D : ℕ) (hD : P.support.sup LocalDataAtPrime.deg + (LocalDataAtPrime.deg j' + C * R) ≤ D) (S : Finset (L.MonomialExponent N))
    (hS : ∀ l, LocalDataAtPrime.deg l ≤ D → l ∈ S) :
    ϖ ^ R ∣ ∑ l ∈ S, coeff (PolynomialActionHighestWeight.vPt v l) P * ev (𝔞.a δ' j' (PolynomialActionHighestWeight.offPt v l).1) * mv y l - eval y P * X := by
  set F := fun l => coeff (PolynomialActionHighestWeight.vPt v l) P * ev (𝔞.a δ' j' (PolynomialActionHighestWeight.offPt v l).1) * mv y l with hF
  have s1 : ∑ l ∈ S.filter (fun l => PolynomialActionHighestWeight.vPt v l ∈ P.support), F l = ∑ l ∈ S, F l :=
    Finset.sum_filter_of_ne fun l _ h => by
      rw [mem_support_iff]
      intro h0
      apply h
      simp only [hF, h0, zero_mul]
  have s2 := Finset.sum_fiberwise_of_maps_to (s := S.filter (fun l => PolynomialActionHighestWeight.vPt v l ∈ P.support)) (t := P.support)
    (g := PolynomialActionHighestWeight.vPt v) (fun l hl => (Finset.mem_filter.1 hl).2) F
  rw [← s1, ← s2, MvPolynomial.eval_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m hm => ?_
  set fib := (S.filter (fun l => PolynomialActionHighestWeight.vPt v l ∈ P.support)).filter (fun l => PolynomialActionHighestWeight.vPt v l = m) with exists_place_above₆
  have s3 : ∑ l ∈ fib, F l = coeff m P * mv y m *
      ∑ l ∈ fib, ev (𝔞.a δ' j' (PolynomialActionHighestWeight.offPt v l).1) * mv y (PolynomialActionHighestWeight.offPt v l).1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlm : PolynomialActionHighestWeight.vPt v l = m := (Finset.mem_filter.1 hl).2
    simp only [hF]
    rw [mv_split v y l, hlm]
    ring
  rw [s3, show (∏ i ∈ m.support, y i ^ m i) = mv y m from rfl, ← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  have hinj : Set.InjOn (fun l => (PolynomialActionHighestWeight.offPt v l).1) (fib : Set (L.MonomialExponent N)) := by
    intro l₁ h₁ l₂ h₂ h
    simp only at h
    rw [← split v l₁, ← split v l₂, (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).2,
      (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).2, h]
  have e := Finset.sum_image (f := fun lo => ev (𝔞.a δ' j' lo) * mv y lo) hinj
  rw [← e]
  set Bn := (𝔞.fin (LocalDataAtPrime.deg j' + C * R)).toFinset.filter (fun lo => ¬ ∀ x ∈ lo.support, L.pl x.1 ≠ v) with hBn
  have hdis : Disjoint (fib.image (fun l => (PolynomialActionHighestWeight.offPt v l).1)) Bn := by
    rw [Finset.disjoint_left]
    intro lo h1 h2
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 h1
    exact (Finset.mem_filter.1 h2).2 (PolynomialActionHighestWeight.offPt v l).2
  have hz : ∑ lo ∈ Bn, ev (𝔞.a δ' j' lo) * mv y lo = 0 :=
    Finset.sum_eq_zero fun lo h => by rw [hvan lo (Finset.mem_filter.1 h).2, map_zero, zero_mul]
  have := hc (fib.image (fun l => (PolynomialActionHighestWeight.offPt v l).1) ∪ Bn) ?_
  · rwa [Finset.sum_union hdis, hz, add_zero] at this
  intro lo hlo
  by_cases hoff : ∀ x ∈ lo.support, L.pl x.1 ≠ v
  · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨m + lo, ?_, offPt_add (hPv m hm) hoff⟩)
    have hv : PolynomialActionHighestWeight.vPt v (m + lo) = m := vPt_add (hPv m hm) hoff
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hS _ ?_, by rw [hv]; exact hm⟩, hv⟩
    rw [deg_add]
    have := Finset.le_sup (f := LocalDataAtPrime.deg) hm
    omega
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hlo, hoff⟩)
end inner
end PointwiseInnerDivisibility
end OffPlaceComponent
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OnePlaceClassicality
theorem classicality_of_rep_of_mod (hR : PolynomialActionHighestWeight.Rep) (hM : PolynomialActionHighestWeight.Mod) : T.ClS := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C Γ σ _ P β η 𝔞 B _ _ _ ev r k v ιc a₀ ex M hK hΔ hPts hev hB hmono ht hex hgap
  obtain ⟨d, W, W₀, Pb, hW, htor, hint, hlat, hact⟩ :=
    hR p O E ϖ L hO N k v ιc (fun e i => β e i + p * r * η e i) hgap
  obtain ⟨M', g, hg, h1, h2, h3, h4, h5, h6, h7⟩ := hM p O E ϖ L hO N C Γ σ P β η 𝔞 B ev r k v a₀ ex M hK hΔ hPts hev hB
    hmono ht hex hgap d (W₀.comp (Submonoid.inclusion hΔ.le)) Pb hlat (fun δ => hact (Submonoid.inclusion hΔ.le δ))
  exact ⟨d, W, W₀.comp (Submonoid.inclusion hΔ.le), M', g, hg, hW, fun δ a ha x hx y hy h => htor (Submonoid.inclusion hΔ.le δ) a ha x hx y hy h,
    h1, h2, h3, hint, h4, h5, h6, h7⟩
end OnePlaceClassicality
end Classicality
namespace Classicality
namespace OnePlaceClassicality
theorem mod_of (hO : PolynomialActionHighestWeight.Off) (hR : PolynomialActionHighestWeight.Res) : PolynomialActionHighestWeight.Mod := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hOk N C Γ σ _ P β η 𝔞 B _ _ _ ev r k v a₀ ex M hK hΔ hPts hev hB hmono ht hex hgap d W₀ Pb
    hlat hact
  obtain ⟨𝔟, M', hM', h1, h2, h3, hfac, hdg, hdv⟩ :=
    hO p O E ϖ L hOk N C Γ σ P β η 𝔞 B ev r k v a₀ ex hK hΔ hPts hev hB ht hex hgap d W₀ Pb hlat hact
  obtain ⟨g, hg, h4, h5, h6, h7⟩ := hR p O E ϖ L hOk N C Γ σ P 𝔞 B ev k v a₀ M hB hmono d W₀ Pb 𝔟 M' hlat hM' hfac hdg hdv
  exact ⟨M', g, hg, h1, h2, h3, h4, h5, h6, h7⟩
end OnePlaceClassicality
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace CoordinateLinearMap
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

def lin (h : IsMono 𝔞 F Set.univ M) (Q : MvPolynomial (L.Var N) O) (j' : PolynomialActionHighestWeight.OffPlaceMonomial L N v) : M.X →ₗ[B] B :=
  ∑ jv ∈ Q.support, algebraMap O B (Q.coeff jv) •
    ((LinearMap.proj (⟨jv + j'.1, trivial⟩ : ↥(Set.univ : Set (L.MonomialExponent N)))) ∘ₗ (coord h).toLinearMap)

theorem lin_apply (h : IsMono 𝔞 F Set.univ M) (Q : MvPolynomial (L.Var N) O) (j' : PolynomialActionHighestWeight.OffPlaceMonomial L N v) (μ : M.X) :
    lin h Q j' μ = ∑ jv ∈ Q.support, algebraMap O B (Q.coeff jv) * coord h μ ⟨jv + j'.1, trivial⟩ := by
  simp [lin, Algebra.smul_def]

def latticeTensorMap (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M') (Pb : Fin d → MvPolynomial (L.Var N) O)
    (W₀ : Δ →* Matrix (Fin d) (Fin d) O) : M.X →ₗ[B] (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X :=
  LinearMap.pi fun c => (coord h').symm.toLinearMap ∘ₗ
    LinearMap.pi fun j' : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v)) => lin h (Pb c) j'.1

theorem coord_g (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M') (Pb : Fin d → MvPolynomial (L.Var N) O)
    (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (μ : M.X) (c : Fin d) (j' : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v))) :
    coord h' (latticeTensorMap h h' Pb W₀ μ c) j' = ∑ jv ∈ (Pb c).support, algebraMap O B ((Pb c).coeff jv) *
      coord h μ ⟨jv + j'.1.1, trivial⟩ := by
  show coord h' ((coord h').symm (fun j'' : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v)) => lin h (Pb c) j''.1 μ)) j' = _
  rw [LinearEquiv.apply_symm_apply, lin_apply]
end CoordinateLinearMap
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace DiagonalCoordinateCancel
variable {B₀ B Γ 𝒢 σ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Group Γ] [Group 𝒢] {P : HeckeMonoidDatum Γ 𝒢 σ}
  {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} {𝔞 : MonoidActionMatrices B₀ P.Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B P.Δ}

theorem diag_coord {S : Set Mo} (hB : CompleteLocalCoefficient B (f ϖ)) (h : IsMono 𝔞 f S M) (δ : P.Δ)
    (hdg : ∀ j l, j ≠ l → 𝔞.a δ j l = 0) (μ : M.X) (j : S) :
    coord h (M.act δ μ) j = f (𝔞.a δ j j) * coord h μ j := by
  refine sep_eq hB.cpl.toIsHausdorff hB.mem fun r => ?_
  have := act_dvd h δ μ j r (insert j (ball 𝔞 S (deg j + C * r)))
    fun l hl => Finset.mem_insert_of_mem ((mem_ball 𝔞).2 hl)
  rwa [Finset.sum_eq_single_of_mem j (Finset.mem_insert_self _ _) fun l _ hl => by
    rw [hdg _ _ (fun e => hl (Subtype.ext e.symm)), map_zero, zero_mul]] at this

theorem smul_cancel {S : Set Mo} (hB : CompleteLocalCoefficient B (f ϖ)) (h : IsMono 𝔞 f S M) (k : ℕ) {a b : M.X}
    (hab : f ϖ ^ k • a = f ϖ ^ k • b) : a = b := by
  apply (coord h).injective
  funext j
  have := congrArg (fun z => coord h z j) hab
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at this
  have hz : (coord h a j - coord h b j) * f ϖ ^ k = 0 := by rw [sub_mul, mul_comm, this, mul_comm, sub_self]
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 (pow_mem hB.nzd k)) _ hz)
end DiagonalCoordinateCancel
end Classicality
namespace Classicality
namespace DiagonalCoordinateCancel
variable {B₀ B Γ 𝒢 σ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Group Γ] [Group 𝒢] {P : HeckeMonoidDatum Γ 𝒢 σ}
  {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ} {𝔞 : MonoidActionMatrices B₀ P.Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B P.Δ}

theorem smallSlope_submodule (hB : CompleteLocalCoefficient B (f ϖ)) (h : IsMono 𝔞 f Set.univ M) (a₀ : σ) (k : ℕ)
    (hdg : ∀ j l, j ≠ l → 𝔞.a (P.t a₀) j l = 0) (hdv : ∀ j, ϖ ^ deg j ∣ 𝔞.a (P.t a₀) j j)
    (S : Submodule B M.X) (hS : ∀ δ, ∀ v ∈ S, M.act δ v ∈ S) (hsat : ∀ x, f ϖ ^ k • x ∈ S → x ∈ S)
    (hz : ∀ μ ∈ S, ∀ j : (Set.univ : Set Mo), deg j.1 < k → coord h μ j = 0) :
    SmP P a₀ (f ϖ) k (filteredSubmodule₂ M S hS) := by
  let q : Mo → B₀ := fun j => Classical.choose (hdv j)
  have hq : ∀ j, 𝔞.a (P.t a₀) j j = ϖ ^ deg j * q j := fun j => Classical.choose_spec (hdv j)
  let Q : ↥(Set.univ : Set Mo) → B := fun j => if k ≤ deg j.1 then f (ϖ ^ (deg j.1 - k) * q j.1) else 0
  let ψ₀ : Module.End B M.X := (coord h).symm.toLinearMap ∘ₗ (LinearMap.pi fun j => Q j • LinearMap.proj j) ∘ₗ
    (coord h).toLinearMap
  have hψc : ∀ μ j, coord h (ψ₀ μ) j = Q j * coord h μ j := by intro μ j; simp [ψ₀]
  have key : ∀ μ ∈ S, M.act (P.t a₀) μ = f ϖ ^ k • ψ₀ μ := by
    intro μ hμ
    apply (coord h).injective
    funext j
    rw [diag_coord hB h _ hdg, map_smul, Pi.smul_apply, hψc, smul_eq_mul, hq]
    by_cases hk : k ≤ deg j.1
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
      simp only [Q, if_pos hk, map_mul, map_pow]
      rw [ht, Nat.add_sub_cancel_left, pow_add]
      ring
    · simp [Q, hk, hz μ hμ j (by omega)]
  have hmem : ∀ μ ∈ S, ψ₀ μ ∈ S := fun μ hμ => hsat _ (key μ hμ ▸ hS _ _ hμ)
  refine ⟨ψ₀.restrict hmem, fun v => Subtype.ext (key v.1 v.2), fun i v hv => ?_, fun x y hx hy hxy v => ?_⟩
  · have hv' : v.1 ∈ M.F i := hv
    show ψ₀ v.1 ∈ M.F i
    rw [mem_F h] at hv' ⊢
    intro j
    rw [hψc]
    exact Ideal.mul_mem_left _ _ (hv' j)
  · apply Subtype.ext
    show M.act _ (ψ₀ v.1) = ψ₀ (M.act _ v.1)
    apply smul_cancel hB h k
    have e1 : (⟨x, P.le x hx⟩ : P.Δ) * P.t a₀ = P.t a₀ * ⟨y, P.le y hy⟩ := Subtype.ext hxy
    rw [← map_smul, ← key _ v.2, ← key _ (hS _ _ v.2), ← Module.End.mul_apply, ← map_mul, e1, map_mul,
      Module.End.mul_apply]
end DiagonalCoordinateCancel
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace LowDegreeKernel
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N : ℕ} {v : L.V}

theorem vPt_add_offPt (j : L.MonomialExponent N) : PolynomialActionHighestWeight.vPt v j + (PolynomialActionHighestWeight.offPt v j).1 = j :=
  Finsupp.filter_add_filter_not j _

theorem deg_add (a b : L.MonomialExponent N) : LocalDataAtPrime.deg (a + b) = LocalDataAtPrime.deg a + LocalDataAtPrime.deg b := by
  unfold LocalDataAtPrime.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem deg_vPt_le (j : L.MonomialExponent N) : LocalDataAtPrime.deg (PolynomialActionHighestWeight.vPt v j) ≤ LocalDataAtPrime.deg j := by
  conv_rhs => rw [← vPt_add_offPt (v := v) j]
  rw [deg_add]
  exact Nat.le_add_right _ _

theorem offPt_le (j : L.MonomialExponent N) : LocalDataAtPrime.deg (PolynomialActionHighestWeight.offPt v j).1 ≤ LocalDataAtPrime.deg j := by
  conv_rhs => rw [← vPt_add_offPt (v := v) j]
  rw [deg_add]
  exact Nat.le_add_left _ _

theorem vPt_supp (j : L.MonomialExponent N) : ∀ x ∈ (PolynomialActionHighestWeight.vPt v j).support, L.pl x.1 = v := fun x hx => by
  unfold PolynomialActionHighestWeight.vPt at hx
  rw [Finsupp.support_filter, Finset.mem_filter] at hx
  exact hx.2
end LowDegreeKernel
end Classicality
namespace Classicality
namespace LowDegreeKernel
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

theorem ker_low (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M') {k : ℕ} {Pb : Fin d → MvPolynomial (L.Var N) O}
    (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (hl : PolynomialActionHighestWeight.IsPolynomialLattice v k Pb) (μ : M.X) (hμ : CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ = 0)
    (j : ↥(Set.univ : Set (L.MonomialExponent N))) (hj : LocalDataAtPrime.deg j.1 ≤ k) : coord h μ j = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1
    (hl.2.2 (PolynomialActionHighestWeight.vPt v j.1) (vPt_supp j.1) ((deg_vPt_le j.1).trans hj))
  set j' : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v)) := ⟨PolynomialActionHighestWeight.offPt v j.1, trivial⟩
  set S := insert (PolynomialActionHighestWeight.vPt v j.1) (Finset.univ.biUnion fun i => (Pb i).support)
  have hsum : ∀ Q : MvPolynomial (L.Var N) O, Q.support ⊆ S →
      ∑ jv ∈ Q.support, algebraMap O B (Q.coeff jv) * coord h μ ⟨jv + j'.1.1, trivial⟩ =
      ∑ jv ∈ S, algebraMap O B (Q.coeff jv) * coord h μ ⟨jv + j'.1.1, trivial⟩ := fun Q hQ =>
    Finset.sum_subset hQ fun x _ hx => by
      rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hx, map_zero, zero_mul]
  have h0 : ∀ i, ∑ jv ∈ S, algebraMap O B ((Pb i).coeff jv) * coord h μ ⟨jv + j'.1.1, trivial⟩ = 0 := by
    intro i
    rw [← hsum _ (fun x hx => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)),
      ← CoordinateLinearMap.coord_g h h' Pb W₀ μ i j', hμ]
    show coord h' 0 j' = 0
    simp
  have h1 : ∑ jv ∈ S, algebraMap O B ((MvPolynomial.monomial (PolynomialActionHighestWeight.vPt v j.1) (1 : O)).coeff jv) *
      coord h μ ⟨jv + j'.1.1, trivial⟩ = coord h μ j := by
    rw [Finset.sum_eq_single_of_mem (PolynomialActionHighestWeight.vPt v j.1) (Finset.mem_insert_self _ _) fun x _ hx => by
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (Ne.symm hx), map_zero, zero_mul]]
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl, map_one, one_mul]
    have e : (⟨PolynomialActionHighestWeight.vPt v j.1 + j'.1.1, trivial⟩ : ↥(Set.univ : Set (L.MonomialExponent N))) = j :=
      Subtype.ext (vPt_add_offPt (v := v) j.1)
    rw [e]
  rw [← h1, ← hc]
  simp only [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum, h0, mul_zero]
end LowDegreeKernel
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace UniformizerCancellation
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]

theorem fC (ev : PowerSeries O →ₐ[O] O) (w : O) :
    ((algebraMap O B).comp (ev : PowerSeries O →+* O)) (PowerSeries.C w) = algebraMap O B w := by
  have : ev (PowerSeries.C w) = w := by
    have h2 : (PowerSeries.C w : PowerSeries O) = algebraMap O (PowerSeries O) w := rfl
    rw [h2]
    exact ev.commutes w
  simp [this]

theorem pi_cancel {Δ Mo' : Type} [Monoid Δ] {deg' : Mo' → ℕ} {𝔟 : MonoidActionMatrices (PowerSeries O) Δ Mo' (PowerSeries.C ϖ) deg' C}
    {M' : ProfiniteCoefficientModule B Δ} {F : PowerSeries O →+* B} (hB : CompleteLocalCoefficient B (F (PowerSeries.C ϖ))) (h' : IsMono 𝔟 F Set.univ M') (k : ℕ)
    (y : Fin d → M'.X) (hy : F (PowerSeries.C ϖ) ^ k • y = 0) : y = 0 := by
  funext c
  apply (coord h').injective
  funext j
  have := congrArg (fun z => coord h' (z c) j) hy
  simp only [Pi.smul_apply, map_smul, Pi.zero_apply, map_zero, smul_eq_mul] at this
  simp only [Pi.zero_apply, map_zero]
  exact (mem_nonZeroDivisors_iff_right.1 (pow_mem hB.nzd k)) _ (by rw [mul_comm]; exact this)

theorem smallSlope_ker_gmap {Γ σ : Type} [Group Γ] {P : HeckeMonoidDatum Γ (L.G N) σ} {𝔞 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
    {𝔟 : MonoidActionMatrices (PowerSeries O) P.Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B P.Δ}
    (ev : PowerSeries O →ₐ[O] O) (hB : CompleteLocalCoefficient B (algebraMap O B ϖ))
    (h : IsMono 𝔞 ((algebraMap O B).comp (ev : PowerSeries O →+* O)) Set.univ M)
    (h' : IsMono 𝔟 ((algebraMap O B).comp (ev : PowerSeries O →+* O)) Set.univ M') (a₀ : σ) (k : ℕ)
    {Pb : Fin d → MvPolynomial (L.Var N) O} (W₀ : P.Δ →* Matrix (Fin d) (Fin d) O) (hl : PolynomialActionHighestWeight.IsPolynomialLattice v k Pb)
    (hdg : ∀ j l, j ≠ l → 𝔞.a (P.t a₀) j l = 0) (hdv : ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a (P.t a₀) j j)
    (hg : ∀ δ x, CoordinateLinearMap.latticeTensorMap h h' Pb W₀ (M.act δ x) = ProfiniteCoefficientModule.act _ δ (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ x)) :
    SmP P a₀ (algebraMap O B ϖ) k (filteredSubmodule₂ M (LinearMap.ker (CoordinateLinearMap.latticeTensorMap h h' Pb W₀)) fun δ x hx => by
      rw [LinearMap.mem_ker, hg, LinearMap.mem_ker.1 hx, map_zero]) := by
  have hB' : CompleteLocalCoefficient B (((algebraMap O B).comp (ev : PowerSeries O →+* O)) (PowerSeries.C ϖ)) := by rw [fC]; exact hB
  have hsat : ∀ x, ((algebraMap O B).comp (ev : PowerSeries O →+* O)) (PowerSeries.C ϖ) ^ k • x ∈
      LinearMap.ker (CoordinateLinearMap.latticeTensorMap h h' Pb W₀) → x ∈ LinearMap.ker (CoordinateLinearMap.latticeTensorMap h h' Pb W₀) := by
    intro x hx
    rw [LinearMap.mem_ker, map_smul] at hx
    rw [LinearMap.mem_ker]
    exact pi_cancel hB' h' k _ hx
  have := DiagonalCoordinateCancel.smallSlope_submodule hB' h a₀ k hdg hdv (LinearMap.ker (CoordinateLinearMap.latticeTensorMap h h' Pb W₀))
    (fun δ x hx => by rw [LinearMap.mem_ker, hg, LinearMap.mem_ker.1 hx, map_zero]) hsat
    fun μ hμ j hj => LowDegreeKernel.ker_low h h' W₀ hl μ hμ j hj.le
  rwa [fC] at this
end UniformizerCancellation
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace CoefficientSurjection
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N : ℕ} {v : L.V}

theorem vPt_add {u : L.MonomialExponent N} (hu : ∀ x ∈ u.support, L.pl x.1 = v) (j' : PolynomialActionHighestWeight.OffPlaceMonomial L N v) :
    PolynomialActionHighestWeight.vPt v (u + j'.1) = u := by
  unfold PolynomialActionHighestWeight.vPt
  rw [Finsupp.filter_add, (Finsupp.filter_eq_self_iff _ _).2 fun x hx => hu x (Finsupp.mem_support_iff.2 hx),
    (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => by
      by_contra h0
      exact j'.2 x (Finsupp.mem_support_iff.2 h0) hx, add_zero]

theorem offPt_add {u : L.MonomialExponent N} (hu : ∀ x ∈ u.support, L.pl x.1 = v) (j' : PolynomialActionHighestWeight.OffPlaceMonomial L N v) :
    PolynomialActionHighestWeight.offPt v (u + j'.1) = j' := by
  apply Subtype.ext
  show (u + j'.1).filter (fun x => L.pl x.1 ≠ v) = j'.1
  rw [Finsupp.filter_add, (Finsupp.filter_eq_zero_iff _ _).2 fun x hx => by
      by_contra h0
      exact hx (hu x (Finsupp.mem_support_iff.2 h0)),
    (Finsupp.filter_eq_self_iff _ _).2 fun x hx => j'.2 x (Finsupp.mem_support_iff.2 hx), zero_add]

theorem supp_v {Q : MvPolynomial (L.Var N) O} (hQ : ∀ x ∈ Q.vars, L.pl x.1 = v) {u : L.MonomialExponent N} (hu : u ∈ Q.support) :
    ∀ x ∈ u.support, L.pl x.1 = v := fun x hx => hQ x ((MvPolynomial.mem_vars_iff_mem_support x).2 ⟨u, hu, hx⟩)

theorem dvd_ppow [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hirr : Irreducible ϖ)
    (hp : (p : O) ∈ maximalIdeal O) {D : O} (hD : D ≠ 0) : ∃ n : ℕ, D ∣ (p : O) ^ n := by
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hD hirr
  refine ⟨n, hn.dvd.trans (pow_dvd_pow_of_dvd ?_ n)⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hirr] at hp
  exact Ideal.mem_span_singleton.1 hp
end CoefficientSurjection
end Classicality
namespace Classicality
namespace CoefficientSurjection
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

def supportUnion₂ (Pb : Fin d → MvPolynomial (L.Var N) O) : Finset (L.MonomialExponent N) := Finset.univ.biUnion fun c => (Pb c).support

theorem mem_supportUnion (Pb : Fin d → MvPolynomial (L.Var N) O) {c : Fin d} {u : L.MonomialExponent N} (hu : u ∈ (Pb c).support) :
    u ∈ supportUnion₂ Pb := Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hu⟩

theorem indep_coeff (Pb : Fin d → MvPolynomial (L.Var N) O) (hl : LinearIndependent O Pb) :
    LinearIndependent O (fun c (u : ↥(supportUnion₂ Pb)) => (Pb c).coeff u.1) := by
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro g hg
  apply hl g
  ext m
  rw [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero]
  simp only [CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hm : m ∈ supportUnion₂ Pb
  · have := congrFun hg ⟨m, hm⟩
    simpa using this
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 fun h => hm (mem_supportUnion Pb h), mul_zero]
end CoefficientSurjection
end Classicality
namespace Classicality
namespace CoefficientSurjection
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

theorem surj [IsDomain O] [IsDiscreteValuationRing O] (hirr : Irreducible ϖ) (hp : (p : O) ∈ maximalIdeal O)
    (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M') {k : ℕ} {Pb : Fin d → MvPolynomial (L.Var N) O}
    (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (hl : PolynomialActionHighestWeight.IsPolynomialLattice v k Pb) :
    ∃ n : ℕ, ∀ y : (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M').X, ∃ x,
      CoordinateLinearMap.latticeTensorMap h h' Pb W₀ x = (p : B) ^ n • y := by
  obtain ⟨Z, D, hD, hAZ⟩ := MatrixRightInverseUpToScalar.exists_mul_eq_smul_one_of_linearIndependent (Matrix.of fun c (u : ↥(supportUnion₂ Pb)) => (Pb c).coeff u.1)
    (indep_coeff Pb hl.2.1)
  obtain ⟨n, w, hw⟩ := dvd_ppow hirr hp hD
  let Z' : L.MonomialExponent N → Fin d → O := fun u c' => if hu : u ∈ supportUnion₂ Pb then Z ⟨u, hu⟩ c' else 0
  have hAZ' : ∀ c c', ∑ u ∈ supportUnion₂ Pb, (Pb c).coeff u * Z' u c' = if c = c' then D else 0 := by
    intro c c'
    have := congrFun (congrFun hAZ c) c'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    rw [← Finset.sum_coe_sort (supportUnion₂ Pb)]
    have e0 : ∀ x : ↥(supportUnion₂ Pb), (Pb c).coeff x.1 * Z' x.1 c' =
        (Matrix.of fun c (u : ↥(supportUnion₂ Pb)) => (Pb c).coeff u.1) c x * Z x c' := fun x => by
      simp only [Z', dif_pos x.2, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun x _ => e0 x, this]
    split_ifs <;> simp
  refine ⟨n, ?_⟩
  show ∀ yf : Fin d → M'.X, ∃ x, @Eq (Fin d → M'.X) (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ x) ((p : B) ^ n • yf)
  intro y
  refine ⟨(coord h).symm fun l => ∑ c', algebraMap O B (Z' (PolynomialActionHighestWeight.vPt v l.1) c' * w) *
    coord h' (y c') ⟨PolynomialActionHighestWeight.offPt v l.1, trivial⟩, ?_⟩
  funext c
  apply (coord h').injective
  funext j'
  rw [CoordinateLinearMap.coord_g, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [LinearEquiv.apply_symm_apply]
  have e1 : ∀ u ∈ (Pb c).support, algebraMap O B ((Pb c).coeff u) * ∑ c', algebraMap O B
      (Z' (PolynomialActionHighestWeight.vPt v (u + j'.1.1)) c' * w) * coord h' (y c')
        ⟨PolynomialActionHighestWeight.offPt v (u + j'.1.1), trivial⟩ =
      ∑ c', algebraMap O B ((Pb c).coeff u * Z' u c' * w) * coord h' (y c') j' := by
    intro u hu
    have hv := supp_v (hl.1 c) hu
    rw [vPt_add hv, offPt_add hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [map_mul, map_mul, map_mul]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ c', ∑ u ∈ (Pb c).support, algebraMap O B ((Pb c).coeff u * Z' u c' * w) *
      coord h' (y c') j' = algebraMap O B ((if c = c' then D else 0) * w) *
      coord h' (y c') j' := by
    intro c'
    rw [← Finset.sum_mul, ← map_sum, ← hAZ' c c', Finset.sum_mul]
    congr 2
    refine Finset.sum_subset (fun u hu => mem_supportUnion Pb hu) fun u _ hu => ?_
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hu, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun c' _ => e2 c', Finset.sum_eq_single c (fun c' _ hc' => by
    rw [if_neg (Ne.symm hc'), zero_mul, map_zero, zero_mul]) (fun h0 => (h0 (Finset.mem_univ c)).elim), if_pos rfl,
    ← hw, map_pow, map_natCast]
end CoefficientSurjection
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace MonomialRegrouping
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N : ℕ} {v : L.V} {B : Type} [CommRing B] [Algebra O B]

theorem regroup (φ : B) (r : ℕ) (X : L.MonomialExponent N → B) (Q : MvPolynomial (L.Var N) O)
    (hQ : ∀ x ∈ Q.vars, L.pl x.1 = v) (bv : PolynomialActionHighestWeight.OffPlaceMonomial L N v → B) (T : Finset (L.MonomialExponent N))
    (T' : Finset (PolynomialActionHighestWeight.OffPlaceMonomial L N v)) (hfar : ∀ l', l' ∉ T' → φ ^ r ∣ bv l')
    (hT : ∀ l' ∈ T', ∀ lv ∈ Q.support, lv + l'.1 ∈ T) :
    φ ^ r ∣ ∑ l ∈ T, algebraMap O B (Q.coeff (PolynomialActionHighestWeight.vPt v l)) * bv (PolynomialActionHighestWeight.offPt v l) * X l -
      ∑ l' ∈ T', bv l' * ∑ lv ∈ Q.support, algebraMap O B (Q.coeff lv) * X (lv + l'.1) := by
  let H : L.MonomialExponent N → B := fun l => algebraMap O B (Q.coeff (PolynomialActionHighestWeight.vPt v l)) * bv (PolynomialActionHighestWeight.offPt v l) * X l
  let G : PolynomialActionHighestWeight.OffPlaceMonomial L N v × L.MonomialExponent N → L.MonomialExponent N := fun q => q.2 + q.1.1
  have hG : ∀ q ∈ T' ×ˢ Q.support, H (G q) = bv q.1 * (algebraMap O B (Q.coeff q.2) * X (q.2 + q.1.1)) := by
    intro q hq
    have hv := CoefficientSurjection.supp_v hQ (Finset.mem_product.1 hq).2
    simp only [H, G, CoefficientSurjection.vPt_add hv, CoefficientSurjection.offPt_add hv]
    ring
  have hinj : Set.InjOn G ↑(T' ×ˢ Q.support) := by
    intro q1 hq1 q2 hq2 e
    have hv1 := CoefficientSurjection.supp_v hQ (Finset.mem_product.1 hq1).2
    have hv2 := CoefficientSurjection.supp_v hQ (Finset.mem_product.1 hq2).2
    have e1 := congrArg (PolynomialActionHighestWeight.vPt v) e
    have e2 := congrArg (PolynomialActionHighestWeight.offPt v) e
    simp only [G, CoefficientSurjection.vPt_add hv1, CoefficientSurjection.vPt_add hv2] at e1
    simp only [G, CoefficientSurjection.offPt_add hv1, CoefficientSurjection.offPt_add hv2] at e2
    exact Prod.ext e2 e1
  have hR : ∑ l' ∈ T', bv l' * ∑ lv ∈ Q.support, algebraMap O B (Q.coeff lv) * X (lv + l'.1) =
      ∑ l ∈ (T' ×ˢ Q.support).image G, H l := by
    rw [Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun l' hl' => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun lv hlv => (hG (l', lv) (Finset.mem_product.2 ⟨hl', hlv⟩)).symm
  have hsub : (T' ×ˢ Q.support).image G ⊆ T := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hl
    exact hT q.1 (Finset.mem_product.1 hq).1 q.2 (Finset.mem_product.1 hq).2
  rw [hR, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.dvd_sum fun l hl => ?_
  obtain ⟨hlT, hlI⟩ := Finset.mem_sdiff.1 hl
  by_cases hc : Q.coeff (PolynomialActionHighestWeight.vPt v l) = 0
  · simp [H, hc]
  · have hoff : PolynomialActionHighestWeight.offPt v l ∉ T' := by
      intro hin
      apply hlI
      refine Finset.mem_image.2 ⟨(PolynomialActionHighestWeight.offPt v l, PolynomialActionHighestWeight.vPt v l),
        Finset.mem_product.2 ⟨hin, MvPolynomial.mem_support_iff.2 hc⟩, ?_⟩
      exact LowDegreeKernel.vPt_add_offPt l
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hfar _ hoff) _) _
end MonomialRegrouping
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace FiltrationUpperBound
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

def maxMonomialDegree (Pb : Fin d → MvPolynomial (L.Var N) O) : ℕ := Finset.univ.sup fun c => (Pb c).support.sup LocalDataAtPrime.deg

theorem deg_le_maxMonomialDegree (Pb : Fin d → MvPolynomial (L.Var N) O) {c : Fin d} {jv : L.MonomialExponent N} (h : jv ∈ (Pb c).support) :
    LocalDataAtPrime.deg jv ≤ maxMonomialDegree Pb :=
  (Finset.le_sup (f := LocalDataAtPrime.deg) h).trans (Finset.le_sup (f := fun c => (Pb c).support.sup LocalDataAtPrime.deg) (Finset.mem_univ c))

theorem filt_le (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M') (Pb : Fin d → MvPolynomial (L.Var N) O)
    (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (i : ℕ) :
    M.F (i + maxMonomialDegree Pb) ≤ (ProfiniteCoefficientModule.F (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M') i).comap
      (CoordinateLinearMap.latticeTensorMap h h' Pb W₀) := by
  intro μ hμ
  rw [Submodule.mem_comap]
  show ∀ c ∈ Set.univ, CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ c ∈ M'.F i
  intro c _
  rw [mem_F h'] at ⊢
  rw [mem_F h] at hμ
  intro j'
  rw [CoordinateLinearMap.coord_g]
  refine Ideal.sum_mem _ fun jv hjv => Ideal.mul_mem_left _ _ ?_
  refine Ideal.pow_le_pow_right ?_ (hμ ⟨jv + j'.1.1, trivial⟩)
  have h1 := deg_le_maxMonomialDegree Pb hjv
  have h2 : LocalDataAtPrime.deg (jv + j'.1.1) = LocalDataAtPrime.deg jv + LocalDataAtPrime.deg j'.1.1 := LowDegreeKernel.deg_add _ _
  exact Nat.div_le_div_right (by simp only [h2]; omega)
end FiltrationUpperBound
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace TensorActionCoordinates

theorem pow_dvd_coord_act_sub_sum {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
    {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {M : ProfiniteCoefficientModule B Δ} (h : IsMono 𝔞 f Set.univ M) (δ : Δ) (μ : M.X) (j : Mo)
    (r : ℕ) (T : Finset Mo) (hT : ∀ l, deg l ≤ deg j + C * r → l ∈ T) :
    f ϖ ^ r ∣ coord h (M.act δ μ) ⟨j, trivial⟩ - ∑ l ∈ T, f (𝔞.a δ j l) * coord h μ ⟨l, trivial⟩ := by
  have := act_dvd h δ μ ⟨j, trivial⟩ r
    (T.map ⟨fun l => (⟨l, trivial⟩ : ↥(Set.univ : Set Mo)), fun a b e => congrArg Subtype.val e⟩)
    fun l hl => Finset.mem_map_of_mem _ (hT l.1 hl)
  rwa [Finset.sum_map] at this

theorem tenP_act_apply_eq_sum {A Δ : Type} [CommRing A] [Monoid Δ] {d : ℕ} (W : Δ →* Matrix (Fin d) (Fin d) A) (M : ProfiniteCoefficientModule A Δ) (δ : Δ)
    (y : Fin d → M.X) (i : Fin d) : ((tensorWithMatrixAction W M).act δ y : Fin d → M.X) i = ∑ j, W δ i j • M.act δ (y j) := by
  change (LinearMap.pi fun i => ∑ j, W δ i j • (M.act δ ∘ₗ LinearMap.proj j)) y i = _
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  simp
end TensorActionCoordinates
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace ActionCoordinateCongruence
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {ev : PowerSeries O →+* O} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

theorem key (hB : CompleteLocalCoefficient B (((algebraMap O B).comp ev) (PowerSeries.C ϖ)))
    (h : IsMono 𝔞 ((algebraMap O B).comp ev) Set.univ M) (h' : IsMono 𝔟 ((algebraMap O B).comp ev) Set.univ M')
    {k : ℕ} {Pb : Fin d → MvPolynomial (L.Var N) O} (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (hl : PolynomialActionHighestWeight.IsPolynomialLattice v k Pb)
    (hfac : PolynomialActionHighestWeight.ActionFactorisationAtPlace v 𝔞.a 𝔟.a ev W₀ Pb) (δ : Δ) (x : M.X) (c : Fin d) :
    CoordinateLinearMap.latticeTensorMap h h' Pb W₀ (M.act δ x) c = ∑ c', algebraMap O B (W₀ δ c c') • M'.act δ (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ x c') := by
  set F := (algebraMap O B).comp ev with hF
  apply ext_dvd' hB h'
  intro j' r
  rw [CoordinateLinearMap.coord_g, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  set X : L.MonomialExponent N → B := fun l => coord h x ⟨l, trivial⟩ with hX
  set T := (𝔞.fin (FiltrationUpperBound.maxMonomialDegree Pb + LocalDataAtPrime.deg j'.1.1 + C * r)).toFinset with hTdef
  set T' := (𝔟.fin (LocalDataAtPrime.deg j'.1.1 + C * r)).toFinset with hT'def
  have s1 : F (PowerSeries.C ϖ) ^ r ∣ ∑ jv ∈ (Pb c).support, algebraMap O B ((Pb c).coeff jv) *
      coord h (M.act δ x) ⟨jv + j'.1.1, trivial⟩ - ∑ jv ∈ (Pb c).support, algebraMap O B ((Pb c).coeff jv) *
      ∑ l ∈ T, F (𝔞.a δ (jv + j'.1.1) l) * X l := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun jv hjv => ?_
    rw [← mul_sub]
    refine Dvd.dvd.mul_left (TensorActionCoordinates.pow_dvd_coord_act_sub_sum h δ x _ r T fun l hl => ?_) _
    rw [hTdef, Set.Finite.mem_toFinset]
    have := FiltrationUpperBound.deg_le_maxMonomialDegree Pb hjv
    rw [LowDegreeKernel.deg_add] at hl
    show LocalDataAtPrime.deg l ≤ _
    omega
  have s2 : ∑ jv ∈ (Pb c).support, algebraMap O B ((Pb c).coeff jv) * ∑ l ∈ T, F (𝔞.a δ (jv + j'.1.1) l) * X l =
      ∑ c', algebraMap O B (W₀ δ c c') * ∑ l ∈ T, algebraMap O B ((Pb c').coeff (PolynomialActionHighestWeight.vPt v l)) *
        F (𝔟.a δ j'.1 (PolynomialActionHighestWeight.offPt v l)) * X l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (algebraMap O B) (hfac δ c j'.1 l)
    simp only [map_sum, map_mul] at this
    simp only [hF, RingHom.comp_apply]
    calc _ = (∑ jv ∈ (Pb c).support, algebraMap O B ((Pb c).coeff jv) * algebraMap O B (ev (𝔞.a δ (jv + j'.1.1) l))) * X l := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [this, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have s3 : F (PowerSeries.C ϖ) ^ r ∣ ∑ c', algebraMap O B (W₀ δ c c') * coord h' (M'.act δ (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ x c')) j' -
      ∑ c', algebraMap O B (W₀ δ c c') * ∑ l' ∈ T', F (𝔟.a δ j'.1 l') *
        ∑ lv ∈ (Pb c').support, algebraMap O B ((Pb c').coeff lv) * X (lv + l'.1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun c' _ => ?_
    rw [← mul_sub]
    refine Dvd.dvd.mul_left ?_ _
    have := TensorActionCoordinates.pow_dvd_coord_act_sub_sum h' δ (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ x c') j'.1 r T' fun l hl => by
      rw [hT'def, Set.Finite.mem_toFinset]; exact hl
    convert this using 2
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [CoordinateLinearMap.coord_g]
  have s4 : F (PowerSeries.C ϖ) ^ r ∣ ∑ c', algebraMap O B (W₀ δ c c') * ∑ l ∈ T, algebraMap O B ((Pb c').coeff
      (PolynomialActionHighestWeight.vPt v l)) * F (𝔟.a δ j'.1 (PolynomialActionHighestWeight.offPt v l)) * X l -
      ∑ c', algebraMap O B (W₀ δ c c') * ∑ l' ∈ T', F (𝔟.a δ j'.1 l') *
        ∑ lv ∈ (Pb c').support, algebraMap O B ((Pb c').coeff lv) * X (lv + l'.1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun c' _ => ?_
    rw [← mul_sub]
    refine Dvd.dvd.mul_left (MonomialRegrouping.regroup (F (PowerSeries.C ϖ)) r X (Pb c') (hl.1 c') (fun l' => F (𝔟.a δ j'.1 l')) T T' (fun l' hl' => ?_) fun l' hl' lv hlv => ?_) _
    · have hfar : ¬ LocalDataAtPrime.deg l'.1 ≤ LocalDataAtPrime.deg j'.1.1 + C * r := fun h0 => hl' (by
        rw [hT'def, Set.Finite.mem_toFinset]; exact h0)
      rw [← map_pow]
      exact map_dvd F (𝔟.bnd δ j'.1 l' r (by show LocalDataAtPrime.deg j'.1.1 + C * r ≤ LocalDataAtPrime.deg l'.1 + (C - 1); omega))
    · rw [hT'def, Set.Finite.mem_toFinset] at hl'
      rw [hTdef, Set.Finite.mem_toFinset]
      have := FiltrationUpperBound.deg_le_maxMonomialDegree Pb hlv
      show LocalDataAtPrime.deg (lv + l'.1) ≤ _
      rw [LowDegreeKernel.deg_add]
      have hl'' : LocalDataAtPrime.deg l'.1 ≤ LocalDataAtPrime.deg j'.1.1 + C * r := hl'
      omega
  rw [s2] at s1
  have := dvd_add (dvd_add s1 s4) (dvd_neg.2 s3)
  convert this using 1
  ring
end ActionCoordinateCongruence
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality
open scoped Classical

noncomputable section
namespace Classicality
namespace FiltrationLowerBound
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

theorem conv (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M') (Pb : Fin d → MvPolynomial (L.Var N) O)
    (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (ν : M.X) (c : Fin d) (j' : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v))) :
    coord h' (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ ν c) j' = ∑ u : ↥(CoefficientSurjection.supportUnion₂ Pb),
      algebraMap O B ((Pb c).coeff u.1) * coord h ν ⟨u.1 + j'.1.1, trivial⟩ := by
  rw [CoordinateLinearMap.coord_g, Finset.sum_coe_sort (CoefficientSurjection.supportUnion₂ Pb)
    (fun u => algebraMap O B ((Pb c).coeff u) * coord h ν ⟨u + j'.1.1, trivial⟩)]
  refine Finset.sum_subset (fun u hu => CoefficientSurjection.mem_supportUnion Pb hu) fun u _ hu => ?_
  rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hu, map_zero, zero_mul]
end FiltrationLowerBound
end Classicality
namespace Classicality
namespace FiltrationLowerBound
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

def col (Pb : Fin d → MvPolynomial (L.Var N) O) (u : ↥(CoefficientSurjection.supportUnion₂ Pb)) : Fin d → B :=
  fun c => algebraMap O B ((Pb c).coeff u.1)

theorem block [IsNoetherianRing B] (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M')
    (Pb : Fin d → MvPolynomial (L.Var N) O) (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (i k0 : ℕ)
    (hk0 : ∀ n ≥ k0, maximalIdeal B ^ n • (⊤ : Submodule B (Fin d → B)) ⊓ Submodule.span B (Set.range (col Pb)) =
      maximalIdeal B ^ (n - k0) • (maximalIdeal B ^ k0 • ⊤ ⊓ Submodule.span B (Set.range (col Pb))))
    (μ : M.X) (hμ : ∀ c, CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ c ∈ M'.F (i + C * (k0 + 1)))
    (j' : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v))) :
    ∃ z : ↥(CoefficientSurjection.supportUnion₂ Pb) → B, (∀ c, ∑ u, z u * col Pb u c = coord h' (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ c) j') ∧
      ∀ u, z u ∈ maximalIdeal B ^ ((i - LocalDataAtPrime.deg (u.1 + j'.1.1)) / C) := by
  have hy : ∀ c, coord h' (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ c) j' =
      ∑ u, coord h μ ⟨u.1 + j'.1.1, trivial⟩ * col Pb u c := fun c => by
    rw [conv]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_cases hn : LocalDataAtPrime.deg j'.1.1 ≤ i
  · set n := (i + C * (k0 + 1) - LocalDataAtPrime.deg j'.1.1) / C with hndef
    have hC : 0 < C := 𝔞.pos
    have hn' : n = (i - LocalDataAtPrime.deg j'.1.1) / C + (k0 + 1) := by
      rw [hndef, show i + C * (k0 + 1) - LocalDataAtPrime.deg j'.1.1 = (i - LocalDataAtPrime.deg j'.1.1) + (k0 + 1) * C by
        rw [mul_comm]; omega, Nat.add_mul_div_right _ _ hC]
    set y : Fin d → B := fun c => coord h' (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ c) j'
    have hy1 : y ∈ maximalIdeal B ^ n • (⊤ : Submodule B (Fin d → B)) := by
      have : y = ∑ c, y c • Pi.single c (1 : B) := by
        funext c'; simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
      have := (mem_F h').1 (hμ c) j'
      exact this
    have hy2 : y ∈ Submodule.span B (Set.range (col Pb)) := by
      have : y = ∑ u, coord h μ ⟨u.1 + j'.1.1, trivial⟩ • col Pb u := by
        funext c; simp only [y, hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]
      exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
    have hy3 : y ∈ maximalIdeal B ^ (n - k0) • Submodule.span B (Set.range (col Pb)) := by
      have := hk0 n (by rw [hn']; exact le_add_left (Nat.le_succ k0)) ▸ (Submodule.mem_inf.2 ⟨hy1, hy2⟩)
      exact Submodule.smul_mono le_rfl inf_le_right this
    obtain ⟨a, ha, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 hy3
    refine ⟨a, fun c => ?_, fun u => Ideal.pow_le_pow_right ?_ (ha u)⟩
    · have := congrFun hsum c
      rw [Finsupp.sum_fintype a (fun u t => t • col Pb u) (fun _ => zero_smul _ _)] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this
    · rw [LowDegreeKernel.deg_add]
      have : (i - (LocalDataAtPrime.deg u.1 + LocalDataAtPrime.deg j'.1.1)) / C ≤ (i - LocalDataAtPrime.deg j'.1.1) / C := Nat.div_le_div_right (by omega)
      omega
  · refine ⟨fun u => coord h μ ⟨u.1 + j'.1.1, trivial⟩, fun c => (hy c).symm, fun u => ?_⟩
    rw [show (i - LocalDataAtPrime.deg (u.1 + j'.1.1)) / C = 0 by rw [LowDegreeKernel.deg_add]; simp only [show i - (LocalDataAtPrime.deg u.1 + LocalDataAtPrime.deg j'.1.1) = 0 by omega, Nat.zero_div], pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
end FiltrationLowerBound
end Classicality
namespace Classicality
namespace FiltrationLowerBound
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E}
  {N C d : ℕ} {Δ : Type} [Monoid Δ] {ϖ : O} {v : L.V} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B]
  {F : PowerSeries O →+* B} {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
  {𝔟 : MonoidActionMatrices (PowerSeries O) Δ (PolynomialActionHighestWeight.OffPlaceMonomial L N v) (PowerSeries.C ϖ) (fun j => LocalDataAtPrime.deg j.1) C} {M M' : ProfiniteCoefficientModule B Δ}

theorem place_eq_of_mem_supportUnion {k : ℕ} {Pb : Fin d → MvPolynomial (L.Var N) O} (hl : PolynomialActionHighestWeight.IsPolynomialLattice v k Pb) {u : L.MonomialExponent N}
    (hu : u ∈ CoefficientSurjection.supportUnion₂ Pb) : ∀ x ∈ u.support, L.pl x.1 = v := by
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.1 hu
  exact CoefficientSurjection.supp_v (hl.1 c) hc

theorem filt_ge [IsNoetherianRing B] (h : IsMono 𝔞 F Set.univ M) (h' : IsMono 𝔟 F Set.univ M') {k : ℕ}
    {Pb : Fin d → MvPolynomial (L.Var N) O} (W₀ : Δ →* Matrix (Fin d) (Fin d) O) (hl : PolynomialActionHighestWeight.IsPolynomialLattice v k Pb) (i : ℕ) :
    ∃ j, (ProfiniteCoefficientModule.F (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M') j).comap (CoordinateLinearMap.latticeTensorMap h h' Pb W₀) ≤
      M.F i ⊔ LinearMap.ker (CoordinateLinearMap.latticeTensorMap h h' Pb W₀) := by
  obtain ⟨k0, hk0⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal B) (Submodule.span B (Set.range (col (B := B) Pb)))
  refine ⟨i + C * (k0 + 1), fun μ hμ => ?_⟩
  have hμ1 : CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ ∈ Submodule.pi Set.univ fun _ : Fin d => M'.F (i + C * (k0 + 1)) := hμ
  have hμ' : ∀ c, CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ c ∈ M'.F (i + C * (k0 + 1)) := fun c =>
    (Submodule.mem_pi.1 hμ1) c (Set.mem_univ c)
  choose z hz1 hz2 using block h h' Pb W₀ i k0 hk0 μ hμ'
  set μ₀ := (coord h).symm fun l : ↥(Set.univ : Set (L.MonomialExponent N)) =>
    if hv : PolynomialActionHighestWeight.vPt v l.1 ∈ CoefficientSurjection.supportUnion₂ Pb then z ⟨PolynomialActionHighestWeight.offPt v l.1, trivial⟩ ⟨_, hv⟩ else 0 with hμ₀
  have h0 : μ₀ ∈ M.F i := by
    rw [mem_F h]
    intro l
    simp only [hμ₀, LinearEquiv.apply_symm_apply]
    split_ifs with hv
    · have := hz2 ⟨PolynomialActionHighestWeight.offPt v l.1, trivial⟩ ⟨_, hv⟩
      convert this using 3
      show i - LocalDataAtPrime.deg l.1 = i - LocalDataAtPrime.deg (PolynomialActionHighestWeight.vPt v l.1 + (PolynomialActionHighestWeight.offPt v l.1).1)
      rw [LowDegreeKernel.vPt_add_offPt]
    · exact zero_mem _
  have hz : ∀ (a : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v))) (j' : ↥(Set.univ : Set (PolynomialActionHighestWeight.OffPlaceMonomial L N v)))
      (b u : ↥(CoefficientSurjection.supportUnion₂ Pb)), a = j' → b.1 = u.1 → z a b = z j' u := by
    rintro a j' b u rfl hb
    rw [Subtype.ext hb]
  have h1 : μ - μ₀ ∈ LinearMap.ker (CoordinateLinearMap.latticeTensorMap h h' Pb W₀) := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    show @Eq (Fin d → M'.X) (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ) (CoordinateLinearMap.latticeTensorMap h h' Pb W₀ μ₀)
    funext c
    apply (coord h').injective
    funext j'
    rw [← hz1 j' c, conv]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hv := place_eq_of_mem_supportUnion hl u.2
    simp only [hμ₀, LinearEquiv.apply_symm_apply]
    rw [dif_pos (by rw [CoefficientSurjection.vPt_add hv]; exact u.2)]
    refine (mul_comm _ _).trans ?_
    exact (congrArg (col Pb u c * ·) (hz ⟨PolynomialActionHighestWeight.offPt v (u.1 + j'.1.1), trivial⟩ j'
      ⟨PolynomialActionHighestWeight.vPt v (u.1 + j'.1.1), by rw [CoefficientSurjection.vPt_add hv]; exact u.2⟩ u
      (Subtype.ext (CoefficientSurjection.offPt_add hv j'.1)) (CoefficientSurjection.vPt_add hv j'.1))).symm
  rw [← add_sub_cancel μ₀ μ]
  exact Submodule.add_mem_sup h0 h1
end FiltrationLowerBound
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing PhiModuleTheory.AdicSeparatedExtensionality

noncomputable section
namespace Classicality
namespace RestrictionToPlace
theorem res_holds : PolynomialActionHighestWeight.Res := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C Γ σ _ P 𝔞 B _ _ _ ev k v a₀ M hB hmono d W₀ Pb 𝔟 M' hl hM' hfac hdg hdv
  have hB' : CompleteLocalCoefficient B (((algebraMap O B).comp (ev : PowerSeries O →+* O)) (PowerSeries.C ϖ)) := by
    rw [UniformizerCancellation.fC]; exact hB
  haveI := hB.noe
  have hg : ∀ δ x, CoordinateLinearMap.latticeTensorMap hmono hM' Pb W₀ (M.act δ x) =
      ProfiniteCoefficientModule.act (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M') δ (CoordinateLinearMap.latticeTensorMap hmono hM' Pb W₀ x) := by
    intro δ x
    have e : ∀ c, (CoordinateLinearMap.latticeTensorMap hmono hM' Pb W₀ (M.act δ x) : Fin d → M'.X) c =
        (ProfiniteCoefficientModule.act (tensorWithMatrixAction ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M') δ (CoordinateLinearMap.latticeTensorMap hmono hM' Pb W₀ x) :
          Fin d → M'.X) c := fun c => by
      exact (ActionCoordinateCongruence.key hB' hmono hM' W₀ hl hfac δ x c).trans
        (TensorActionCoordinates.tenP_act_apply_eq_sum ((algebraMap O B).mapMatrix.toMonoidHom.comp W₀) M' δ (CoordinateLinearMap.latticeTensorMap hmono hM' Pb W₀ x) c).symm
    exact funext e
  obtain ⟨n, hn⟩ := CoefficientSurjection.surj hO.irr hO.pm hmono hM' W₀ hl
  exact ⟨CoordinateLinearMap.latticeTensorMap hmono hM' Pb W₀, hg, ⟨n, hn⟩, fun i => ⟨_, FiltrationUpperBound.filt_le hmono hM' Pb W₀ i⟩,
    FiltrationLowerBound.filt_ge hmono hM' W₀ hl, UniformizerCancellation.smallSlope_ker_gmap ev hB hmono hM' a₀ k W₀ hl hdg hdv hg⟩
end RestrictionToPlace
end Classicality
end
end
section

namespace Classicality
theorem classicality_at_place₂ (hR : PolynomialActionHighestWeight.Rep) (hO : PolynomialActionHighestWeight.Off) : T.ClS :=
  OnePlaceClassicality.classicality_of_rep_of_mod hR (OnePlaceClassicality.mod_of hO RestrictionToPlace.res_holds)
end Classicality

end
section

open scoped Matrix

noncomputable section
namespace Classicality
namespace ReversedUnitriangular
section mat
variable {R : Type} [CommRing R] {N : ℕ}
def antiTranspose (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R := Matrix.of fun i j => M j.rev i.rev

theorem antiTranspose_mul (A B : Matrix (Fin N) (Fin N) R) : antiTranspose (A * B) = antiTranspose B * antiTranspose A := by
  ext i j
  simp only [antiTranspose, Matrix.of_apply, Matrix.mul_apply]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp [mul_comm]

theorem antiTranspose_map {S : Type} [CommRing S] (f : R →+* S) (M : Matrix (Fin N) (Fin N) R) : (antiTranspose M).map f = antiTranspose (M.map f) := by
  ext i j; rfl

theorem low_mul_diag {A B : Matrix (Fin N) (Fin N) R} (hA : ∀ i j, i < j → A i j = 0) (hB : ∀ i j, i < j → B i j = 0)
    (i : Fin N) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hB l i h, mul_zero]
    · rw [hA i l h, zero_mul]
  · simp

theorem map_inv_eq {E : Type} [Field E] (f : R →+* E) (A B : Matrix (Fin N) (Fin N) R) (h : B * A = 1) :
    B.map f = (A.map f)⁻¹ := by
  have h2 : B.map f * A.map f = 1 := by rw [← Matrix.map_mul, h, Matrix.map_one _ f.map_zero f.map_one]
  exact (Matrix.inv_eq_left_inv h2).symm

theorem isUnit_det_unitriangular (y : {x : Fin N × Fin N // x.1 < x.2} → R) : IsUnit (upperUnipotentMatrix y).det := by
  rw [Matrix.det_of_isUpperTriangular (UnipotentLowerTriangularUniqueness.uniM_blockTriangular y)]
  simp [UnipotentLowerTriangularUniqueness.uniM_apply_diag]

theorem blockTriangular_unitriangular_inv (y : {x : Fin N × Fin N // x.1 < x.2} → R) : (upperUnipotentMatrix y)⁻¹.BlockTriangular id := by
  letI := (upperUnipotentMatrix y).invertibleOfIsUnitDet (isUnit_det_unitriangular y)
  exact Matrix.blockTriangular_inv_of_blockTriangular (UnipotentLowerTriangularUniqueness.uniM_blockTriangular y)

theorem unitriangular_inv_apply_self (y : {x : Fin N × Fin N // x.1 < x.2} → R) (i : Fin N) : (upperUnipotentMatrix y)⁻¹ i i = 1 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_det_unitriangular y)) i) i
  rw [UnipotentLowerTriangularUniqueness.up_mul_diag (blockTriangular_unitriangular_inv y) (UnipotentLowerTriangularUniqueness.uniM_blockTriangular y), UnipotentLowerTriangularUniqueness.uniM_apply_diag, mul_one] at h
  simpa using h

theorem unitriangular_dual_eq_antiTranspose_inv (y : {x : Fin N × Fin N // x.1 < x.2} → R) :
    upperUnipotentMatrix (fun x => (upperUnipotentMatrix y)⁻¹ x.1.2.rev x.1.1.rev) = antiTranspose (upperUnipotentMatrix y)⁻¹ := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [upperUnipotentMatrix, antiTranspose, h]
  · rw [UnipotentLowerTriangularUniqueness.uniM_apply_diag]; simp only [antiTranspose, Matrix.of_apply]; rw [unitriangular_inv_apply_self]
  · have h1 : ¬ i < j := not_lt.2 h.le
    have h2 : i ≠ j := h.ne'
    simp only [upperUnipotentMatrix, antiTranspose, Matrix.of_apply, h1, h2, dif_neg, if_false, not_false_eq_true]
    exact (blockTriangular_unitriangular_inv y (Fin.rev_lt_rev.2 h)).symm
end mat
end ReversedUnitriangular
end Classicality
end
end
section

open ChangeOfWeight
open scoped Matrix Classical

noncomputable section
namespace Classicality
namespace TriangularDecomposition
open ReversedUnitriangular
section loc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

theorem unit_inv (w : Oˣ) : algebraMap O E ((w⁻¹ : Oˣ) : O) = (algebraMap O E w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

theorem triangularDecomposition_dual_point (T : Set L.V) (θ : L.G N ≃* L.G N) (δ : L.G N) (y y' : L.Var N → O) (u : L.Emb → Fin N → Oˣ)
    (hθ : IsOut T θ) (h : LocalDataAtPrime.Dec δ y y' u) : LocalDataAtPrime.Dec (θ δ) (DeepTriangularDecomposition.dualUnitriangularPoint T y) (DeepTriangularDecomposition.dualUnitriangularPoint T y') (DeepTriangularDecomposition.dualUnits T u) := by
  intro e
  obtain ⟨b, k, hb, hd, heq⟩ := h e
  by_cases he : L.pl e ∈ T
  · have hb0 : ∀ i, b i i ≠ 0 := fun i => by
      rw [hd]; exact mul_ne_zero (zpow_ne_zero _ (OffPlaceComponent.DecompositionUniqueness.embedding_uniformizer_ne_zero₂ e)) (OffPlaceComponent.DecompositionUniqueness.unit_ne _)
    have hdet : IsUnit b.det := by
      rw [Matrix.det_of_lowerTriangular b (fun i j (hij : OrderDual.toDual j < OrderDual.toDual i) => hb i j hij)]
      exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hb0 i)
    letI := b.invertibleOfIsUnitDet hdet
    have hbl : (b⁻¹).BlockTriangular OrderDual.toDual :=
      Matrix.blockTriangular_inv_of_blockTriangular (fun i j (hij : OrderDual.toDual j < OrderDual.toDual i) => hb i j hij)
    have hbl' : ∀ i j, i < j → b⁻¹ i j = 0 := fun i j hij => hbl hij
    have hbi : ∀ i, b⁻¹ i i = (b i i)⁻¹ := fun i => by
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) i) i
      rw [low_mul_diag hbl' hb, Matrix.one_apply_eq] at h1
      exact eq_inv_of_mul_eq_one_left h1
    refine ⟨antiTranspose b⁻¹, fun i => -k i.rev, fun i j hij => hbl' _ _ (Fin.rev_lt_rev.2 hij), fun i => ?_, ?_⟩
    · simp only [antiTranspose, Matrix.of_apply, hbi, hd, DeepTriangularDecomposition.dualUnits, he, if_true, unit_inv, zpow_neg, mul_inv]
    · have hy : ∀ z : L.Var N → O, (upperUnipotentMatrix fun x => DeepTriangularDecomposition.dualUnitriangularPoint T z (e, x)) = antiTranspose (upperUnipotentMatrix fun x => z (e, x))⁻¹ := fun z => by
        rw [← unitriangular_dual_eq_antiTranspose_inv]; congr 1; funext x; simp [DeepTriangularDecomposition.dualUnitriangularPoint, he]
      have hθe : (θ δ (L.pl e)).val = antiTranspose ((δ (L.pl e))⁻¹).val := by
        ext i j; rw [hθ]; simp [he, antiTranspose]
      have hD := map_inv_eq (L.τ e : L.K (L.pl e) →+* E) _ _ (δ (L.pl e)).inv_mul
      have hn := fun z : L.Var N → O => map_inv_eq (algebraMap O E) _ _ (Matrix.nonsing_inv_mul _ (isUnit_det_unitriangular fun x => z (e, x)))
      rw [hy, hy, hθe]
      change (antiTranspose _).map (L.τ e : L.K (L.pl e) →+* E) * (antiTranspose _).map (algebraMap O E) = (antiTranspose _).map (algebraMap O E) * _
      rw [antiTranspose_map, antiTranspose_map, antiTranspose_map, ← antiTranspose_mul, ← antiTranspose_mul, hn, hn, hD, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]
      change antiTranspose ((δ (L.pl e)).val.map (L.τ e) * _)⁻¹ = _
      rw [heq]
  · refine ⟨b, k, hb, fun i => by simp [hd, DeepTriangularDecomposition.dualUnits, he], ?_⟩
    have hθe : (θ δ (L.pl e)).val = (δ (L.pl e)).val := by ext i j; rw [hθ]; simp [he]
    have hy : ∀ z : L.Var N → O, (fun x => DeepTriangularDecomposition.dualUnitriangularPoint T z (e, x)) = fun x => z (e, x) := fun z => by
      funext x; simp [DeepTriangularDecomposition.dualUnitriangularPoint, he]
    rw [hθe, hy, hy, heq]
end loc

theorem decD : DeepTriangularDecomposition.DecompositionDuality := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N T θ δ y y' u hθ h
  exact triangularDecomposition_dual_point T θ δ y y' u hθ h

theorem decU : DeepTriangularDecomposition.DecompositionUniqueness₃ := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N δ y y₁ y₂ u₁ u₂ h₁ h₂
  have hinj : Function.Injective (algebraMap O E) := by
    haveI := hO.frac; exact IsFractionRing.injective O E
  exact ⟨funext fun x => (OffPlaceComponent.DecompositionUniqueness.dec_uniq hinj x.1 rfl (fun _ => rfl) h₁ h₂).1 x.2,
    funext fun e => (OffPlaceComponent.DecompositionUniqueness.dec_uniq hinj e rfl (fun _ => rfl) h₁ h₂).2⟩
end TriangularDecomposition
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical

noncomputable section
namespace Classicality
namespace DualProductConjugation
section loc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

theorem prod_dual (T : Set L.V) (u : L.Emb → Fin N → Oˣ) (β η : L.Emb → Fin N → ℤ) (a : ℤ) :
    (∏ e, ∏ i, DeepTriangularDecomposition.dualUnits T u e i ^ (β e i + a * η e i)) = ∏ e, ∏ i, u e i ^ (dualWeightOn T β e i + a * dualWeightOn T η e i) := by
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : L.pl e ∈ T
  · simp only [DeepTriangularDecomposition.dualUnits, dualWeightOn, he, if_true]
    refine Eq.trans ?_ (Equiv.prod_comp Fin.revPerm _)
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, inv_zpow']
    congr 1; ring
  · simp [DeepTriangularDecomposition.dualUnits, dualWeightOn, he]
end loc

theorem conj : DeepTriangularDecomposition.Conj := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO hPI N T θ φ s hθ hφ hsd hsv C β η 𝔞 𝔟 h𝔞 h𝔟 δ j m S hS
  let G : ℕ → Finset (L.MonomialExponent N) := fun d => (𝔞.fin d).toFinset
  have hG : ∀ d l, l ∈ G d ↔ LocalDataAtPrime.deg l ≤ d := fun d l => by simp [G]
  have hz : ∀ m l, ¬ LocalDataAtPrime.deg l = LocalDataAtPrime.deg m → 𝔞.a (φ δ) j l * PowerSeries.C (s l m) = 0 := fun m l h => by
    by_cases h' : s l m = 0
    · rw [h', map_zero, mul_zero]
    · exact absurd (hsd l m h').symm h
  let c : L.MonomialExponent N → PowerSeries O := fun m => (∑ l ∈ G (LocalDataAtPrime.deg m), 𝔞.a (φ δ) j l * PowerSeries.C (s l m)) -
    (s j).sum fun l c => PowerSeries.C c * 𝔟.a δ l m
  have h1 : ∀ R : ℕ, {m | ¬ PowerSeries.C ϖ ^ R ∣ c m}.Finite := fun R => by
    refine (𝔞.fin (LocalDataAtPrime.deg j + C * R)).subset fun m hm => ?_
    by_contra hlt
    simp only [Set.mem_setOf_eq, not_le] at hlt hm
    apply hm
    refine dvd_sub (Finset.dvd_sum fun l _ => ?_) (Finset.dvd_sum fun l hl => ?_)
    · by_cases h' : s l m = 0
      · rw [h', map_zero, mul_zero]; exact dvd_zero _
      · have := hsd l m h'
        exact Dvd.dvd.mul_right (𝔞.bnd (φ δ) j l R (by omega)) _
    · have := hsd j l (Finsupp.mem_support_iff.1 hl)
      exact Dvd.dvd.mul_left (𝔟.bnd δ l m R (by omega)) _
  have hevC : ∀ (ev : PowerSeries O →ₐ[O] O) (a : O), ev (PowerSeries.C a) = a := fun ev a => ev.commutes a
  have h2 : ∀ (y : L.Var N → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ,
      ∃ S₀ : Finset (L.MonomialExponent N), ∀ S ⊇ S₀, ϖ ^ R ∣ ∑ l ∈ S, ev (c l) * l.prod fun x k => y x ^ k := by
    intro y ev r hev R
    obtain ⟨y', u, hd', hPb⟩ := h𝔟 δ y
    obtain ⟨y'', u'', hd'', hPa⟩ := h𝔞 (φ δ) (DeepTriangularDecomposition.dualUnitriangularPoint T y)
    have hdd := TriangularDecomposition.triangularDecomposition_dual_point T θ δ y y' u hθ hd'
    rw [hφ] at hd''
    obtain ⟨e1, e2⟩ := TriangularDecomposition.decU p O E ϖ L hO N _ _ _ _ _ _ hd'' hdd
    subst e1 e2
    refine ⟨G (LocalDataAtPrime.deg j + C * R), fun S hS => ?_⟩
    have hAd : ∀ l, LocalDataAtPrime.deg j + C * R < LocalDataAtPrime.deg l → ϖ ^ R ∣ ev (𝔞.a (φ δ) j l) := fun l hl => by
      have := map_dvd ev (𝔞.bnd (φ δ) j l R (by omega))
      rwa [map_pow, hevC] at this
    have hA := SubstitutedSumCongruence.dvd_substitution_coordinates_sub LocalDataAtPrime.deg s hsd (fun l => ev (𝔞.a (φ δ) j l)) (fun m => m.prod fun x k => y x ^ k)
      (fun l => l.prod fun x k => DeepTriangularDecomposition.dualUnitriangularPoint T y x ^ k) (fun l => hsv l y) ϖ R (LocalDataAtPrime.deg j + C * R) hAd
      (G (LocalDataAtPrime.deg j + C * R)) (hG _) (fun m => G (LocalDataAtPrime.deg m)) (fun m l h => (hG _ _).2 h.le) S hS
    have hPa' := hPa ev r hev j R (G (LocalDataAtPrime.deg j + C * R)) (fun l hl => (hG _ _).2 hl)
    have hB := SubstitutedSumCongruence.dvd_sum_substituted_monomials_sub (s j) (fun l m => ev (𝔟.a δ l m)) (fun m => m.prod fun x k => y x ^ k)
      (fun l => l.prod fun x k => y' x ^ k) _ ϖ R S (fun l hl => hPb ev r hev l R S (fun m hm => hS ((hG _ _).2 (by
        have := hsd j l (Finsupp.mem_support_iff.1 hl); omega))))
    have hU := congrArg Units.val (prod_dual T u β η ((p : ℤ) * r))
    have hc : ∑ m ∈ S, ev (c m) * (m.prod fun x k => y x ^ k) =
        (∑ m ∈ S, (∑ l ∈ G (LocalDataAtPrime.deg m), ev (𝔞.a (φ δ) j l) * s l m) * m.prod fun x k => y x ^ k) -
        ∑ m ∈ S, ((s j).sum fun l c => c * ev (𝔟.a δ l m)) * m.prod fun x k => y x ^ k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [c, Finsupp.sum, map_sub, map_sum, map_mul, hevC, sub_mul]
    rw [hc]
    convert dvd_sub (dvd_add hA hPa') hB using 1
    rw [hsv j y', hU]
    ring
  have key := hPI p O E ϖ L hO (L.Var N) c h1 h2
  rw [SubstitutedSumCongruence.sum_eq_of (fun l => LocalDataAtPrime.deg l = LocalDataAtPrime.deg m) _ (hz m) S (G (LocalDataAtPrime.deg m)) hS (fun l hl => (hG _ _).2 hl.le)]
  exact sub_eq_zero.1 (key m)
end DualProductConjugation
end Classicality
end
end
section

namespace Classicality
namespace DeepTriangularDecomposition
theorem decD_holds : DecompositionDuality := TriangularDecomposition.decD
theorem decU_holds : DecompositionUniqueness₃ := TriangularDecomposition.decU
theorem conj_holds : Conj := DualProductConjugation.conj
end DeepTriangularDecomposition
end Classicality

end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MinorRepresentation
def NormalisedAlgebraicRepresentation : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N k : ℕ) (v : L.V) (ιc : E →+* ℂ) (μ : L.Emb → Fin N → ℤ),
  (∀ e, L.pl e = v → ∀ i j : Fin N, i < j → μ e i + k ≤ μ e j) →
  ∃ (d : ℕ) (W : L.G N →* Matrix (Fin d) (Fin d) E) (W₀ : L.IwahoriDominantMonoid N →* Matrix (Fin d) (Fin d) O)
    (P : Fin d → MvPolynomial (L.Var N) O), IsAlgW ιc v μ W ∧
    (∀ (x : L.G N) (hx : x ∈ L.SemilocalIwahoriSubgroup N), W x = (W₀ ⟨x, show x ∈ L.IwahoriDominantMonoid N from le_sup_left (a := (L.SemilocalIwahoriSubgroup N).toSubmonoid) hx⟩).map (algebraMap O E)) ∧
    (∀ (a : L.V → Fin N → ℤ) (h : L.tor a ∈ L.IwahoriDominantMonoid N), Antitone (a v) →
      W (L.tor a) = (∏ e ∈ Finset.univ.filter (L.pl · = v), L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ ∑ i, μ e i * a v i) •
        (W₀ ⟨_, h⟩).map (algebraMap O E)) ∧
    (∀ x : L.G N, (∀ i j, (x v).val i j ∈ L.Ov v ∧ (x v)⁻¹.val i j ∈ L.Ov v) → ∀ a b, W x a b ∈ (algebraMap O E).range) ∧
    PolynomialActionHighestWeight.IsPolynomialLattice v k P ∧ ∀ δ : L.IwahoriDominantMonoid N, PolynomialActionHighestWeight.PolyAct v μ (δ : L.G N) P (W₀ δ)

theorem rep_of (hR : NormalisedAlgebraicRepresentation) : PolynomialActionHighestWeight.Rep := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N k v ιc μ hμ
  obtain ⟨d, W, W₀, P, hA, hI, hD, hZ, hL, hP⟩ := hR p O E ϖ L hO N k v ιc μ hμ
  refine ⟨d, W, W₀, P, hA, ?_, hZ, hL, hP⟩
  intro δ a ha x hx y hy hδ
  have hxD : x ∈ L.IwahoriDominantMonoid N := le_sup_left (a := (L.SemilocalIwahoriSubgroup N).toSubmonoid) hx
  have hyD : y ∈ L.IwahoriDominantMonoid N := le_sup_left (a := (L.SemilocalIwahoriSubgroup N).toSubmonoid) hy
  have hxi : x⁻¹ ∈ L.IwahoriDominantMonoid N := le_sup_left (a := (L.SemilocalIwahoriSubgroup N).toSubmonoid) ((L.SemilocalIwahoriSubgroup N).inv_mem hx)
  have hyi : y⁻¹ ∈ L.IwahoriDominantMonoid N := le_sup_left (a := (L.SemilocalIwahoriSubgroup N).toSubmonoid) ((L.SemilocalIwahoriSubgroup N).inv_mem hy)
  have ht : L.tor a = x⁻¹ * (δ : L.G N) * y⁻¹ := by rw [hδ]; group
  have htD : L.tor a ∈ L.IwahoriDominantMonoid N := ht ▸ (L.IwahoriDominantMonoid N).mul_mem ((L.IwahoriDominantMonoid N).mul_mem hxi δ.2) hyi
  have hδ' : δ = ⟨x, hxD⟩ * ⟨L.tor a, htD⟩ * ⟨y, hyD⟩ := Subtype.ext hδ
  have e : (W₀ δ).map (algebraMap O E) = (W₀ ⟨x, hxD⟩).map (algebraMap O E) * (W₀ ⟨L.tor a, htD⟩).map (algebraMap O E) *
      (W₀ ⟨y, hyD⟩).map (algebraMap O E) := by
    rw [hδ', map_mul, map_mul, Matrix.map_mul, Matrix.map_mul]
  rw [e, hδ, map_mul, map_mul, hI x hx, hI y hy, hD a htD (ha v), Matrix.mul_smul, Matrix.smul_mul]
end MinorRepresentation

namespace MinorRepresentation
section
variable {E : Type} [Field E] {N : ℕ}
def IwP (O : Type) [CommRing O] [Algebra O E] (t : Eˣ) : Subgroup (GL (Fin N) E) :=
  Subgroup.closure {g | ∀ i j, g.val i j ∈ (algebraMap O E).range ∧ g⁻¹.val i j ∈ (algebraMap O E).range ∧
    (j < i → ∃ z : O, g.val i j = (t : E) * algebraMap O E z)}
def diagonalZpowUnit (t : Eˣ) (a : Fin N → ℤ) : GL (Fin N) E :=
  ⟨Matrix.diagonal fun i => ((t ^ a i : Eˣ) : E), Matrix.diagonal fun i => ((t ^ (-a i) : Eˣ) : E),
    by rw [Matrix.diagonal_mul_diagonal]; simp [← Units.val_mul, ← zpow_add, ← Matrix.diagonal_one, -Units.val_zpow_eq_zpow_val],
    by rw [Matrix.diagonal_mul_diagonal]; simp [← Units.val_mul, ← zpow_add, ← Matrix.diagonal_one, -Units.val_zpow_eq_zpow_val]⟩
def DlP (O : Type) [CommRing O] [Algebra O E] (t : Eˣ) : Submonoid (GL (Fin N) E) :=
  (IwP O t).toSubmonoid ⊔ Submonoid.closure {g | ∃ a : Fin N → ℤ, Antitone a ∧ g = diagonalZpowUnit t a}
def hdeg (j : {x : Fin N × Fin N // x.1 < x.2} →₀ ℕ) : ℕ := j.sum fun x m => m * (x.1.2.val - x.1.1.val)
end
def MinRep : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E] (t : Eˣ) (π : O),
  algebraMap O E π = t → ¬ IsUnit π → ∀ (N k : ℕ) (μ : Fin N → ℤ), (∀ i j : Fin N, i < j → μ i + k ≤ μ j) → ∀ ιc : E →+* ℂ,
  ∃ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E)
    (T₀ : DlP (N := N) O t →* Matrix (Fin D) (Fin D) O) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ) (R R' : Matrix (Fin D) (Fin D) ℂ),
    LinearIndependent O q ∧
    (∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range q)) ∧
    (∀ (g : GL (Fin N) E) (y y' : {x : Fin N × Fin N // x.1 < x.2} → E) (b : Matrix (Fin N) (Fin N) E),
      (∀ i j, i < j → b i j = 0) → g.val * upperUnipotentMatrix y = upperUnipotentMatrix y' * b →
      ∀ c, (∏ i, b i i ^ μ i) * MvPolynomial.eval y' ((q c).map (algebraMap O E)) =
        ∑ c', T g c c' * MvPolynomial.eval y ((q c').map (algebraMap O E))) ∧
    (∀ g : GL (Fin N) E, (∀ i j, g.val i j ∈ (algebraMap O E).range ∧ g⁻¹.val i j ∈ (algebraMap O E).range) →
      ∀ a b, T g a b ∈ (algebraMap O E).range) ∧
    (∀ (g : GL (Fin N) E) (hg : g ∈ IwP O t), T g = (T₀ ⟨g, show g ∈ DlP O t from le_sup_left (a := (IwP O t).toSubmonoid) hg⟩).map (algebraMap O E)) ∧
    (∀ (a : Fin N → ℤ) (h : diagonalZpowUnit t a ∈ DlP O t), Antitone a → T (diagonalZpowUnit t a) = ((t : E) ^ ∑ i, μ i * a i) • (T₀ ⟨_, h⟩).map (algebraMap O E)) ∧
    (∀ (g : DlP (N := N) O t) (y y' : {x : Fin N × Fin N // x.1 < x.2} → O) (b : Matrix (Fin N) (Fin N) E) (kk : Fin N → ℤ) (u : Fin N → Oˣ),
      (∀ i j, i < j → b i j = 0) → (∀ i, b i i = (t : E) ^ kk i * algebraMap O E (u i)) →
      (g : GL (Fin N) E).val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y').map (algebraMap O E) * b →
      ∀ c, ((∏ i, u i ^ μ i : Oˣ) : O) * MvPolynomial.eval y' (q c) = ∑ c', T₀ g c c' * MvPolynomial.eval y (q c')) ∧
    DefiniteUnitaryGroup.IsHighestWeightRep (fun i => μ i.rev) ξ ∧ R * R' = 1 ∧ R' * R = 1 ∧
    ∀ g : GL (Fin N) E, (T g).map ιc * R = R * ξ (Matrix.GeneralLinearGroup.map ιc g)
end MinorRepresentation
end Classicality
end
end
section

open scoped Classical Matrix

noncomputable section
namespace Classicality
namespace LocalMonoidMap
open MinorRepresentation
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) {N : ℕ}

def phi (e : L.Emb) : L.G N →* GL (Fin N) E :=
  (Matrix.GeneralLinearGroup.map (L.τ e : L.K (L.pl e) →+* E)).comp (Pi.evalMonoidHom (fun v => GL (Fin N) (L.K v)) (L.pl e))

theorem phi_val (e : L.Emb) (g : L.G N) (i j : Fin N) : (phi L e g).val i j = L.τ e ((g (L.pl e)).val i j) := rfl

theorem phi_inv_val (e : L.Emb) (g : L.G N) (i j : Fin N) : (phi L e g)⁻¹.val i j = L.τ e ((g (L.pl e))⁻¹.val i j) := by
  rw [← map_inv]; rfl

def tE (e : L.Emb) : Eˣ := Units.map ((L.τ e : L.K (L.pl e) →+* E) : L.K (L.pl e) →* E) (L.ϖ (L.pl e))

theorem coe_tE_eq_embedding_uniformizer (e : L.Emb) : (tE L e : E) = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) := rfl

theorem phi_mem_iwahori (e : L.Emb) {x : L.G N} (hx : x ∈ L.SemilocalIwahoriSubgroup N) : phi L e x ∈ IwP (N := N) O (tE L e) := by
  refine (Subgroup.closure_le ((IwP O (tE L e)).comap (phi L e))).2 ?_ hx
  intro g hg
  refine Subgroup.subset_closure fun i j => ⟨?_, ?_, fun hji => ?_⟩
  · rw [phi_val]; exact L.τint e _ (hg (L.pl e) i j).1
  · rw [phi_inv_val]; exact L.τint e _ (hg (L.pl e) i j).2.1
  · obtain ⟨z, hz⟩ := L.τint e _ ((hg (L.pl e) i j).2.2 hji)
    refine ⟨z, ?_⟩
    rw [phi_val, hz, coe_tE_eq_embedding_uniformizer, ← map_mul]
    congr 1
    rw [mul_comm, mul_assoc, Units.inv_mul, mul_one]

theorem phi_tor (e : L.Emb) (a : L.V → Fin N → ℤ) : phi L e (L.tor a) = diagonalZpowUnit (tE L e) (a (L.pl e)) := by
  ext i j
  rw [phi_val]
  simp only [LocalDataAtPrime.tor, diagonalZpowUnit, Matrix.diagonal_apply]
  split_ifs
  · simp [tE, map_zpow]
  · exact map_zero _

theorem embeddingMap_mem_deltaMonoid (e : L.Emb) {δ : L.G N} (hδ : δ ∈ L.IwahoriDominantMonoid N) : phi L e δ ∈ DlP (N := N) O (tE L e) := by
  have h : L.IwahoriDominantMonoid N ≤ (DlP (N := N) O (tE L e)).comap (phi L e) := by
    refine sup_le (fun x hx => le_sup_left (a := (IwP (N := N) O (tE L e)).toSubmonoid) (phi_mem_iwahori L e hx)) ?_
    refine (Submonoid.closure_le).2 fun t ht => ?_
    obtain ⟨a, ha, rfl⟩ := ht
    show phi L e (L.tor a) ∈ DlP (N := N) O (tE L e)
    rw [phi_tor]
    exact le_sup_right (a := (IwP (N := N) O (tE L e)).toSubmonoid) (Submonoid.subset_closure ⟨_, ha _, rfl⟩)
  exact h hδ

def psi (e : L.Emb) : L.IwahoriDominantMonoid N →* DlP (N := N) O (tE L e) where
  toFun δ := ⟨phi L e (δ : L.G N), embeddingMap_mem_deltaMonoid L e δ.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (phi L e) (x : L.G N) y)

end LocalMonoidMap
end Classicality
end
end
section

open Matrix Finset

noncomputable section
namespace Classicality
namespace KroneckerProductAction
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

def kr (A : ∀ i, Matrix (Fin (D i)) (Fin (D i)) R) : Matrix (∀ i, Fin (D i)) (∀ i, Fin (D i)) R :=
  Matrix.of fun a b => ∏ i, A i (a i) (b i)

theorem piKronecker_apply (A : ∀ i, Matrix (Fin (D i)) (Fin (D i)) R) (a b : ∀ i, Fin (D i)) :
    kr A a b = ∏ i, A i (a i) (b i) := rfl

theorem piKronecker_mul₂ (A B : ∀ i, Matrix (Fin (D i)) (Fin (D i)) R) : kr (fun i => A i * B i) = kr A * kr B := by
  ext a b
  simp only [piKronecker_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib]

theorem piKronecker_one₂ : kr (fun i => (1 : Matrix (Fin (D i)) (Fin (D i)) R)) = 1 := by
  ext a b
  simp only [piKronecker_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem piKronecker_map (f : R →+* S) (A : ∀ i, Matrix (Fin (D i)) (Fin (D i)) R) :
    (kr A).map f = kr fun i => (A i).map f := by
  ext a b
  simp [piKronecker_apply, map_prod]

theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (Fin (D i)) (Fin (D i)) R) :
    kr (fun i => c i • A i) = (∏ i, c i) • kr A := by
  ext a b
  simp [piKronecker_apply, Finset.prod_mul_distrib]

def krH {M : Type} [Monoid M] (eq : Fin (Fintype.card (∀ i, Fin (D i))) ≃ (∀ i, Fin (D i)))
    (T : ∀ i, M →* Matrix (Fin (D i)) (Fin (D i)) R) :
    M →* Matrix (Fin (Fintype.card (∀ i, Fin (D i)))) (Fin (Fintype.card (∀ i, Fin (D i)))) R where
  toFun m := (kr fun i => T i m).submatrix eq eq
  map_one' := by simp only [map_one, piKronecker_one₂, submatrix_one_equiv]
  map_mul' x y := by simp only [map_mul, piKronecker_mul₂, submatrix_mul_equiv]

theorem piKroneckerHom_apply {M : Type} [Monoid M] (eq : Fin (Fintype.card (∀ i, Fin (D i))) ≃ (∀ i, Fin (D i)))
    (T : ∀ i, M →* Matrix (Fin (D i)) (Fin (D i)) R) (m : M) (a b) :
    krH eq T m a b = ∏ i, T i m (eq a i) (eq b i) := rfl

end KroneckerProductAction
end Classicality
end
end
section

open Finset

noncomputable section
namespace Classicality
namespace ProductFunctionIndependence
variable {E : Type} [Field E]

theorem dual_pts {X : Type} {D : ℕ} (f : Fin D → X → E) (hf : LinearIndependent E f) (c : Fin D) :
    ∃ w : X →₀ E, ∀ c', (w.sum fun x a => a * f c' x) = if c' = c then 1 else 0 := by
  classical
  set v : X → (Fin D → E) := fun x c' => f c' x with hv
  have htop : Submodule.span E (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    have h0 : ∀ x, φ (v x) = 0 := fun x => by
      have : φ (v x) ∈ (Submodule.span E (Set.range v)).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
      rw [hmap] at this
      exact (Submodule.mem_bot E).1 this
    have hsum : ∀ u : Fin D → E, φ u = ∑ c', u c' * φ (Pi.single c' 1) := fun u => by
      conv_lhs => rw [show u = ∑ c', u c' • Pi.single c' (1 : E) from by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul]
    have hz : ∑ c', φ (Pi.single c' 1) • f c' = 0 := by
      ext x
      have := h0 x
      rw [hsum] at this
      simpa [Finset.sum_apply, hv, mul_comm] using this
    have hall := Fintype.linearIndependent_iff.1 hf _ hz
    apply hφ
    refine LinearMap.ext fun u => ?_
    rw [hsum]
    simp [hall]
  have hc : (Pi.single c (1 : E) : Fin D → E) ∈ Submodule.span E (Set.range v) := by rw [htop]; trivial
  obtain ⟨w, hw⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hc
  refine ⟨w, fun c' => ?_⟩
  have := congrFun hw c'
  simp only [Finsupp.sum, Finset.sum_apply] at this
  simp only [Finsupp.sum]
  simpa [hv, Pi.single_apply, mul_comm] using this

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {X : ι → Type}

theorem prod_indep (f : ∀ i, Fin (D i) → X i → E) (hf : ∀ i, LinearIndependent E (f i))
    (α : (∀ i, Fin (D i)) → E) (h : ∀ x : ∀ i, X i, ∑ b, α b * ∏ i, f i (b i) (x i) = 0) : α = 0 := by
  classical
  funext b
  show α b = 0
  choose w hw using fun i => dual_pts (f i) (hf i)
  have key : ∑ r ∈ Fintype.piFinset (fun i => (w i (b i)).support),
      (∏ i, w i (b i) (r i)) * ∑ b', α b' * ∏ i, f i (b' i) (r i) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [h r, mul_zero]
  rw [← key]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ b', ∑ r ∈ Fintype.piFinset (fun i => (w i (b i)).support),
      (∏ i, w i (b i) (r i)) * (α b' * ∏ i, f i (b' i) (r i)) = α b' * if b' = b then 1 else 0 := fun b' => by
    have : ∀ i, ((w i (b i)).sum fun x a => a * f i (b' i) x) = if b' i = b i then 1 else 0 := fun i => hw i (b i) (b' i)
    have hp : ∏ i, ((w i (b i)).sum fun x a => a * f i (b' i) x) = if b' = b then 1 else 0 := by
      simp_rw [this]
      by_cases hb : b' = b
      · subst hb; simp
      · rw [if_neg hb]
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [← hp]
    simp only [Finsupp.sum]
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [e]
  simp

theorem fun_indep {O : Type} [CommRing O] [IsDomain O] [Algebra O E] [IsFractionRing O E] [Infinite E] {σ : Type} {D : ℕ}
    (q : Fin D → MvPolynomial σ O) (hq : LinearIndependent O q) :
    LinearIndependent E (fun c (y : σ → E) => MvPolynomial.eval y ((q c).map (algebraMap O E))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) (Finset.univ.image g)
  choose a ha using fun c => hb (g c) (Finset.mem_image_of_mem g (Finset.mem_univ c))
  have hz : (∑ c, a c • q c).map (algebraMap O E) = 0 := by
    apply MvPolynomial.funext
    intro y
    have := congrFun hg y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have e : ∀ c, MvPolynomial.eval y ((a c • q c).map (algebraMap O E)) =
        algebraMap O E b * (g c * MvPolynomial.eval y ((q c).map (algebraMap O E))) := fun c => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_mul,
        MvPolynomial.eval_C, ha c, Algebra.smul_def, mul_assoc]
    rw [map_sum, map_sum]
    simp only [e, ← Finset.mul_sum, this, mul_zero, map_zero]
  have h0 : ∑ c, a c • q c = 0 := MvPolynomial.map_injective _ (IsFractionRing.injective O E) (by rw [hz, map_zero])
  have hac := Fintype.linearIndependent_iff.1 hq a h0 c
  have hbc := ha c
  rw [hac, map_zero, Algebra.smul_def] at hbc
  have hb0 : algebraMap O E b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  exact (mul_eq_zero.1 hbc.symm).resolve_left hb0

end ProductFunctionIndependence
end Classicality
end
end
section

open MvPolynomial Finset
open scoped Classical

noncomputable section
namespace Classicality
namespace RenamedProductIndependence
open MinorRepresentation
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) {N : ℕ}
  (v : L.V)

def rn (e : {e : L.Emb // L.pl e = v}) (x : {x : Fin N × Fin N // x.1 < x.2}) : L.Var N := (e.1, x)

theorem rn_inj (e : {e : L.Emb // L.pl e = v}) : Function.Injective (rn (N := N) L v e) := fun x y h => by
  simpa [rn] using h

def pr (f : ∀ e : {e : L.Emb // L.pl e = v}, MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) : MvPolynomial (L.Var N) O :=
  ∏ e, rename (rn L v e) (f e)

theorem pl_eq_of_mem_vars_pr (f : ∀ e : {e : L.Emb // L.pl e = v}, MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) :
    ∀ x ∈ (pr L v f).vars, L.pl x.1 = v := by
  intro x hx
  have := MvPolynomial.vars_prod (s := Finset.univ) (fun e => rename (rn L v e) (f e)) hx
  obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 this
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ _ he)
  exact e.2

theorem eval_map_pr_eq_prod {R : Type} [CommRing R] (g : O →+* R) (y : L.Var N → R)
    (f : ∀ e : {e : L.Emb // L.pl e = v}, MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) :
    eval y ((pr L v f).map g) = ∏ e, eval (fun x => y (e.1, x)) ((f e).map g) := by
  simp only [pr, map_prod, MvPolynomial.map_rename, MvPolynomial.eval_rename]
  rfl

theorem pr_mem_span_products {D : {e : L.Emb // L.pl e = v} → ℕ} (q : ∀ e, Fin (D e) → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
    (f : ∀ e : {e : L.Emb // L.pl e = v}, MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
    (hf : ∀ e, f e ∈ Submodule.span O (Set.range (q e))) :
    pr L v f ∈ Submodule.span O (Set.range fun b : (∀ e, Fin (D e)) => pr L v fun e => q e (b e)) := by
  choose c hc using fun e => (Submodule.mem_span_range_iff_exists_fun O).1 (hf e)
  have : pr L v f = ∑ b : (∀ e, Fin (D e)), (∏ e, c e (b e)) • pr L v fun e => q e (b e) := by
    simp only [pr, ← hc, map_sum, map_smul]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
  rw [this]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

def jc (j : L.MonomialExponent N) (e : {e : L.Emb // L.pl e = v}) : {x : Fin N × Fin N // x.1 < x.2} →₀ ℕ :=
  Finsupp.comapDomain (rn L v e) j (rn_inj L v e).injOn

theorem mono_split (j : L.MonomialExponent N) (hj : ∀ x ∈ j.support, L.pl x.1 = v) :
    j = ∑ e, Finsupp.mapDomain (rn L v e) (jc L v j e) := by
  ext ⟨e', x⟩
  rw [Finsupp.finset_sum_apply]
  by_cases h : L.pl e' = v
  · rw [Finset.sum_eq_single ⟨e', h⟩]
    · rw [show ((e', x) : L.Var N) = rn L v ⟨e', h⟩ x from rfl, Finsupp.mapDomain_apply_of_injective (rn_inj L v _)]
      rfl
    · intro e _ he
      apply Finsupp.mapDomain_notin_range
      rintro ⟨y, hy⟩
      apply he
      simp only [rn, Prod.mk.injEq] at hy
      exact Subtype.ext hy.1
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · have h0 : j (e', x) = 0 := by
      by_contra hne
      exact h (hj _ (Finsupp.mem_support_iff.2 hne))
    rw [h0]
    refine (Finset.sum_eq_zero fun e _ => Finsupp.mapDomain_notin_range _ _ ?_).symm
    rintro ⟨y, hy⟩
    simp only [rn, Prod.mk.injEq] at hy
    exact h (hy.1 ▸ e.2)

theorem monomial_eq_prod_monomial (j : L.MonomialExponent N) (hj : ∀ x ∈ j.support, L.pl x.1 = v) :
    MvPolynomial.monomial j (1 : O) = pr L v fun e => MvPolynomial.monomial (jc L v j e) 1 := by
  conv_lhs => rw [mono_split L v j hj]
  rw [MvPolynomial.monomial_sum_one]
  simp only [pr, MvPolynomial.rename_monomial]

theorem deg_mapDomain (e : {e : L.Emb // L.pl e = v}) (m : {x : Fin N × Fin N // x.1 < x.2} →₀ ℕ) :
    LocalDataAtPrime.deg (Finsupp.mapDomain (rn L v e) m) = hdeg m := by
  unfold LocalDataAtPrime.deg hdeg
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rfl

theorem hdeg_jc_le_deg (j : L.MonomialExponent N) (hj : ∀ x ∈ j.support, L.pl x.1 = v) (e : {e : L.Emb // L.pl e = v}) :
    hdeg (jc L v j e) ≤ LocalDataAtPrime.deg j := by
  have hs : LocalDataAtPrime.deg j = ∑ e, LocalDataAtPrime.deg (Finsupp.mapDomain (rn L v e) (jc L v j e)) := by
    conv_lhs => rw [mono_split L v j hj]
    unfold LocalDataAtPrime.deg
    rw [Finsupp.sum_finset_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rw [hs, ← deg_mapDomain L v e]
  exact Finset.single_le_sum (f := fun e => LocalDataAtPrime.deg (Finsupp.mapDomain (rn L v e) (jc L v j e)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

def join (x : ∀ _ : {e : L.Emb // L.pl e = v}, {x : Fin N × Fin N // x.1 < x.2} → E) : L.Var N → E :=
  fun z => if h : L.pl z.1 = v then x ⟨z.1, h⟩ z.2 else 0

theorem join_rn (x : ∀ _ : {e : L.Emb // L.pl e = v}, {x : Fin N × Fin N // x.1 < x.2} → E) (e : {e : L.Emb // L.pl e = v}) :
    (fun s => join L v x (e.1, s)) = x e := by
  funext s
  simp [join, e.2]

theorem linearIndependent_pr [IsDomain O] [IsFractionRing O E] [Infinite E] {D : {e : L.Emb // L.pl e = v} → ℕ}
    (q : ∀ e, Fin (D e) → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) (hq : ∀ e, LinearIndependent O (q e)) :
    LinearIndependent O (fun b : (∀ e, Fin (D e)) => pr L v fun e => q e (b e)) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα b
  have hE := ProductFunctionIndependence.prod_indep (E := E) (X := fun _ => {x : Fin N × Fin N // x.1 < x.2} → E)
    (fun e c y => eval y ((q e c).map (algebraMap O E))) (fun e => ProductFunctionIndependence.fun_indep (q e) (hq e))
    (fun b => algebraMap O E (α b)) (fun x => by
      have := congrArg (fun F => eval (join L v x) (F.map (algebraMap O E))) hα
      simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, map_zero] at this
      simp only [eval_map_pr_eq_prod, join_rn] at this
      exact this)
  have := congrFun hE b
  exact IsFractionRing.injective O E (by rw [this, map_zero]; rfl)

theorem eval_pr_eq_prod (y : L.Var N → O) (f : ∀ e : {e : L.Emb // L.pl e = v}, MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) :
    eval y (pr L v f) = ∏ e, eval (fun x => y (e.1, x)) (f e) := by
  simp only [pr, map_prod, MvPolynomial.eval_rename]
  rfl

end RenamedProductIndependence
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IntegralMinorAction
open MinorRepresentation
section
variable {O E : Type} [CommRing O] [Field E] [Algebra O E] {N D : ℕ}
def PolynomialActionIdentity (μ : Fin N → ℤ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
    (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) : Prop :=
  ∀ (g : GL (Fin N) E) (y y' : {x : Fin N × Fin N // x.1 < x.2} → E) (b : Matrix (Fin N) (Fin N) E),
    (∀ i j, i < j → b i j = 0) → g.val * upperUnipotentMatrix y = upperUnipotentMatrix y' * b →
    ∀ c, (∏ i, b i i ^ μ i) * MvPolynomial.eval y' ((q c).map (algebraMap O E)) =
      ∑ c', T g c c' * MvPolynomial.eval y ((q c').map (algebraMap O E))
def IsIntegralOnIntegralPoints (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) : Prop :=
  ∀ g : GL (Fin N) E, (∀ i j, g.val i j ∈ (algebraMap O E).range ∧ g⁻¹.val i j ∈ (algebraMap O E).range) →
    ∀ a b, T g a b ∈ (algebraMap O E).range
def complexForms (ιc : E →+* ℂ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) (c : Fin D) :
    MinorMonomialLattice.UpperUnitriangularMatrix N ℂ → ℂ :=
  fun n => MvPolynomial.eval (fun x => n.1 x.1.1 x.1.2) ((q c).map (ιc.comp (algebraMap O E)))
def IsComplexFormBasis (μ : Fin N → ℤ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) : Prop :=
  ∀ ιc : E →+* ℂ, LinearIndependent ℂ (complexForms ιc q) ∧
    Submodule.span ℂ (Set.range (complexForms ιc q)) = MinorMonomialLattice.MinorMonomialSpan (F := ℂ) ℂ (MinorMonomialLattice.wMult fun i => μ i.rev)
end
def MinRepD : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] (t : Eˣ) (π : O),
  algebraMap O E π = t → ¬ IsUnit π → ∀ (N k : ℕ) (μ : Fin N → ℤ), (∀ i j : Fin N, i < j → μ i + k ≤ μ j) → ∀ ιc : E →+* ℂ,
  ∃ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E)
    (T₀ : DlP (N := N) O t →* Matrix (Fin D) (Fin D) O) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ) (R R' : Matrix (Fin D) (Fin D) ℂ),
    LinearIndependent O q ∧
    (∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range q)) ∧
    (∀ (g : GL (Fin N) E) (y y' : {x : Fin N × Fin N // x.1 < x.2} → E) (b : Matrix (Fin N) (Fin N) E),
      (∀ i j, i < j → b i j = 0) → g.val * upperUnipotentMatrix y = upperUnipotentMatrix y' * b →
      ∀ c, (∏ i, b i i ^ μ i) * MvPolynomial.eval y' ((q c).map (algebraMap O E)) =
        ∑ c', T g c c' * MvPolynomial.eval y ((q c').map (algebraMap O E))) ∧
    (∀ g : GL (Fin N) E, (∀ i j, g.val i j ∈ (algebraMap O E).range ∧ g⁻¹.val i j ∈ (algebraMap O E).range) →
      ∀ a b, T g a b ∈ (algebraMap O E).range) ∧
    (∀ (g : GL (Fin N) E) (hg : g ∈ IwP O t), T g = (T₀ ⟨g, show g ∈ DlP O t from le_sup_left (a := (IwP O t).toSubmonoid) hg⟩).map (algebraMap O E)) ∧
    (∀ (a : Fin N → ℤ) (h : diagonalZpowUnit t a ∈ DlP O t), Antitone a → T (diagonalZpowUnit t a) = ((t : E) ^ ∑ i, μ i * a i) • (T₀ ⟨_, h⟩).map (algebraMap O E)) ∧
    (∀ (g : DlP (N := N) O t) (y y' : {x : Fin N × Fin N // x.1 < x.2} → O) (b : Matrix (Fin N) (Fin N) E) (kk : Fin N → ℤ) (u : Fin N → Oˣ),
      (∀ i j, i < j → b i j = 0) → (∀ i, b i i = (t : E) ^ kk i * algebraMap O E (u i)) →
      (g : GL (Fin N) E).val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y').map (algebraMap O E) * b →
      ∀ c, ((∏ i, u i ^ μ i : Oˣ) : O) * MvPolynomial.eval y' (q c) = ∑ c', T₀ g c c' * MvPolynomial.eval y (q c')) ∧
    DefiniteUnitaryGroup.IsHighestWeightRep (fun i => μ i.rev) ξ ∧ R * R' = 1 ∧ R' * R = 1 ∧
    ∀ g : GL (Fin N) E, (T g).map ιc * R = R * ξ (Matrix.GeneralLinearGroup.map ιc g)
def LatticeAndAlgebraicAction : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] (N k : ℕ) (μ : Fin N → ℤ), (∀ i j : Fin N, i < j → μ i + k ≤ μ j) →
  ∃ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E),
    LinearIndependent O q ∧ (∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range q)) ∧
    PolynomialActionIdentity μ q T ∧ IsIntegralOnIntegralPoints (O := O) T ∧ IsComplexFormBasis (E := E) μ q
def T0Part : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] (t : Eˣ) (π : O), algebraMap O E π = t → ¬ IsUnit π → ∀ (N k : ℕ) (μ : Fin N → ℤ),
  (∀ i j : Fin N, i < j → μ i + k ≤ μ j) → ∀ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
  (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E), LinearIndependent O q →
  (∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range q)) → PolynomialActionIdentity μ q T → IsIntegralOnIntegralPoints (O := O) T →
  ∃ T₀ : DlP (N := N) O t →* Matrix (Fin D) (Fin D) O,
    (∀ (g : GL (Fin N) E) (hg : g ∈ IwP O t), T g = (T₀ ⟨g, show g ∈ DlP O t from le_sup_left (a := (IwP O t).toSubmonoid) hg⟩).map (algebraMap O E)) ∧
    (∀ (a : Fin N → ℤ) (h : diagonalZpowUnit t a ∈ DlP O t), Antitone a → T (diagonalZpowUnit t a) = ((t : E) ^ ∑ i, μ i * a i) • (T₀ ⟨_, h⟩).map (algebraMap O E)) ∧
    ∀ (g : DlP (N := N) O t) (y y' : {x : Fin N × Fin N // x.1 < x.2} → O) (b : Matrix (Fin N) (Fin N) E) (kk : Fin N → ℤ) (u : Fin N → Oˣ),
      (∀ i j, i < j → b i j = 0) → (∀ i, b i i = (t : E) ^ kk i * algebraMap O E (u i)) →
      (g : GL (Fin N) E).val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y').map (algebraMap O E) * b →
      ∀ c, ((∏ i, u i ^ μ i : Oˣ) : O) * MvPolynomial.eval y' (q c) = ∑ c', T₀ g c c' * MvPolynomial.eval y (q c')
def XiPart : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (N : ℕ)
  (μ : Fin N → ℤ), Monotone μ → ∀ (ιc : E →+* ℂ) (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
  (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E), PolynomialActionIdentity μ q T → IsComplexFormBasis (E := E) μ q →
  ∃ (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ) (R R' : Matrix (Fin D) (Fin D) ℂ),
    DefiniteUnitaryGroup.IsHighestWeightRep (fun i => μ i.rev) ξ ∧ R * R' = 1 ∧ R' * R = 1 ∧
    ∀ g : GL (Fin N) E, (T g).map ιc * R = R * ξ (Matrix.GeneralLinearGroup.map ιc g)

theorem minRepD_of (h1 : LatticeAndAlgebraicAction) (h2 : T0Part) (h3 : XiPart) : MinRepD := by
  intro O E _ _ _ _ _ _ t π hπ hu N k μ hμ ιc
  obtain ⟨D, q, T, hq, hm, hA, hI, hC⟩ := h1 O E N k μ hμ
  obtain ⟨T₀, h5, h6, h7⟩ := h2 O E t π hπ hu N k μ hμ D q T hq hm hA hI
  have hmono : Monotone μ := fun i j hij => by
    rcases hij.lt_or_eq with h | h
    · have := hμ i j h; omega
    · rw [h]
  obtain ⟨ξ, R, R', h8, h9, h10, h11⟩ := h3 O E N μ hmono ιc D q T hA hC
  exact ⟨D, q, T, T₀, ξ, R, R', hq, hm, hA, hI, h5, h6, h7, h8, h9, h10, h11⟩
end IntegralMinorAction
end Classicality

namespace Classicality
namespace IntegralMinorAction
def XiId {N D : ℕ} (lam : Fin N → ℤ) (Q : Fin D → (MinorMonomialLattice.UpperUnitriangularMatrix N ℂ → ℂ)) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ) : Prop :=
  ∀ (g : GL (Fin N) ℂ) (m m' : MinorMonomialLattice.UpperUnitriangularMatrix N ℂ) (b : Matrix (Fin N) (Fin N) ℂ), b.IsLowerTriangular → (∀ i, b i i ≠ 0) →
    g.val * m.1 = m'.1 * b → ∀ c, (∏ i, b i i ^ lam i.rev) * Q c m' = ∑ c', ξ g c c' * Q c' m
def XiCon : Prop := ∀ (N D : ℕ) (lam : Fin N → ℤ), Antitone lam → ∀ Q : Fin D → (MinorMonomialLattice.UpperUnitriangularMatrix N ℂ → ℂ),
  LinearIndependent ℂ Q → Submodule.span ℂ (Set.range Q) = MinorMonomialLattice.MinorMonomialSpan (F := ℂ) ℂ (MinorMonomialLattice.wMult lam) →
  ∃ ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ, XiId lam Q ξ
def Agree : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (N : ℕ)
  (μ : Fin N → ℤ), Monotone μ → ∀ (ιc : E →+* ℂ) (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
  (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ), PolynomialActionIdentity μ q T → IsComplexFormBasis (E := E) μ q →
  XiId (fun i => μ i.rev) (complexForms ιc q) ξ → ∀ g : GL (Fin N) E, (T g).map ιc = ξ (Matrix.GeneralLinearGroup.map ιc g)

theorem xiPart_of (hC : XiCon) (hH : PolynomialActionHighestWeight.MinorModelIrreducible) (hA : Agree) : XiPart := by
  intro O E _ _ _ _ _ _ N μ hμ ιc D q T hT hB
  have hlam : Antitone fun i : Fin N => μ i.rev := fun i j hij => hμ (Fin.rev_le_rev.2 hij)
  obtain ⟨hli, hsp⟩ := hB ιc
  obtain ⟨ξ, hξ⟩ := hC N D _ hlam (complexForms ιc q) hli hsp
  refine ⟨ξ, 1, 1, hH N D _ (complexForms ιc q) ξ hlam hli hsp ?_, one_mul 1, one_mul 1, fun g => ?_⟩
  · intro g m m' b hb h0 he c
    exact hξ g m m' b hb h0 he c
  · rw [Matrix.mul_one, Matrix.one_mul, hA O E N μ hμ ιc D q T ξ hT hB hξ g]
end IntegralMinorAction
end Classicality
end
end
section

open MvPolynomial Finset
open scoped Classical Matrix

noncomputable section
namespace Classicality
namespace NormalisedRepOfMinors

theorem normalisedRepresentation_of_minorRepresentation (hM : IntegralMinorAction.MinRepD) : MinorRepresentation.NormalisedAlgebraicRepresentation := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N k v ιc μ hμ
  haveI := hO.frac
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  haveI : Infinite E := Infinite.of_injective (Nat.cast : ℕ → E) Nat.cast_injective
  have hπ : ∀ e : {e : L.Emb // L.pl e = v}, ∃ π : O, algebraMap O E π = LocalMonoidMap.tE L e.1 ∧ ¬ IsUnit π := fun e => by
    obtain ⟨π, hπ⟩ := L.τint e.1 _ (L.mem (L.pl e.1)).1
    exact ⟨π, hπ, L.τϖ e.1 π hπ⟩
  choose π hπ1 hπ2 using hπ
  have H := fun e : {e : L.Emb // L.pl e = v} => hM O E (LocalMonoidMap.tE L e.1) (π e) (hπ1 e) (hπ2 e) N k (μ e.1)
    (fun i j h => hμ e.1 e.2 i j h) ιc
  choose D q T T₀ ξ R R' hq hmon hact hint hiw htor hpa hhw hRR hRR' hξ using H
  set eqv := (Fintype.equivFin (∀ e, Fin (D e))).symm with heqv
  refine ⟨Fintype.card (∀ e, Fin (D e)), KroneckerProductAction.krH eqv fun e => (T e).comp (LocalMonoidMap.phi L e.1),
    KroneckerProductAction.krH eqv fun e => (T₀ e).comp (LocalMonoidMap.psi L e.1), fun b => RenamedProductIndependence.pr L v fun e => q e (eqv b e),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨D, ξ, (KroneckerProductAction.kr R).submatrix eqv id, (KroneckerProductAction.kr R').submatrix id eqv, hhw, ?_, ?_, ?_⟩
    · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, ← KroneckerProductAction.piKronecker_mul₂]
      simp only [hRR, KroneckerProductAction.piKronecker_one₂, Matrix.submatrix_one_equiv]
    · rw [← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, ← KroneckerProductAction.piKronecker_mul₂]
      simp only [hRR', KroneckerProductAction.piKronecker_one₂, Matrix.submatrix_id_id]
    · intro g
      have hW : ((KroneckerProductAction.krH eqv fun e => (T e).comp (LocalMonoidMap.phi L e.1)) g).map ιc =
          (KroneckerProductAction.kr fun e => (T e (LocalMonoidMap.phi L e.1 g)).map ιc).submatrix eqv eqv := by
        ext a b
        simp [KroneckerProductAction.piKroneckerHom_apply, KroneckerProductAction.piKronecker_apply, map_prod]
      have hX : (Matrix.of fun a b => ∏ e, ξ e (Matrix.GeneralLinearGroup.map (ιc.comp (L.τ e.1 : L.K (L.pl e.1) →+* E))
          (g (L.pl e.1))) (a e) (b e)) = (KroneckerProductAction.kr fun e => (ξ e (Matrix.GeneralLinearGroup.map ιc (LocalMonoidMap.phi L e.1 g)) :
            Matrix (Fin (D e)) (Fin (D e)) ℂ)).submatrix id id := by
        ext a b
        simp only [KroneckerProductAction.piKronecker_apply, Matrix.submatrix_apply, Matrix.of_apply, id]
        rfl
      have e2 := Matrix.submatrix_mul (KroneckerProductAction.kr R) (KroneckerProductAction.kr fun e => (ξ e (Matrix.GeneralLinearGroup.map ιc
        (LocalMonoidMap.phi L e.1 g)) : Matrix (Fin (D e)) (Fin (D e)) ℂ)) eqv id id Function.bijective_id
      rw [← KroneckerProductAction.piKronecker_mul₂] at e2
      rw [hW, hX, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, ← KroneckerProductAction.piKronecker_mul₂]
      simp only [hξ]
      exact e2
  · intro x hx
    ext a b
    rw [KroneckerProductAction.piKroneckerHom_apply, Matrix.map_apply, KroneckerProductAction.piKroneckerHom_apply, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    have h1 := hiw e _ (LocalMonoidMap.phi_mem_iwahori L e.1 hx)
    exact congrFun (congrFun h1 _) _
  · intro a h ha
    have hT : ∀ e : {e : L.Emb // L.pl e = v}, T e (LocalMonoidMap.phi L e.1 (L.tor a)) =
        ((LocalMonoidMap.tE L e.1 : E) ^ ∑ i, μ e.1 i * a v i) • (T₀ e (LocalMonoidMap.psi L e.1 ⟨_, h⟩)).map (algebraMap O E) := by
      intro e
      have hd : LocalMonoidMap.phi L e.1 (L.tor a) = MinorRepresentation.diagonalZpowUnit (LocalMonoidMap.tE L e.1) (a v) := by
        rw [LocalMonoidMap.phi_tor, e.2]
      have hm : MinorRepresentation.diagonalZpowUnit (LocalMonoidMap.tE L e.1) (a v) ∈ MinorRepresentation.DlP (N := N) O (LocalMonoidMap.tE L e.1) :=
        hd ▸ LocalMonoidMap.embeddingMap_mem_deltaMonoid L e.1 h
      have hp : LocalMonoidMap.psi L e.1 ⟨_, h⟩ = ⟨_, hm⟩ := Subtype.ext hd
      rw [hp, ← htor e (a v) hm ha, hd]
    ext a' b'
    rw [KroneckerProductAction.piKroneckerHom_apply, Matrix.smul_apply, Matrix.map_apply, KroneckerProductAction.piKroneckerHom_apply, map_prod, smul_eq_mul]
    simp only [MonoidHom.comp_apply, hT, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.filter (L.pl · = v)) (p := fun e => L.pl e = v) (by simp)]
    rfl
  · intro x hx a b
    rw [KroneckerProductAction.piKroneckerHom_apply]
    refine prod_mem fun e _ => ?_
    obtain ⟨e, he⟩ := e
    subst he
    exact hint _ _ (fun i j => ⟨by rw [LocalMonoidMap.phi_val]; exact L.τint e _ (hx i j).1,
      by rw [LocalMonoidMap.phi_inv_val]; exact L.τint e _ (hx i j).2⟩) _ _
  · refine ⟨fun b => RenamedProductIndependence.pl_eq_of_mem_vars_pr L v _, (RenamedProductIndependence.linearIndependent_pr L v q hq).comp eqv eqv.injective, ?_⟩
    intro j hj hk
    rw [RenamedProductIndependence.monomial_eq_prod_monomial L v j hj]
    have := RenamedProductIndependence.pr_mem_span_products L v q _ (fun e => hmon e _ ((RenamedProductIndependence.hdeg_jc_le_deg L v j hj e).trans hk))
    rwa [← eqv.surjective.range_comp] at this
  · intro δ y y' u hD b
    have he : ∀ (e : {e : L.Emb // L.pl e = v}) (c : Fin (D e)), ((∏ i, u e.1 i ^ μ e.1 i : Oˣ) : O) *
        eval (fun x => y' (e.1, x)) (q e c) =
        ∑ c', T₀ e (LocalMonoidMap.psi L e.1 δ) c c' * eval (fun x => y (e.1, x)) (q e c') := by
      intro e c
      obtain ⟨bb, kk, hlow, hdiag, heq⟩ := hD e.1
      exact hpa e (LocalMonoidMap.psi L e.1 δ) _ _ bb kk (u e.1) hlow hdiag heq c
    rw [RenamedProductIndependence.eval_pr_eq_prod, Units.coe_prod,
      Finset.prod_subtype (Finset.univ.filter (L.pl · = v)) (p := fun e => L.pl e = v) (by simp), ← Finset.prod_mul_distrib]
    simp only [he]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [KroneckerProductAction.piKroneckerHom_apply, RenamedProductIndependence.eval_pr_eq_prod, ← Finset.prod_mul_distrib]
    rfl

end NormalisedRepOfMinors
end Classicality
end
end
section

namespace Classicality
namespace PolynomialActionHighestWeight

theorem rep_holds (hM : IntegralMinorAction.MinRepD) : Rep := MinorRepresentation.rep_of (NormalisedRepOfMinors.normalisedRepresentation_of_minorRepresentation hM)

end PolynomialActionHighestWeight
end Classicality

end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace OffPlaceTorusAction
theorem actOne_holds : ActOne := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔟 f M δ hB h hδ
  refine LinearMap.ext fun μ => PhiModuleTheory.AdicSeparatedExtensionality.act_eq' hB h fun j r =>
    ⟨PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔟 Set.univ (deg j + C * r), fun l hl => (PhiModuleTheory.AdicSeparatedExtensionality.mem_ball 𝔟).2 hl, ?_⟩
  have hj : j ∈ PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔟 Set.univ (deg j + C * r) := (PhiModuleTheory.AdicSeparatedExtensionality.mem_ball 𝔟).2 (Nat.le_add_right _ _)
  have hs : ∑ l ∈ PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔟 Set.univ (deg j + C * r), f (𝔟.a δ j l) * PhiModuleTheory.AdicSeparatedExtensionality.coord h μ l =
      PhiModuleTheory.AdicSeparatedExtensionality.coord h μ j := by
    rw [Finset.sum_eq_single j]
    · rw [hδ, 𝔟.one, if_pos rfl, map_one, one_mul]
    · intro l _ hl
      rw [hδ, 𝔟.one, if_neg (fun e => hl (Subtype.ext e).symm), map_zero, zero_mul]
    · intro h'
      exact absurd hj h'
  rw [Module.End.one_apply, hs, sub_self]
  exact dvd_zero _
theorem torD_holds : DominantTorusDiagonal := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C Δ β η 𝔞 t ex hΔ hP hPts hIw ht hex
  subst hΔ
  rcases t with ⟨t, ht0⟩
  simp only at ht
  subst ht
  exact (hIw p O E ϖ L hO N).2.2.2.2 C β η 𝔞 hP hPts ex ht0 hex
theorem resEx_holds : ResEx := by
  intro B₀ Δ Mo _ _ ϖ deg C 𝔞 φ Q hv
  refine ⟨⟨fun δ j l => 𝔞.a (φ δ) j.1 l.1, 𝔞.pos, fun d => (𝔞.fin d).preimage Subtype.val_injective.injOn,
    fun δ j l r h => 𝔞.bnd (φ δ) j.1 l.1 r h, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro j l
    rw [map_one, 𝔞.one]
    rcases eq_or_ne j l with rfl | h
    · simp
    · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h]
  · intro δ δ' j l' r S hS
    let T := (𝔞.fin (deg j.1 + C * r)).toFinset
    have hc : ∀ l, deg l ≤ deg j.1 + C * r → l ∈ S.map (Function.Embedding.subtype Q) ∪ T.filter (fun l => ¬ Q l) := by
      intro l hl
      by_cases hq : Q l
      · exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨⟨l, hq⟩, hS ⟨l, hq⟩ hl, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hl, hq⟩)
    have hd : Disjoint (S.map (Function.Embedding.subtype Q)) (T.filter (fun l => ¬ Q l)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 ha
      exact (Finset.mem_filter.1 hb).2 b.2
    have := 𝔞.mul (φ δ) (φ δ') j.1 l'.1 r _ hc
    rw [Finset.sum_union hd, Finset.sum_map] at this
    have h0 : ∑ l ∈ T.filter (fun l => ¬ Q l), 𝔞.a (φ δ) j.1 l * 𝔞.a (φ δ') l l'.1 = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hv δ j.1 l j.2 (Finset.mem_filter.1 hl).2, zero_mul]
    rw [h0, add_zero, ← map_mul] at this
    exact this
end OffPlaceTorusAction
end OffPlaceComponent
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace DeepRestriction
theorem deepRes_holds : DeepRes := by
  intro B₀ B Δ Mo _ _ _ _ ϖ deg C 𝔞 f φ Q 𝔟 M₀ M' hB hv h𝔟 h0 h' δ i hδ x
  obtain ⟨μ, hμ0⟩ : ∃ μ, PhiModuleTheory.AdicSeparatedExtensionality.coord h0 μ = fun j => if hq : Q j.1 then PhiModuleTheory.AdicSeparatedExtensionality.coord h' x ⟨⟨j.1, hq⟩, trivial⟩ else 0 :=
    ⟨(PhiModuleTheory.AdicSeparatedExtensionality.coord h0).symm _, LinearEquiv.apply_symm_apply _ _⟩
  have hμ : ∀ j : (Set.univ : Set {j // Q j}), PhiModuleTheory.AdicSeparatedExtensionality.coord h0 μ ⟨j.1.1, trivial⟩ = PhiModuleTheory.AdicSeparatedExtensionality.coord h' x j := fun j => by
    rw [hμ0]
    simp only [dif_pos j.1.2]
  have hc : ∀ j : (Set.univ : Set {j // Q j}), PhiModuleTheory.AdicSeparatedExtensionality.coord h0 (M₀.act (φ δ) μ) ⟨j.1.1, trivial⟩ = PhiModuleTheory.AdicSeparatedExtensionality.coord h' (M'.act δ x) j := by
    intro j
    refine PhiModuleTheory.AdicSeparatedExtensionality.sep_eq hB.cpl.toIsHausdorff hB.mem fun r => ?_
    have d1 : f ϖ ^ r ∣ PhiModuleTheory.AdicSeparatedExtensionality.coord h0 (M₀.act (φ δ) μ) ⟨j.1.1, trivial⟩ -
        ∑ l ∈ PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔞 Set.univ (deg j.1.1 + C * r), f (𝔞.a (φ δ) j.1.1 l.1) * PhiModuleTheory.AdicSeparatedExtensionality.coord h0 μ l :=
      PhiModuleTheory.AdicSeparatedExtensionality.act_dvd_ball h0 (φ δ) μ ⟨j.1.1, trivial⟩ r
    have d2 : f ϖ ^ r ∣ PhiModuleTheory.AdicSeparatedExtensionality.coord h' (M'.act δ x) j -
        ∑ l ∈ PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔟 Set.univ (deg j.1.1 + C * r), f (𝔟.a δ j.1 l.1) * PhiModuleTheory.AdicSeparatedExtensionality.coord h' x l :=
      PhiModuleTheory.AdicSeparatedExtensionality.act_dvd_ball h' δ x j r
    have hs : ∑ l ∈ PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔟 Set.univ (deg j.1.1 + C * r), f (𝔟.a δ j.1 l.1) * PhiModuleTheory.AdicSeparatedExtensionality.coord h' x l =
        ∑ l ∈ PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔞 Set.univ (deg j.1.1 + C * r), f (𝔞.a (φ δ) j.1.1 l.1) * PhiModuleTheory.AdicSeparatedExtensionality.coord h0 μ l := by
      refine Finset.sum_bij_ne_zero (fun a _ _ => ⟨a.1.1, trivial⟩) ?_ ?_ ?_ ?_
      · intro a ha _
        exact (PhiModuleTheory.AdicSeparatedExtensionality.mem_ball (S := Set.univ) 𝔞).2 ((PhiModuleTheory.AdicSeparatedExtensionality.mem_ball (S := Set.univ) 𝔟).1 ha)
      · intro a₁ _ _ a₂ _ _ h
        have h1 := congrArg Subtype.val h
        simp only at h1
        exact Subtype.ext (Subtype.ext h1)
      · intro b hb hne
        have hq : Q b.1 := by
          by_contra hq
          exact hne (by rw [hv δ j.1.1 b.1 j.1.2 hq, map_zero, zero_mul])
        have hdb : deg b.1 ≤ deg j.1.1 + C * r := (PhiModuleTheory.AdicSeparatedExtensionality.mem_ball (S := Set.univ) 𝔞).1 hb
        have heq : f (𝔟.a δ j.1 ⟨b.1, hq⟩) * PhiModuleTheory.AdicSeparatedExtensionality.coord h' x ⟨⟨b.1, hq⟩, trivial⟩ = f (𝔞.a (φ δ) j.1.1 b.1) * PhiModuleTheory.AdicSeparatedExtensionality.coord h0 μ b := by
          rw [h𝔟, ← hμ ⟨⟨b.1, hq⟩, trivial⟩]
        exact ⟨⟨⟨b.1, hq⟩, trivial⟩, (PhiModuleTheory.AdicSeparatedExtensionality.mem_ball (S := Set.univ) 𝔟).2 hdb, heq ▸ hne, rfl⟩
      · intro a _ _
        rw [h𝔟, hμ]
    rw [hs] at d2
    have := dvd_sub d1 d2
    rwa [sub_sub_sub_cancel_right] at this
  rw [PhiModuleTheory.AdicSeparatedExtensionality.mem_F h']
  intro j
  have hm := (PhiModuleTheory.AdicSeparatedExtensionality.mem_F h0).1 (hδ μ) ⟨j.1.1, trivial⟩
  rw [map_sub, Pi.sub_apply] at hm ⊢
  rw [hc j, hμ j] at hm
  exact hm
end DeepRestriction
end OffPlaceComponent
end Classicality
end
end
section

open ChangeOfWeight
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace OffPlaceIwahori
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
def awayFromPlaceHom (v : L.V) : L.G N →* L.G N where
  toFun := eraseComponent₂ v
  map_one' := eraseComponent_one v
  map_mul' := eraseComponent_mul v
theorem awayFromPlace_torus (v : L.V) (a : L.V → Fin N → ℤ) : eraseComponent₂ v (L.tor a) = L.tor (Function.update a v 0) := by
  funext w
  rcases eq_or_ne w v with rfl | hw
  · rw [eraseComponent₂, Function.update_self]
    ext i j
    simp [LocalDataAtPrime.tor, Matrix.one_apply, Matrix.diagonal_apply]
  · rw [eraseComponent₂, Function.update_of_ne hw]
    ext i j
    simp [LocalDataAtPrime.tor, Function.update_of_ne hw]
theorem iwahori_le_comap_awayFromPlaceHom (v : L.V) : L.SemilocalIwahoriSubgroup N ≤ (L.SemilocalIwahoriSubgroup N).comap (awayFromPlaceHom v) := by
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ?_
  intro w i j
  rcases eq_or_ne w v with rfl | hw
  · simp only [awayFromPlaceHom, MonoidHom.coe_mk, OneHom.coe_mk, eraseComponent₂, Function.update_self, Units.val_one, inv_one]
    refine ⟨?_, ?_, fun hji => ?_⟩
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · rw [Matrix.one_apply, if_neg (ne_of_gt hji)]; simp
  · simp only [awayFromPlaceHom, MonoidHom.coe_mk, OneHom.coe_mk, eraseComponent₂, Function.update_of_ne hw]
    exact hg w i j
end
theorem offPlaceMemMonoid_holds : OffPlaceMemMonoid := by
  intro p _ O E _ _ _ _ L N v
  have h : L.IwahoriDominantMonoid N ≤ (L.IwahoriDominantMonoid N).comap (awayFromPlaceHom v) := by
    refine sup_le (fun g hg => ?_) ((Submonoid.closure_le).2 ?_)
    · exact (le_sup_left : (L.SemilocalIwahoriSubgroup N).toSubmonoid ≤ L.IwahoriDominantMonoid N) (iwahori_le_comap_awayFromPlaceHom v hg)
    · rintro t ⟨a, ha, rfl⟩
      show eraseComponent₂ v (L.tor a) ∈ L.IwahoriDominantMonoid N
      rw [awayFromPlace_torus]
      refine (le_sup_right : L.Tp N ≤ L.IwahoriDominantMonoid N) (Submonoid.subset_closure ⟨_, fun w => ?_, rfl⟩)
      rcases eq_or_ne w v with rfl | hw
      · rw [Function.update_self]
        exact fun _ _ _ => le_rfl
      · simpa [Function.update_of_ne hw] using ha w
  exact fun g hg => h hg
end OffPlaceIwahori
end OffPlaceComponent
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace OffPlaceComponent
namespace PlaceFactorization
open PlaceMonomialVanishing PlaceMonomialSplitting PointwiseInnerDivisibility
theorem fac_holds : Fac := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C d Δ β η 𝔞 v ev r Pb δ δ' A hP hPts hev hvars hAct hδ' c j' l
  have hinj : Function.Injective (algebraMap O E) := by
    have := hO.frac
    exact IsFractionRing.injective O E
  have hδ'v : (δ' : L.G N) v = 1 := by rw [hδ']; exact eraseComponent_self v _
  have hvan : ∀ lo, ¬ (∀ x ∈ lo.support, L.pl x.1 ≠ v) → 𝔞.a δ' j'.1 lo = 0 :=
    fun lo h => PlaceMonomialVanishing.vanish_holds p O E ϖ L hO N C Δ β η 𝔞 v hP hPts δ' hδ'v j'.1 lo j'.2 h
  have hPv : ∀ c', ∀ m ∈ (Pb c').support, ∀ x ∈ m.support, L.pl x.1 = v := fun c' m hm x hx =>
    hvars c' x ((MvPolynomial.mem_vars x).2 ⟨m, hm, hx⟩)
  have hevC : ev (PowerSeries.C ϖ) = ϖ := ev.commutes ϖ
  have evd : ∀ (R : ℕ) (q : PowerSeries O), PowerSeries.C ϖ ^ R ∣ q → ϖ ^ R ∣ ev q := by
    rintro R q ⟨q', rfl⟩
    rw [map_mul, map_pow, hevC]
    exact dvd_mul_right _ _
  let cL : L.MonomialExponent N → O := fun l => ∑ jv ∈ (Pb c).support, coeff jv (Pb c) * ev (𝔞.a δ (jv + j'.1) l)
  let cR : L.MonomialExponent N → O := fun l => ∑ c', A c c' * coeff (PolynomialActionHighestWeight.vPt v l) (Pb c') * ev (𝔞.a δ' j'.1 (PolynomialActionHighestWeight.offPt v l).1)
  set Dl := (Pb c).support.sup (fun jv => LocalDataAtPrime.deg (jv + j'.1)) with hDl
  set Dv := Finset.univ.sup (fun c' => (Pb c').support.sup LocalDataAtPrime.deg) with hDv
  have hDv' : ∀ c', (Pb c').support.sup LocalDataAtPrime.deg ≤ Dv := fun c' =>
    Finset.le_sup (f := fun c' => (Pb c').support.sup LocalDataAtPrime.deg) (Finset.mem_univ c')
  have hfin : ∀ R : ℕ, ∃ D, ∀ l, ¬ ϖ ^ R ∣ cL l - cR l → LocalDataAtPrime.deg l ≤ D := by
    intro R
    refine ⟨Dl + C * R + (Dv + (LocalDataAtPrime.deg j'.1 + C * R)), fun l hl => ?_⟩
    by_contra hd
    apply hl
    refine dvd_sub (Finset.dvd_sum fun jv hjv => dvd_mul_of_dvd_right (evd R _ (PhiModuleTheory.AdicSeparatedExtensionality.dvd_far 𝔞 δ ?_)) _)
      (Finset.dvd_sum fun c' _ => ?_)
    · have h5 : LocalDataAtPrime.deg (jv + j'.1) ≤ Dl := Finset.le_sup (f := fun jv => LocalDataAtPrime.deg (jv + j'.1)) hjv
      omega
    · by_cases hm : PolynomialActionHighestWeight.vPt v l ∈ (Pb c').support
      · refine dvd_mul_of_dvd_right (evd R _ (PhiModuleTheory.AdicSeparatedExtensionality.dvd_far 𝔞 δ' ?_)) _
        have h6 : LocalDataAtPrime.deg (PolynomialActionHighestWeight.vPt v l) ≤ Dv := (Finset.le_sup (f := LocalDataAtPrime.deg) hm).trans (hDv' c')
        have h7 := deg_split v l
        omega
      · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, mul_zero, zero_mul]
        exact dvd_zero _
  have hpt : ∀ (y : L.Var N → O) (R : ℕ), ∃ S₀ : Finset (L.MonomialExponent N), ∀ S ⊇ S₀, ϖ ^ R ∣ ∑ l ∈ S, (cL l - cR l) * mv y l := by
    intro y R
    set D := Dl + C * R + (Dv + (LocalDataAtPrime.deg j'.1 + C * R)) with hD
    refine ⟨(𝔞.fin D).toFinset, fun S hS₀ => ?_⟩
    have hS : ∀ l, LocalDataAtPrime.deg l ≤ D → l ∈ S := fun l hl => hS₀ ((Set.Finite.mem_toFinset _).2 hl)
    obtain ⟨y', u, hD', hc⟩ := hP δ y
    obtain ⟨y'', u'', hD'', hc''⟩ := hP δ' y
    have hLa : ϖ ^ R ∣ ∑ l ∈ S, cL l * mv y l -
        ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y' j'.1 * eval y' (Pb c) := by
      have e1 : ∑ l ∈ S, cL l * mv y l =
          ∑ jv ∈ (Pb c).support, coeff jv (Pb c) * ∑ l ∈ S, ev (𝔞.a δ (jv + j'.1) l) * mv y l := by
        simp only [cL, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jv _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have e2 : ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y' j'.1 * eval y' (Pb c) =
          ∑ jv ∈ (Pb c).support, coeff jv (Pb c) *
            (((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y' (jv + j'.1)) := by
        rw [CompatibilityTheory.MvPolynomial.eval_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun jv _ => ?_
        rw [mv_add, show (∏ i ∈ jv.support, y' i ^ jv i) = mv y' jv from rfl]
        ring
      rw [e1, e2, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun jv hjv => ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right (hc ev r hev (jv + j'.1) R S fun l hl => hS l ?_) _
      have h5 : LocalDataAtPrime.deg (jv + j'.1) ≤ Dl := Finset.le_sup (f := fun jv => LocalDataAtPrime.deg (jv + j'.1)) hjv
      omega
    have hRb : ϖ ^ R ∣ ∑ l ∈ S, cR l * mv y l -
        ((∏ e, ∏ i, u'' e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y'' j'.1 * ∑ c', A c c' * eval y (Pb c') := by
      have e3 : ∑ l ∈ S, cR l * mv y l = ∑ c', A c c' * ∑ l ∈ S, coeff (PolynomialActionHighestWeight.vPt v l) (Pb c') *
          ev (𝔞.a δ' j'.1 (PolynomialActionHighestWeight.offPt v l).1) * mv y l := by
        simp only [cR, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      have e4 : ((∏ e, ∏ i, u'' e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y'' j'.1 * ∑ c', A c c' * eval y (Pb c') =
          ∑ c', A c c' * (eval y (Pb c') * (((∏ e, ∏ i, u'' e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y'' j'.1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        ring
      rw [e3, e4, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun c' _ => ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right (inner_dvd 𝔞 v ev δ' j'.1 hvan y _ R (fun S hS => hc'' ev r hev j'.1 R S hS) (Pb c') (hPv c')
        D ?_ S hS) _
      have := hDv' c'
      omega
    have hu1 : ∀ e, L.pl e = v → u'' e = fun _ => 1 := fun e he =>
      (DecompositionUniqueness.dec_one hinj e (by rw [he]; exact hδ'v) hD'').2
    have hu2 : ∀ e, L.pl e ≠ v → u'' e = u e := fun e he =>
      (DecompositionUniqueness.dec_uniq hinj e (by rw [hδ']; exact Function.update_of_ne he _ _) (fun _ => rfl) hD'' hD').2
    have hy : mv y'' j'.1 = mv y' j'.1 := mv_off j'.2 fun x hx =>
      (DecompositionUniqueness.dec_uniq hinj x.1 (by rw [hδ']; exact Function.update_of_ne hx _ _) (fun _ => rfl) hD'' hD').1 x.2
    have hχ : (∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) =
        (∏ e ∈ Finset.univ.filter (L.pl · = v), ∏ i, u e i ^ (β e i + p * r * η e i)) *
          ∏ e, ∏ i, u'' e i ^ (β e i + p * r * η e i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (L.pl · = v),
        ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (f := fun e => ∏ i, u'' e i ^ (β e i + p * r * η e i)) (L.pl · = v)]
      have h1 : ∏ e ∈ Finset.univ.filter (L.pl · = v), ∏ i, u'' e i ^ (β e i + p * r * η e i) = 1 :=
        Finset.prod_eq_one fun e he => by rw [hu1 e (Finset.mem_filter.1 he).2]; simp
      have h2 : ∏ e ∈ Finset.univ.filter (fun e => ¬ L.pl e = v), ∏ i, u'' e i ^ (β e i + p * r * η e i) =
          ∏ e ∈ Finset.univ.filter (fun e => ¬ L.pl e = v), ∏ i, u e i ^ (β e i + p * r * η e i) :=
        Finset.prod_congr rfl fun e he => by rw [hu2 e (Finset.mem_filter.1 he).2]
      rw [h1, h2, one_mul]
    have hA := hAct y y' u hD' c
    have hK : ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y' j'.1 * eval y' (Pb c) =
        ((∏ e, ∏ i, u'' e i ^ (β e i + p * r * η e i) : Oˣ) : O) * mv y'' j'.1 * ∑ c', A c c' * eval y (Pb c') := by
      rw [← hA, hy, hχ, Units.val_mul]
      ring
    have hsum : ∑ l ∈ S, (cL l - cR l) * mv y l = ∑ l ∈ S, cL l * mv y l - ∑ l ∈ S, cR l * mv y l := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => sub_mul _ _ _
    rw [hsum]
    have := dvd_sub hLa hRb
    rwa [hK, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 (ptsC hPts hO (fun D => 𝔞.fin D) (fun l => cL l - cR l) hfin hpt l)
end PlaceFactorization
end OffPlaceComponent
end Classicality
end
end
section

namespace Classicality
namespace PolynomialActionHighestWeight
theorem off_holds (hPts : T.PtsId) (hIw : T.LocalIwahoriFactorisation) (hMC : T.MonomialModuleContinuity) : PolynomialActionHighestWeight.Off :=
  OffPlaceComponent.off_of OffPlaceComponent.OffPlaceIwahori.offPlaceMemMonoid_holds OffPlaceComponent.OffPlaceTorusAction.resEx_holds OffPlaceComponent.DeepRestriction.deepRes_holds
    OffPlaceComponent.OffPlaceTorusAction.actOne_holds OffPlaceComponent.PlaceMonomialVanishing.vanish_holds OffPlaceComponent.PlaceFactorization.fac_holds OffPlaceComponent.OffPlaceTorusAction.torD_holds hPts hIw hMC
end PolynomialActionHighestWeight
end Classicality

end
section

open Matrix

noncomputable section
namespace Classicality
namespace TransposeContragredient

variable {N D : ℕ}

def trU (g : GL (Fin N) ℂ) : GL (Fin N) ℂ :=
  ⟨g.valᵀ, g⁻¹.valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩

theorem transposeUnit_one₂ : trU (1 : GL (Fin N) ℂ) = 1 := Units.ext (by simp [trU])

theorem transposeUnit_mul₂ (g h : GL (Fin N) ℂ) : trU (g * h) = trU h * trU g :=
  Units.ext (by simp [trU, transpose_mul])

theorem transpose_transposeUnit_val (g : GL (Fin N) ℂ) : (trU g).valᵀ = g.val := by simp [trU]

end TransposeContragredient
end Classicality

namespace Classicality
namespace TransposeContragredient
open ChangeOfWeight.MinorMonomialLattice
variable {N D D0 : ℕ} {V : Submodule ℂ (UpperUnitriangularMatrix N ℂ → ℂ)}

def lmap (β : Module.Basis (Fin D0) ℂ V) (ξ₀ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D0 ℂ) (g : GL (Fin N) ℂ) : V →ₗ[ℂ] V :=
  β.equivFun.symm.toLinearMap ∘ₗ (Matrix.mulVecLin (ξ₀ (trU g))) ∘ₗ β.equivFun.toLinearMap

theorem lmap_one (β : Module.Basis (Fin D0) ℂ V) (ξ₀ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D0 ℂ) (f : V) :
    lmap β ξ₀ 1 f = f := by
  simp [lmap, transposeUnit_one₂]

theorem lmap_mul (β : Module.Basis (Fin D0) ℂ V) (ξ₀ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D0 ℂ) (g h : GL (Fin N) ℂ) (f : V) :
    lmap β ξ₀ (g * h) f = lmap β ξ₀ h (lmap β ξ₀ g f) := by
  show β.equivFun.symm (ξ₀ (trU (g * h)) *ᵥ β.equivFun f) =
    β.equivFun.symm (ξ₀ (trU h) *ᵥ β.equivFun (β.equivFun.symm (ξ₀ (trU g) *ᵥ β.equivFun f)))
  rw [LinearEquiv.apply_symm_apply, transposeUnit_mul₂, map_mul, Matrix.mulVec_mulVec]

def xiM (B : Module.Basis (Fin D) ℂ V) (β : Module.Basis (Fin D0) ℂ V) (ξ₀ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D0 ℂ) :
    GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ where
  toFun g := Matrix.of fun c c' => B.repr (lmap β ξ₀ g (B c)) c'
  map_one' := by
    ext c c'
    simp only [lmap_one, Module.Basis.repr_self, Matrix.of_apply, Finsupp.single_apply, Matrix.one_apply]
  map_mul' g h := by
    ext c c''
    simp only [Matrix.of_apply, Matrix.mul_apply, lmap_mul]
    have e := B.sum_repr (lmap β ξ₀ g (B c))
    conv_lhs => rw [← e]
    rw [map_sum (lmap β ξ₀ h), map_sum B.repr]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem lmap_basis_apply_eq_sum (B : Module.Basis (Fin D) ℂ V) (β : Module.Basis (Fin D0) ℂ V) (ξ₀ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D0 ℂ)
    (g : GL (Fin N) ℂ) (c : Fin D) (m : UpperUnitriangularMatrix N ℂ) :
    (lmap β ξ₀ g (B c) : UpperUnitriangularMatrix N ℂ → ℂ) m = ∑ c', xiM B β ξ₀ g c c' * (B c' : UpperUnitriangularMatrix N ℂ → ℂ) m := by
  have h := B.sum_repr (lmap β ξ₀ g (B c))
  calc _ = ((∑ i, B.repr (lmap β ξ₀ g (B c)) i • B i : V) : UpperUnitriangularMatrix N ℂ → ℂ) m := by rw [h]
    _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl

end TransposeContragredient
end Classicality

namespace Classicality
namespace TransposeContragredient
open ChangeOfWeight.MinorMonomialLattice

theorem xiCon_holds : IntegralMinorAction.XiCon := by
  intro N D lam hlam Q hli hsp
  obtain ⟨D0, β, ξ₀, -, hact⟩ := ChangeOfWeight.PolynomialMatrixFunction.minorModel_highest_weight lam hlam
  let B : Module.Basis (Fin D) ℂ (MinorMonomialSpan (F := ℂ) ℂ (wMult lam)) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  have hB : ∀ c, (B c : UpperUnitriangularMatrix N ℂ → ℂ) = Q c := fun c => by simp [B, Module.Basis.span_apply]
  refine ⟨xiM B β ξ₀, ?_⟩
  intro g m m' b hb h0 he c
  have h1 := hact (trU g) (B c) m m' b hb (by rw [transpose_transposeUnit_val]; exact he)
  calc (∏ i, b i i ^ lam i.rev) * Q c m' = (∏ i, b i i ^ lam i.rev) * (B c : UpperUnitriangularMatrix N ℂ → ℂ) m' := by rw [hB]
    _ = (lmap β ξ₀ g (B c) : UpperUnitriangularMatrix N ℂ → ℂ) m := h1.symm
    _ = _ := by rw [lmap_basis_apply_eq_sum]; simp only [hB]

end TransposeContragredient
end Classicality
end
end
section

open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

noncomputable section
namespace Classicality
namespace GeneralLinearInduction

variable {F : Type*} [Field F] {N : ℕ}

theorem tr_diag (t : TransvectionStruct (Fin N) F) (a : Fin N) : t.toMatrix a a = 1 := by
  rcases t with ⟨i, j, hij, c⟩
  simp only [TransvectionStruct.toMatrix_mk, transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
  split_ifs with h
  · exact absurd (h.1.trans h.2.symm) hij
  · simp

theorem tr_off (t : TransvectionStruct (Fin N) F) (a b : Fin N) (hab : a ≠ b) (h : ¬ (a = t.i ∧ b = t.j)) :
    t.toMatrix a b = 0 := by
  rcases t with ⟨i, j, hij, c⟩
  simp only [TransvectionStruct.toMatrix_mk, transvection, Matrix.add_apply, Matrix.one_apply_ne hab, Matrix.single_apply]
  split_ifs with h'
  · exact absurd ⟨h'.1.symm, h'.2.symm⟩ h
  · simp

theorem leadingMinorsNeZero_tr (t : TransvectionStruct (Fin N) F) : LeadingMinorsNeZero t.toMatrix := by
  intro k hk
  rcases lt_or_gt_of_ne t.hij with h | h
  · have hU : IsUni t.toMatrix := ⟨fun a b hba => tr_off t a b (ne_of_gt hba) fun e => by
      rw [e.1, e.2] at hba; exact absurd (hba.trans h) (lt_irrefl _), tr_diag t⟩
    rw [leadingPrincipalMinor_uni hk hU]; exact one_ne_zero
  · have hL : t.toMatrix.IsLowerTriangular := fun a b hab => tr_off t a b (ne_of_lt hab) fun e => by
      rw [e.1, e.2] at hab; exact absurd (hab.trans h) (lt_irrefl _)
    rw [leadingPrincipalMinor_low hk hL]; simp [tr_diag]

theorem leadingMinorsNeZero_diag (D : Fin N → F) (hD : ∀ i, D i ≠ 0) : LeadingMinorsNeZero (diagonal D) := by
  intro k hk
  have hL : (diagonal D).IsLowerTriangular := fun a b hab => diagonal_apply_ne _ (ne_of_lt hab)
  rw [leadingPrincipalMinor_low hk hL]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [diagonal_apply_eq]; exact hD _

def trU (t : TransvectionStruct (Fin N) F) : GL (Fin N) F := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩

theorem gl_induct (P : GL (Fin N) F → Prop) (hmul : ∀ g h, P g → P h → P (g * h))
    (hloc : ∀ g : GL (Fin N) F, LeadingMinorsNeZero (g⁻¹ : GL (Fin N) F).val → P g) (g : GL (Fin N) F) : P g := by
  obtain ⟨L, L', D, hg⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.val
  have hlist : ∀ L : List (TransvectionStruct (Fin N) F), P (L.map trU).prod ∧
      ((L.map trU).prod).val = (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => exact ⟨hloc 1 (by rw [inv_one, Units.val_one]; exact fun k hk => by rw [leadingPrincipalMinor_uni hk uni_one]; exact one_ne_zero), by simp⟩
    | cons t L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ⟨hmul _ _ (hloc _ (leadingMinorsNeZero_tr t.inv)) ih.1, by rw [Units.val_mul, ih.2]; rfl⟩
  have hdet : ∀ i, D i ≠ 0 := by
    have h0 := g.isUnit.map Matrix.detMonoidHom
    have e : g.val.det = ∏ i, D i := by
      rw [hg, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod, det_diagonal]
      ring
    intro i hi
    have : g.val.det = 0 := by rw [e]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact (isUnit_iff_ne_zero.1 (by simpa using h0)) this
  let dG : GL (Fin N) F := ⟨diagonal D, diagonal fun i => (D i)⁻¹, by
    rw [diagonal_mul_diagonal]; simp [hdet], by rw [diagonal_mul_diagonal]; simp [hdet]⟩
  have hd : P dG := hloc dG (leadingMinorsNeZero_diag _ fun i => inv_ne_zero (hdet i))
  have e : g = (L.map trU).prod * dG * (L'.map trU).prod := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, (hlist L).2, (hlist L').2]
    exact hg
  rw [e]
  exact hmul _ _ (hmul _ _ (hlist L).1 hd) (hlist L').1

end GeneralLinearInduction
end Classicality
end
end
section

open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality MvPolynomial

noncomputable section
namespace Classicality
namespace BigCellDecomposition

variable {E : Type} [Field E] {N : ℕ}

abbrev AboveDiagonalIndex₂ (N : ℕ) : Type := {x : Fin N × Fin N // x.1 < x.2}

theorem isUnitriangular_of_entries {R : Type} [CommRing R] (y : AboveDiagonalIndex₂ N → R) : IsUni (upperUnipotentMatrix y) :=
  ⟨fun i j hij => by have hij' : j < i := hij; simp [upperUnipotentMatrix, not_lt_of_gt hij', ne_of_gt hij'], fun i => by simp [upperUnipotentMatrix]⟩

theorem unitriangular_zero : upperUnipotentMatrix (0 : AboveDiagonalIndex₂ N → E) = 1 := by
  ext i j
  by_cases h : i < j
  · simp [upperUnipotentMatrix, h, ne_of_lt h]
  · by_cases h' : i = j
    · subst h'; simp [upperUnipotentMatrix]
    · simp [upperUnipotentMatrix, h, h', one_apply_ne h']

theorem generic_unitriangular_map_eval (y : AboveDiagonalIndex₂ N → E) :
    (upperUnipotentMatrix (fun x => (X x : MvPolynomial (AboveDiagonalIndex₂ N) E))).map (eval y) = upperUnipotentMatrix y := by
  ext i j
  simp only [upperUnipotentMatrix, map_apply, of_apply]
  split_ifs <;> simp

theorem adj_uni (y : AboveDiagonalIndex₂ N → E) : (upperUnipotentMatrix y).adjugate = (upperUnipotentMatrix y)⁻¹ := by
  rw [inv_def, det_uni (isUnitriangular_of_entries y)]; simp

def gPol (g : GL (Fin N) E) : MvPolynomial (AboveDiagonalIndex₂ N) E :=
  ∏ k : Fin (N + 1), leadingPrincipalMinor ((upperUnipotentMatrix (fun x => (X x : MvPolynomial (AboveDiagonalIndex₂ N) E))).adjugate * (g⁻¹.val).map C) k
    (Nat.lt_succ_iff.1 k.2)

theorem eval_gPol (g : GL (Fin N) E) (y : AboveDiagonalIndex₂ N → E) :
    eval y (gPol g) = ∏ k : Fin (N + 1), leadingPrincipalMinor ((upperUnipotentMatrix y)⁻¹ * g⁻¹.val) k (Nat.lt_succ_iff.1 k.2) := by
  rw [gPol, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← leadingPrincipalMinor_map]
  congr 1
  rw [Matrix.map_mul, ← adj_uni, ← generic_unitriangular_map_eval y]
  have h := (eval y).map_adjugate (upperUnipotentMatrix (fun x => (X x : MvPolynomial (AboveDiagonalIndex₂ N) E)))
  simp only [RingHom.mapMatrix_apply] at h
  rw [h]
  congr 1
  ext i j
  simp

theorem gPol_zero (g : GL (Fin N) E) (hg : LeadingMinorsNeZero (g⁻¹ : GL (Fin N) E).val) : eval 0 (gPol g) ≠ 0 := by
  rw [eval_gPol, unitriangular_zero, inv_one, one_mul]
  exact Finset.prod_ne_zero_iff.2 fun k _ => hg _ _

theorem gPol_ne (g : GL (Fin N) E) (hg : LeadingMinorsNeZero (g⁻¹ : GL (Fin N) E).val) : gPol g ≠ 0 := fun h =>
  gPol_zero g hg (by rw [h, map_zero])

theorem dec (g : GL (Fin N) E) (y : AboveDiagonalIndex₂ N → E) (h : eval y (gPol g) ≠ 0) :
    ∃ (y' : AboveDiagonalIndex₂ N → E) (b : Matrix (Fin N) (Fin N) E), b.IsLowerTriangular ∧ (∀ i, b i i ≠ 0) ∧
      g.val * upperUnipotentMatrix y = upperUnipotentMatrix y' * b := by
  have hD : LeadingMinorsNeZero (g.val * upperUnipotentMatrix y)⁻¹ := by
    intro k hk
    rw [eval_gPol] at h
    have := (Finset.prod_ne_zero_iff.1 h) ⟨k, Nat.lt_succ_of_le hk⟩ (Finset.mem_univ _)
    rw [Matrix.mul_inv_rev, ← Matrix.coe_units_inv]; exact this
  have hu : IsUnit (g.val * upperUnipotentMatrix y).det := by
    rw [det_mul, det_uni (isUnitriangular_of_entries y), mul_one]
    exact g.isUnit.map Matrix.detMonoidHom
  obtain ⟨hU, hl, h0, he⟩ := ChangeOfWeight.MinorMonomialLattice.eq_inv_up_inv_mul_inv_low_inv hu hD
  generalize (ChangeOfWeight.IwahoriLUDecomposition.up (g.val * upperUnipotentMatrix y)⁻¹)⁻¹ = V at hU he
  refine ⟨fun x => V x.1.1 x.1.2, _, hl, h0, ?_⟩
  convert he using 2
  ext i j
  simp only [upperUnipotentMatrix, of_apply]
  split_ifs with h1 h2
  · rfl
  · rw [h2, hU.2]
  · exact (hU.1 (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2))).symm

end BigCellDecomposition
end Classicality
end
end
section

open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality MvPolynomial

noncomputable section
namespace Classicality
namespace ComplexPointEvaluation
open BigCellDecomposition

variable {O E : Type} [CommRing O] [Field E] [Algebra O E] {N : ℕ}

theorem ev_map (ιc : E →+* ℂ) (p : MvPolynomial (AboveDiagonalIndex₂ N) O) (y : AboveDiagonalIndex₂ N → E) :
    eval (ιc ∘ y) (p.map (ιc.comp (algebraMap O E))) = ιc (eval y (p.map (algebraMap O E))) := by
  rw [eval_map, eval_map, eval₂_comp_left]

theorem pt_map (ιc : E →+* ℂ) (y : AboveDiagonalIndex₂ N → E) :
    (fun x : AboveDiagonalIndex₂ N => ((upperUnipotentMatrix y).map ιc) x.1.1 x.1.2) = ιc ∘ y := by
  funext x
  simp [upperUnipotentMatrix, x.2]

def upt (ιc : E →+* ℂ) (y : AboveDiagonalIndex₂ N → E) : ChangeOfWeight.MinorMonomialLattice.UpperUnitriangularMatrix N ℂ := ⟨(upperUnipotentMatrix y).map ιc, uni_map ιc (isUnitriangular_of_entries y)⟩

theorem ev_map' (ιc : E →+* ℂ) (G : MvPolynomial (AboveDiagonalIndex₂ N) E) (y : AboveDiagonalIndex₂ N → E) :
    eval (ιc ∘ y) (G.map ιc) = ιc (eval y G) := by
  rw [eval_map]
  have h := eval₂_comp_left ιc (RingHom.id E) y G
  rw [RingHom.comp_id] at h
  exact h.symm

theorem complexForms_apply_eq_eval (ιc : E →+* ℂ) {D : ℕ} (q : Fin D → MvPolynomial (AboveDiagonalIndex₂ N) O) (c : Fin D) (y : AboveDiagonalIndex₂ N → E) :
    IntegralMinorAction.complexForms ιc q c (upt ιc y) = ιc (eval y ((q c).map (algebraMap O E))) := by
  simp only [IntegralMinorAction.complexForms, upt]
  rw [pt_map, ev_map]

theorem loc_pt (ιc : E →+* ℂ) {D : ℕ} (μ : Fin N → ℤ) (q : Fin D → MvPolynomial (AboveDiagonalIndex₂ N) O)
    (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ)
    (hT : IntegralMinorAction.PolynomialActionIdentity μ q T) (hξ : IntegralMinorAction.XiId (fun i => μ i.rev) (IntegralMinorAction.complexForms ιc q) ξ)
    (g : GL (Fin N) E) (y y' : AboveDiagonalIndex₂ N → E) (b : Matrix (Fin N) (Fin N) E) (hb : b.IsLowerTriangular)
    (h0 : ∀ i, b i i ≠ 0) (he : g.val * upperUnipotentMatrix y = upperUnipotentMatrix y' * b) (c : Fin D) :
    ∑ c', ιc (T g c c') * ιc (eval y ((q c').map (algebraMap O E))) =
      ∑ c', ξ (Matrix.GeneralLinearGroup.map ιc g) c c' * ιc (eval y ((q c').map (algebraMap O E))) := by
  have h1 := hT g y y' b (fun i j hij => hb hij) he c
  have h2 := hξ (Matrix.GeneralLinearGroup.map ιc g) (upt ιc y) (upt ιc y') (b.map ιc) (low_map ιc hb)
    (fun i => by simpa using h0 i) (by
      show (g.val.map ιc) * ((upperUnipotentMatrix y).map ιc) = (upperUnipotentMatrix y').map ιc * b.map ιc
      rw [← Matrix.map_mul, he, Matrix.map_mul]) c
  simp only [complexForms_apply_eq_eval] at h2
  have h1' := congrArg ιc h1
  simp only [map_mul, map_sum, map_prod, map_zpow₀] at h1'
  rw [← h1', ← h2]
  simp [Fin.rev_rev]

end ComplexPointEvaluation
end Classicality
end
end
section

open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality MvPolynomial

noncomputable section
namespace Classicality
namespace RepresentationAgreement
open BigCellDecomposition ComplexPointEvaluation

variable {O E : Type} [CommRing O] [Field E] [Algebra O E] {N : ℕ}

theorem loc (ιc : E →+* ℂ) {D : ℕ} (μ : Fin N → ℤ) (q : Fin D → MvPolynomial (AboveDiagonalIndex₂ N) O)
    (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat D ℂ)
    (hT : IntegralMinorAction.PolynomialActionIdentity μ q T) (hξ : IntegralMinorAction.XiId (fun i => μ i.rev) (IntegralMinorAction.complexForms ιc q) ξ)
    (hli : LinearIndependent ℂ (IntegralMinorAction.complexForms ιc q)) [Infinite E] (g : GL (Fin N) E) (hg : LeadingMinorsNeZero (g⁻¹ : GL (Fin N) E).val) :
    (T g).map ιc = ξ (Matrix.GeneralLinearGroup.map ιc g) := by
  ext c c'
  let A : Fin D → ℂ := fun c' => ιc (T g c c') - ξ (Matrix.GeneralLinearGroup.map ιc g) c c'
  let H : MvPolynomial (AboveDiagonalIndex₂ N) ℂ := ∑ c', C (A c') * (q c').map (ιc.comp (algebraMap O E))
  have hH : ∀ y : AboveDiagonalIndex₂ N → E, eval (ιc ∘ y) H * ιc (eval y (gPol g)) = 0 := by
    intro y
    by_cases h : eval y (gPol g) = 0
    · rw [h, map_zero, mul_zero]
    · obtain ⟨y', b, hb, h0, he⟩ := dec g y h
      have h1 := loc_pt ιc μ q T ξ hT hξ g y y' b hb h0 he c
      have e : eval (ιc ∘ y) H = 0 := by
        simp only [H, A, map_sum, map_mul, eval_C, ev_map, sub_mul, Finset.sum_sub_distrib]
        rw [h1, sub_self]
      rw [e, zero_mul]
  have hH0 : H * (gPol g).map ιc = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range ιc) (fun _ => Set.infinite_range_of_injective ιc.injective)
    intro x hx
    have hx' : ∀ i, ∃ e, ιc e = x i := fun i => Set.mem_univ_pi.1 hx i
    choose y hy using hx'
    have : x = ιc ∘ y := funext fun i => (hy i).symm
    subst this
    rw [map_mul, ev_map', hH, map_zero]
  have hG : (gPol g).map ιc ≠ 0 := fun h0 =>
    gPol_ne g hg ((MvPolynomial.map_injective ιc ιc.injective) (by rw [h0, map_zero]))
  have hH1 : H = 0 := (mul_eq_zero.1 hH0).resolve_right hG
  have hs : ∑ c', A c' • IntegralMinorAction.complexForms ιc q c' = 0 := by
    funext m
    have := congrArg (eval fun x : AboveDiagonalIndex₂ N => m.1 x.1.1 x.1.2) hH1
    simpa [H, IntegralMinorAction.complexForms, Finset.sum_apply] using this
  have := Fintype.linearIndependent_iff.1 hli A hs c'
  simpa [A, sub_eq_zero] using this

theorem agree_holds : IntegralMinorAction.Agree := by
  intro O E _ _ _ _ _ _ N μ hμ ιc D q T ξ hT hB hξ
  have : Infinite O := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact IsDiscreteValuationRing.not_isField O (Finite.isField_of_domain O)
  have : Infinite E := Infinite.of_injective _ (IsFractionRing.injective O E)
  refine GeneralLinearInduction.gl_induct _ (fun g h hg hh => ?_) (fun g hg => loc ιc μ q T ξ hT hξ (hB ιc).1 g hg)
  rw [map_mul, Matrix.map_mul, hg, hh, map_mul, map_mul]

end RepresentationAgreement
end Classicality
end
end
section

namespace Classicality
namespace IntegralMinorAction

theorem xiPart_holds (hH : PolynomialActionHighestWeight.MinorModelIrreducible) : XiPart := xiPart_of TransposeContragredient.xiCon_holds hH RepresentationAgreement.agree_holds

theorem minRepD_holds (h1 : LatticeAndAlgebraicAction) (h2 : T0Part) (hH : PolynomialActionHighestWeight.MinorModelIrreducible) : MinRepD :=
  minRepD_of h1 h2 (xiPart_holds hH)

end IntegralMinorAction
end Classicality

end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MinorLattice
open MinorRepresentation IntegralMinorAction

def pMin (O : Type) [CommRing O] {N : ℕ} (a : Fin N → ℕ) (c : MinorMonomialLattice.Mono a) :
    MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O :=
  MinorMonomialLattice.minorMonomial a c (upperUnipotentMatrix (N := N) fun x => MvPolynomial.X x)

def LatFree : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] (N : ℕ) (a : Fin N → ℕ),
  ∃ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O),
    LinearIndependent O q ∧ Submodule.span O (Set.range q) = Submodule.span O (Set.range (pMin O a))

def MonoLat : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [Infinite E] (N k : ℕ) (a : Fin N → ℕ), (∀ k' : Fin N, (k' : ℕ) + 1 < N → k ≤ a k') →
  ∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range (pMin O a))

def ActLat : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [Infinite E] (N : ℕ) (μ : Fin N → ℤ), Monotone μ → ∀ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O),
  LinearIndependent O q → Submodule.span O (Set.range q) = Submodule.span O (Set.range (pMin O (MinorMonomialLattice.wMult fun i => μ i.rev))) →
  ∃ T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E, PolynomialActionIdentity μ q T ∧ IsIntegralOnIntegralPoints (O := O) T

def ComplexLatticeBasis : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  (N : ℕ) (μ : Fin N → ℤ) (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O),
  LinearIndependent O q → Submodule.span O (Set.range q) = Submodule.span O (Set.range (pMin O (MinorMonomialLattice.wMult fun i => μ i.rev))) →
  IsComplexFormBasis (E := E) μ q

def IwahoriTorusExponent : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] (t : Eˣ) (π : O), algebraMap O E π = t → ¬ IsUnit π → ∀ (N : ℕ) (μ : Fin N → ℤ),
  ∃ w : DlP (N := N) O t → ℤ, (∀ g h, w (g * h) = w g + w h) ∧
    (∀ (g : GL (Fin N) E) (hg : g ∈ IwP O t), w ⟨g, le_sup_left (a := (IwP O t).toSubmonoid) hg⟩ = 0) ∧
    (∀ (a : Fin N → ℤ) (h : diagonalZpowUnit t a ∈ DlP O t), Antitone a → w ⟨_, h⟩ = ∑ i, μ i * a i) ∧
    ∀ (g : DlP (N := N) O t) (y y' : {x : Fin N × Fin N // x.1 < x.2} → O) (b : Matrix (Fin N) (Fin N) E) (kk : Fin N → ℤ) (u : Fin N → Oˣ),
      (∀ i j, i < j → b i j = 0) → (∀ i, b i i = (t : E) ^ kk i * algebraMap O E (u i)) →
      (g : GL (Fin N) E).val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y').map (algebraMap O E) * b →
      ∑ i, μ i * kk i = w g

def TorInt : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] (t : Eˣ) (π : O), algebraMap O E π = t → ¬ IsUnit π → ∀ (N k : ℕ) (μ : Fin N → ℤ),
  (∀ i j : Fin N, i < j → μ i + k ≤ μ j) → ∀ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
  (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E), LinearIndependent O q →
  Submodule.span O (Set.range q) = Submodule.span O (Set.range (pMin O (MinorMonomialLattice.wMult fun i => μ i.rev))) →
  (∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range q)) → PolynomialActionIdentity μ q T → IsIntegralOnIntegralPoints (O := O) T →
  ∀ a : Fin N → ℤ, Antitone a → ∀ c c', ((t : E) ^ (-∑ i, μ i * a i)) * T (diagonalZpowUnit t a) c c' ∈ (algebraMap O E).range

end MinorLattice
end Classicality
end
end
section

open scoped Classical Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TriangularDecompositionMonoid
open MinorRepresentation
section
variable {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E] {N : ℕ}

def Dec (t : Eˣ) (g : GL (Fin N) E) (k : Fin N → ℤ) : Prop :=
  ∀ y : {x : Fin N × Fin N // x.1 < x.2} → O, ∃ (y' : {x : Fin N × Fin N // x.1 < x.2} → O)
    (b : Matrix (Fin N) (Fin N) E) (u : Fin N → Oˣ),
    (∀ i j, i < j → b i j = 0) ∧ (∀ i, b i i = (t : E) ^ k i * algebraMap O E (u i)) ∧
    g.val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y').map (algebraMap O E) * b

theorem expUniq (hi : Function.Injective (algebraMap O E)) (π : O) (hπ : ¬ IsUnit π) (t : Eˣ)
    (ht : algebraMap O E π = t) (k k' : ℤ) (u u' : Oˣ)
    (h : (t : E) ^ k * algebraMap O E u = (t : E) ^ k' * algebraMap O E u') : k = k' := by
  wlog hk : k ≤ k' generalizing k k' u u'
  · exact (this k' k u' u h.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Int.le.dest hk
  rw [zpow_add₀ t.ne_zero, mul_assoc, zpow_natCast] at h
  have h1 := mul_left_cancel₀ (zpow_ne_zero k t.ne_zero) h
  rw [← ht, ← map_pow, ← map_mul] at h1
  have h2 := hi h1
  cases d with
  | zero => simp
  | succ d =>
    exfalso; apply hπ
    have : IsUnit (π ^ (d + 1) * u') := h2 ▸ u.isUnit
    rw [pow_succ', mul_assoc] at this
    exact isUnit_of_mul_isUnit_left this

theorem decUniq (hi : Function.Injective (algebraMap O E)) (π : O) (hπ : ¬ IsUnit π) (t : Eˣ)
    (ht : algebraMap O E π = t) (g : GL (Fin N) E) (y y1 y2 : {x : Fin N × Fin N // x.1 < x.2} → O)
    (b1 b2 : Matrix (Fin N) (Fin N) E) (k1 k2 : Fin N → ℤ) (u1 u2 : Fin N → Oˣ)
    (hb1 : ∀ i j, i < j → b1 i j = 0) (hd1 : ∀ i, b1 i i = (t : E) ^ k1 i * algebraMap O E (u1 i))
    (hb2 : ∀ i j, i < j → b2 i j = 0) (hd2 : ∀ i, b2 i i = (t : E) ^ k2 i * algebraMap O E (u2 i))
    (e1 : g.val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y1).map (algebraMap O E) * b1)
    (e2 : g.val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y2).map (algebraMap O E) * b2) : k1 = k2 := by
  have hne : ∀ i, b1 i i ≠ 0 := fun i => by
    rw [hd1]; refine mul_ne_zero (zpow_ne_zero _ t.ne_zero) ?_
    exact fun h0 => (u1 i).ne_zero (hi (by rw [h0, map_zero]))
  obtain ⟨-, hb⟩ := UpperLowerDecomposition.upper_lower_decomposition_unique _ _ b1 b2 (UpperLowerDecomposition.uni_low _ y1) (UpperLowerDecomposition.uni_one _ y1)
    (UpperLowerDecomposition.uni_low _ y2) (UpperLowerDecomposition.uni_one _ y2) hb1 hb2 hne (e1.symm.trans e2)
  funext i
  have := congrFun (congrFun hb i) i
  rw [hd1, hd2] at this
  exact expUniq hi π hπ t ht _ _ _ _ this

theorem decK (hi : Function.Injective (algebraMap O E)) (π : O) (hπ : ¬ IsUnit π) (t : Eˣ)
    (ht : algebraMap O E π = t) {g : GL (Fin N) E} {k k' : Fin N → ℤ} (hk : Dec (O := O) t g k)
    (hk' : Dec (O := O) t g k') : k = k' := by
  obtain ⟨y1, b1, u1, hb1, hd1, e1⟩ := hk fun _ => 0
  obtain ⟨y2, b2, u2, hb2, hd2, e2⟩ := hk' fun _ => 0
  exact decUniq hi π hπ t ht g _ y1 y2 b1 b2 k k' u1 u2 hb1 hd1 hb2 hd2 e1 e2

theorem decMul (t : Eˣ) {g h : GL (Fin N) E} {k k' : Fin N → ℤ} (hg : Dec (O := O) t g k)
    (hh : Dec (O := O) t h k') : Dec (O := O) t (g * h) (k + k') := by
  intro y
  obtain ⟨y1, b1, u1, hb1, hd1, e1⟩ := hh y
  obtain ⟨y2, b2, u2, hb2, hd2, e2⟩ := hg y1
  refine ⟨y2, b2 * b1, u2 * u1, fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
    rcases lt_or_ge c j with hc | hc
    · rw [hb1 c j hc, mul_zero]
    · rw [hb2 i c (lt_of_lt_of_le hij hc), zero_mul]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun c _ hc => ?_) (by simp)]
    · rw [hd1, hd2, Pi.add_apply, zpow_add₀ t.ne_zero, Pi.mul_apply, Units.val_mul, map_mul]; ring
    · rcases lt_or_gt_of_ne hc with hc | hc
      · rw [hb1 c i hc, mul_zero]
      · rw [hb2 i c hc, zero_mul]
  · rw [Units.val_mul, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, Matrix.mul_assoc]

theorem decOne (t : Eˣ) : Dec (O := O) t (1 : GL (Fin N) E) 0 := by
  intro y
  refine ⟨y, 1, 1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, by simp⟩

variable (O) in
def decomposableSubmonoid (t : Eˣ) : Submonoid (GL (Fin N) E) where
  carrier := {g | ∃ k, Dec (O := O) t g k}
  mul_mem' := fun ⟨k, hk⟩ ⟨k', hk'⟩ => ⟨k + k', decMul t hk hk'⟩
  one_mem' := ⟨0, decOne t⟩
end
end TriangularDecompositionMonoid
end Classicality
end
end
section

open scoped Classical Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace LowerTriangularIwahori
open MinorRepresentation TriangularDecompositionMonoid
section
variable {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E] {N : ℕ}

theorem invLow (hi : Function.Injective (algebraMap O E)) (π : O) (t : Eˣ) (ht : algebraMap O E π = t)
    (g : GL (Fin N) E) (hg : ∀ i j, g.val i j ∈ (algebraMap O E).range ∧ g⁻¹.val i j ∈ (algebraMap O E).range ∧
      (j < i → ∃ z : O, g.val i j = (t : E) * algebraMap O E z)) :
    ∀ i j, j < i → ∃ z : O, g⁻¹.val i j = (t : E) * algebraMap O E z := by
  choose G hG using fun i j => RingHom.mem_range.1 (hg i j).1
  choose G' hG' using fun i j => RingHom.mem_range.1 (hg i j).2.1
  have e : Matrix.of G * Matrix.of G' = 1 := by
    apply Matrix.map_injective hi
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : (Matrix.of G).map (algebraMap O E) = g.val := by ext i j; exact hG i j
    have h2 : (Matrix.of G').map (algebraMap O E) = g⁻¹.val := by ext i j; exact hG' i j
    rw [h1, h2]; exact g.mul_inv
  let q := Ideal.Quotient.mk (Ideal.span {π})
  have hup : ((Matrix.of G).map q).BlockTriangular id := fun i j hij => by
    obtain ⟨z, hz⟩ := (hg i j).2.2 hij
    have : G i j = π * z := hi (by rw [hG, map_mul, ht, hz])
    simp only [Matrix.map_apply, Matrix.of_apply, this]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π))
  have e2 : (Matrix.of G).map q * (Matrix.of G').map q = 1 := by
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  let _ := Matrix.invertibleOfIsUnitDet _ (Matrix.isUnit_det_of_right_inverse e2)
  have e3 : (Matrix.of G').map q = ((Matrix.of G).map q)⁻¹ := (Matrix.inv_eq_right_inv e2).symm
  have hlow := Matrix.blockTriangular_inv_of_blockTriangular hup
  intro i j hij
  have h0 : q (G' i j) = 0 := by
    have := hlow hij; rw [← e3] at this; simpa using this
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  exact ⟨z, by rw [← hG', ← hz, map_mul, ht, mul_comm]⟩

theorem lowMul (t : Eˣ) (A B : Matrix (Fin N) (Fin N) E) (hA : ∀ i j, A i j ∈ (algebraMap O E).range)
    (hB : ∀ i j, B i j ∈ (algebraMap O E).range) (hA' : ∀ i j, j < i → ∃ z : O, A i j = (t : E) * algebraMap O E z)
    (hB' : ∀ i j, j < i → ∃ z : O, B i j = (t : E) * algebraMap O E z) :
    ∀ i j, j < i → ∃ z : O, (A * B) i j = (t : E) * algebraMap O E z := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => ∃ z : O, x = (t : E) * algebraMap O E z)
    (fun a b ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z + w, by rw [hz, hw, map_add, mul_add]⟩) ⟨0, by simp⟩ fun c _ => ?_
  rcases lt_or_ge c i with hc | hc
  · obtain ⟨z, hz⟩ := hA' i c hc
    obtain ⟨w, hw⟩ := RingHom.mem_range.1 (hB c j)
    exact ⟨z * w, by rw [hz, ← hw, map_mul, mul_assoc]⟩
  · obtain ⟨z, hz⟩ := RingHom.mem_range.1 (hA i c)
    obtain ⟨w, hw⟩ := hB' c j (lt_of_lt_of_le hij hc)
    exact ⟨z * w, by rw [← hz, hw, map_mul]; ring⟩

theorem rngMul (A B : Matrix (Fin N) (Fin N) E) (hA : ∀ i j, A i j ∈ (algebraMap O E).range)
    (hB : ∀ i j, B i j ∈ (algebraMap O E).range) : ∀ i j, (A * B) i j ∈ (algebraMap O E).range := fun i j => by
  rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (hA i c) (hB c j)

def IwQ (t : Eˣ) (g : GL (Fin N) E) : Prop :=
  (∀ i j, g.val i j ∈ (algebraMap O E).range) ∧ (∀ i j, g⁻¹.val i j ∈ (algebraMap O E).range) ∧
  (∀ i j, j < i → ∃ z : O, g.val i j = (t : E) * algebraMap O E z) ∧
  (∀ i j, j < i → ∃ z : O, g⁻¹.val i j = (t : E) * algebraMap O E z)

theorem iwQ (hi : Function.Injective (algebraMap O E)) (π : O) (t : Eˣ) (ht : algebraMap O E π = t)
    (g : GL (Fin N) E) (hg : g ∈ IwP O t) : IwQ (O := O) t g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨fun i j => (hx i j).1, fun i j => (hx i j).2.1, fun i j => (hx i j).2.2, invLow hi π t ht x hx⟩
  | one =>
    have r : ∀ i j : Fin N, (1 : Matrix (Fin N) (Fin N) E) i j ∈ (algebraMap O E).range := fun i j => by
      rw [Matrix.one_apply]; split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    have l : ∀ i j : Fin N, j < i → ∃ z : O, (1 : Matrix (Fin N) (Fin N) E) i j = (t : E) * algebraMap O E z :=
      fun i j hij => ⟨0, by rw [Matrix.one_apply_ne hij.ne', map_zero, mul_zero]⟩
    simp only [IwQ, inv_one, Units.val_one]
    exact ⟨r, r, l, l⟩
  | mul x y _ _ hx hy =>
    simp only [IwQ, mul_inv_rev, Units.val_mul]
    exact ⟨rngMul _ _ hx.1 hy.1, rngMul _ _ hy.2.1 hx.2.1, lowMul t _ _ hx.1 hy.1 hx.2.2.1 hy.2.2.1,
      lowMul t _ _ hy.2.1 hx.2.1 hy.2.2.2 hx.2.2.2⟩
  | inv x _ hx =>
    simp only [IwQ, inv_inv]
    exact ⟨hx.2.1, hx.1, hx.2.2.2, hx.2.2.1⟩
end
end LowerTriangularIwahori
end Classicality
end
end
section

open scoped Classical Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IwahoriTorusDecomposition
open MinorRepresentation TriangularDecompositionMonoid
section
variable {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E] {N : ℕ}

theorem iwahori_decomposition (hi : Function.Injective (algebraMap O E)) (π : O) (t : Eˣ) (ht : algebraMap O E π = t)
    (hJ : ∀ y : O, IsUnit (π * y + 1)) (g : GL (Fin N) E) (hg : g ∈ IwP O t) : Dec (O := O) t g 0 := by
  obtain ⟨h1, h2, h3, -⟩ := LowerTriangularIwahori.iwQ hi π t ht g hg
  choose G hG using fun i j => RingHom.mem_range.1 (h1 i j)
  choose G' hG' using fun i j => RingHom.mem_range.1 (h2 i j)
  have hGm : (Matrix.of G).map (algebraMap O E) = g.val := by ext i j; exact hG i j
  have e : Matrix.of G * Matrix.of G' = 1 := by
    apply Matrix.map_injective hi
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2' : (Matrix.of G').map (algebraMap O E) = g⁻¹.val := by ext i j; exact hG' i j
    rw [hGm, h2']; exact g.mul_inv
  intro y
  have hU : ∀ i j : Fin N, j < i → upperUnipotentMatrix y i j = 0 := fun i j h => by simp [upperUnipotentMatrix, not_lt.2 h.le, h.ne']
  have hdet : IsUnit (Matrix.of G * upperUnipotentMatrix y).det := by
    rw [Matrix.det_mul, Matrix.det_of_isUpperTriangular (M := upperUnipotentMatrix y) (fun i j h => hU i j h),
      Finset.prod_eq_one (fun i _ => by simp [upperUnipotentMatrix]), mul_one]
    exact Matrix.isUnit_det_of_right_inverse e
  have hbel : ChangeOfWeight.IwahoriLUDecomposition.BelowIn (Matrix.of G * upperUnipotentMatrix y) π := fun i j hij => by
    rw [Matrix.mul_apply]
    refine Ideal.sum_mem _ fun c _ => ?_
    rcases lt_or_ge c i with hc | hc
    · obtain ⟨z, hz⟩ := h3 i c hc
      have : G i c = π * z := hi (by rw [hG, map_mul, ht, hz])
      rw [Matrix.of_apply, this, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)
    · rw [hU c j (lt_of_lt_of_le hij hc), mul_zero]; exact Ideal.zero_mem _
  obtain ⟨Nm, Bm, ⟨hNu, hN1⟩, hBl, hBd, -, eNB⟩ := ChangeOfWeight.GoodLowerTriangular.iwahori_UL_jacobson hJ hdet hbel
  have hNe : upperUnipotentMatrix (fun x : {x : Fin N × Fin N // x.1 < x.2} => Nm x.1.1 x.1.2) = Nm := by
    ext i j; simp only [upperUnipotentMatrix, Matrix.of_apply]
    split_ifs with h h'
    · rfl
    · subst h'; exact (hN1 i).symm
    · exact (hNu (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h'))).symm
  refine ⟨fun x => Nm x.1.1 x.1.2, Bm.map (algebraMap O E), fun i => (hBd i).unit, fun i j hij => ?_,
    fun i => by simp, ?_⟩
  · rw [Matrix.map_apply, hBl (i := i) (j := j) (OrderDual.toDual_lt_toDual.2 hij), map_zero]
  · rw [hNe, ← hGm, ← Matrix.map_mul, ← Matrix.map_mul, eNB]

theorem torVal (t : Eˣ) (a : Fin N → ℤ) : (diagonalZpowUnit t a).val = Matrix.diagonal fun i => (t : E) ^ a i := by
  ext i j; simp [diagonalZpowUnit, Matrix.diagonal_apply]

theorem torDec (π : O) (t : Eˣ) (ht : algebraMap O E π = t) (a : Fin N → ℤ) (ha : Antitone a) :
    Dec (O := O) t (diagonalZpowUnit t a) a := by
  intro y
  refine ⟨fun x => π ^ (a x.1.1 - a x.1.2).toNat * y x, (diagonalZpowUnit t a).val, 1, fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [torVal, Matrix.diagonal_apply_ne _ hij.ne]
  · rw [torVal, Matrix.diagonal_apply_eq]; simp
  · ext i j
    rw [torVal, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.map_apply, upperUnipotentMatrix, Matrix.of_apply]
    split_ifs with h h'
    · have hn : ((a i - a j).toNat : ℤ) = a i - a j := Int.toNat_of_nonneg (by linarith [ha h.le])
      rw [map_mul, map_pow, ht, ← zpow_natCast, hn, zpow_sub₀ t.ne_zero]
      field_simp
    · simp [h']
    · simp
end
end IwahoriTorusDecomposition
end Classicality
end
end
section

open scoped Classical Matrix

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace MonoidDecompositionJacobson
open MinorRepresentation TriangularDecompositionMonoid
section
variable {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E] {N : ℕ}

theorem dlS (hi : Function.Injective (algebraMap O E)) (π : O) (t : Eˣ) (ht : algebraMap O E π = t)
    (hJ : ∀ y : O, IsUnit (π * y + 1)) : DlP (N := N) O t ≤ decomposableSubmonoid O t :=
  sup_le (fun g hg => ⟨0, IwahoriTorusDecomposition.iwahori_decomposition hi π t ht hJ g hg⟩)
    (Submonoid.closure_le.2 fun g ⟨a, ha, e⟩ => ⟨a, e ▸ IwahoriTorusDecomposition.torDec π t ht a ha⟩)

theorem jac (π : O) [IsLocalRing O] (hπ : ¬ IsUnit π) (y : O) : IsUnit (π * y + 1) := by
  by_contra h
  have m1 : π * y + 1 ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 h
  have m2 : π * y ∈ IsLocalRing.maximalIdeal O :=
    Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hπ)
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top
    ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.sub_mem _ m1 m2))
end
end MonoidDecompositionJacobson

namespace MinorLattice
open MinorRepresentation TriangularDecompositionMonoid

theorem wDec_holds : IwahoriTorusExponent := by
  intro O E _ _ _ _ _ _ t π ht hπ N μ
  have hi : Function.Injective (algebraMap O E) := IsFractionRing.injective O E
  have hS := MonoidDecompositionJacobson.dlS (N := N) hi π t ht (MonoidDecompositionJacobson.jac π hπ)
  have hK : ∀ g : DlP (N := N) O t, Dec (O := O) t g.1 (hS g.2).choose := fun g => (hS g.2).choose_spec
  refine ⟨fun g => ∑ i, μ i * (hS g.2).choose i, fun g h => ?_, fun g hg => ?_, fun a h ha => ?_,
    fun g y y' b kk u hb hd e => ?_⟩
  · have := decK hi π hπ t ht (hK (g * h)) (decMul t (hK g) (hK h))
    simp only [this, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · have := decK hi π hπ t ht (hK ⟨g, le_sup_left (a := (IwP O t).toSubmonoid) hg⟩) (IwahoriTorusDecomposition.iwahori_decomposition hi π t ht (MonoidDecompositionJacobson.jac π hπ) g hg)
    simp [this]
  · have := decK hi π hπ t ht (hK ⟨_, h⟩) (IwahoriTorusDecomposition.torDec π t ht a ha)
    simp only [this]
  · obtain ⟨y2, b2, u2, hb2, hd2, e2⟩ := hK g y
    have := decUniq hi π hπ t ht g.1 y y' y2 b b2 kk _ u u2 hb hd hb2 hd2 e e2
    simp only [this]
end MinorLattice
end Classicality

end
end
section

open ChangeOfWeight MvPolynomial

noncomputable section
namespace Classicality
namespace ComplexMinorPolynomials

abbrev AboveDiagonalVariable (N : ℕ) : Type := {x : Fin N × Fin N // x.1 < x.2}

theorem indep_frac {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
    {D : ℕ} {σ : Type} (q : Fin D → MvPolynomial σ O) (hq : LinearIndependent O q) :
    LinearIndependent E (fun c => (q c).map (algebraMap O E)) := by
  have h1 : LinearIndependent O (fun c => (q c).map (algebraMap O E)) := by
    have hk : LinearMap.ker (MvPolynomial.mapAlgHom (σ := σ) (Algebra.ofId O E)).toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact MvPolynomial.map_injective _ (IsFractionRing.injective O E)
    have h := hq.map' _ hk
    have e : (fun c => (q c).map (algebraMap O E)) =
        ⇑(MvPolynomial.mapAlgHom (σ := σ) (Algebra.ofId O E)).toLinearMap ∘ q := by
      funext c
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.mapAlgHom_apply]
      rfl
    rw [e]
    exact h
  exact (LinearIndependent.iff_fractionRing O E).mp h1

theorem indep_ext {K L : Type} [Field K] [Field L] (f : K →+* L) {D : ℕ} {σ : Type}
    (p : Fin D → MvPolynomial σ K) (hp : LinearIndependent K p) :
    LinearIndependent L (fun c => (p c).map f) := by
  let _ : Algebra K L := f.toAlgebra
  have h1 := Module.Flat.linearIndependent_one_tmul (S := L) hp
  have hk : LinearMap.ker (MvPolynomial.algebraTensorAlgEquiv (σ := σ) K L).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (AlgEquiv.injective _)
  have h2 := h1.map' _ hk
  have e : (fun c => (p c).map f) =
      ⇑(MvPolynomial.algebraTensorAlgEquiv (σ := σ) K L).toLinearMap ∘ fun x => (1 : L) ⊗ₜ[K] p x := by
    funext c
    simp only [Function.comp_apply, AlgEquiv.toLinearMap_apply, MvPolynomial.algebraTensorAlgEquiv_tmul,
      one_smul]
    rfl
  rw [e]
  exact h2


section

variable {N : ℕ}

def ent (n : MinorMonomialLattice.UpperUnitriangularMatrix N ℂ) : AboveDiagonalVariable N → ℂ := fun x => n.1 x.1.1 x.1.2

theorem isUnitriangular_of_complex_entries (y : AboveDiagonalVariable N → ℂ) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (upperUnipotentMatrix (N := N) y) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have h1 : ¬ i < j := not_lt.mpr (le_of_lt hij)
    have h2 : i ≠ j := ne_of_gt hij
    simp [upperUnipotentMatrix, Matrix.of_apply, h1, h2]
  · simp [upperUnipotentMatrix, Matrix.of_apply]

def unitriangularPoint (y : AboveDiagonalVariable N → ℂ) : MinorMonomialLattice.UpperUnitriangularMatrix N ℂ := ⟨upperUnipotentMatrix y, isUnitriangular_of_complex_entries y⟩

theorem entries_unitriangularPoint (y : AboveDiagonalVariable N → ℂ) : ent (unitriangularPoint y) = y := by
  funext x
  simp [ent, unitriangularPoint, upperUnipotentMatrix, Matrix.of_apply, x.2]

theorem unitriangular_entries (n : MinorMonomialLattice.UpperUnitriangularMatrix N ℂ) : upperUnipotentMatrix (ent n) = n.1 := by
  funext i j
  simp only [upperUnipotentMatrix, Matrix.of_apply, ent]
  by_cases h : i < j
  · simp [h]
  · by_cases h' : i = j
    · subst h'; simp [n.2.2 i]
    · have hji : j < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm h')
      simp [h, h', n.2.1 hji]

def evL : MvPolynomial (AboveDiagonalVariable N) ℂ →ₗ[ℂ] (MinorMonomialLattice.UpperUnitriangularMatrix N ℂ → ℂ) where
  toFun p := fun n => MvPolynomial.eval (ent n) p
  map_add' p p' := by funext n; simp
  map_smul' a p := by funext n; simp

theorem ker_evalUnitriangular : LinearMap.ker (evL (N := N)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro p hp
  apply MvPolynomial.funext
  intro y
  have h := congrFun hp (unitriangularPoint y)
  simp only [evL, LinearMap.coe_mk, AddHom.coe_mk, entries_unitriangularPoint, Pi.zero_apply] at h
  simp [h]

end

section

variable {N : ℕ} {O E : Type} [CommRing O] [Field E] [Algebra O E]

def complexPolynomialForm (ιc : E →+* ℂ) (p : MvPolynomial (AboveDiagonalVariable N) O) : MinorMonomialLattice.UpperUnitriangularMatrix N ℂ → ℂ :=
  fun n => MvPolynomial.eval (ent n) (p.map (ιc.comp (algebraMap O E)))

theorem complexPolynomialForm_zero (ιc : E →+* ℂ) : complexPolynomialForm ιc (0 : MvPolynomial (AboveDiagonalVariable N) O) = 0 := by
  funext n; simp [complexPolynomialForm]

theorem complexPolynomialForm_add (ιc : E →+* ℂ) (p p' : MvPolynomial (AboveDiagonalVariable N) O) :
    complexPolynomialForm ιc (p + p') = complexPolynomialForm ιc p + complexPolynomialForm ιc p' := by
  funext n; simp [complexPolynomialForm]

theorem complexPolynomialForm_smul (ιc : E →+* ℂ) (a : O) (p : MvPolynomial (AboveDiagonalVariable N) O) :
    complexPolynomialForm ιc (a • p) = (ιc (algebraMap O E a)) • complexPolynomialForm ιc p := by
  funext n; simp [complexPolynomialForm, MvPolynomial.smul_eq_C_mul]

theorem complexPolynomialForm_span (ιc : E →+* ℂ) {S : Set (MvPolynomial (AboveDiagonalVariable N) O)} {p : MvPolynomial (AboveDiagonalVariable N) O}
    (hp : p ∈ Submodule.span O S) : complexPolynomialForm ιc p ∈ Submodule.span ℂ (complexPolynomialForm ιc '' S) := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [complexPolynomialForm_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [complexPolynomialForm_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [complexPolynomialForm_smul]; exact Submodule.smul_mem _ _ hx

theorem ringHom_minorMonomial {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {m : ℕ} (a : Fin m → ℕ)
    (c : MinorMonomialLattice.Mono a) (M : Matrix (Fin m) (Fin m) R) : f (MinorMonomialLattice.minorMonomial a c M) = MinorMonomialLattice.minorMonomial a c (f.mapMatrix M) := by
  simp only [MinorMonomialLattice.minorMonomial, MinorMonomialLattice.lastColumnsMinor, map_prod, RingHom.map_det]
  rfl

theorem mapMatrix_unitriangular {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (y : AboveDiagonalVariable N → R) :
    f.mapMatrix (upperUnipotentMatrix y) = upperUnipotentMatrix (fun x => f (y x)) := by
  funext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, upperUnipotentMatrix, Matrix.of_apply]
  split_ifs <;> simp

theorem complexPolynomialForm_pMin (ιc : E →+* ℂ) (a : Fin N → ℕ) (c : MinorMonomialLattice.Mono a) :
    complexPolynomialForm ιc (MinorLattice.pMin O a c) = MinorMonomialLattice.genV a c := by
  funext n
  have h := ringHom_minorMonomial ((MvPolynomial.eval (ent n)).comp (MvPolynomial.map (ιc.comp (algebraMap O E))))
    a c (upperUnipotentMatrix (N := N) fun x => MvPolynomial.X x)
  rw [mapMatrix_unitriangular] at h
  simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X] at h
  rw [show (fun x => ent n x) = ent n from rfl, unitriangular_entries] at h
  exact h

end

end ComplexMinorPolynomials
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial

noncomputable section
namespace Classicality
namespace ComplexFormBasis
open ComplexMinorPolynomials

theorem complexForms_indep {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
    {N D : ℕ} (ιc : E →+* ℂ) (q : Fin D → MvPolynomial (AboveDiagonalVariable N) O) (hq : LinearIndependent O q) :
    LinearIndependent ℂ (IntegralMinorAction.complexForms ιc q) := by
  have h := (indep_ext ιc _ (indep_frac (E := E) q hq)).map' evL ker_evalUnitriangular
  have e : IntegralMinorAction.complexForms ιc q = ⇑evL ∘ fun c => ((q c).map (algebraMap O E)).map ιc := by
    funext c n
    simp only [IntegralMinorAction.complexForms, Function.comp_apply, evL, LinearMap.coe_mk, AddHom.coe_mk,
      MvPolynomial.map_map]
    rfl
  rw [e]
  exact h

theorem complexForms_span {O E : Type} [CommRing O] [Field E] [Algebra O E] {N D : ℕ} (ιc : E →+* ℂ)
    (a : Fin N → ℕ) (q : Fin D → MvPolynomial (AboveDiagonalVariable N) O)
    (hs : Submodule.span O (Set.range q) = Submodule.span O (Set.range (MinorLattice.pMin O a))) :
    Submodule.span ℂ (Set.range (IntegralMinorAction.complexForms ιc q)) = MinorMonomialLattice.MinorMonomialSpan (F := ℂ) ℂ a := by
  have hq : IntegralMinorAction.complexForms ιc q = fun c => complexPolynomialForm ιc (q c) := rfl
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    have h1 : q c ∈ Submodule.span O (Set.range (MinorLattice.pMin O a)) :=
      hs ▸ Submodule.subset_span ⟨c, rfl⟩
    refine Submodule.span_mono ?_ (complexPolynomialForm_span ιc h1)
    rintro _ ⟨_, ⟨c', rfl⟩, rfl⟩
    exact ⟨c', (complexPolynomialForm_pMin ιc a c').symm⟩
  · rw [MinorMonomialLattice.MinorMonomialSpan, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    rw [← complexPolynomialForm_pMin (O := O) ιc a c]
    have h1 : MinorLattice.pMin O a c ∈ Submodule.span O (Set.range q) :=
      hs ▸ Submodule.subset_span ⟨c, rfl⟩
    refine Submodule.span_mono ?_ (complexPolynomialForm_span ιc h1)
    rintro _ ⟨_, ⟨c', rfl⟩, rfl⟩
    exact ⟨c', rfl⟩

end ComplexFormBasis

theorem MinorLattice.complexLatticeBasis_holds : MinorLattice.ComplexLatticeBasis := by
  intro O E _ _ _ _ _ N μ D q hq hs ιc
  exact ⟨ComplexFormBasis.complexForms_indep ιc q hq, ComplexFormBasis.complexForms_span ιc _ q hs⟩

end Classicality

end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonotoneWeightAssembly
open MinorRepresentation IntegralMinorAction MinorLattice

theorem infinite_frac (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
    [IsFractionRing O E] : Infinite E := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj : Function.Injective fun n : ℕ => ϖ ^ n := pow_injective_of_not_isUnit hϖ.not_isUnit hϖ.ne_zero
  have : Infinite O := Infinite.of_injective _ hinj
  exact Infinite.of_injective _ (IsFractionRing.injective O E)

theorem wMult_ge (N k : ℕ) (μ : Fin N → ℤ) (hμ : ∀ i j : Fin N, i < j → μ i + k ≤ μ j) :
    ∀ k' : Fin N, (k' : ℕ) + 1 < N → k ≤ MinorMonomialLattice.wMult (fun i => μ i.rev) k' := by
  intro k' hk'
  simp only [MinorMonomialLattice.wMult, dif_pos hk']
  have := hμ (Fin.rev ⟨(k' : ℕ) + 1, hk'⟩) (Fin.rev k') (by simp only [Fin.lt_def, Fin.val_rev]; omega)
  omega

theorem mono_of (N k : ℕ) (μ : Fin N → ℤ) (hμ : ∀ i j : Fin N, i < j → μ i + k ≤ μ j) : Monotone μ := fun i j hij => by
  rcases hij.lt_or_eq with h | h
  · have := hμ i j h; omega
  · rw [h]

theorem tPart_of (hF : LatFree) (hM : MonoLat) (hA : ActLat) (hC : ComplexLatticeBasis) : LatticeAndAlgebraicAction := by
  intro O E _ _ _ _ _ _ N k μ hμ
  have := infinite_frac O E
  obtain ⟨D, q, hq, hs⟩ := hF O N (MinorMonomialLattice.wMult fun i => μ i.rev)
  obtain ⟨T, hT1, hT2⟩ := hA O E N μ (mono_of N k μ hμ) D q hq hs
  refine ⟨D, q, T, hq, fun j hj => ?_, hT1, hT2, hC O E N μ D q hq hs⟩
  rw [hs]
  exact hM O E N k _ (wMult_ge N k μ hμ) j hj
end MonotoneWeightAssembly
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriCharacterIntegrality
open MinorRepresentation IntegralMinorAction MinorLattice
section
variable {O E : Type} [CommRing O] [Field E] [Algebra O E] {N : ℕ}

theorem integral_entries_of_mem_iwahori (t : Eˣ) (g : GL (Fin N) E) (hg : g ∈ IwP O t) :
    ∀ i j, g.val i j ∈ (algebraMap O E).range ∧ g⁻¹.val i j ∈ (algebraMap O E).range := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact fun i j => ⟨(hx i j).1, (hx i j).2.1⟩
  | one =>
    intro i j
    simp only [inv_one, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact ⟨Subring.one_mem _, Subring.one_mem _⟩
    · exact ⟨Subring.zero_mem _, Subring.zero_mem _⟩
  | mul x y _ _ hx hy =>
    intro i j
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨Subring.sum_mem _ fun c _ => Subring.mul_mem _ (hx i c).1 (hy c j).1,
      Subring.sum_mem _ fun c _ => Subring.mul_mem _ (hy i c).2 (hx c j).2⟩
  | inv x _ hx => exact fun i j => ⟨(hx i j).2, by rw [inv_inv]; exact (hx i j).1⟩

theorem unitriangular_algebraMap (y : {x : Fin N × Fin N // x.1 < x.2} → O) :
    upperUnipotentMatrix (fun x => algebraMap O E (y x)) = (upperUnipotentMatrix y).map (algebraMap O E) := by
  ext i j
  simp only [upperUnipotentMatrix, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem eval_alg (y : {x : Fin N × Fin N // x.1 < x.2} → O) (p : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) :
    MvPolynomial.eval (fun x => algebraMap O E (y x)) (p.map (algebraMap O E)) = algebraMap O E (MvPolynomial.eval y p) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
    RingHom.comp_id]
  rfl

theorem alg_units_zpow (v : Oˣ) (z : ℤ) : algebraMap O E ((v ^ z : Oˣ) : O) = (algebraMap O E (v : O)) ^ z := by
  have h := congrArg Units.val (map_zpow (Units.map (algebraMap O E : O →* E)) v z)
  rw [Units.coe_map, Units.val_zpow_eq_zpow_val, Units.coe_map] at h
  exact h

theorem char_eq (t : Eˣ) (μ kk : Fin N → ℤ) (u : Fin N → Oˣ) (b : Matrix (Fin N) (Fin N) E)
    (hd : ∀ i, b i i = (t : E) ^ kk i * algebraMap O E (u i)) :
    ∏ i, b i i ^ μ i = (t : E) ^ (∑ i, μ i * kk i) * algebraMap O E ((∏ i, u i ^ μ i : Oˣ) : O) := by
  simp only [hd, mul_zpow, Finset.prod_mul_distrib, Units.coe_prod, map_prod, alg_units_zpow]
  congr 1
  rw [← MinorMonomialLattice.prod_zpow_sum Finset.univ t.ne_zero]
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, mul_comm]
end
end IwahoriCharacterIntegrality
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IntegralActionMul
open MinorRepresentation IntegralMinorAction MinorLattice IwahoriCharacterIntegrality
section
variable {O E : Type} [CommRing O] [Field E] [Algebra O E] {N D : ℕ}

theorem int_mul (t : Eˣ) (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) (w : DlP (N := N) O t → ℤ)
    (hw : ∀ g h, w (g * h) = w g + w h) (g h : DlP (N := N) O t)
    (hg : ∀ a b, (t : E) ^ (-w g) * T g a b ∈ (algebraMap O E).range)
    (hh : ∀ a b, (t : E) ^ (-w h) * T h a b ∈ (algebraMap O E).range) :
    ∀ a b, (t : E) ^ (-w (g * h)) * T (g * h : DlP (N := N) O t) a b ∈ (algebraMap O E).range := by
  intro a b
  have e : (t : E) ^ (-w (g * h)) * T (g * h : DlP (N := N) O t) a b =
      ∑ c, ((t : E) ^ (-w g) * T g a c) * ((t : E) ^ (-w h) * T h c b) := by
    rw [hw, neg_add, zpow_add₀ t.ne_zero, Submonoid.coe_mul, map_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e]
  exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (hg a c) (hh c b)

theorem int_one (t : Eˣ) (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) (w : DlP (N := N) O t → ℤ)
    (hw : ∀ g h, w (g * h) = w g + w h) :
    ∀ a b, (t : E) ^ (-w 1) * T ((1 : DlP (N := N) O t) : GL (Fin N) E) a b ∈ (algebraMap O E).range := by
  have h0 : w 1 = 0 := by have := hw 1 1; rw [mul_one] at this; omega
  intro a b
  rw [h0, neg_zero, zpow_zero, one_mul, OneMemClass.coe_one, map_one, Matrix.one_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _
end
end IntegralActionMul
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IntegralActionAll
open MinorRepresentation IntegralMinorAction MinorLattice IwahoriCharacterIntegrality IntegralActionMul
section
variable {O E : Type} [CommRing O] [Field E] [Algebra O E] {N D : ℕ}

theorem int_all (t : Eˣ) (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E) (w : DlP (N := N) O t → ℤ)
    (hw : ∀ g h, w (g * h) = w g + w h)
    (hw2 : ∀ (g : GL (Fin N) E) (hg : g ∈ IwP O t), w ⟨g, le_sup_left (a := (IwP O t).toSubmonoid) hg⟩ = 0)
    (hI : IsIntegralOnIntegralPoints (O := O) T)
    (hgen : ∀ (a : Fin N → ℤ) (h : diagonalZpowUnit t a ∈ DlP O t), Antitone a →
      ∀ c c', (t : E) ^ (-w ⟨_, h⟩) * T (diagonalZpowUnit t a) c c' ∈ (algebraMap O E).range) :
    ∀ (g : DlP (N := N) O t) a b, (t : E) ^ (-w g) * T g a b ∈ (algebraMap O E).range := by
  rintro ⟨x, hx⟩
  have hx2 := hx
  rw [DlP, Submonoid.sup_eq_closure] at hx2
  revert hx
  induction hx2 using Submonoid.closure_induction with
  | mem y hy =>
    intro hx
    rcases hy with hy | hy
    · intro a b
      have e := hw2 y hy
      have e' : w ⟨y, hx⟩ = 0 := e
      rw [e', neg_zero, zpow_zero, one_mul]
      exact hI y (integral_entries_of_mem_iwahori t y hy) a b
    · revert hx
      induction hy using Submonoid.closure_induction with
      | mem z hz =>
        intro hx
        obtain ⟨a', ha', rfl⟩ := hz
        exact hgen a' hx ha'
      | one => intro hx; exact int_one t T w hw
      | mul z1 z2 h1 h2 ih1 ih2 =>
        intro hx
        have m1 : z1 ∈ DlP O t := le_sup_right (a := (IwP O t).toSubmonoid) h1
        have m2 : z2 ∈ DlP O t := le_sup_right (a := (IwP O t).toSubmonoid) h2
        exact int_mul t T w hw ⟨z1, m1⟩ ⟨z2, m2⟩ (ih1 m1) (ih2 m2)
  | one => intro hx; exact int_one t T w hw
  | mul y1 y2 h1 h2 ih1 ih2 =>
    intro hx
    have m1 : y1 ∈ DlP O t := by rw [DlP, Submonoid.sup_eq_closure]; exact h1
    have m2 : y2 ∈ DlP O t := by rw [DlP, Submonoid.sup_eq_closure]; exact h2
    exact int_mul t T w hw ⟨y1, m1⟩ ⟨y2, m2⟩ (ih1 m1) (ih2 m2)
end
end IntegralActionAll
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CompactTorusPart
open MinorRepresentation IntegralMinorAction MinorLattice IwahoriCharacterIntegrality IntegralActionMul IntegralActionAll

def T0PartS : Prop := ∀ (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] (t : Eˣ) (π : O), algebraMap O E π = t → ¬ IsUnit π → ∀ (N k : ℕ) (μ : Fin N → ℤ),
  (∀ i j : Fin N, i < j → μ i + k ≤ μ j) → ∀ (D : ℕ) (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
  (T : GL (Fin N) E →* Matrix (Fin D) (Fin D) E), LinearIndependent O q →
  Submodule.span O (Set.range q) = Submodule.span O (Set.range (pMin O (MinorMonomialLattice.wMult fun i => μ i.rev))) →
  (∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range q)) → PolynomialActionIdentity μ q T → IsIntegralOnIntegralPoints (O := O) T →
  ∃ T₀ : DlP (N := N) O t →* Matrix (Fin D) (Fin D) O,
    (∀ (g : GL (Fin N) E) (hg : g ∈ IwP O t), T g = (T₀ ⟨g, show g ∈ DlP O t from le_sup_left (a := (IwP O t).toSubmonoid) hg⟩).map (algebraMap O E)) ∧
    (∀ (a : Fin N → ℤ) (h : diagonalZpowUnit t a ∈ DlP O t), Antitone a → T (diagonalZpowUnit t a) = ((t : E) ^ ∑ i, μ i * a i) • (T₀ ⟨_, h⟩).map (algebraMap O E)) ∧
    ∀ (g : DlP (N := N) O t) (y y' : {x : Fin N × Fin N // x.1 < x.2} → O) (b : Matrix (Fin N) (Fin N) E) (kk : Fin N → ℤ) (u : Fin N → Oˣ),
      (∀ i j, i < j → b i j = 0) → (∀ i, b i i = (t : E) ^ kk i * algebraMap O E (u i)) →
      (g : GL (Fin N) E).val * (upperUnipotentMatrix y).map (algebraMap O E) = (upperUnipotentMatrix y').map (algebraMap O E) * b →
      ∀ c, ((∏ i, u i ^ μ i : Oˣ) : O) * MvPolynomial.eval y' (q c) = ∑ c', T₀ g c c' * MvPolynomial.eval y (q c')

theorem t0PartS_of (hW : IwahoriTorusExponent) (hT : TorInt) : T0PartS := by
  intro O E _ _ _ _ _ _ t π hπ hu N k μ hμ D q T hq hs hm hA hI
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := hW O E t π hπ hu N μ
  have hTor := hT O E t π hπ hu N k μ hμ D q T hq hs hm hA hI
  have hint := int_all t T w hw1 hw2 hI (fun a h ha c c' => by rw [hw3 a h ha]; exact hTor a ha c c')
  let T0f : DlP (N := N) O t → Matrix (Fin D) (Fin D) O := fun g =>
    Matrix.of fun a b => (RingHom.mem_range.1 (hint g a b)).choose
  have hT0f : ∀ g, (T0f g).map (algebraMap O E) = ((t : E) ^ (-w g)) • T g := by
    intro g; ext a b
    simp only [T0f, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact (RingHom.mem_range.1 (hint g a b)).choose_spec
  have inj : Function.Injective fun M : Matrix (Fin D) (Fin D) O => M.map (algebraMap O E) :=
    Matrix.map_injective (IsFractionRing.injective O E)
  have h0 : w 1 = 0 := by have := hw1 1 1; rw [mul_one] at this; omega
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : DlP (N := N) O t →* Matrix (Fin D) (Fin D) O,
      ∀ g, (T₀ g).map (algebraMap O E) = ((t : E) ^ (-w g)) • T g := ⟨
    { toFun := T0f
      map_one' := inj (by
        show (T0f 1).map _ = (1 : Matrix (Fin D) (Fin D) O).map _
        rw [hT0f, h0, neg_zero, zpow_zero, one_smul, OneMemClass.coe_one, map_one,
          Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => inj (by
        show (T0f (g * h)).map _ = (T0f g * T0f h).map _
        rw [Matrix.map_mul, hT0f, hT0f, hT0f, hw1, neg_add, zpow_add₀ t.ne_zero, Submonoid.coe_mul, map_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]) }, hT0f⟩
  have hT0e : ∀ g c c', algebraMap O E (T₀ g c c') = (t : E) ^ (-w g) * T g c c' := fun g c c' => by
    have := congrFun (congrFun (hT₀ g) c) c'
    simpa using this
  refine ⟨T₀, fun g hg => ?_, fun a h ha => ?_, ?_⟩
  · rw [hT₀, hw2 g hg, neg_zero, zpow_zero, one_smul]
  · rw [hT₀, hw3 a h ha, smul_smul, ← zpow_add₀ t.ne_zero, add_neg_cancel, zpow_zero, one_smul]
  · intro g y y' b kk u hb hd he c
    have hW4 := hw4 g y y' b kk u hb hd he
    have hE := hA (g : GL (Fin N) E) (fun x => algebraMap O E (y x)) (fun x => algebraMap O E (y' x)) b hb
      (by rw [unitriangular_algebraMap, unitriangular_algebraMap]; exact he) c
    rw [char_eq t μ kk u b hd, hW4] at hE
    simp only [eval_alg] at hE
    apply IsFractionRing.injective O E
    have hc : ∀ c', algebraMap O E (T₀ g c c' * MvPolynomial.eval y (q c')) =
        (t : E) ^ (-w g) * (T g c c' * algebraMap O E (MvPolynomial.eval y (q c'))) := fun c' => by
      rw [map_mul, hT0e, mul_assoc]
    rw [map_mul, map_sum, Finset.sum_congr rfl fun c' _ => hc c', ← Finset.mul_sum, ← hE, ← mul_assoc, ← mul_assoc, ← zpow_add₀ t.ne_zero, neg_add_cancel, zpow_zero, one_mul]
end CompactTorusPart
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MinorLatticeFree
open MinorRepresentation IntegralMinorAction MinorLattice

theorem latFree_holds : LatFree := by
  intro O _ _ _ N a
  set L := Submodule.span O (Set.range (pMin O a))
  have hfin : Module.Finite O L := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
  have hfree : Module.Free O L := Module.free_of_finite_type_torsion_free'
  let bs := Module.finBasis O L
  refine ⟨Module.finrank O L, fun i => (bs i : MvPolynomial _ O), ?_, ?_⟩
  · exact (LinearIndependent.map' bs.linearIndependent L.subtype (Submodule.ker_subtype L))
  · have e : Set.range (fun i => (bs i : MvPolynomial _ O)) = L.subtype '' Set.range bs := by
      rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
end MinorLatticeFree
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ExponentUnitriangular
open MinorRepresentation IntegralMinorAction MinorLattice
section
variable {N : ℕ}

def exponentMatrix₂ (j : {x : Fin N × Fin N // x.1 < x.2} →₀ ℕ) : Fin N → Fin N → ℕ :=
  fun i i' => if h : i < i' then j ⟨(i, i'), h⟩ else 0

theorem uni_isUni {E : Type} [Field E] (y : {x : Fin N × Fin N // x.1 < x.2} → E) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (upperUnipotentMatrix y) := by
  refine ⟨fun i i' h => ?_, fun i => ?_⟩
  · have h1 : ¬ i < i' := not_lt.2 (le_of_lt h)
    have h2 : i ≠ i' := ne_of_gt h
    simp [upperUnipotentMatrix, h1, h2]
  · simp [upperUnipotentMatrix]

theorem wdeg_expM_eq_hdeg (j : {x : Fin N × Fin N // x.1 < x.2} →₀ ℕ) : MonomialEnumeration.heightWeightedDegree (exponentMatrix₂ j) = hdeg j := by
  have e1 : hdeg j = ∑ x : {x : Fin N × Fin N // x.1 < x.2}, j x * ((x.1.2 : ℕ) - x.1.1) := by
    rw [hdeg, Finsupp.sum_fintype]; intro x; simp
  let F : Fin N × Fin N → ℕ := fun p => if h : p.1 < p.2 then j ⟨p, h⟩ * ((p.2 : ℕ) - p.1) else 0
  have e2 : MonomialEnumeration.heightWeightedDegree (exponentMatrix₂ j) = ∑ p, F p := by
    rw [MonomialEnumeration.heightWeightedDegree, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i < i' <;> simp [F, exponentMatrix₂, h]
  rw [e1, e2, ← Fintype.sum_subtype_add_sum_subtype (fun p : Fin N × Fin N => p.1 < p.2) F]
  have e3 : ∑ x : {p : Fin N × Fin N // ¬ p.1 < p.2}, F x = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [F, x.2]
  rw [e3, add_zero]
  exact Finset.sum_congr rfl fun x _ => by simp [F, x.2]

theorem prod_pow_exponentMatrix {E : Type} [Field E] (j : {x : Fin N × Fin N // x.1 < x.2} →₀ ℕ)
    (y : {x : Fin N × Fin N // x.1 < x.2} → E) :
    (∏ i, ∏ i', if i < i' then (upperUnipotentMatrix y) i i' ^ exponentMatrix₂ j i i' else 1) = ∏ x, y x ^ j x := by
  let F : Fin N × Fin N → E := fun p => if h : p.1 < p.2 then y ⟨p, h⟩ ^ j ⟨p, h⟩ else 1
  have e2 : (∏ i, ∏ i', if i < i' then (upperUnipotentMatrix y) i i' ^ exponentMatrix₂ j i i' else 1) = ∏ p, F p := by
    rw [← Finset.univ_product_univ, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun i' _ => ?_
    by_cases h : i < i' <;> simp [F, exponentMatrix₂, upperUnipotentMatrix, h]
  rw [e2, ← Fintype.prod_subtype_mul_prod_subtype (fun p : Fin N × Fin N => p.1 < p.2) F]
  have e3 : ∏ x : {p : Fin N × Fin N // ¬ p.1 < p.2}, F x = 1 :=
    Finset.prod_eq_one fun x _ => by simp [F, x.2]
  rw [e3, mul_one]
  exact Finset.prod_congr rfl fun x _ => by simp [F, x.2]
end
end ExponentUnitriangular
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialsInMinorLattice
open MinorRepresentation IntegralMinorAction MinorLattice ExponentUnitriangular

theorem eval_pMin {O E : Type} [CommRing O] [Field E] [Algebra O E] {N : ℕ} (a : Fin N → ℕ) (c : MinorMonomialLattice.Mono a)
    (y : {x : Fin N × Fin N // x.1 < x.2} → E) :
    MvPolynomial.eval y ((pMin O a c).map (algebraMap O E)) = MinorMonomialLattice.minorMonomial a c (upperUnipotentMatrix y) := by
  let φ : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O →+* E :=
    (MvPolynomial.eval y).comp (MvPolynomial.map (algebraMap O E))
  have hm : ∀ M : Matrix (Fin N) (Fin N) (MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O),
      MinorMonomialLattice.minorMonomial a c (φ.mapMatrix M) = φ (MinorMonomialLattice.minorMonomial a c M) := fun M => by
    simp only [MinorMonomialLattice.minorMonomial, MinorMonomialLattice.lastColumnsMinor, map_prod, RingHom.map_det]; rfl
  have hu : φ.mapMatrix (upperUnipotentMatrix fun x => MvPolynomial.X x) = upperUnipotentMatrix y := by
    ext i i'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, upperUnipotentMatrix, Matrix.of_apply]
    split_ifs <;> simp [φ]
  show φ (pMin O a c) = _
  rw [pMin, ← hm, hu]

theorem monoLat_holds : MonoLat := by
  intro O E _ _ _ _ _ _ N k a ha j hj
  have hV := ChangeOfWeight.monomial_mem_vlam_of_le_multiplicity (F := E) (O := O) a k ha (exponentMatrix₂ j) (by rw [wdeg_expM_eq_hdeg]; exact hj)
  rw [MinorMonomialLattice.MinorMonomialSpan, Submodule.mem_span_range_iff_exists_fun] at hV
  obtain ⟨cf, hcf⟩ := hV
  have key : MvPolynomial.monomial j (1 : O) = ∑ c, cf c • pMin O a c := by
    apply MvPolynomial.map_injective (algebraMap O E) (IsFractionRing.injective O E)
    apply MvPolynomial.funext
    intro y
    have h1 := congrFun hcf ⟨upperUnipotentMatrix y, uni_isUni y⟩
    simp only [Finset.sum_apply, Algebra.smul_def, prod_pow_exponentMatrix] at h1
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← h1]
    simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, eval_pMin]
    rfl
  rw [key]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
end MonomialsInMinorLattice
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MinorIndexEnumeration
open MinorRepresentation IntegralMinorAction MinorLattice
section
variable {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E] {N D : ℕ}

theorem linearIndependent_map_algebraMap (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) (hq : LinearIndependent O q) :
    LinearIndependent E fun c => (q c).map (algebraMap O E) := by
  have inj : Function.Injective (MvPolynomial.mapAlgHom (σ := {x : Fin N × Fin N // x.1 < x.2}) (Algebra.ofId O E)) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective O E)
  have h1 := hq.map' (MvPolynomial.mapAlgHom (σ := {x : Fin N × Fin N // x.1 < x.2}) (Algebra.ofId O E)).toLinearMap
    (LinearMap.ker_eq_bot.2 inj)
  exact (LinearIndependent.iff_fractionRing O E).1 h1

theorem coef_zero [Infinite E] (q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O) (hq : LinearIndependent O q)
    (e : Fin D → E) (h : ∀ y, ∑ c, e c * MvPolynomial.eval y ((q c).map (algebraMap O E)) = 0) : e = 0 := by
  have hP : ∑ c, e c • (q c).map (algebraMap O E) = 0 :=
    MvPolynomial.funext fun y => by
      rw [map_sum, map_zero]; simp only [MvPolynomial.smul_eval]; exact h y
  funext c
  exact Fintype.linearIndependent_iff.1 (linearIndependent_map_algebraMap q hq) e hP c
end

theorem strictMono_le {s : ℕ} (f : Fin s → Fin N) (hf : StrictMono f) :
    ∀ d : ℕ, ∀ x : Fin s, (x : ℕ) + d + 1 = s → (f x : ℕ) + d < N := by
  intro d
  induction d with
  | zero => intro x _; simp only [add_zero]; exact (f x).isLt
  | succ d ih =>
    intro x hx
    have hx1 : (x : ℕ) + 1 < s := by omega
    have h1 := ih ⟨(x : ℕ) + 1, hx1⟩ (by simp only; omega)
    have h2 : f x < f ⟨(x : ℕ) + 1, hx1⟩ := hf (Fin.lt_def.2 (by simp))
    rw [Fin.lt_def] at h2
    omega

theorem subsetEnumeration_add_le {s : ℕ} (I : MinorMonomialLattice.CardSubset N s) (x : Fin s) : (MinorMonomialLattice.sortedEnum I x : ℕ) + s ≤ N + x := by
  have := strictMono_le (MinorMonomialLattice.sortedEnum I) (I.1.orderEmbOfFin I.2).strictMono (s - 1 - x) x (by omega)
  omega
end MinorIndexEnumeration
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TorusConjugationCharacter
open MinorRepresentation IntegralMinorAction MinorLattice MinorIndexEnumeration
section
variable {O E : Type} [CommRing O] [Field E] [Algebra O E] {N : ℕ}

theorem torusCoefficient_mem_range_algebraMap (t : Eˣ) (π : O) (hπ : algebraMap O E π = t) (a : Fin N → ℤ) (ha : Antitone a)
    (w : Fin N → ℕ) (d : MinorMonomialLattice.Mono w) :
    ∃ ε : O, algebraMap O E ε = MinorMonomialLattice.torC w d (fun i => (t : E) ^ a i) (fun i => (t : E) ^ (-a i)) := by
  refine ⟨∏ k, ∏ r : Fin (w k), ∏ x : Fin ((k : ℕ) + 1),
    π ^ (a (MinorMonomialLattice.sortedEnum (d k r) x) - a (MinorMonomialLattice.lastColumns k.isLt x)).toNat, ?_⟩
  simp only [map_prod, map_pow, hπ, MinorMonomialLattice.torC]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun r _ => ?_
  rw [← MinorMonomialLattice.prod_sortedEnum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hle : a (MinorMonomialLattice.lastColumns k.isLt x) ≤ a (MinorMonomialLattice.sortedEnum (d k r) x) := ha (Fin.le_def.2 (by
    have := subsetEnumeration_add_le (d k r) x
    simp only [MinorMonomialLattice.lastColumns]
    omega))
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ t.ne_zero, div_eq_mul_inv, zpow_neg]

theorem unitriangular_diagonal_conj (t : Eˣ) (a : Fin N → ℤ) (y : {x : Fin N × Fin N // x.1 < x.2} → E) :
    upperUnipotentMatrix (fun x => (t : E) ^ (a x.1.1 - a x.1.2) * y x) =
      Matrix.diagonal (fun i => (t : E) ^ a i) * upperUnipotentMatrix y * Matrix.diagonal (fun i => (t : E) ^ (-a i)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, upperUnipotentMatrix, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [zpow_sub₀ t.ne_zero, zpow_neg]; ring
  · subst h2; rw [mul_one, ← zpow_add₀ t.ne_zero, add_neg_cancel, zpow_zero]
  · simp

theorem diagonalZpowUnit_val (t : Eˣ) (a : Fin N → ℤ) : (diagonalZpowUnit t a).val = Matrix.diagonal (fun i => (t : E) ^ a i) := by
  show Matrix.diagonal _ = _
  simp only [Units.val_zpow_eq_zpow_val]

theorem diagonalZpowUnit_mul_unitriangular (t : Eˣ) (a : Fin N → ℤ) (y : {x : Fin N × Fin N // x.1 < x.2} → E) :
    (diagonalZpowUnit t a).val * upperUnipotentMatrix y = upperUnipotentMatrix (fun x => (t : E) ^ (a x.1.1 - a x.1.2) * y x) * (diagonalZpowUnit t a).val := by
  rw [diagonalZpowUnit_val]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, upperUnipotentMatrix, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [zpow_sub₀ t.ne_zero]; field_simp
  · subst h2; ring
  · simp

theorem prod_diagonalZpowUnit_zpow (t : Eˣ) (a μ : Fin N → ℤ) :
    ∏ i, (diagonalZpowUnit t a).val i i ^ μ i = (t : E) ^ ∑ i, μ i * a i := by
  rw [diagonalZpowUnit_val, ← MinorMonomialLattice.prod_zpow_sum Finset.univ t.ne_zero]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.diagonal_apply_eq, ← zpow_mul, mul_comm]

theorem eval_comb {ι : Type} [Fintype ι] (r : ι → O) (P : ι → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O)
    (y : {x : Fin N × Fin N // x.1 < x.2} → E) :
    MvPolynomial.eval y ((∑ i, r i • P i).map (algebraMap O E)) =
      ∑ i, algebraMap O E (r i) * MvPolynomial.eval y ((P i).map (algebraMap O E)) := by
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C]
end
end TorusConjugationCharacter
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TorusIntegrality
open MinorRepresentation IntegralMinorAction MinorLattice MinorIndexEnumeration TorusConjugationCharacter

theorem torInt_holds : TorInt := by
  intro O E _ _ _ _ _ _ t π hπ hu N k μ hμ D q T hq hs hm hA hI a ha c c'
  have := MonotoneWeightAssembly.infinite_frac O E
  set w := MinorMonomialLattice.wMult fun i => μ i.rev
  let yp : ({x : Fin N × Fin N // x.1 < x.2} → E) → {x : Fin N × Fin N // x.1 < x.2} → E :=
    fun y x => (t : E) ^ (a x.1.1 - a x.1.2) * y x
  choose ε hε using fun d : MinorMonomialLattice.Mono w => torusCoefficient_mem_range_algebraMap t π hπ a ha w d
  have hP : ∀ d y, MvPolynomial.eval (yp y) ((pMin O w d).map (algebraMap O E)) =
      algebraMap O E (ε d) * MvPolynomial.eval y ((pMin O w d).map (algebraMap O E)) := by
    intro d y
    rw [MonomialsInMinorLattice.eval_pMin, MonomialsInMinorLattice.eval_pMin, unitriangular_diagonal_conj, MinorMonomialLattice.minorMonomial_diagonal_mul_diagonal, hε]
  have hqc : q c ∈ Submodule.span O (Set.range (pMin O w)) := by
    rw [← hs]; exact Submodule.subset_span ⟨c, rfl⟩
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hqc
  have hpd : ∀ d, ∃ γ : Fin D → O, ∑ c', γ c' • q c' = pMin O w d := fun d =>
    (Submodule.mem_span_range_iff_exists_fun O).1 (by rw [hs]; exact Submodule.subset_span ⟨d, rfl⟩)
  choose γ hγ using hpd
  let m : Fin D → O := fun c' => ∑ d, β d * ε d * γ d c'
  have hm' : ∀ y, MvPolynomial.eval (yp y) ((q c).map (algebraMap O E)) =
      ∑ c', algebraMap O E (m c') * MvPolynomial.eval y ((q c').map (algebraMap O E)) := by
    intro y
    rw [← hβ, eval_comb]
    simp only [hP]
    simp only [← hγ, eval_comb]
    simp only [m, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hAct : ∀ y, (t : E) ^ (∑ i, μ i * a i) * MvPolynomial.eval (yp y) ((q c).map (algebraMap O E)) =
      ∑ c', T (diagonalZpowUnit t a) c c' * MvPolynomial.eval y ((q c').map (algebraMap O E)) := by
    intro y
    have h := hA (diagonalZpowUnit t a) y (yp y) (diagonalZpowUnit t a).val
      (fun i j hij => by rw [diagonalZpowUnit_val, Matrix.diagonal_apply_ne _ (ne_of_lt hij)]) (diagonalZpowUnit_mul_unitriangular t a y) c
    rwa [prod_diagonalZpowUnit_zpow] at h
  have hz := coef_zero q hq (fun c' => (t : E) ^ (-∑ i, μ i * a i) * T (diagonalZpowUnit t a) c c' - algebraMap O E (m c'))
    (fun y => by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← hAct y, ← hm' y]
      rw [← mul_assoc, ← zpow_add₀ t.ne_zero, neg_add_cancel, zpow_zero, one_mul, sub_self])
  have h2 := congrFun hz c'
  simp only [Pi.zero_apply, sub_eq_zero] at h2
  exact ⟨m c', h2.symm⟩
end TorusIntegrality
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MinorRepresentationAssembly
open MinorRepresentation IntegralMinorAction MinorLattice

theorem minorRepresentation_of_action_lattice (hA : ActLat) (hC : ComplexLatticeBasis) (hW : IwahoriTorusExponent) (hT : TorInt) (hX : XiPart) : MinRepD := by
  intro O E _ _ _ _ _ _ t π hπ hu N k μ hμ ιc
  have := MonotoneWeightAssembly.infinite_frac O E
  obtain ⟨D, q, hq, hs⟩ := MinorLatticeFree.latFree_holds O N (MinorMonomialLattice.wMult fun i => μ i.rev)
  have hmono := MonotoneWeightAssembly.mono_of N k μ hμ
  obtain ⟨T, hT1, hT2⟩ := hA O E N μ hmono D q hq hs
  have hm : ∀ j, hdeg j ≤ k → MvPolynomial.monomial j 1 ∈ Submodule.span O (Set.range q) := fun j hj => by
    rw [hs]; exact MonomialsInMinorLattice.monoLat_holds O E N k _ (MonotoneWeightAssembly.wMult_ge N k μ hμ) j hj
  obtain ⟨T₀, h5, h6, h7⟩ := CompactTorusPart.t0PartS_of hW hT O E t π hπ hu N k μ hμ D q T hq hs hm hT1 hT2
  obtain ⟨ξ, R, R', h8, h9, h10, h11⟩ := hX O E N μ hmono ιc D q T hT1 (hC O E N μ D q hq hs)
  exact ⟨D, q, T, T₀, ξ, R, R', hq, hm, hT1, hT2, h5, h6, h7, h8, h9, h10, h11⟩
theorem minorRepresentation_of_free_monomial_lattice (hF : LatFree) (hM : MonoLat) (hA : ActLat) (hC : ComplexLatticeBasis) (hW : IwahoriTorusExponent) (hT : TorInt)
    (hX : XiPart) : MinRepD :=
  minorRepresentation_of_action_lattice hA hC hW hT hX

theorem minRepD_of_open (hA : ActLat) (hC : ComplexLatticeBasis) (hW : IwahoriTorusExponent) (hX : XiPart) : MinRepD :=
  minorRepresentation_of_action_lattice hA hC hW TorusIntegrality.torInt_holds hX
end MinorRepresentationAssembly
end Classicality

end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ProportionalWeightMatrices
def ccAlg (O : Type) [CommRing O] : PowerSeries O →ₐ[O] O :=
  { (PowerSeries.constantCoeff : PowerSeries O →+* O) with commutes' := fun a => PowerSeries.constantCoeff_C a }
theorem ccAlg_X (O : Type) [CommRing O] (p : ℕ) : ccAlg O PowerSeries.X = (p : O) * ((0 : ℕ) : O) := by
  rw [Nat.cast_zero, mul_zero]; exact PowerSeries.constantCoeff_X
theorem cc_dvd {O : Type} [CommRing O] {ϖ : O} {r : ℕ} {x : PowerSeries O} (h : PowerSeries.C ϖ ^ r ∣ x) :
    ϖ ^ r ∣ PowerSeries.constantCoeff x := by
  have := map_dvd (PowerSeries.constantCoeff : PowerSeries O →+* O) h
  rwa [map_pow, PowerSeries.constantCoeff_C] at this
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : LocalDataAtPrime p O E}
theorem dec_det {N : ℕ} {δ : L.G N} {y y' : L.Var N → O} {u : L.Emb → Fin N → Oˣ} (h : LocalDataAtPrime.Dec δ y y' u) (e : L.Emb) :
    ∃ k : ℤ, L.τ e (δ (L.pl e)).val.det = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k * algebraMap O E ((∏ i, u e i : Oˣ) : O) := by
  obtain ⟨b, k, hlow, hdiag, heq⟩ := h e
  have hu : ∀ z : {x : Fin N × Fin N // x.1 < x.2} → O, ((upperUnipotentMatrix z).map (algebraMap O E)).det = 1 := by
    intro z
    rw [Matrix.det_of_upperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [upperUnipotentMatrix]
    · intro i j hij
      simp only [id] at hij
      simp only [upperUnipotentMatrix, Matrix.map_apply, Matrix.of_apply, dif_neg (not_lt.2 hij.le), if_neg (ne_of_gt hij), map_zero]
  have hd := congrArg Matrix.det heq
  rw [Matrix.det_mul, Matrix.det_mul, hu, hu, mul_one, one_mul, Matrix.det_of_isLowerTriangular _ (fun i j hij => hlow i j hij)] at hd
  refine ⟨∑ i, k i, ?_⟩
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hd]
  simp only [hdiag, Finset.prod_mul_distrib, Units.coe_prod, map_prod]
  have ht := OffPlaceComponent.DecompositionUniqueness.embedding_uniformizer_ne_zero₂ (L := L) e
  have key : ∀ s : Finset (Fin N), ∏ x ∈ s, L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k x =
      L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ ∑ i ∈ s, k i := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht]
  rw [key Finset.univ]

theorem matProp (hP : T.PtsId) (hO : CoefficientRingConditions p O E ϖ) {N : ℕ} {Δ : Submonoid (L.G N)} {c c' : ℕ} {β β' η η' : L.Emb → Fin N → ℤ}
    (𝔟 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c)
    (𝔟' : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c') (h : LocalDataAtPrime.Pts β η 𝔟) (h' : LocalDataAtPrime.Pts β' η' 𝔟')
    (δ : Δ) (lam : Oˣ)
    (hl : ∀ y y' u, LocalDataAtPrime.Dec (δ : L.G N) y y' u → (∏ e, ∏ i, u e i ^ β e i : Oˣ) = lam * ∏ e, ∏ i, u e i ^ β' e i) (j m : L.MonomialExponent N) :
    PowerSeries.constantCoeff (𝔟.a δ j m) = (lam : O) * PowerSeries.constantCoeff (𝔟'.a δ j m) := by
  refine sub_eq_zero.1 (OffPlaceComponent.PointwiseInnerDivisibility.ptsC hP hO 𝔟.fin (fun m => PowerSeries.constantCoeff (𝔟.a δ j m) -
    (lam : O) * PowerSeries.constantCoeff (𝔟'.a δ j m)) (fun R => ?_) (fun y R => ?_) m)
  · refine ⟨LocalDataAtPrime.deg j + c * R + c' * R, fun m hm => ?_⟩
    by_contra hlt
    exact hm (dvd_sub (cc_dvd (𝔟.bnd δ j m R (by omega))) (Dvd.dvd.mul_left (cc_dvd (𝔟'.bnd δ j m R (by omega))) _))
  · obtain ⟨y', u, hD, H⟩ := h δ y
    obtain ⟨z', w, hD', H'⟩ := h' δ y
    have hinj : Function.Injective (algebraMap O E) := haveI := hO.frac; IsFractionRing.injective _ _
    have hu := fun e : L.Emb => OffPlaceComponent.DecompositionUniqueness.dec_uniq (δ := δ.1) (δ' := δ.1) hinj e rfl (fun _ => rfl) hD' hD
    obtain rfl : z' = y' := funext fun x => (hu x.1).1 x.2
    obtain rfl : w = u := funext fun e => (hu e).2
    refine ⟨(𝔟.fin (LocalDataAtPrime.deg j + c * R + c' * R)).toFinset, fun S hS => ?_⟩
    have hT : ∀ m, LocalDataAtPrime.deg m ≤ LocalDataAtPrime.deg j + c * R + c' * R → m ∈ S := fun m hm => hS (by simpa using hm)
    have d1 := H (ccAlg _) 0 (ccAlg_X _ p) j R S fun m hm => hT m (by omega)
    have d2 := H' (ccAlg _) 0 (ccAlg_X _ p) j R S fun m hm => hT m (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at d1 d2
    rw [hl y z' w hD, Units.val_mul] at d1
    have d3 := dvd_sub d1 (Dvd.dvd.mul_left d2 (lam : O))
    convert d3 using 1
    rw [mul_sub, mul_assoc, sub_sub_sub_cancel_right, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    show (_ - _) * _ = PowerSeries.constantCoeff (𝔟.a δ j m) * OffPlaceComponent.PlaceMonomialVanishing.mv y m -
      (lam : O) * (PowerSeries.constantCoeff (𝔟'.a δ j m) * OffPlaceComponent.PlaceMonomialVanishing.mv y m)
    ring
theorem matEq (hP : T.PtsId) (hO : CoefficientRingConditions p O E ϖ) {N : ℕ} {Δ : Submonoid (L.G N)} {c c' : ℕ} {β η η' : L.Emb → Fin N → ℤ}
    (𝔟 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c)
    (𝔟' : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c') (h : LocalDataAtPrime.Pts β η 𝔟) (h' : LocalDataAtPrime.Pts β η' 𝔟')
    (δ : Δ) (j m : L.MonomialExponent N) : PowerSeries.constantCoeff (𝔟.a δ j m) = PowerSeries.constantCoeff (𝔟'.a δ j m) := by
  simpa using matProp hP hO 𝔟 𝔟' h h' δ 1 (fun _ _ _ _ => (one_mul _).symm) j m
def UnitPt {N : ℕ} (g : L.G N) (e : L.Emb) (w : Oˣ) : Prop :=
  ∃ k : ℤ, L.τ e (g (L.pl e)).val.det = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k * algebraMap O E (w : O)
theorem UnitPt.uniq (hO : CoefficientRingConditions p O E ϖ) {N : ℕ} {g : L.G N} {e : L.Emb} {w w' : Oˣ} (h : UnitPt g e w) (h' : UnitPt g e w') : w = w' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  have hinj : Function.Injective (algebraMap O E) := haveI := hO.frac; IsFractionRing.injective _ _
  exact OffPlaceComponent.DecompositionUniqueness.pow_unit_eq hinj e (hk.symm.trans hk')
theorem UnitPt.mul {N : ℕ} {g g' : L.G N} {e : L.Emb} {w w' : Oˣ} (h : UnitPt g e w) (h' : UnitPt g' e w') :
    UnitPt (g * g') e (w * w') := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  refine ⟨k + k', ?_⟩
  rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, map_mul, hk, hk', zpow_add₀ (OffPlaceComponent.DecompositionUniqueness.embedding_uniformizer_ne_zero₂ (L := L) e), Units.val_mul, map_mul]
  ring
theorem unitPt_one {N : ℕ} (e : L.Emb) : UnitPt (1 : L.G N) e 1 := ⟨0, by simp⟩
theorem unitPt_tor {N : ℕ} (a : L.V → Fin N → ℤ) (e : L.Emb) : UnitPt (L.tor a) e 1 := by
  refine ⟨∑ i, a (L.pl e) i, ?_⟩
  have ht := OffPlaceComponent.DecompositionUniqueness.embedding_uniformizer_ne_zero₂ (L := L) e
  have key : ∀ s : Finset (Fin N), ∏ x ∈ s, L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ a (L.pl e) x =
      L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ ∑ i ∈ s, a (L.pl e) i := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht]
  rw [← key]
  simp [LocalDataAtPrime.tor, Matrix.det_diagonal, map_prod]
theorem det_mem {K : Type} [Field K] (V : ValuationSubring K) {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (h : ∀ i j, A i j ∈ V) :
    A.det ∈ V := by
  rw [Matrix.det_apply']
  refine V.toSubring.sum_mem fun s _ => V.toSubring.mul_mem (intCast_mem V.toSubring _) (V.toSubring.prod_mem fun i _ => h _ _)
theorem unit_det (hO : CoefficientRingConditions p O E ϖ) {N : ℕ} (g : L.G N) (h : ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v) (e : L.Emb) :
    ∃ w : Oˣ, algebraMap O E (w : O) = L.τ e (g (L.pl e)).val.det := by
  have hinj : Function.Injective (algebraMap O E) := haveI := hO.frac; IsFractionRing.injective _ _
  obtain ⟨x, hx⟩ := L.τint e _ (det_mem _ _ fun i j => (h (L.pl e) i j).1)
  obtain ⟨x', hx'⟩ := L.τint e _ (det_mem _ _ fun i j => (h (L.pl e) i j).2)
  have : x * x' = 1 := hinj (by rw [map_mul, hx, hx', ← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp)
  exact ⟨⟨x, x', this, by rw [mul_comm, this]⟩, hx⟩
theorem matRel (hP : T.PtsId) (hI : T.LocalIwahoriFactorisation) (hO : CoefficientRingConditions p O E ϖ) {N : ℕ} {Γ σ : Type} [Group Γ] (P : HeckeMonoidDatum Γ (L.G N) σ) {c c' : ℕ}
    {β η η' : L.Emb → Fin N → ℤ} {sh : L.Emb → ℤ} (χ : L.G N →* Oˣ)
    {𝔟 : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c}
    {𝔟' : MonoidActionMatrices (PowerSeries O) P.Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c'}
    (hK : P.K = L.SemilocalIwahoriSubgroup N) (ht : ∀ b, (P.t b : L.G N) ∈ L.Tp N)
    (hχ : ∀ k ∈ L.SemilocalIwahoriSubgroup N, algebraMap O E (χ k) = ∏ e, L.τ e (k (L.pl e)).val.det ^ sh e) (h1 : LocalDataAtPrime.Pts β η 𝔟)
    (h2 : LocalDataAtPrime.Pts (fun e i => β e i - sh e) η' 𝔟') :
    ∃ ρ : P.Δ →* Oˣ, (∀ δ j l, PowerSeries.constantCoeff (𝔟.a δ j l) = (ρ δ : O) * PowerSeries.constantCoeff (𝔟'.a δ j l)) ∧
      (∀ δ : P.Δ, (δ : L.G N) ∈ P.K → ρ δ = χ δ) ∧ ∀ b, ρ (P.t b) = 1 := by
  have hinj : Function.Injective (algebraMap O E) := haveI := hO.frac; IsFractionRing.injective _ _
  have hex : ∀ (δ : P.Δ) (e : L.Emb), ∃ w, UnitPt (δ : L.G N) e w := fun δ e => by
    obtain ⟨y', u, hD, -⟩ := h1 δ 0
    exact ⟨_, dec_det hD e⟩
  choose W hW using hex
  have W1 : ∀ e, W 1 e = 1 := fun e => (hW 1 e).uniq hO (unitPt_one e)
  have Wm : ∀ δ δ' e, W (δ * δ') e = W δ e * W δ' e := fun δ δ' e => (hW (δ * δ') e).uniq hO ((hW δ e).mul (hW δ' e))
  let ρ : P.Δ →* Oˣ :=
    { toFun := fun δ => ∏ e, W δ e ^ sh e
      map_one' := by simp [W1]
      map_mul' := fun δ δ' => by simp [Wm, mul_zpow, Finset.prod_mul_distrib] }
  have hρ : ∀ δ, ρ δ = ∏ e, W δ e ^ sh e := fun _ => rfl
  obtain ⟨hIw, hTp, -⟩ := hI p O E ϖ L hO N
  refine ⟨ρ, fun δ j l => matProp hP hO 𝔟 𝔟' h1 h2 δ (ρ δ) (fun y y' u hD => ?_) j l, fun δ hδ => ?_, fun b => ?_⟩
  · rw [hρ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [(hW δ e).uniq hO (dec_det hD e), ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add]
    congr 1
    ring
  · rw [hK] at hδ
    refine Units.ext (hinj ?_)
    rw [hχ _ hδ, hρ, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    obtain ⟨w, hw⟩ := unit_det hO (δ : L.G N) (fun v i j => ⟨((hIw _).1 hδ v i j).1, ((hIw _).1 hδ v i j).2.1⟩) e
    rw [(hW δ e).uniq hO (w' := w) ⟨0, by rw [zpow_zero, one_mul, hw]⟩, ← hw]
    exact congrArg Units.val (map_zpow (Units.map (algebraMap O E : O →* E)) w (sh e)) |>.trans (by simp)
  · obtain ⟨a, -, ha⟩ := (hTp _).1 (ht b)
    rw [hρ]
    refine Finset.prod_eq_one fun e _ => ?_
    rw [(hW (P.t b) e).uniq hO (ha ▸ unitPt_tor a e), one_zpow]
end ProportionalWeightMatrices
end Classicality
end
end
section

open Matrix MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MinorCombinationMap
open ChangeOfWeight.MinorMonomialLattice
open ChangeOfWeight.MinorMonomialLattice

variable {N : ℕ}

theorem minorMonomial_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin N → ℕ)
    (c : Mono a) (M : Matrix (Fin N) (Fin N) R) :
    minorMonomial a c (M.map f) = f (minorMonomial a c M) := by
  simp only [minorMonomial, lastColumnsMinor, map_prod, RingHom.map_det]
  rfl

theorem unitriangular_map₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (y : {x : Fin N × Fin N // x.1 < x.2} → R) :
    (upperUnipotentMatrix y).map f = upperUnipotentMatrix (fun x => f (y x)) := by
  ext i j
  simp only [upperUnipotentMatrix, map_apply, of_apply]
  split_ifs <;> simp

theorem uni_eq {R : Type} [CommRing R] {n : Matrix (Fin N) (Fin N) R} (hn : ChangeOfWeight.IwahoriLUDecomposition.IsUni n) :
    n = upperUnipotentMatrix (fun x => n x.1.1 x.1.2) := by
  ext i j
  simp only [upperUnipotentMatrix, of_apply]
  split_ifs with h1 h2
  · rfl
  · subst h2; exact hn.2 i
  · exact hn.1 (show id j < id i from lt_of_le_of_ne (not_lt.1 h1) (fun h => h2 h.symm))

theorem linInd_map {O E : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E]
    [IsFractionRing O E] {σ : Type} {D : ℕ} {q : Fin D → MvPolynomial σ O}
    (hq : LinearIndependent O q) :
    LinearIndependent E (fun c => (q c).map (algebraMap O E)) := by
  have h1 : LinearIndependent O (fun c => (q c).map (algebraMap O E)) := by
    have := hq.map' (MvPolynomial.mapAlgHom (σ := σ) (Algebra.ofId O E)).toLinearMap
      (LinearMap.ker_eq_bot.2 (MvPolynomial.map_injective _ (IsFractionRing.injective O E)))
    exact this
  exact (LinearIndependent.iff_fractionRing O E).1 h1



def minorCombination {E S : Type*} [Field E] [CommRing S] (φ : E →+* S) (a : Fin N → ℕ) (α : Mono a → E)
    (x : Matrix (Fin N) (Fin N) S) : S := ∑ c, φ (α c) * minorMonomial a c x

theorem minorCombination_map {E R S : Type*} [Field E] [CommRing R] [CommRing S] (φ : E →+* R)
    (f : R →+* S) (a : Fin N → ℕ) (α : Mono a → E) (x : Matrix (Fin N) (Fin N) R) :
    minorCombination (f.comp φ) a α (x.map f) = f (minorCombination φ a α x) := by
  simp only [minorCombination, minorMonomial_map, map_sum, map_mul, RingHom.comp_apply]

theorem minorCombination_mul_lowerTriangular {E S : Type*} [Field E] [CommRing S] (φ : E →+* S) (a : Fin N → ℕ)
    (α : Mono a → E) (x : Matrix (Fin N) (Fin N) S) {b : Matrix (Fin N) (Fin N) S}
    (hb : b.IsLowerTriangular) : minorCombination φ a α (x * b) = minorMonomialLowerChar a b * minorCombination φ a α x := by
  simp only [minorCombination, minorMonomial_mul_lowerTriangular a _ x hb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

def VanishesOnGenericUnitriangular {E : Type} [Field E] (a : Fin N → ℕ) (α : Mono a → E) : Prop :=
  minorCombination (C : E →+* MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E) a α
    (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E)) = 0

theorem minorCombination_unitriangular_eq_zero {E S : Type} [Field E] [CommRing S] (φ : E →+* S) (a : Fin N → ℕ)
    (α : Mono a → E) (hα : VanishesOnGenericUnitriangular a α) {n : Matrix (Fin N) (Fin N) S} (hn : ChangeOfWeight.IwahoriLUDecomposition.IsUni n) :
    minorCombination φ a α n = 0 := by
  set y : {x : Fin N × Fin N // x.1 < x.2} → S := fun x => n x.1.1 x.1.2
  have e1 : n = (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E)).map
      (eval₂Hom φ y) := by
    rw [unitriangular_map₂]
    simp only [eval₂Hom_X']
    exact uni_eq hn
  have e2 : φ = (eval₂Hom φ y).comp C := RingHom.ext fun e => (eval₂Hom_C φ y e).symm
  have e3 := minorCombination_map C (eval₂Hom φ y) a α
    (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E))
  rw [← e2] at e3
  rw [e1, e3, hα, map_zero]



def genericMatrix (E : Type) [Field E] : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) E) :=
  Matrix.of fun i j => X (i, j)

def genericAntiTranspose (E : Type) [Field E] : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) E) :=
  Matrix.of fun i j => X (j.rev, i.rev)

theorem leadingPrincipalMinor_genericMatrix (E : Type) [Field E] (k : ℕ) (hk : k ≤ N) :
    ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor (genericMatrix (N := N) E) k hk ≠ 0 := by
  intro h
  have e1 : (genericMatrix (N := N) E).map
      (eval₂Hom (RingHom.id E) fun p : Fin N × Fin N => if p.1 = p.2 then (1 : E) else 0) = 1 := by
    ext i j; simp [genericMatrix, Matrix.one_apply]
  have e2 := ChangeOfWeight.LowerUpperIntegrality.leadingPrincipalMinor_map
    (eval₂Hom (RingHom.id E) fun p : Fin N × Fin N => if p.1 = p.2 then (1 : E) else 0) (genericMatrix E) k hk
  rw [e1, h, map_zero] at e2
  rw [ChangeOfWeight.IwahoriLUDecomposition.leadingPrincipalMinor, ChangeOfWeight.IwahoriLUDecomposition.lead, submatrix_one _ (Fin.castLE_injective hk), det_one] at e2
  exact one_ne_zero e2

theorem minorCombination_genericAntiTranspose {E : Type} [Field E] (a : Fin N → ℕ) (α : Mono a → E) (hα : VanishesOnGenericUnitriangular a α) :
    minorCombination (C : E →+* MvPolynomial (Fin N × Fin N) E) a α (genericAntiTranspose E) = 0 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin N × Fin N) E)
      (FractionRing (MvPolynomial (Fin N × Fin N) E))) := IsFractionRing.injective _ _
  have hD : ChangeOfWeight.IwahoriLUDecomposition.LeadingMinorsNeZero ((genericMatrix (N := N) E).map (algebraMap (MvPolynomial (Fin N × Fin N) E)
      (FractionRing (MvPolynomial (Fin N × Fin N) E)))) := fun k hk => by
    rw [ChangeOfWeight.LowerUpperIntegrality.leadingPrincipalMinor_map]; exact (map_ne_zero_iff _ hinj).2 (leadingPrincipalMinor_genericMatrix E k hk)
  obtain ⟨L, U, hL, hL0, hU, he⟩ := ChangeOfWeight.IwahoriLUDecomposition.exists_LU hD
  have e1 : (genericAntiTranspose (N := N) E).map (algebraMap (MvPolynomial (Fin N × Fin N) E)
      (FractionRing (MvPolynomial (Fin N × Fin N) E))) =
      (Uᵀ.submatrix Fin.revPerm Fin.revPerm) * (Lᵀ.submatrix Fin.revPerm Fin.revPerm) := by
    rw [submatrix_mul_equiv, ← transpose_mul, ← he]
    ext i j; simp [genericAntiTranspose, genericMatrix]
  have hn : ChangeOfWeight.IwahoriLUDecomposition.IsUni (Uᵀ.submatrix Fin.revPerm Fin.revPerm) := by
    refine ⟨fun i j h => ?_, fun i => ?_⟩
    · simp only [submatrix_apply, transpose_apply, Fin.revPerm_apply]
      exact hU.1 (show id (Fin.rev i) < id (Fin.rev j) from Fin.rev_lt_rev.2 h)
    · simp only [submatrix_apply, transpose_apply, Fin.revPerm_apply]; exact hU.2 _
  have hb : (Lᵀ.submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular := by
    intro i j h
    have hij : i < j := OrderDual.toDual_lt_toDual.1 h
    simp only [submatrix_apply, transpose_apply, Fin.revPerm_apply]
    exact hL (OrderDual.toDual_lt_toDual.2 (Fin.rev_lt_rev.2 hij))
  have e2 := minorCombination_map C (algebraMap (MvPolynomial (Fin N × Fin N) E)
      (FractionRing (MvPolynomial (Fin N × Fin N) E))) a α (genericAntiTranspose E)
  rw [e1, minorCombination_mul_lowerTriangular _ _ _ _ hb, minorCombination_unitriangular_eq_zero _ a α hα hn, mul_zero] at e2
  exact hinj (e2.symm.trans (map_zero _).symm)

theorem minorCombination_eq_zero {E S : Type} [Field E] [CommRing S] (φ : E →+* S) (a : Fin N → ℕ)
    (α : Mono a → E) (hα : VanishesOnGenericUnitriangular a α) (x : Matrix (Fin N) (Fin N) S) : minorCombination φ a α x = 0 := by
  have e1 : (genericAntiTranspose (N := N) E).map (eval₂Hom φ fun p : Fin N × Fin N => x p.2.rev p.1.rev) = x := by
    ext i j; simp [genericAntiTranspose]
  have e2 : φ = (eval₂Hom φ fun p : Fin N × Fin N => x p.2.rev p.1.rev).comp C :=
    RingHom.ext fun e => (eval₂Hom_C φ _ e).symm
  have e3 := minorCombination_map C (eval₂Hom φ fun p : Fin N × Fin N => x p.2.rev p.1.rev) a α (genericAntiTranspose E)
  rw [← e2, e1, minorCombination_genericAntiTranspose a α hα, map_zero] at e3
  exact e3

end MinorCombinationMap
end Classicality
end
end
section

open Matrix MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MinorProductMatrix
open ChangeOfWeight.MinorMonomialLattice MinorCombinationMap

variable {N D : ℕ} {O E : Type} [CommRing O] [Field E] [Algebra O E]

def genericMinorProduct (E : Type) [Field E] (a : Fin N → ℕ) (c : Mono a) :
    MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E :=
  minorMonomial a c (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E))

def matrixOfMinorProducts (a : Fin N → ℕ) (g : Matrix (Fin N) (Fin N) E) : Matrix (Mono a) (Mono a) E :=
  Matrix.of fun c c' => ∏ k : Fin N, ∏ r : Fin (a k), sortedMinor₂ (c k r) (c' k r) g

def qMat (E : Type) [Field E] [Algebra O E] (a : Fin N → ℕ) (Q : Fin D → Mono a → O) :
    Matrix (Fin D) (Mono a) E := Matrix.of fun e c => algebraMap O E (Q e c)

def pMat (E : Type) [Field E] [Algebra O E] (a : Fin N → ℕ) (P : Mono a → Fin D → O) :
    Matrix (Mono a) (Fin D) E := Matrix.of fun c e => algebraMap O E (P c e)

def tAct (a : Fin N → ℕ) (Q : Fin D → Mono a → O) (P : Mono a → Fin D → O)
    (g : Matrix (Fin N) (Fin N) E) : Matrix (Fin D) (Fin D) E :=
  Matrix.of fun e e' => ∑ c', (∑ c, qMat E a Q e c * matrixOfMinorProducts a g c c') * pMat E a P c' e'

theorem minor_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k : ℕ} (t u : CardSubset N k)
    (g : Matrix (Fin N) (Fin N) R) : sortedMinor₂ t u (g.map f) = f (sortedMinor₂ t u g) := by
  rw [sortedMinor₂, sortedMinor₂, RingHom.map_det]; rfl

theorem minorCombination_mul_left {S : Type} [CommRing S] (φ : E →+* S) (a : Fin N → ℕ) (α : Mono a → E)
    (g : Matrix (Fin N) (Fin N) E) (x : Matrix (Fin N) (Fin N) S) :
    minorCombination φ a α (g.map φ * x) = minorCombination φ a (fun c' => ∑ c, α c * matrixOfMinorProducts a g c c') x := by
  simp only [minorCombination, minorMonomial_mul_cauchyBinet, minor_map_ringHom, matrixOfMinorProducts, of_apply, Finset.mul_sum, map_sum, map_mul,
    map_prod, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by ring

theorem minorCombination_sum_mul {ι : Type} [Fintype ι] {S : Type} [CommRing S] (φ : E →+* S) (a : Fin N → ℕ)
    (β : ι → E) (R : ι → Mono a → E) (x : Matrix (Fin N) (Fin N) S) :
    minorCombination φ a (fun c' => ∑ i, β i * R i c') x = ∑ i, φ (β i) * minorCombination φ a (R i) x := by
  simp only [minorCombination, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

theorem minorCombination_sub {S : Type} [CommRing S] (φ : E →+* S) (a : Fin N → ℕ) (α β : Mono a → E)
    (x : Matrix (Fin N) (Fin N) S) :
    minorCombination φ a (fun c => α c - β c) x = minorCombination φ a α x - minorCombination φ a β x := by
  simp only [minorCombination, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem minorCombination_single {S : Type} [CommRing S] (φ : E →+* S) (a : Fin N → ℕ) (c : Mono a)
    (x : Matrix (Fin N) (Fin N) S) :
    minorCombination φ a (fun c' => if c' = c then 1 else 0) x = minorMonomial a c x := by
  simp [minorCombination]

theorem pMin_map (a : Fin N → ℕ) (c : Mono a) :
    (MinorLattice.pMin O a c).map (algebraMap O E) = genericMinorProduct E a c := by
  rw [MinorLattice.pMin, genericMinorProduct, ← minorMonomial_map, unitriangular_map₂]
  simp only [map_X]


variable   {q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O} {a : Fin N → ℕ}
  {Q : Fin D → Mono a → O} {P : Mono a → Fin D → O}

theorem minorCombination_qMat_generic (hQ : ∀ e, ∑ c, Q e c • MinorLattice.pMin O a c = q e) (e : Fin D) :
    minorCombination C a (fun c => qMat E a Q e c)
      (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E)) =
      (q e).map (algebraMap O E) := by
  rw [← hQ e]
  simp only [minorCombination, qMat, of_apply, map_sum, smul_eq_C_mul, map_mul, map_C, pMin_map, genericMinorProduct]

theorem minorMonomial_generic_eq_sum_pMat (hP : ∀ c, ∑ e, P c e • q e = MinorLattice.pMin O a c) (c : Mono a) :
    minorMonomial a c (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E)) =
      ∑ e, C (pMat E a P c e) * (q e).map (algebraMap O E) := by
  rw [show minorMonomial a c (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E)) =
    genericMinorProduct E a c from rfl, ← pMin_map (O := O) (E := E), ← hP c]
  simp only [pMat, of_apply, map_sum, smul_eq_C_mul, map_mul, map_C]

theorem minorCombination_pMat_mul_qMat (hQ : ∀ e, ∑ c, Q e c • MinorLattice.pMin O a c = q e)
    (hP : ∀ c, ∑ e, P c e • q e = MinorLattice.pMin O a c) {S : Type} [CommRing S] (φ : E →+* S)
    (c : Mono a) (x : Matrix (Fin N) (Fin N) S) :
    minorCombination φ a (fun c'' => ∑ e, pMat E a P c e * qMat E a Q e c'') x = minorMonomial a c x := by
  have hz : VanishesOnGenericUnitriangular a (fun c'' => (∑ e, pMat E a P c e * qMat E a Q e c'') - if c'' = c then 1 else 0) := by
    unfold VanishesOnGenericUnitriangular
    rw [minorCombination_sub, minorCombination_single, minorCombination_sum_mul C a (fun e => pMat E a P c e) (fun e c'' => qMat E a Q e c'')]
    simp only [minorCombination_qMat_generic hQ, minorMonomial_generic_eq_sum_pMat hP, sub_self]
  have h := minorCombination_eq_zero φ a _ hz x
  rw [minorCombination_sub, minorCombination_single, sub_eq_zero] at h
  exact h

theorem act_G (hQ : ∀ e, ∑ c, Q e c • MinorLattice.pMin O a c = q e)
    (hP : ∀ c, ∑ e, P c e • q e = MinorLattice.pMin O a c) {S : Type} [CommRing S] (φ : E →+* S)
    (g : Matrix (Fin N) (Fin N) E) (x : Matrix (Fin N) (Fin N) S) (e : Fin D) :
    minorCombination φ a (fun c => qMat E a Q e c) (g.map φ * x) =
      ∑ e', φ (tAct a Q P g e e') * minorCombination φ a (fun c => qMat E a Q e' c) x := by
  rw [minorCombination_mul_left, ← minorCombination_sum_mul φ a (fun e' => tAct a Q P g e e') (fun e' c => qMat E a Q e' c)]
  have key : (fun c'' => ∑ e', tAct a Q P g e e' * qMat E a Q e' c'') =
      fun c'' => ∑ c', (∑ c, qMat E a Q e c * matrixOfMinorProducts a g c c') *
        (∑ e', pMat E a P c' e' * qMat E a Q e' c'') := by
    funext c''
    simp only [tAct, of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun e' _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [key, minorCombination_sum_mul φ a (fun c' => ∑ c, qMat E a Q e c * matrixOfMinorProducts a g c c')
    (fun c' c'' => ∑ e', pMat E a P c' e' * qMat E a Q e' c'')]
  simp only [minorCombination_pMat_mul_qMat hQ hP]
  rfl

end MinorProductMatrix
end Classicality
end
end
section

open Matrix MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TwistedActionDeterminant
open ChangeOfWeight.MinorMonomialLattice MinorCombinationMap MinorProductMatrix

variable {N D : ℕ} {O E : Type} [CommRing O] [Field E] [Algebra O E]
  {q : Fin D → MvPolynomial {x : Fin N × Fin N // x.1 < x.2} O} {a : Fin N → ℕ}
  {Q : Fin D → Mono a → O} {P : Mono a → Fin D → O}

theorem coef_eq [IsDomain O] [IsFractionRing O E] (hq : LinearIndependent O q)
    {A B : Matrix (Fin D) (Fin D) E}
    (h : ∀ e, ∑ e', C (A e e') * (q e').map (algebraMap O E) =
      ∑ e', C (B e e') * (q e').map (algebraMap O E)) : A = B := by
  have hE := linInd_map (E := E) hq
  ext e e'
  have h2 : ∑ i, (A e i - B e i) • (q i).map (algebraMap O E) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, smul_eq_C_mul, h e, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hE _ h2 e')

theorem tAct_mul [IsDomain O] [IsFractionRing O E] (hq : LinearIndependent O q)
    (hQ : ∀ e, ∑ c, Q e c • MinorLattice.pMin O a c = q e)
    (hP : ∀ c, ∑ e, P c e • q e = MinorLattice.pMin O a c) (g h : Matrix (Fin N) (Fin N) E) :
    tAct a Q P (g * h) = tAct a Q P g * tAct a Q P h := by
  apply coef_eq hq
  intro e
  have h1 := act_G hQ hP C (g * h)
    (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E)) e
  rw [Matrix.map_mul, Matrix.mul_assoc, act_G hQ hP C g] at h1
  simp only [act_G hQ hP C h, minorCombination_qMat_generic hQ] at h1
  rw [← h1]
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem tAct_one [IsDomain O] [IsFractionRing O E] (hq : LinearIndependent O q)
    (hQ : ∀ e, ∑ c, Q e c • MinorLattice.pMin O a c = q e)
    (hP : ∀ c, ∑ e, P c e • q e = MinorLattice.pMin O a c) :
    tAct a Q P (1 : Matrix (Fin N) (Fin N) E) = 1 := by
  apply coef_eq hq
  intro e
  have h1 := act_G hQ hP C (1 : Matrix (Fin N) (Fin N) E)
    (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E)) e
  rw [Matrix.map_one _ (map_zero C) (map_one C), Matrix.one_mul] at h1
  simp only [minorCombination_qMat_generic hQ] at h1
  rw [← h1]
  simp [Matrix.one_apply]

theorem minorCombination_qMat_eq_eval (hQ : ∀ e, ∑ c, Q e c • MinorLattice.pMin O a c = q e) (e : Fin D)
    (z : {x : Fin N × Fin N // x.1 < x.2} → E) :
    minorCombination (RingHom.id E) a (fun c => qMat E a Q e c) (upperUnipotentMatrix z) =
      MvPolynomial.eval z ((q e).map (algebraMap O E)) := by
  rw [← minorCombination_qMat_generic hQ e]
  have h2 := minorCombination_map C (MvPolynomial.eval z) a (fun c => qMat E a Q e c)
    (upperUnipotentMatrix fun x => (X x : MvPolynomial {x : Fin N × Fin N // x.1 < x.2} E))
  have e2 : (MvPolynomial.eval z).comp C = RingHom.id E := RingHom.ext fun r => eval_C r
  rw [e2, unitriangular_map₂] at h2
  simp only [eval_X] at h2
  exact h2

theorem act_low (hQ : ∀ e, ∑ c, Q e c • MinorLattice.pMin O a c = q e)
    (hP : ∀ c, ∑ e, P c e • q e = MinorLattice.pMin O a c) (g : Matrix (Fin N) (Fin N) E)
    (y y' : {x : Fin N × Fin N // x.1 < x.2} → E) (b : Matrix (Fin N) (Fin N) E)
    (hlow : ∀ i j, i < j → b i j = 0) (he : g * upperUnipotentMatrix y = upperUnipotentMatrix y' * b) (c : Fin D) :
    minorMonomialLowerChar a b * MvPolynomial.eval y' ((q c).map (algebraMap O E)) =
      ∑ c', tAct a Q P g c c' * MvPolynomial.eval y ((q c').map (algebraMap O E)) := by
  have hb : b.IsLowerTriangular := fun i j h => hlow i j (OrderDual.toDual_lt_toDual.1 h)
  have h1 := act_G hQ hP (RingHom.id E) g (upperUnipotentMatrix y) c
  have hg : g.map (RingHom.id E) = g := by ext; simp
  rw [hg, he, minorCombination_mul_lowerTriangular _ _ _ _ hb] at h1
  simp only [minorCombination_qMat_eq_eval hQ, RingHom.id_apply] at h1
  exact h1



theorem isUnitriangular_of_field_entries (y : {x : Fin N × Fin N // x.1 < x.2} → E) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (upperUnipotentMatrix y) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · have h' : j < i := h
    simp only [upperUnipotentMatrix, of_apply, dif_neg (not_lt.2 h'.le), if_neg (ne_of_gt h')]
  · simp [upperUnipotentMatrix]

theorem tAct_int {a : Fin N → ℕ} (Q : Fin D → Mono a → O) (P : Mono a → Fin D → O)
    (g0 : Matrix (Fin N) (Fin N) O) (e e' : Fin D) :
    tAct a Q P (g0.map (algebraMap O E)) e e' ∈ (algebraMap O E).range := by
  simp only [tAct, of_apply, matrixOfMinorProducts, qMat, pMat, minor_map_ringHom]
  exact Subring.sum_mem _ fun c' _ => Subring.mul_mem _ (Subring.sum_mem _ fun c _ =>
    Subring.mul_mem _ ⟨_, rfl⟩ (Subring.prod_mem _ fun k _ => Subring.prod_mem _ fun r _ =>
      ⟨_, rfl⟩)) ⟨_, rfl⟩

theorem det_ne (g : GL (Fin N) E) : g.val.det ≠ 0 := fun h0 => by
  have h1 : (g.val * g⁻¹.val).det = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  rw [det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

theorem det_zpow_int (g : GL (Fin N) E) (g0 g1 : Matrix (Fin N) (Fin N) O)
    (h0 : g.val = g0.map (algebraMap O E)) (h1 : g⁻¹.val = g1.map (algebraMap O E)) (d : ℤ) :
    g.val.det ^ d ∈ (algebraMap O E).range := by
  have ed0 : g.val.det = algebraMap O E g0.det := by rw [h0, RingHom.map_det]; rfl
  have ed1 : g⁻¹.val.det = algebraMap O E g1.det := by rw [h1, RingHom.map_det]; rfl
  have hm : g.val.det * g⁻¹.val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  have hinv : (g.val.det)⁻¹ = algebraMap O E g1.det := by
    rw [← ed1]; exact inv_eq_of_mul_eq_one_right hm
  rcases d with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, ed0, ← map_pow]; exact ⟨_, rfl⟩
  · rw [zpow_negSucc, ← inv_pow, hinv, ← map_pow]; exact ⟨_, rfl⟩

end TwistedActionDeterminant

open ChangeOfWeight.MinorMonomialLattice MinorCombinationMap MinorProductMatrix TwistedActionDeterminant in
theorem actLat_holds : MinorLattice.ActLat := by
  intro O E _ _ _ _ _ _ N μ hμ D q hq hspan
  have hP0 : ∀ c, ∃ f : Fin D → O, ∑ i, f i • q i = MinorLattice.pMin O (wMult fun i => μ i.rev) c :=
    fun c => (Submodule.mem_span_range_iff_exists_fun O).1
      (by rw [hspan]; exact Submodule.subset_span ⟨c, rfl⟩)
  have hQ0 : ∀ e, ∃ f : Mono (wMult fun i => μ i.rev) → O,
      ∑ c, f c • MinorLattice.pMin O (wMult fun i => μ i.rev) c = q e :=
    fun e => (Submodule.mem_span_range_iff_exists_fun O).1
      (by rw [← hspan]; exact Submodule.subset_span ⟨e, rfl⟩)
  choose P hP using hP0
  choose Q hQ using hQ0
  have hmul := tAct_mul (E := E) hq hQ hP
  have hone := tAct_one (E := E) hq hQ hP
  refine ⟨{ toFun := fun g => (g.val.det ^ wDet (fun i => μ i.rev)) •
              tAct (wMult fun i => μ i.rev) Q P g.val
            map_one' := by simp [hone]
            map_mul' := fun g h => by
              simp only [Units.val_mul, det_mul, mul_zpow, hmul, smul_mul_smul_comm] }, ?_, ?_⟩
  · intro g y y' b hlow he c
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul]
    have hb : b.IsLowerTriangular := fun i j h => hlow i j (OrderDual.toDual_lt_toDual.1 h)
    have hdet : g.val.det = ∏ i, b i i := by
      have := congrArg Matrix.det he
      rwa [det_mul, det_mul, ChangeOfWeight.LowerUpperIntegrality.det_uni (isUnitriangular_of_field_entries y), ChangeOfWeight.LowerUpperIntegrality.det_uni (isUnitriangular_of_field_entries y'),
        mul_one, one_mul, det_of_isLowerTriangular b hb] at this
    have hne : ∏ i, b i i ≠ 0 := by rw [← hdet]; exact det_ne g
    have h0 : ∀ i, b i i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ i)
    have hanti : Antitone (fun i : Fin N => μ i.rev) := fun i j hij => hμ (Fin.rev_le_rev.2 hij)
    have hw := lowerBorelChar_weight _ hanti b h0
    simp only [lowerBorelChar, Fin.rev_rev] at hw
    rw [← hw, ← hdet, mul_comm (minorMonomialLowerChar _ b), mul_assoc, act_low hQ hP g.val y y' b hlow he c,
      Finset.mul_sum]
    simp only [mul_assoc]
  · intro g hg i j
    choose g0 hg0 using fun i j => (hg i j).1
    choose g1 hg1 using fun i j => (hg i j).2
    have hG0 : g.val = (Matrix.of g0).map (algebraMap O E) := by ext; simp [hg0]
    have hG1 : g⁻¹.val = (Matrix.of g1).map (algebraMap O E) := by ext; simp [hg1]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul]
    exact Subring.mul_mem _ (det_zpow_int g _ _ hG0 hG1 _)
      (by rw [hG0]; exact tAct_int Q P _ i j)

end Classicality

end
end
