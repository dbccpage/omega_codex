import Gln.Results.Clauses.AbelianVarieties.Modularity.Statement

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial Complex
open NumberField hiding Place
open scoped Classical

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.AbelianModularity ReciprocityAllWeights.LocalGlobalCompatibility
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Constituent GaloisGroup Place)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open ReciprocityAllWeights.FrobeniusSemisimplicity₂ (IsWeilDeligne)

variable {k : Fld} [NumberField k] {n : ℕ}

section
variable {ℓ : ℕ} [Fact ℓ.Prime] (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) (v : Place k)

def HasEulerFactor (Q : (PadicAlgCl ℓ)[X]) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(Qb/k), (∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
    ∃ keeps : ∀ y ∈ FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(Qb/k)), (R g⁻¹).val.mulVecLin y ∈ FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(Qb/k)),
      ∀ T, Q.eval T = LinearMap.det (1 - T • (R g⁻¹).val.mulVecLin.restrict keeps)

def GoodIff (p : Prop) : Prop :=
  ((ℓ : 𝓞 k) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → (p ↔ ∀ g ∈ 𝔓.inertia Gal(Qb/k), R g = 1)) ∧
    ∀ e, IsOver v e → (p ↔ IsCrystalline R e)

def SemistableIff (p : Prop) : Prop :=
  ((ℓ : 𝓞 k) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → (p ↔ ∀ g ∈ 𝔓.inertia Gal(Qb/k), IsNilpotent ((R g).val - 1))) ∧
    ∀ e, IsOver v e → (p ↔ IsSemistable R e)
end

def IsRec (π : CF k) (v : Place k) (U : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ n) : Prop := U.IsFrobeniusSemisimple ∧ U.par = π.f.par (WeilDeligneTheory.ptV k v)

def FormExponent (π : CF k) (v : Place k) (a : ℕ) : Prop :=
  (∃ U, IsRec (n := π.rk) π v U) ∧ ∀ U, IsRec (n := π.rk) π v U → IsArtinExponent U a

def ForParts (P : Pair k ℂ) (C : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), (P.E →+* PadicAlgCl ℓ) → (Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) → Prop) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (lam : P.E →+* PadicAlgCl ℓ) (c n d) (t : Rep k ℓ n), Constituent P.A (fun e => lam (P.toImageField e)) d t → C ℓ n lam (cohomology c t.toMonoidHom)

def ForTate (A : AbelianVariety k) (C : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), (Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) → Prop) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c n) (ρ : GaloisGroup k →* GL (Fin n) (PadicAlgCl ℓ)), IsTate A ρ → C ℓ n (cohomology c ρ)

def VarietyExponent (A : AbelianVariety k) (v : Place k) (a : ℕ) : Prop := ForTate A fun ℓ _ _ H => (∃ V, IsWeilDeligne H v V) ∧
  ∀ V, IsWeilDeligne H v V → ∀ σ : PadicAlgCl ℓ ≃+* ℂ, IsArtinExponent (x := WeilDeligneTheory.ptV k v) (V.map σ.toRingHom) a

def IsEulerProduct (A : AbelianVariety k) (Q : Place k → ℤ[X]) : Prop :=
  ∀ v : Place k, ForTate A fun ℓ _ _ H => (ℓ : 𝓞 k) ∉ v.asIdeal → HasEulerFactor H v ((Q v).map (Int.castRingHom _))

section
variable (P : Pair k ℂ) (π : CF k) (v : Place k)

structure EulerFactorsAt : Prop where
  euler : ∃ Rv : P.E[X], (∀ i, IsIntegral ℤ (Rv.coeff i)) ∧ (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s = Rv.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
    ForParts P fun ℓ _ _ lam R => (ℓ : 𝓞 k) ∉ v.asIdeal → HasEulerFactor R v (Rv.map lam)
  parts : ForParts P fun _ _ _ _ R => GoodIff R v (π.f.loc v).Sph
  tate : ForTate P.A fun _ _ _ H => GoodIff H v (π.f.loc v).Sph
  hecke : (π.f.loc v).Sph → ∃ Q : P.E[X], (∀ i, IsIntegral ℤ (Q.coeff i)) ∧ Q.map P.E.subtype = MainClauses.AbelianCuspForms.polynomial (satI {π}) 1 v ∧
    ForParts P fun ℓ _ _ lam R => (ℓ : 𝓞 k) ∉ v.asIdeal → Projector.HasPolynomial R v (Q.map lam)

structure LocalGlobalCompatibilityAt : Prop where
  weilDeligne : ForParts P fun ℓ _ n lam R => (∃ V, IsWeilDeligne R v V) ∧ (∃ U, IsRec (n := n) (motivic π) v U) ∧
    ∀ ι : ℂ ≃+* PadicAlgCl ℓ, (∀ a, lam a = ι a) → ∀ V U, IsWeilDeligne R v V → IsRec (motivic π) v U → V.Iso (U.map ι.toRingHom)
  parts : ForParts P fun _ _ _ _ R => SemistableIff R v (IwahoriSpherical π.f v)
  tate : ForTate P.A fun _ _ _ H => SemistableIff H v (IwahoriSpherical π.f v)
  conductor (d) : P.Index d → ∃ a, FormExponent π v a ∧ VarietyExponent P.A v (d * Module.finrank ℚ P.E * a)
  conjugates (s : ℂ ≃+* ℂ) (π₁) : Belongs (conjugate P (s.toRingHom.comp P.E.subtype)) π₁ →
    π₁.rk = π.rk ∧ ∀ U, IsRec (n := π.rk) (motivic π) v U → IsRec (motivic π₁) v (U.map s.toRingHom)

def Weights : Prop := ForParts P fun ℓ _ n lam R => n = π.rk ∧ (∀ c : Qb ≃ₐ[k] AlgebraicClosure k, FontaineMazurTheory.IsDeRham (R.comp c.autCongr.symm.toMonoidHom)) ∧
  ∀ ι : ℂ ≃+* PadicAlgCl ℓ, (∀ a, lam a = ι a) → ∀ (τ : k →+* ℂ) (e : Qb →+* PadicAlgCl ℓ), (∀ x : k, e x = ι (τ x)) → ∀ h,
    HasWeights R e h ↔ h = Multiset.replicate (n - (π.f.inf τ).count (-1 / 2)) 0 + Multiset.replicate ((π.f.inf τ).count (-1 / 2)) 1
end

def HasseWeil (A : AbelianVariety k) : Prop := ∃ (g : ℕ) (Q : Place k → ℤ[X]) (f : Place k →₀ ℕ) (L Λ : ℂ → ℂ) (w : ℂ),
  topologicalKrullDim A.X.left = g ∧ IsEulerProduct A Q ∧ (∀ v, VarietyExponent A v (f v)) ∧
  (∃ B : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.rank B = 2 * g ∧ ∀ v s, LocalLanglandsTheory.localLFactorInv B v s = aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v)) ∧
  (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : Place k => (aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v))⁻¹) (L s) ∧ Λ s = Gammaℂ s ^ (g * Module.finrank ℚ k) * L s) ∧
  Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
  (∀ s, Λ s = w * (Ideal.absNorm (f.prod fun v a => v.asIdeal ^ a) * (NumberField.discr k).natAbs ^ (2 * g) : ℕ) ^ (1 - s) * Λ (2 - s)) ∧ ∀ s, Λ s = 0 → s.re = 1

def ProductFormula (P : Pair k ℂ) : Prop := ∀ (d : ℕ) (π : (P.E →+* ℂ) → CF k) (Q), P.Index d → (∀ ψ, Belongs (conjugate P ψ) (π ψ)) → IsEulerProduct P.A Q →
  ∀ (v : Place k) (s : ℂ), aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v) = ∏ᶠ ψ, LocalLanglandsTheory.localLFactorInv {motivic (π ψ)} v s ^ d

variable (k) in
def FontaineMazurWeightsZeroOne : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (n : ℕ) (r : GaloisGroup k →* GL (Fin n) (PadicAlgCl ℓ)),
  IsGeometric r → MainClauses.ArithmeticGeometry.IsIrreducible r → (∀ e h, HasWeights (r.comp c.autCongr.toMonoidHom) e h → ∀ a ∈ h, a = 0 ∨ a = 1) → (Set.range r).Finite ∨
    (Set.range fun g => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter (AlgebraicClosure k) ℓ g.toRingEquiv) • (r g).val).Finite ∨
    ∃ (P : Pair k (PadicAlgCl ℓ)) (d : ℕ) (t : Rep k ℓ n), Constituent P.A P.φ d t ∧ r = dual t.toMonoidHom

variable (k) in
structure Exist : Prop where
  closure : Nonempty (Qb ≃ₐ[k] AlgebraicClosure k)
  complex (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ)
  frobenius (v : Place k) : ∃ (𝔓 : Ideal (𝓞 Qb)) (g : Gal(Qb/k)), 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓
  above (ℓ : ℕ) [Fact ℓ.Prime] (v : Place k) : (ℓ : 𝓞 k) ∈ v.asIdeal ↔ ∃ e : Qb →+* PadicAlgCl ℓ, IsOver v e
  embedding (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (τ : k →+* ℂ) : ∃ e : Qb →+* PadicAlgCl ℓ, ∀ x : k, e x = ι (τ x)
  form (P : Pair k ℂ) : NumberField P.E ∧ (∃ d, P.Index d) ∧ ∃! π, Belongs P π
  part (P : Pair k ℂ) (d) (ℓ : ℕ) [Fact ℓ.Prime] : P.Index d → Nonempty (P.E →+* PadicAlgCl ℓ) ∧ ∀ lam : P.E →+* PadicAlgCl ℓ,
    (∃ ι : ℂ ≃+* PadicAlgCl ℓ, ∀ a, lam a = ι a) ∧ ∃ (n : ℕ) (t : Rep k ℓ n), Constituent P.A (fun e => lam (P.toImageField e)) d t
  tate (A : AbelianVariety k) (ℓ : ℕ) [Fact ℓ.Prime] : ∃ (n : ℕ) (ρ : GaloisGroup k →* GL (Fin n) (PadicAlgCl ℓ)), IsTate A ρ

def EveryPlace : Prop := ∀ (k : Fld) [NumberField k], Exist k ∧
  (∀ (P : Pair k ℂ) π, Belongs P π → (∀ v, EulerFactorsAt P π v ∧ LocalGlobalCompatibilityAt P π v) ∧ Weights P π) ∧ (∀ A : AbelianVariety k, HasseWeil A) ∧ ∀ P : Pair k ℂ, ProductFormula P

def Result : Prop := (MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts → EveryPlace) ∧ (MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields → ∀ (k : Fld) [NumberField k], FontaineMazurWeightsZeroOne k)

end AbelianMotives.ClassicalResults₂.WeightOneSystems
