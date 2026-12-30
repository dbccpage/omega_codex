import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Statement
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.ImageClosureStatement
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Statement
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Steps
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Steps

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Function
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup cyclotomic Represents IsEquidistributed)
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter IrrOn SameFrobeniusEigenvalues Alike Over Same Generic componentMapKernel)
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open Lift (U)
open Transfer (Grp)

def InConjClassAt {ι G : Type} [Group G] (x : ι → G) (v : ι) (u : G) : Prop := IsConj (x v) u
def SameEigenvaluesAlmostEverywhere {ι : Type} {d : ℕ} (a b : ι → U d) : Prop := ∀ᶠ v in cofinite, unitaryMatrixEigenvalues (a v) = unitaryMatrixEigenvalues (b v)

def St_tw : Prop := ∀ (ι : Type) (G G' : Cpt) (d : ℕ) (t : G →ₜ* U d) (t' : G' →ₜ* U d) (x : ι → G) (x' : ι → G'), SameEigenvaluesAlmostEverywhere (t ∘ x) (t' ∘ x') → SameFrobeniusEigenvalues (InConjClassAt x) (InConjClassAt x') (tr t) (tr t')
def St_norm : Prop := ∀ (G : Cpt) (d : ℕ) (r : G →ₜ* U d) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
  IrrOn Set.univ r ↔ ∫ g, tr r g * conj (tr r g) ∂μ = 1
def St_tensor : Prop := ∀ (G : Cpt) (n d : ℕ) (j : G →ₜ* U n) (r : G →ₜ* U d), Injective j → IrrOn Set.univ r → ∃ a b : ℕ, ∀ (s : ℕ) (e : Fin s → ℕ) (t : ∀ i, G →ₜ* U (e i)),
  (∀ i, IrrOn Set.univ (t i)) → (∀ g, ∑ i, tr (t i) g = tr j g ^ a * conj (tr j g) ^ b) → ∃ i, tr r = tr (t i)
def St_alike : Prop := ∀ (F : Type) [Field F] [NumberField F] (G G' : Cpt) (n : ℕ) (j : G →ₜ* U n) (j' : G' →ₜ* U n) (x : RamanujanSelberg.Pl F → G) (x' : RamanujanSelberg.Pl F → G'), Injective j → Injective j' →
  IsEquidistributed x → IsEquidistributed x' → (∀ a b : ℕ, ∃ (s : ℕ) (e : Fin s → ℕ) (t : ∀ i, G →ₜ* U (e i)) (t' : ∀ i, G' →ₜ* U (e i)), (∀ i, IrrOn Set.univ (t' i) ∧ SameEigenvaluesAlmostEverywhere (t i ∘ x) (t' i ∘ x')) ∧
    (∀ g, ∑ i, tr (t i) g = tr j g ^ a * conj (tr j g) ^ b) ∧ ∀ g, ∑ i, tr (t' i) g = tr j' g ^ a * conj (tr j' g) ^ b) → Alike (InConjClassAt x) (InConjClassAt x')
def St_limit : Prop := ∀ (ι : Type) (G G' : Cpt) (x : ι → G) (x' : ι → G'), (∀ O ∈ 𝓝 (1 : G), ∀ O' ∈ 𝓝 (1 : G'), ∃ (H H' : Cpt) (π : G →ₜ* H) (π' : G' →ₜ* H'),
  Surjective π ∧ Surjective π' ∧ (∀ g, π g = 1 → g ∈ O) ∧ (∀ g, π' g = 1 → g ∈ O') ∧ Alike (InConjClassAt (π ∘ x)) (InConjClassAt (π' ∘ x'))) → Alike (InConjClassAt x) (InConjClassAt x')
def St_over : Prop := ∀ (ι : Type) (G G' Γ : Cpt) [TotallyDisconnectedSpace Γ] (x : ι → G) (x' : ι → G') (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ), Alike (InConjClassAt x) (InConjClassAt x') → (∀ v, γ (x v) = γ' (x' v)) →
  (∀ f : Γ → ℂ, IsUnitaryRepCharacter f → SameFrobeniusEigenvalues (InConjClassAt x) (InConjClassAt x') (f ∘ γ) (f ∘ γ')) ∧ (Surjective γ → Over γ' → Over γ)
def St_classes : Prop := ∀ (ι : Type) (n : ℕ) (K : Subgroup (GL (Fin n) ℂ)) (Γ : Subgroup (U n)) [CompactSpace K] [CompactSpace Γ] (x : ι → K) (y : ι → Γ), Alike (InConjClassAt x) (InConjClassAt y) →
  ∃ e : ConjClasses K ≃ ConjClasses Γ, KeepsLaws e ∧ (∀ a b, e (.mk a) = .mk b ↔ GeneralLinearForms.Unique.Rel (InConjClassAt x) (InConjClassAt y) a b) ∧ ∀ᶠ v in cofinite, e (.mk (x v)) = .mk (y v)
def St_align : Prop := ∀ (ι : Type) (G G' Γ₀ : Cpt) (n : ℕ) (K : Subgroup (GL (Fin n) ℂ)) (Γ : Subgroup (U n)) (Δ : Type) [Group Δ] [Finite Δ] (γ : G →ₜ* Γ₀) (γ' : G' →ₜ* Γ₀)
  (j : G →ₜ* K) (j' : G' →ₜ* Γ) (x : ι → G) (x' : ι → G') (r : Γ₀ →* Δ) (q : Γ →* Δ) (e : ConjClasses K ≃ ConjClasses Γ) (u : K →ₜ* U n) (b : GL (Fin n) ℂ),
  Same (InConjClassAt x) (InConjClassAt x') γ γ' → Surjective j → Surjective j' → Surjective q → (∀ g, q (j' g) = r (γ' g)) → (∀ y, q y = 1 → ∃ g ∈ componentMapKernel γ', j' g = y) →
  (∀ a, (u a).val = (b * a * b⁻¹).val) → SameEigenvaluesAlmostEverywhere (u ∘ j ∘ x) (fun v => (j' (x' v)).val) → (∀ a c, e (.mk a) = .mk c ↔ GeneralLinearForms.Unique.Rel (InConjClassAt (j ∘ x)) (InConjClassAt (j' ∘ x')) a c) →
  ∃ p : K →* Δ, IsComponents p ∧ (∀ g, p (j g) = r (γ g)) ∧ Aligned p q e
def St_flag : Prop := ∀ (n : ℕ) (H : Subgroup (GL (Fin n) ℂ)), SatoTateMaximalCompact.IsAlg H → ∀ a b : ℕ, ∃ (s : ℕ) (d : Fin s → ℕ) (T : ∀ i, H →* Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ),
  (∀ i, SatoTateMaximalCompact.IsReg (T i) ∧ Submodule.span ℂ (Set.range (T i)) = ⊤) ∧ ∀ g : H, ∑ i, (T i g).trace = g.val.val.trace ^ a * g⁻¹.val.val.trace ^ b

abbrev AbsGaloisGroupOf (k : Fld) : Type := Gal(AlgebraicClosure k/k)
abbrev AdicGaloisHom (k : Fld) (ℓ n : ℕ) [Fact ℓ.Prime] : Type := AbsGaloisGroupOf k →* GL (Fin n) (PadicAlgCl ℓ)
def sum {E : Type} [Zero E] {n m : ℕ} (M : Matrix (Fin n) (Fin n) E) (N : Matrix (Fin m) (Fin m) E) : Matrix (Fin (n + m)) (Fin (n + m)) E :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N)

section
variable {D : Datum} {k : Fld} [NumberField k] {n ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (R : AdicGaloisHom k ℓ n)
def phases (g : AbsGaloisGroupOf k) : Multiset ℂ := ((R g).val.charpoly.map σ.toRingHom).roots.map fun α : ℂ => α / ‖α‖
def Near (x : GL (Fin n) ℂ) (g : AbsGaloisGroupOf k) : Prop := ∀ S ∈ 𝓝 g, LiesOver σ R S x
def Fits (φ : AbsGaloisGroupOf k) (x : GL (Fin n) ℂ) : Prop := ∃ y, Near σ R y 1 ∧ FontaineMazurTheory.SatoTate.IsUnitaryPart ((R φ).val.map σ) (y * x * y⁻¹).val
structure NearLaws : Prop where
  group : ∃ N : Subgroup (GL (Fin n) ℂ × AbsGaloisGroupOf k), IsClosed (N : Set (GL (Fin n) ℂ × AbsGaloisGroupOf k)) ∧ ∀ x g, (x, g) ∈ N ↔ Near σ R x g
  univ (x) : LiesOver σ R Set.univ x ↔ x ∈ algebraicGroup σ.toRingHom R
  point (S x) : IsCompact S → LiesOver σ R S x → ∃ g ∈ S, Near σ R x g
  part (v : RamanujanSelberg.Pl k) (φ) (s : GL (Fin n) ℂ) : (ℓ : 𝓞 k) ∉ v.asIdeal → FontaineMazurTheory.SatoTate.IsFrobenius v φ → FontaineMazurTheory.SatoTate.IsUnitaryPart ((R φ).val.map σ) s.val → Near σ R s φ
structure IsBig {K : Subgroup (GL (Fin n) ℂ)} (G : Subgroup (K × AbsGaloisGroupOf k)) : Prop where
  mem (x g) : (x, g) ∈ G ↔ Near σ R x g
  closed : IsClosed (G : Set (K × AbsGaloisGroupOf k))
  left (x) : ∃ g, (x, g) ∈ G
  right (g) : ∃ x, (x, g) ∈ G
  fits (v : RamanujanSelberg.Pl k) (φ) : (ℓ : 𝓞 k) ∉ v.asIdeal → FontaineMazurTheory.SatoTate.IsFrobenius v φ → ∃ x, (x, φ) ∈ G ∧ Fits σ R φ x

structure IsGal (c : Qb ≃ₐ[k] AlgebraicClosure k) (γ : Grp D k →ₜ* AbsGaloisGroupOf k) : Prop where
  onto : Surjective γ
  apply (z a) : γ z (c a) = c (D.gal z a)
  frob (v z) : IsFrobenius v z → FontaineMazurTheory.SatoTate.IsFrobenius v (γ z)
def Tied (γ : Grp D k →ₜ* AbsGaloisGroupOf k) (ρ : Rep D k n) : Prop := ∀ᶠ v in cofinite, ∀ z, IsFrobenius v z → unitaryMatrixEigenvalues (ρ z) = phases σ R (γ z)
variable (D k) in
structure In : Prop where
  langlands : D.IsLanglands
  par : Param.OverField D k
  sums : Sums D k
  algebraic : Algebraic D k
  twists : Twists k
  classes : FrobeniusClasses D k
  reciprocity : IsobaricReciprocity
  law : SatoTateMaximalCompact.Geometric
end

def ForAd (P : ∀ (k : Fld) [NumberField k] (n ℓ : ℕ) [Fact ℓ.Prime], (PadicAlgCl ℓ ≃+* ℂ) → AdicGaloisHom k ℓ n → Prop) : Prop := ∀ (k : Fld) [NumberField k] (n ℓ : ℕ) [Fact ℓ.Prime] σ R, P k n ℓ σ R

def St_generic : Prop := ∀ (k : Fld) [NumberField k], CompactSpace (AbsGaloisGroupOf k) ∧ T2Space (AbsGaloisGroupOf k) ∧ SecondCountableTopology (AbsGaloisGroupOf k) ∧ Generic (AbsGaloisGroupOf k) ∧
  ∀ O ∈ 𝓝 (1 : AbsGaloisGroupOf k), ∃ V : Subgroup (AbsGaloisGroupOf k), V.Normal ∧ IsOpen (V : Set (AbsGaloisGroupOf k)) ∧ (V : Set (AbsGaloisGroupOf k)) ⊆ O
def St_dense : Prop := ∀ (k : Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime], (∀ᶠ v : RamanujanSelberg.Pl k in cofinite, (ℓ : 𝓞 k) ∉ v.asIdeal) ∧
  Dense {φ : AbsGaloisGroupOf k | ∃ v : RamanujanSelberg.Pl k, (ℓ : 𝓞 k) ∉ v.asIdeal ∧ FontaineMazurTheory.SatoTate.IsFrobenius v φ}
def St_gal : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] c, ∃ γ : Grp D k →ₜ* AbsGaloisGroupOf k, IsGal c γ
def St_near : Prop := ForAd fun _ _ _ _ _ σ R => NearLaws σ R
def St_big : Prop := ForAd fun k _ _ _ _ σ R => ∀ K, IsMaximalCompact (algebraicGroup σ.toRingHom R) K → ∃ G : Subgroup (K × AbsGaloisGroupOf k), IsBig σ R G
def St_artin : Prop := ForAd fun k _ n ℓ _ σ R => IsGeometric R → ∀ V : Subgroup (AbsGaloisGroupOf k), V.Normal → IsOpen (V : Set (AbsGaloisGroupOf k)) → ∃ (m : ℕ) (a : AbsGaloisGroupOf k →ₜ* U m) (R' : AdicGaloisHom k ℓ (n + m)),
  (∀ g, a g = 1 ↔ g ∈ V) ∧ IsGeometric R' ∧ (∀ g, (R' g).val.map σ = sum ((R g).val.map σ) (a g).val) ∧ ∀ g, phases σ R' g = phases σ R g + unitaryMatrixEigenvalues (a g)
def St_step : Prop := ForAd fun k _ n ℓ _ σ R => ∀ K, IsMaximalCompact (algebraicGroup σ.toRingHom R) K → ∀ G : Subgroup (K × AbsGaloisGroupOf k), IsBig σ R G →
  ∀ (m : ℕ) (a : AbsGaloisGroupOf k →ₜ* U m) (R' : AdicGaloisHom k ℓ (n + m)), IsOpen {g | a g = 1} → (∀ g, (R' g).val.map σ = sum ((R g).val.map σ) (a g).val) →
  ∃ (K' : Subgroup (GL (Fin (n + m)) ℂ)) (π : G →ₜ* K'), IsMaximalCompact (algebraicGroup σ.toRingHom R') K' ∧ Surjective π ∧ (∀ u, π u = 1 → u.val.1 = 1 ∧ a u.val.2 = 1) ∧
    ∀ u : G, Fits σ R u.val.2 u.val.1 → Represents σ.toRingHom R' u.val.2 (π u)
def St_parts : Prop := ForAd fun k _ n ℓ _ σ R => IsGeometric R → ∀ K : Subgroup (GL (Fin n) ℂ), (K : Set (GL (Fin n) ℂ)) ⊆ algebraicGroup σ.toRingHom R → IsCompact (K : Set (GL (Fin n) ℂ)) → ∀ a b : ℕ,
  ∃ (s : ℕ) (d : Fin s → ℕ) (T : ∀ i, AdicGaloisHom k ℓ (d i)) (t : ∀ i, K →ₜ* U (d i)), (∀ i, IsGeometric (T i) ∧ MainClauses.ArithmeticGeometry.IsIrreducible (T i) ∧ ∀ φ (x : K), Represents σ.toRingHom R φ x → unitaryMatrixEigenvalues (t i x) = phases σ (T i) φ) ∧
    ∀ x : K, ∑ i, (t i x).val.trace = x.val.val.trace ^ a * x⁻¹.val.val.trace ^ b

def St_field : Prop := ∀ (D : Datum) (k : Fld) [NumberField k], In D k → ∀ (n : ℕ) (ρ : Rep D k n), ∃ L q, IsField ρ L q
def St_fibre : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (n : ℕ) (ρ : Rep D k n) L q c (γ : Grp D k →ₜ* AbsGaloisGroupOf k), IsField ρ L q → IsGal c γ →
  ∃ (r : AbsGaloisGroupOf k →* Gal(L/k)) (j : image (ρ.prod γ) →ₜ* image ρ) (δ : image (ρ.prod γ) →ₜ* AbsGaloisGroupOf k), (∀ s, IsClopen {g | r g = s} ∧ {g | r g = s} = {g | ∀ a : L, g (c a) = c (s a)}) ∧
    (∀ u, (j u).val = u.val.1 ∧ δ u = u.val.2) ∧ Surjective j ∧ Over δ ∧ (∀ u, q (j u) = r (δ u)) ∧ ∀ y, q y = 1 → ∃ u ∈ componentMapKernel δ, j u = y
def St_sum : Prop := ∀ (D : Datum) (k : Fld) [NumberField k] (n m : ℕ) (ρ : Rep D k n) (γ : Grp D k →ₜ* AbsGaloisGroupOf k) (a : AbsGaloisGroupOf k →ₜ* U m), ∃ (ρ' : Rep D k (n + m)) (π : image (ρ.prod γ) →ₜ* image ρ'),
  (∀ z, unitaryMatrixEigenvalues (ρ' z) = unitaryMatrixEigenvalues (ρ z) + unitaryMatrixEigenvalues (a (γ z)) ∧ π (toImage _ z) = toImage ρ' z) ∧ Surjective π ∧ ∀ u, π u = 1 → u.val.1 = 1 ∧ a u.val.2 = 1
def St_factor : Prop := ∀ (D : Datum) (k : Fld) [NumberField k], In D k → ∀ (n a b s : ℕ) (d : Fin s → ℕ) (ρ : Rep D k n) (τ : ∀ i, Rep D k (d i)) (z : RamanujanSelberg.Pl k → Grp D k), (∀ v, IsFrobenius v (z v)) →
  (∀ᶠ v in cofinite, ∑ i, (τ i (z v)).val.trace = (ρ (z v)).val.trace ^ a * conj (ρ (z v)).val.trace ^ b) →
  ∃ t : ∀ i, image ρ →ₜ* U (d i), (∀ i w, t i (toImage ρ w) = τ i w) ∧ ∀ y, ∑ i, (t i y).val.trace = y.val.val.trace ^ a * conj y.val.val.trace ^ b

def St_exists : Prop := ForAd fun k _ n _ _ σ R => ∀ D, In D k → IsGeometric R → (∃ (A B : Isob k) (ρ : Rep D k n), IsLAlgebraic A ∧ MainClauses.ArithmeticGeometry.Matches σ R A ∧ IsUnitaryPart (satI A) B ∧ IsParameter B ρ) ∧
  ∀ (A B : Isob k) (ρ : Rep D k n) c γ, MainClauses.ArithmeticGeometry.Matches σ R A → IsUnitaryPart (satI A) B → IsParameter B ρ → IsGal c γ → Tied σ R γ ρ
def St_form : Prop := ForAd fun k _ n _ _ σ R => ∀ D c γ, In D k → IsGal c γ → IsGeometric R → MainClauses.ArithmeticGeometry.IsIrreducible R → ∃ τ : Rep D k n, IrrOn Set.univ τ ∧ Tied σ R γ τ
structure Level {D : Datum} {k : Fld} [NumberField k] {n ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (R : AdicGaloisHom k ℓ n) (c : Qb ≃ₐ[k] AlgebraicClosure k) (γ : Grp D k →ₜ* AbsGaloisGroupOf k) (ρ : Rep D k n)
    {K : Subgroup (GL (Fin n) ℂ)} (x : RamanujanSelberg.Pl k → K) (z : RamanujanSelberg.Pl k → Grp D k) : Prop where
  heads : In D k
  gal : IsGal c γ
  geometric : IsGeometric R
  tied : Tied σ R γ ρ
  max : IsMaximalCompact (algebraicGroup σ.toRingHom R) K
  frob (v) : IsFrobenius v (z v)
  rep : ∀ᶠ v in cofinite, Represents σ.toRingHom R (γ (z v)) (x v)
def SatoTateEquidistribution : Prop := ForAd fun k _ n _ _ σ R => ∀ D c γ (ρ : Rep D k n) (K : Subgroup (GL (Fin n) ℂ)) (x : RamanujanSelberg.Pl k → K) z, Level σ R c γ ρ x z → IsEquidistributed x ∧ IsEquidistributed (toImage ρ ∘ z) ∧
  (∀ᶠ v in cofinite, ∀ φ (x' : K) z', FontaineMazurTheory.SatoTate.IsFrobenius v φ → Represents σ.toRingHom R φ x' → IsFrobenius v z' → IsConj (x v) x' ∧ IsConj (toImage ρ (z v)) (toImage ρ z')) ∧
  ∃ (u : K →ₜ* U n) (b : GL (Fin n) ℂ), (∀ a, (u a).val = (b * a * b⁻¹).val) ∧ SameEigenvaluesAlmostEverywhere (u ∘ x) (ρ ∘ z)
def St_level : Prop := ForAd fun k _ n _ _ σ R => ∀ D c γ (ρ : Rep D k n) (K : Subgroup (GL (Fin n) ℂ)) (x : RamanujanSelberg.Pl k → K) z, Level σ R c γ ρ x z → Alike (InConjClassAt x) (InConjClassAt (toImage ρ ∘ z))

theorem secondGL (n : ℕ) : SecondCountableTopology (GL (Fin n) ℂ) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

end MainClauses.ArithmeticGeometry.Name
