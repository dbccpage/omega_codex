import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.Statement
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Statement
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisStatement
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.NumberFieldStatement

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Matrix Filter Topology
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentation (Rep Fam)
open Model (Geometric Isobaric Algebraic Matching Has)

abbrev CuspidalRepresentation (F : Type) [Field F] [NumberField F] : Type := {p : Σ n, Rep F n // p.2.Cuspidal}
abbrev Sum (F : Type) [Field F] [NumberField F] : Type := Multiset (CuspidalRepresentation F)
abbrev Galois (F E : Type) [Field F] [Field E] (n : ℕ) : Type := Gal(AlgebraicClosure F/F) →* GL (Fin n) E

section
variable (rec : LocalCorrespondence.Rec) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}

def IsFamily (A : Sum F) (ψ : Fam F n) : Prop := ∃ (r : ℕ) (π : Fin r → CuspidalRepresentation F), A = ∑ i, {π i} ∧ ψ.Sum rec fun i => (π i).1.2
def IsUnitary (A : Sum F) : Prop := ∀ π ∈ A, π.1.2.Unitary
def IsAlgebraic (A : Sum F) : Prop := ∃ (n : ℕ) (ψ : Fam F n), IsFamily rec A ψ ∧ Algebraic ψ
def IsProduct (A B Y : Sum F) : Prop := ∃ (n n' : ℕ) (φ : Fam F n) (φ' : Fam F n') (χ : _), IsFamily rec A φ ∧ IsFamily rec B φ' ∧ IsFamily rec Y χ ∧ φ.IsTensorFamily φ' χ
def IsArtin (A : Sum F) (r : Galois F ℂ n) : Prop := Continuous r ∧ ∃ φ : Fam F n, IsFamily rec A φ ∧ φ.Gal r
def IsArtinType (ψ : Fam F n) : Prop := ∀ τ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → ψ.inf τ x = 1

variable [Algebra F K]
def IsBaseChange (A : Sum F) (B : Sum K) : Prop := ∃ (n : ℕ) (φ : Fam F n) (ψ : Fam K n), IsFamily rec A φ ∧ IsFamily rec B ψ ∧ φ.Res ψ
def IsInduction (B : Sum K) (A : Sum F) : Prop := ∃ (n : ℕ) (ψ : Fam K n) (φ : Fam F (n * Module.finrank F K)), IsFamily rec B ψ ∧ IsFamily rec A φ ∧ ψ.Ind φ
def IsConjugate (g : Gal(K/F)) (B B' : Sum K) : Prop := @IsBaseChange rec K K _ _ _ _ g.toRingEquiv.toRingHom.toAlgebra B B'
def IsRestriction (res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)) : Prop :=
  ∃ j : AlgebraicClosure F ≃+* AlgebraicClosure K, (∀ x : F, j (algebraMap F _ x) = algebraMap K _ (algebraMap F K x)) ∧ ∀ g x, j (res g x) = g (j x)
variable (F) in
def IsInvariant (B : Sum K) : Prop := ∀ g : Gal(K/F), IsConjugate rec g B B
variable (K) in
def Belongs (ξ : CuspidalRepresentation F) : Prop := ∃ (r : Galois F ℂ ξ.1.1) (res : _), IsArtin rec {ξ} r ∧ IsRestriction (K := K) res ∧ r.comp res = 1
variable (K) in
def IsTwistInvariant (A : Sum F) : Prop := ∀ χ : CuspidalRepresentation F, χ.1.1 = 1 → Belongs rec K χ → IsProduct rec A {χ} A
end

section
variable (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

structure Sums : Prop where
  family (A : Sum F) : ∃ ψ : Fam F (A.map (·.1.1)).sum, IsFamily rec A ψ
  isobaric (n : ℕ) (ψ : Fam F n) : (Isobaric rec ψ .univ ↔ ∃! A, IsFamily rec A ψ) ∧ ∀ A, IsFamily rec A ψ →
    (A.map (·.1.1)).sum = n ∧ (∀ ψ', IsFamily rec A ψ' ↔ ψ.Iso ψ') ∧ (Isobaric rec ψ {0} ↔ IsUnitary A)
  models (k : Fld) [NumberField k] (σ : k ≃+* F) : ∃ e : AutomorphicTensorProduct.CF k ≃ CuspidalRepresentation F, ∀ (n : ℕ) (ψ : Fam F n) (A : AutomorphicTensorProduct.Isob k), IsFamily rec (A.map e) ψ ↔ Has σ ψ A
  product (A B : Sum F) : ∃! Y, IsProduct rec A B Y

variable (K : Type) [Field K] [NumberField K] [Algebra F K]

structure Descent : Prop where
  exist : (∀ A : Sum F, ∃! B : Sum K, IsBaseChange rec A B) ∧ (∀ B : Sum K, ∃! A : Sum F, IsInduction rec B A) ∧
    (∀ (g : Gal(K/F)) (B : Sum K), ∃ B', B'.card = B.card ∧ ∀ B'', IsConjugate rec g B B'' ↔ B'' = B') ∧ ∃ res, IsRestriction (F := F) (K := K) res
  kind (A : Sum F) (B : Sum K) : IsBaseChange rec A B → IsInvariant rec F B ∧ (IsUnitary A ↔ IsUnitary B) ∧ (IsAlgebraic rec B → IsAlgebraic rec A)
  cuspidal : (∀ (A X : Sum F) (B : Sum K), IsUnitary A → IsBaseChange rec A B → IsInduction rec B X → (B.card = 1 ↔ ∃ π, A = {π} ∧ X.count π = 1)) ∧
    ∀ (B X : Sum K) (A : Sum F), IsUnitary B → IsInduction rec B A → IsBaseChange rec A X → (A.card = 1 ↔ ∃ π, B = {π} ∧ X.count π = 1)
  parameter (B : Sum K) (n : ℕ) (ψ : Fam K n) (f k : Fld) [NumberField f] [NumberField k] (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (B₀ : AutomorphicTensorProduct.Isob k)
    (D : LocalLanglandsTheory.Datum) (m : ℕ) (r : D.Z → LocalLanglandsTheory.Mat m) : (∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) → IsUnitary B → IsFamily rec B ψ → Has σ ψ B₀ → D.IsLanglands →
    D.IsRep (LocalLanglandsTheory.inc k) r → LocalLanglandsTheory.Compatible B₀ D r → ((∃ A : Sum F, IsBaseChange rec A B) ↔ ∃ ρ, D.IsRep (LocalLanglandsTheory.inc f) ρ ∧ ∀ g, D.H (LocalLanglandsTheory.inc k) g → ρ g = r g)
  galois (B : Sum K) (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ψ : Fam K n) (τ : Galois K (PadicAlgCl ℓ) n) (res) : IsRestriction (F := F) res →
    IsFamily rec B ψ → Geometric τ → IsSemisimple τ → Matching ι τ ψ → ((∃ A : Sum F, IsBaseChange rec A B) ↔ ∃ ρ : Galois F (PadicAlgCl ℓ) n, ρ.comp res = τ) ∧
      ∀ ρ : Galois F (PadicAlgCl ℓ) n, ρ.comp res = τ → Geometric ρ ∧ IsSemisimple ρ ∧ ∀ (A : Sum F) φ, IsFamily rec A φ → Matching ι ρ φ → IsBaseChange rec A B
  cyclic : IsGalois F K → IsCyclic Gal(K/F) →
    (∀ B : Sum K, (∃ A : Sum F, IsBaseChange rec A B) ↔ IsInvariant rec F B) ∧ (∀ A : Sum F, (∃ B : Sum K, IsInduction rec B A) ↔ IsTwistInvariant rec K A) ∧
    (∀ π : CuspidalRepresentation K, π.1.2.Unitary → IsInvariant rec F {π} → ∃ τ : CuspidalRepresentation F, τ.1.2.Unitary ∧ IsBaseChange rec {τ} {π}) ∧
    ∀ τ : CuspidalRepresentation F, τ.1.2.Unitary → IsTwistInvariant rec K {τ} → ∃ π : CuspidalRepresentation K, π.1.2.Unitary ∧ IsInduction rec {π} {τ}
  clifford : IsGalois F K → ∀ π : CuspidalRepresentation K, let O := {π' : CuspidalRepresentation K | ∃ g : Gal(K/F), IsConjugate rec g {π} {π'}}
    O.Finite ∧ (∃ (τ : CuspidalRepresentation F) (B : _), IsBaseChange rec {τ} B ∧ π ∈ B) ∧
    (∀ (τ : CuspidalRepresentation F) B A, IsBaseChange rec {τ} B → IsInduction rec {π} A → B.count π = A.count τ ∧
      (π ∈ B → (∀ π', B.count π' = if π' ∈ O then B.count π else 0) ∧ B.count π ^ 2 * O.ncard ≤ Module.finrank F K)) ∧
    ∀ τ : CuspidalRepresentation F, IsBaseChange rec {τ} {π} → (∀ ξ, Belongs rec K ξ → ∃ τ', IsProduct rec {τ} {ξ} {τ'}) ∧ ∀ (τ' : CuspidalRepresentation F) B, IsBaseChange rec {τ'} B →
      (π ∈ B ↔ ∃! ξ, Belongs rec K ξ ∧ IsProduct rec {τ} {ξ} {τ'}) ∧ (B = {π} ↔ ∃ χ : CuspidalRepresentation F, χ.1.1 = 1 ∧ Belongs rec K χ ∧ IsProduct rec {τ} {χ} {τ'})
  twisted : IsGalois F K → ∀ π : CuspidalRepresentation K, IsInvariant rec F {π} → ∃ (χ π' : CuspidalRepresentation K) (r : Galois K ℂ 1) (τ : CuspidalRepresentation F), IsArtin rec {χ} r ∧ IsInvariant rec F {χ} ∧
    τ.1.1 = π.1.1 ∧ (π.1.2.Unitary → τ.1.2.Unitary) ∧ IsProduct rec {π} {χ} {π'} ∧ IsBaseChange rec {τ} {π'}
end

def Descents (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop := Sums rec F ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Descent rec F K

section
variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r)

abbrev IsFrobenius (v : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F)) : Prop :=
  ∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓

def IsArithmetic (w : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Polynomial E),
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
      ∀ g, IsFrobenius 𝔭 𝔓 g → (ρ g⁻¹).val.charpoly = (P 𝔭).map j) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    ∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)

def HasArithmeticTwist (w : ℤ) (m : ℕ) : Prop := ∃ (u : ℕ) (τ : _), (u : ℤ) = w + 2 * m ∧ Field.IsTwist ρ m τ ∧ IsArithmetic τ u

def IsMonodromy (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (N : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : Prop := IsNilpotent N ∧
  (∃ t ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ∃ c : PadicAlgCl ℓ, c ≠ 0 ∧ (ρ t).val = IsNilpotent.exp (c • N)) ∧
  ∀ᶠ t in 𝓝 1, t ∈ 𝔓.inertia Gal(AlgebraicClosure F/F) → ∃ c : PadicAlgCl ℓ, (ρ t).val = IsNilpotent.exp (c • N)

variable (C : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → ℕ → Prop)

def Away : Prop := ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
  (∃ g, IsFrobenius v 𝔓 g) ∧ ∃ N, IsMonodromy ρ 𝔓 N ∧ ∀ g, IsFrobenius v 𝔓 g →
    N * (ρ g⁻¹).val = (Ideal.absNorm v.asIdeal : PadicAlgCl ℓ) • ((ρ g⁻¹).val * N) ∧ C (ρ g⁻¹).val N (Ideal.absNorm v.asIdeal)

def Above : Prop := ∀ e K L, Ring.IsLocal ρ e K L →
  let f := Module.finrank ℚ_[ℓ] (Ring.unramifiedPart K)
  Ring.IsRep K L ∧ Ring.IsDeRham K L ∧ (∃ D N, Ring.IsFontaineWeilDeligne K L D N) ∧ (∃ Φ ∈ K.fixingSubgroup, Ring.HasDegree Φ 0 f) ∧
    ∀ D N, Ring.IsFontaineWeilDeligne K L D N → ∀ Φ ∈ K.fixingSubgroup, Ring.HasDegree Φ 0 f → C (D Φ) N (ℓ ^ f)

def AtEveryPlace : Prop := Away ρ C ∧ Above ρ C
end

variable (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

abbrev Places : Type := ∀ {ℓ r : ℕ} [Fact ℓ.Prime], Galois F (PadicAlgCl ℓ) r → (Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) → ℕ → Prop) → Prop

def FontaineMazur : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Galois F (PadicAlgCl ℓ) r) (c : Continuous ρ), IsSemisimple ρ →
  List.TFAE [Geometric ρ,
    ∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧ Matching ι ρ ψ,
    ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F) (θ A wt : _), Field.IsChart σ θ ∧ IsExact ι (ρ.comp θ.toMonoidHom) A wt,
    ∃ ψ : Fam F r, ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) θ, Field.IsChart σ θ → ∃ A, Has σ ψ A ∧ Model.CompatibleAlong ι σ (ρ.comp θ.toMonoidHom) ψ A,
    ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) θ (i : Qb ≃ₐ[k] AlgebraicClosure k), Model.IsTransport σ θ → ∃ 𝒮 : CompatibleSystem k r, 𝒮.IsMember i ι (ρ.comp θ.toMonoidHom) ∧
      ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ), ∃ ρ₁ : Galois F (PadicAlgCl ℓ₁) r, 𝒮.IsMember i ι₁ (ρ₁.comp θ.toMonoidHom),
    ∃ (ℓ₁ : ℕ) (_ : Fact ℓ₁.Prime) (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Galois F (PadicAlgCl ℓ₁) r), Geometric ρ₁ ∧
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g, IsFrobenius v 𝔓 g →
        (ρ g⁻¹).val.charpoly.map ι.toRingHom = (ρ₁ g⁻¹).val.charpoly.map ι₁.toRingHom,
    ∃ (s : ℕ) (n : Fin s → ℕ) (τ : ∀ j, Galois F (PadicAlgCl ℓ) (n j)),
      (∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) ∧ ∀ j, Continuous (τ j) ∧ IsIrreducible (τ j) ∧ ∃ w m, HasArithmeticTwist (τ j) w m,
    GeneralLinearForms.MainStatements₂.Arithmetic (K := F) ⟨ρ, c⟩] ∧
  ∀ w, Geometric ρ ∧ Field.IsPure ι ρ w ↔ ∃ m, HasArithmeticTwist ρ w m

structure WeightMonodromy (At : Places F) : Prop where
  weight (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r) : 0 < r → Geometric ρ →
    (IsIrreducible ρ ∨ ∃ e : PadicAlgCl ℓ →+* ℂ, ∃ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      ∀ g, IsFrobenius v 𝔓 g → ∀ α β, (ρ g⁻¹).val.charpoly.IsRoot α → (ρ g⁻¹).val.charpoly.IsRoot β → ‖e α‖ = ‖e β‖) →
    ∃ (w : ℤ) (m : ℕ), (∀ ι w', Field.IsPure ι ρ w' ↔ w' = w) ∧ HasArithmeticTwist ρ w m ∧
      At ρ fun Φ _ q => ∀ α, Φ.charpoly.IsRoot α → IsIntegral ℤ ((q : PadicAlgCl ℓ) ^ m * α)
  geometric (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r) : Geometric ρ → (∀ ι w, Field.IsPure ι ρ w → At ρ (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w)) ∧
    (IsSemisimple ρ → At ρ fun Φ _ _ => Module.End.IsSemisimple Φ.mulVecLin)
  arithmetic (ℓ r w : ℕ) [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r) : Continuous ρ → IsArithmetic ρ w → FontaineMazurTheory.IsDeRham ρ ∨ IsSemisimple ρ → At ρ fun Φ N q =>
    let V (i : ℤ) := FontaineMazurTheory.weightSpace Φ q (w + i)
    ⨆ i, V i = ⊤ ∧ ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (V i) (V (-i))
  cohomology (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d ℓ i : ℕ) [Fact ℓ.Prime] : Proper.IsSmoothProper d f →
    (∃ (r : ℕ) (ρ : Galois F (PadicAlgCl ℓ) r), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Galois F (PadicAlgCl ℓ) r), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i ρ → Geometric ρ ∧ At ρ (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · i)

structure ArtinType : Prop where
  unramified (n : ℕ) (r : Galois F ℂ n) (A : Sum F) (v : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) : IsArtin rec A r → 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    ((∀ π ∈ A, ∃ a, π.1.2.HasSatakeParameters v a) ↔ ∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), r g = 1) ∧
    ∀ (a : CuspidalRepresentation F → Multiset ℂ) g, (∀ π ∈ A, π.1.2.HasSatakeParameters v (a π)) → IsFrobenius v 𝔓 g → (r g⁻¹).val.charpoly.roots = A.bind a
  roots (n : ℕ) (ψ : Fam F n) (A : Sum F) : IsFamily rec A ψ → IsUnitary A → IsArtinType ψ → ∃ M : ℕ, 0 < M ∧ ∀ v,
    (∀ a : CuspidalRepresentation F → Multiset ℂ, (∀ π ∈ A, π.1.2.HasSatakeParameters v (a π)) → ∀ α ∈ A.bind a, α ^ M = 1) ∧
    ∃ b : Multiset ℂ, (∀ α ∈ b, α ^ M = 1) ∧ ∀ (X : CompletedLFunctionResults.Aux F) s, CompletedLFunctionResults.InverseLocalLFactor₂ X ψ (.inl v) s = (b.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod
  adic (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) :
    let a (r : Galois F ℂ n) : Galois F (PadicAlgCl ℓ) n := (GeneralLinearGroup.map ι.symm.toRingHom).comp r
    (∀ r : Galois F ℂ n, Continuous r → Geometric (a r) ∧ IsSemisimple (a r) ∧ ∀ ψ, Isobaric rec ψ .univ → (ψ.Gal r ↔ Matching ι (a r) ψ)) ∧
    ∀ (τ : Galois F (PadicAlgCl ℓ) n) ψ, Geometric τ → IsSemisimple τ → Isobaric rec ψ .univ → Matching ι τ ψ →
      [Isobaric rec ψ {0} ∧ IsArtinType ψ, ∃ r, τ = a r ∧ Continuous r ∧ ψ.Gal r, (Set.range τ).Finite, ∀ e, Field.HasWeights τ e (Multiset.replicate n 0)].TFAE

def Result : Prop := (∀ (F : Type) [Field F] [NumberField F], WeightMonodromy F AtEveryPlace) ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Descents rec F ∧ FontaineMazur rec F ∧ ArtinType rec F

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
